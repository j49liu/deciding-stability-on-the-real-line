"""Build the proofs and enforce the axiom lists in both audit files.

The joint import supports hosts with a low Linux vm.max_map_count.
All .olean parts, including private proofs, remain available. The final
three modules only apply previously proved theorems. They need no separate
compiler IR from the mathematical libraries outside Lean and tactic support.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
LIBRARY = ROOT / ".lake/build/lib/lean"
SETUP = ROOT / ".lake/full-check"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_axioms(source, output):
    """Match each named declaration against its own report from Lean."""
    expected = re.findall(r"^#print axioms (\S+)$", source, re.MULTILINE)
    if not expected or len(set(expected)) != len(expected):
        raise ValueError("An audit must list distinct declarations")
    found = []
    for name, deps in re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        output,
    ):
        extra = {s.strip() for s in deps.split(",") if s.strip()} - ALLOWED
        if extra:
            raise ValueError(f"Unexpected axioms in {name}: {sorted(extra)}")
        found.append(name)
    if found != expected:
        raise ValueError(f"Audit results differ from the requested list: {found}")
    return len(found)


def audit(name, options=()):
    source = ROOT / (name + ".lean")
    result = subprocess.run(
        ["lake", "env", "lean", "-j4", *options, source.name],
        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    count = check_axioms(source.read_text(encoding="utf-8"), result.stdout)
    if name == "AuditFull":
        total = 1 + sum(1 for _ in (ROOT / "Scalar").rglob("*.lean"))
        report = re.search(r"Checked (\d+) declarations in (\d+) Scalar modules", result.stdout)
        if not report or int(report[1]) < count or int(report[2]) != total:
            raise ValueError(f"Expected axiom checks for all {total} Scalar modules")
    print(f"{name} passed for {count} declarations", flush=True)


def proof_files():
    artifacts = {}
    for base, namespace in [
        (LIBRARY, "OAI"),
        (ROOT / ".lake/packages/mathlib/.lake/build/lib/lean", "Mathlib"),
    ]:
        for path in (base / namespace).rglob("*.olean"):
            rel = path.relative_to(base)
            if "Tactic" in rel.parts or "Lean" in rel.parts:
                continue
            if Path(str(path) + ".private").exists():
                name = ".".join(rel.with_suffix("").parts)
                artifacts[name] = [[str(path) + suffix for suffix in ("", ".server", ".private")]]
    return artifacts


def verify(core_only):
    targets = ["Scalar"]
    if not core_only:
        targets.append("OAI.NumberTheory.Transcendence.Schanuel")
    subprocess.run(["lake", "build", *targets], cwd=ROOT, check=True)
    audit("Audit")
    if core_only:
        return
    SETUP.mkdir(exist_ok=True)
    artifacts = proof_files()
    for name in ("Scalar.Arithmetic", "Scalar.Verified", "AuditFull"):
        module = Path(*name.split("."))
        setup = SETUP / (name + ".json")
        setup.write_text(json.dumps({
            "name": name, "options": {}, "plugins": [], "dynlibs": [],
            "isModule": False, "importArts": artifacts,
        }))
        print(f"Checking {name}", flush=True)
        if name == "AuditFull":
            audit(name, ["--setup", str(setup)])
            continue
        subprocess.run(
            ["lake", "env", "lean", "-j4", "--setup", str(setup),
             "-o", str(LIBRARY / module.with_suffix(".olean")), str(module.with_suffix(".lean"))],
            cwd=ROOT, check=True,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", action="store_true", help="omit the external Schanuel proof")
    verify(parser.parse_args().core)
