# Deciding stability on the real line

This repository accompanies Jun Liu's *Deciding stability on the real line*.
The Lean project proves the main results of Sections 2–8 of the manuscript.
Start with [Verified.lean](Scalar/Verified.lean) for the conclusions that use
complex Schanuel, [FixedFamilies.lean](Scalar/FixedFamilies.lean) for the
one-parameter hardness results, and [BasinReduction.lean](Scalar/BasinReduction.lean)
for the basin impossibility theorems.
[EquilibriumCount.lean](Scalar/EquilibriumCount.lean) proves the sharp
threshold for a sink with a bounded basin when all equilibria are hyperbolic.
With at most four equilibria, including the origin, both endpoints are
computable. With at most five, no algorithm always finds an inner radius.
The [theorem guide](THEOREMS.md) gives the precise promises and the
differences between the formal and printed proofs.
OpenAI Codex assisted in developing and checking the formalization.

## Reproduce the full check

Run these commands from the directory containing this file. You need Git
with sparse checkout support, Bash, Python 3 and elan. The project pins
Lean 4.34.1 and Mathlib in `lean-toolchain` and `lake-manifest.json`.

```sh
lake exe cache get
bash fetch-proofs.sh all
python3 verify-full.py
```

The first build compiles several thousand external proof modules. Allow
ample time and disk space. Set `LEAN_NUM_THREADS` to limit parallelism if
memory is scarce. Subsequent runs can use the existing Lake build.

The verifier builds the core library, checks [Audit.lean](Audit.lean),
then checks [Arithmetic.lean](Scalar/Arithmetic.lean), [Verified.lean](Scalar/Verified.lean)
and [AuditFull.lean](AuditFull.lean) together with the external Schanuel proof.
It exits unsuccessfully on a failed command, a missing or duplicated audit
entry, or an axiom outside `propext`, `Classical.choice` and `Quot.sound`.
The current lists contain 104 core declarations and 21 joint declarations.
The full audit also asks Lean for the transitive axiom dependencies of
all 6,721 declarations in the 279 project modules, including private
lemmas and generated auxiliaries. The verifier checks that the module
count agrees with the source tree.
An explicit hypothesis in a theorem's type does not appear in an axiom list.
For the conclusions with the arithmetic hypotheses discharged, inspect the
statements in `Scalar.Verified`.

On hosts with a low Linux `vm.max_map_count`, loading all the libraries
together can exhaust the number of file mappings. The verifier keeps all
Lean proof data, including private proofs, and omits optional compiler IR
for mathematical dependencies outside the Lean and tactic namespaces in
the three final invocations. It writes setup files under `.lake/full-check`.
On a host with enough mappings the ordinary Lake target is
`lake build Scalar.Verified`, followed by `lake env lean AuditFull.lean`.

## Work on the core alone

```sh
lake exe cache get
bash fetch-proofs.sh core
python3 verify-full.py --core
```

This checks the [core imports](Scalar.lean) and the first audit. It keeps
`Scalar.Schanuel` explicit where needed. The lower bounds and the fixed
templates use the checked polynomial single-fold theorem. For day-to-day
work after the initial checkout, `lake build Scalar` rebuilds the core.

## Arithmetic sources

Both proofs come from [OpenAI's formal mathematics repository](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory)
at revision `0a7d702ba75db81ba09de7600adeefcd637588c1`. The fetch script
checks out the relevant sources under `.lake/proofs`. The full selection
in [proof-paths.txt](proof-paths.txt) groups the dependencies listed in
[Sutherland's verification](https://math.mit.edu/~drew/schanuel/index.html)
by directory and includes the single-fold proof. Both targets use Mathlib
revision `d13f23b723b8a846827a245b89c10fc7d3f11612`.

The proofs establish existence, termination on promised inputs and
correctness of partial recursive algorithms. The project does not supply
an executable stability solver.
