#!/usr/bin/env bash
# Fetch proof sources only. Lake uses this project's own pinned Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
revision=0a7d702ba75db81ba09de7600adeefcd637588c1
url=https://github.com/openai/math.git
destination=.lake/proofs
patterns=$PWD/proof-paths.txt
case "${1:-core}" in
  core|all) ;;
  *) echo "Usage: bash fetch-proofs.sh [core|all]" >&2; exit 2 ;;
esac
mkdir -p "$destination"
if [[ ! -d $destination/.git ]]; then
  git init -q "$destination"
  git -C "$destination" remote add origin "$url"
fi
cd "$destination"
[[ $(git remote get-url origin) == "$url" ]]
if git rev-parse --verify -q HEAD >/dev/null; then
  [[ $(git rev-parse HEAD) == "$revision" ]]
  [[ -z $(git status --porcelain) ]]
else
  git fetch --depth 1 --filter=blob:none origin "$revision"
fi
# A core-only invocation preserves any existing full checkout.
if [[ ${1:-core} == all ]]; then
  git sparse-checkout set --no-cone --stdin < "$patterns"
elif [[ ! -d lean/OAI/NumberTheory/SingleFold ]]; then
  git sparse-checkout set --no-cone /lean/OAI/NumberTheory/SingleFold/
fi
git checkout --detach "$revision"
