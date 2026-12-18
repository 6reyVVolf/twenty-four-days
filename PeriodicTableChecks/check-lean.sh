#!/usr/bin/env bash
# Usage: bash check-lean.sh /absolute/path/to/twenty-four-days/lean
# Invoke from an environment where Lean and Lake 4.37.0 are on PATH.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?pass the repository lean directory}"
lean --version
lake build
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$(lake env printenv LEAN_PATH):$out"
for name in ChemicalSharp TableEvery; do
    lean --root=review -o "$out/$name.olean" "review/$name.lean"
done
for name in ShareLimit Boundary StrictCheck StrictRounding Consequences LateMargins; do
    printf 'Checking %s\n' "$name"
    lean --root="$here" -o "$out/$name.olean" "$here/$name.lean" | tee "$out/$name.log"
    if grep -qE 'error|warning|sorryAx|ofReduceBool|trustCompiler' "$out/$name.log"; then
        exit 1
    fi
    grep -Fq 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/$name.log"
done
leanchecker --verbose ShareLimit Boundary StrictCheck StrictRounding Consequences LateMargins
printf 'Lean checks and replay finished.\n'
