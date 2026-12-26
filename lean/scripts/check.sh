#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
# Builds the library from its sources and checks the axioms of the main statements.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

for file in lean-toolchain lakefile.toml lake-manifest.json PrintAxioms.lean WeightedYTD/Paper/Final.lean; do
    [[ -s "$file" ]] || { echo "Missing or empty file: $file" >&2; exit 1; }
done

# No open proof, no axiom declaration and no proof by compiled code in any source file.
if grep -rnE --include='*.lean' '(^|[^A-Za-z0-9_])(sorry|native_decide|implemented_by)([^A-Za-z0-9_]|$)|^[[:space:]]*(private |protected |public )*(axiom|unsafe) ' WeightedYTD; then
    echo 'A source file contains a forbidden word, see the lines above.' >&2
    exit 1
fi

if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
build_log=$(mktemp)
trap 'rm -f "$build_log"' EXIT
lake build 2>&1 | tee "$build_log"
# Lean itself reports every open proof, however it is written.
if grep -E 'declaration uses .sorry' "$build_log"; then
    echo 'Lean reports an open proof, see the lines above.' >&2
    exit 1
fi

report=$(lake env lean PrintAxioms.lean)
printf '%s\n' "$report"
expected=$(grep -c '^#print axioms ' PrintAxioms.lean)
found=$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' <<< "$report" || true)
if [[ "$found" != "$expected" ]]; then
    echo "Only $found of $expected statements have exactly the three standard axioms." >&2
    exit 1
fi
echo "PASS Build, source scan and axioms of $found statements."
