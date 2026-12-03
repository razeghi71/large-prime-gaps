#!/usr/bin/env bash
# Checks that the Lean files prove what the paper claims, using only Lean's standard axioms:
#   1. builds the library (all proofs are checked by the Lean kernel);
#   2. prints `#print axioms` for every theorem of docs/PAPER_MAP.md and compares the output with
#      scripts/expected_axioms.txt (each must depend on propext, Classical.choice, Quot.sound only);
#   3. rejects `sorry`, `admit`, `native_decide`, `implemented_by` and `axiom` declarations in the
#      sources, and lines longer than 100 characters.
# Exits with a non-zero status on any problem.
set -euo pipefail
cd "$(dirname "$0")/.."

LAKE="${LAKE:-lake}"
if ! command -v "$LAKE" >/dev/null 2>&1; then LAKE="$HOME/.elan/bin/lake"; fi

status=0
fail() { echo "FAIL: $*" >&2; status=1; }

echo "== 1. Mathlib cache"
if [ ! -d .lake/packages/mathlib/.lake/build/lib ]; then
  "$LAKE" exe cache get
fi

echo "== 2. Build"
build_log=$(mktemp)
if ! "$LAKE" build 2>&1 | tee "$build_log"; then
  fail "lake build failed"
fi
if grep -q "declaration uses 'sorry'" "$build_log"; then fail "a declaration uses sorry"; fi
rm -f "$build_log"

echo "== 3. Axioms"
"$LAKE" env lean scripts/check_axioms.lean > axioms.out 2>&1 || fail "check_axioms.lean failed"
if diff -u scripts/expected_axioms.txt axioms.out; then
  echo "all $(wc -l < axioms.out | tr -d ' ') theorems depend only on [propext, Classical.choice, Quot.sound]"
else
  fail "axiom output differs from scripts/expected_axioms.txt"
fi

echo "== 4. Forbidden keywords and line length"
src=(LargePrimeGaps LargePrimeGaps.lean scripts/check_axioms.lean)
if grep -rnwE 'sorry|admit|native_decide|implemented_by' --include='*.lean' "${src[@]}"; then
  fail "forbidden keyword"
fi
if grep -rnE '^[[:space:]]*((private|protected|noncomputable|unsafe)[[:space:]]+)*axiom[[:space:]]' --include='*.lean' "${src[@]}"; then
  fail "axiom declaration"
fi
if grep -rnE '^[[:space:]]*(unsafe|@\[extern|@\[implemented_by)' --include='*.lean' "${src[@]}"; then
  fail "unsafe or extern declaration"
fi
long=$(python3 - "${src[@]}" <<'PY'
import pathlib, sys
for root in sys.argv[1:]:
    p = pathlib.Path(root)
    for f in ([p] if p.is_file() else sorted(p.rglob('*.lean'))):
        for i, line in enumerate(f.read_text(encoding='utf-8').splitlines(), 1):
            if len(line) > 100:
                print(f"{f}:{i}")
PY
)
if [ -n "$long" ]; then echo "$long"; fail "lines longer than 100 characters"; fi

if [ "$status" -eq 0 ]; then echo "== OK: all checks passed"; else echo "== FAILED" >&2; fi
exit "$status"
