#!/usr/bin/env bash
# Every formal check, in the order a reviewer would want them:
#   1. the hand-written model builds and rests on standard axioms only (formal/check.sh);
#   2. the committed Lean translation is the current translation of math.rs (extract.sh);
#   3. the specifications and bridges about the translation build;
#   4. none of them rests on anything but standard axioms.
# Step 2 needs Charon and Aeneas at the pinned commit (AENEAS_DIR); the rest needs only elan.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
echo "== model";      "$here/check.sh" | tail -1
echo "== extraction"; "$here/extracted/extract.sh"
echo "== specs";      ( cd "$here/extracted" && lake build 2>&1 | tail -1 )
echo "== axioms"
out=$(cd "$here/extracted" && lake env lean Axioms.lean 2>&1)
if echo "$out" | grep -q 'sorryAx\|error'; then echo "$out" >&2; echo "FAIL" >&2; exit 1; fi
bad=$(echo "$out" | grep 'depends on axioms' | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | tr -d ' ' \
  | grep -vxE 'propext|Classical.choice|Quot.sound' || true)
[ -z "$bad" ] || { echo "FAIL: unexpected axioms: $bad" >&2; exit 1; }
echo "OK: $(echo "$out" | grep -c 'depends on axioms') theorems about the extracted code, standard axioms only"
