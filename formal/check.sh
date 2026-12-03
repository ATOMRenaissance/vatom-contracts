#!/usr/bin/env bash
# Build every proof, then refuse if any headline theorem rests on anything but Lean's standard
# axioms (in particular `sorryAx`, an unfinished proof).
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
lake build
out=$(lake env lean Axioms.lean 2>&1)
echo "$out"
if echo "$out" | grep -q 'sorryAx\|error'; then echo "FAIL: unfinished proof or error" >&2; exit 1; fi
bad=$(echo "$out" | grep 'depends on axioms' | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | tr -d ' ' \
  | grep -vxE 'propext|Classical.choice|Quot.sound' || true)
[ -z "$bad" ] || { echo "FAIL: unexpected axioms: $bad" >&2; exit 1; }
echo "OK: all proofs complete"
