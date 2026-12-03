#!/usr/bin/env bash
# Regenerate the Lean translation of contracts/vatom/src/math.rs and compare it with the committed
# VatomMath/Types.lean and VatomMath/Funs.lean.
#
#   formal/extracted/extract.sh          # check: fail if the committed translation is stale
#   formal/extracted/extract.sh --write  # update the committed translation
#
# The specifications in VatomMath/Spec.lean are proved against the committed translation, so this
# check is what ties them to the code that is compiled and deployed. Needs Charon and Aeneas at the
# commit pinned in lakefile.toml: clone https://github.com/AeneasVerif/aeneas, check out that
# commit, build it with `make setup-charon && make`, and point AENEAS_DIR at the checkout.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
crate="$here/../../contracts/vatom"
aeneas_dir="${AENEAS_DIR:?set AENEAS_DIR to an Aeneas checkout at the pinned commit; see the header}"
work="$(mktemp -d)"; trap 'rm -rf "$work"' EXIT

# The proofs were checked against the translation this exact Aeneas produces; a different version
# can translate differently, so refuse to compare against anything else.
pinned=$(sed -n 's/^rev = "\([0-9a-f]*\)"$/\1/p' "$here/lakefile.toml" | head -1)
actual=$(git -C "$aeneas_dir" rev-parse HEAD)
[ "$pinned" = "$actual" ] || { echo "Aeneas at $aeneas_dir is $actual, lakefile.toml pins $pinned" >&2; exit 1; }

( cd "$crate" && "$aeneas_dir/charon/bin/charon" cargo --preset=aeneas --start-from 'vatom::math' \
    --dest-file "$work/vatom_math.llbc" -- --lib ) > "$work/charon.log" 2>&1 \
  || { cat "$work/charon.log" >&2; exit 1; }
"$aeneas_dir/bin/aeneas" -backend lean -split-files -dest "$work" "$work/vatom_math.llbc" \
  > "$work/aeneas.log" 2>&1 || { cat "$work/aeneas.log" >&2; exit 1; }
if grep -q 'Error' "$work/aeneas.log"; then grep 'Error' "$work/aeneas.log" >&2; exit 1; fi

if [ "${1:-}" = "--write" ]; then
  cp "$work/Types.lean" "$work/Funs.lean" "$here/VatomMath/"
  echo "updated VatomMath/Types.lean and VatomMath/Funs.lean"
  exit 0
fi
stale=0
for f in Types.lean Funs.lean; do
  diff -q "$work/$f" "$here/VatomMath/$f" >/dev/null || { echo "STALE: VatomMath/$f differs from math.rs" >&2; stale=1; }
done
[ "$stale" = 0 ] || { echo "Run extract.sh --write, then rebuild and fix the proofs." >&2; exit 1; }
echo "OK: VatomMath/ is the current translation of math.rs"
