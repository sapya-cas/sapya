#!/bin/sh
# build_fast.sh -- fast iteration build (-O1, no LTO) for harness and
# correction cycles during a round.  Usage: sh build_fast.sh [output]
# (default: calc_fast)
#
# This is NOT the official binary: nothing lands on a fast build.  The
# final build is always `sh build.sh` (-O3 -flto), run once for the
# official gates (UB has shown up only under LTO before, round 479).
# Cat approved this protocol on 14/12/2026; see progress.md, round
# time budget.  Measured fast build 3m31-3m44, final 6m22-6m35
# (corrected measurements, 23/12/2026).
set -e
cd "$(dirname "$0")"
OUT="${1:-calc_fast}"
if [ "$OUT" = "calc" ]; then
  echo "error: refusing to overwrite the official calc with a fast build" >&2
  echo "use sh build.sh for the official binary" >&2
  exit 1
fi
CXX="${CXX:-g++}"
# Dual layout (round 1011): repository sources live in src/, the
# working tree keeps them flat next to this script.
SRC="."
[ -f src/calc.cpp ] && SRC="src"
command -v "$CXX" >/dev/null 2>&1 || { echo "error: $CXX not found" >&2; exit 1; }
"$CXX" -std=c++23 -O1 -march=native -fno-math-errno -fno-trapping-math -ffp-contract=fast -I"$SRC" "$SRC/calc.cpp" -o "$OUT"
ls -lh "$OUT"
echo "ok: $OUT (iteration build only; final gates need sh build.sh)"
