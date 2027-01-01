#!/bin/sh
# build.sh -- build Sapya with g++ (C++23).  Usage: sh build.sh [output]
# Default output: calc.  This is the official build (-O3 + LTO);
# build_fast.sh is the -O1 iteration build and never lands anything.
# If -march=native fails on another machine, override the flags, e.g.
#   CXXFLAGS="-std=c++23 -O3 -fno-math-errno -fno-trapping-math -ffp-contract=fast -flto" sh build.sh
set -e
cd "$(dirname "$0")"
OUT="${1:-calc}"
CXX="${CXX:-g++}"
CXXFLAGS="${CXXFLAGS:--std=c++23 -O3 -march=native -fno-math-errno -fno-trapping-math -ffp-contract=fast -flto}"
# Dual layout (round 1011, same scheme as build_lib.sh in round 1010):
# the repository keeps the sources in src/ (owner decision 26/12/2026),
# the working tree keeps them flat next to this script.  Compile from
# wherever calc.cpp actually is.
SRC="."
[ -f src/calc.cpp ] && SRC="src"
command -v "$CXX" >/dev/null 2>&1 || { echo "error: $CXX not found" >&2; exit 1; }
# shellcheck disable=SC2086 # CXXFLAGS is a word list by design
"$CXX" $CXXFLAGS -I"$SRC" "$SRC/calc.cpp" -o "$OUT"
ls -lh "$OUT"
echo "ok: $OUT"
