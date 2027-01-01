#!/bin/sh
# build_lib.sh -- shared library with the C ABI (sapya_capi.cpp) for the
# Python wrapper.  Usage: sh build_lib.sh [output] [--fast]
# Default output libsapya.so, -O3+LTO like build.sh; --fast is the
# -O1 iteration build (nothing lands on it, same protocol as
# build_fast.sh).  -march=$SAPYA_MARCH, default native for
# development; the distributable wheel build (setup.py, round 971)
# sets SAPYA_MARCH=x86-64-v2.
set -e
cd "$(dirname "$0")"
OUT="libsapya.so"
FAST=0
for a in "$@"; do
  case "$a" in
    --fast) FAST=1 ;;
    *) OUT="$a" ;;
  esac
done
CXX="${CXX:-g++}"
MARCH="${SAPYA_MARCH:-native}"
# Dual layout (round 1010): the repository keeps the sources in src/
# (owner decision 26/12/2026), the working tree keeps them flat next
# to this script.  Compile from wherever sapya_capi.cpp actually is.
SRC="."
[ -f src/sapya_capi.cpp ] && SRC="src"
command -v "$CXX" >/dev/null 2>&1 || { echo "error: $CXX not found" >&2; exit 1; }
if [ "$FAST" = 1 ]; then
  "$CXX" -std=c++23 -O1 -march=$MARCH -fno-math-errno -fno-trapping-math \
    -ffp-contract=fast -fPIC -shared -I"$SRC" "$SRC/sapya_capi.cpp" -o "$OUT"
else
  "$CXX" -std=c++23 -O3 -march=$MARCH -fno-math-errno -fno-trapping-math \
    -ffp-contract=fast -flto -fPIC -shared -I"$SRC" "$SRC/sapya_capi.cpp" -o "$OUT"
fi
ls -lh "$OUT"
echo "ok: $OUT"
