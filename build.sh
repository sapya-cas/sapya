#!/bin/sh
# build.sh — compila o cacak2 com g++ (C++23). Uso: sh build.sh [saída]
# Equivalente ao comando do comentário em src/calc.cpp, com g++ no lugar do clang++.
set -e
cd "$(dirname "$0")"
OUT="${1:-calc}"
CXX="${CXX:-g++}"
command -v "$CXX" >/dev/null 2>&1 || { echo "erro: $CXX não encontrado" >&2; exit 1; }
"$CXX" -std=c++23 -O3 -march=native -fno-math-errno -fno-trapping-math -ffp-contract=fast -flto src/calc.cpp -o "$OUT"
ls -lh "$OUT"
echo "ok: $OUT"
