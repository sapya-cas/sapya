# Sapya — build com g++ (fontes em src/)
# O comentário original em src/calc.cpp só citava clang++; o g++ 13.3 (Ubuntu 24.04)
# compila limpo com as mesmas flags. Se -march=native falhar noutra máquina,
# rode: make CXXFLAGS="-std=c++23 -O3 -fno-math-errno -fno-trapping-math -ffp-contract=fast -flto"
CXX ?= g++
CXXFLAGS ?= -std=c++23 -O3 -march=native -fno-math-errno -fno-trapping-math -ffp-contract=fast -flto

calc: src/calc.cpp $(wildcard src/*.hpp)
	$(CXX) $(CXXFLAGS) src/calc.cpp -o calc

test: calc
	CALC_WARMUP=0 ./calc --selftest
	CALC_WARMUP=0 ./calc --vmtest

clean:
	rm -f calc

.PHONY: test clean
