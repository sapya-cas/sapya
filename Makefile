# cacak2 v5-improved — build com g++
# O comentário original em calc.cpp só citava clang++; o g++ 13.3 (Ubuntu 24.04)
# compila limpo com as mesmas flags. Se -march=native falhar noutra máquina,
# rode: make CXXFLAGS="-std=c++23 -O3 -fno-math-errno -fno-trapping-math -ffp-contract=fast -flto"
CXX ?= g++
CXXFLAGS ?= -std=c++23 -O3 -march=native -fno-math-errno -fno-trapping-math -ffp-contract=fast -flto

calc: calc.cpp common.hpp engine.hpp symbolic.hpp parser.hpp vmath.hpp tape.hpp gen.hpp
	$(CXX) $(CXXFLAGS) calc.cpp -o calc

test: calc
	CALC_WARMUP=0 ./calc --selftest
	CALC_WARMUP=0 ./calc --vmtest
	CALC_WARMUP=0 ./calc --table table_20261203.csv
	CALC_WARMUP=0 sh bench_suite.sh ./calc

clean:
	rm -f calc

.PHONY: test clean
