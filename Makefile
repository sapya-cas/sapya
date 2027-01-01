# Sapya -- build with g++ (C++23)
# If -march=native fails on another machine, override the flags, e.g.
#   make CXXFLAGS="-std=c++23 -O3 -fno-math-errno -fno-trapping-math -ffp-contract=fast -flto"
CXX ?= g++
CXXFLAGS ?= -std=c++23 -O3 -march=native -fno-math-errno -fno-trapping-math -ffp-contract=fast -flto

# Dual layout (round 1011): the repository keeps the sources in src/
# (owner decision 26/12/2026), the working tree keeps them flat here.
SRC := $(if $(wildcard src/calc.cpp),src,.)

calc: $(SRC)/calc.cpp $(wildcard $(SRC)/*.hpp)
	$(CXX) $(CXXFLAGS) -I$(SRC) $(SRC)/calc.cpp -o calc

test: calc
	CALC_WARMUP=0 ./calc --selftest
	CALC_WARMUP=0 ./calc --vmtest
	@if [ -f table_20261203.csv ]; then \
		CALC_WARMUP=0 ./calc --table table_20261203.csv; \
	else echo "skipping table gate: table_20261203.csv not present"; fi
	@if [ -f bench_suite.sh ]; then \
		CALC_WARMUP=0 sh bench_suite.sh ./calc; \
	else echo "skipping bench suite: bench_suite.sh not present"; fi

clean:
	rm -f calc

.PHONY: test clean
