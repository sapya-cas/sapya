#!/bin/sh
# bench_suite.sh — suite of known expressions
# Usage: sh bench_suite.sh [binary]   (default: ./calc)
BIN="${1:-./calc}"; X="${X:-1.1}"; N="${N:-2000000}"
b() { printf "%-52s " "$1"; "$BIN" "$1" "$X" "$N" 2>&1 | tail -1; }

echo "=== arithmetic (ExprTk/muParser baseline) ==="
b "1/sqrt(2*x)"
b "(1-x)^(1/3)"
b "cos(x)/x"
b "sin(x)+cos(x)+tan(x)"
b "(sin(x)+cos(x)+tan(x))*(sin(x)-cos(x)-tan(x))"

echo "=== polynomials (Horner-friendly) ==="
b "x^5+3*x^4-7*x^3+2*x^2-x+9"
b "(x+1)*(x+2)*(x+3)*(x+4)*(x+5)"

echo "=== CSE (repeated subexpressions) ==="
b "sin(x)^2*sin(x)^2*sin(x)^2*sin(x)^2"
b "(sin(x)+cos(x))^2*(sin(x)-cos(x))^2"
b "sin(x)^2+cos(x)^2"     # identity = 1

echo "=== deep nesting ==="
b "sin(sin(sin(sin(sin(sin(sin(sin(sin(sin(x))))))))))"
b "exp(atan(sin(cos(tanh(x)))))"
b "ln(exp(exp(atan(x))))"

echo "=== mixed transcendentals ==="
b "exp(sin(x))*ln(cos(x)+2)"
b "erf(sin(x))*tanh(cos(x))"

echo "=== symbolic quadrature (solves without integrating) ==="
b "int(x^3,1)"
b "int(exp(x)*sin(x),2)"
b "int(d(sin(x^2),3),3)"

echo "=== numeric quadrature (does not solve) ==="
b "int(sin(x)/x,1,0,1)"
b "int(sqrt(1-x^2),1,0,1)"
b "int(sin(x)^2,4,0,pi)"
b "int(int(int(int(sin(exp(x)),1),1),1),1)"   # heavy tail

echo "=== symbolic derivatives ==="
b "d(d(d(d(sin(exp(x)),1),1),1),1)"
b "d(d(x^x,1),1)"
