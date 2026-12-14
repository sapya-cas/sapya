#pragma once
#include "symbolic.hpp"

namespace {

// ---------------- parser (descida recursiva) ----------------
struct Parser {
    Engine& e;
    std::string s;
    std::size_t p = 0;
    bool allowY = false;  // y so existe dentro dos dois primeiros argumentos de solve2 e do 1o de ode/ode2
    bool allowYp = false;  // yp (= y') so existe no 1o argumento de ode2
    bool allowZ = false;  // z (2a variavel dependente) so existe nos dois 1os argumentos de odesys
    bool allowU = false;  // y1..yn so existem nos n 1os argumentos de odesysn
    int maxU = 0;  // n de odesysn: y1..yn validos sao 1..maxU

    Parser(Engine& eng, std::string_view src) : e(eng), s(src) {}

    void ws() { while (p < s.size() && s[p] == ' ') ++p; }
    char peek() { ws(); return p < s.size() ? s[p] : '\0'; }
    [[noreturn]] void fail(const std::string& m) { throw std::runtime_error(m + " (pos " + std::to_string(p) + ")"); }
    void expect(char c) { if (peek() != c) fail(std::string("esperado '") + c + "'"); ++p; }

    Id parse() {
        Id r = expr();
        if (peek() == '=') fail("equacao precisa de solve: use solve(LHS=RHS,a,b)");
        if (peek() != '\0') fail("lixo no fim da expressao");
        return r;
    }
    // Equacao LHS=RHS (so no 1o argumento de solve): resolve como
    // LHS-RHS = 0, sem tocar no resto da gramatica. Sem '=', e so expr().
    Id equation() {
        Id l = expr();
        if (peek() == '=') { ++p; return e.sub(l, expr()); }
        return l;
    }
    // Expressao com x e y (so o 1o argumento de ode): liga allowY
    // durante o parse do argumento e restaura.
    Id exprY() {
        const bool old = allowY;
        allowY = true;
        Id r = expr();
        allowY = old;
        return r;
    }
    // Expressao com x, y e yp (= y') (so o 1o argumento de ode2):
    // liga allowY e allowYp durante o parse do argumento e restaura.
    Id exprYY() {
        const bool oldY = allowY, oldYp = allowYp;
        allowY = true; allowYp = true;
        Id r = expr();
        allowY = oldY; allowYp = oldYp;
        return r;
    }
    // Expressao com x, y e z (so os dois 1os argumentos de odesys):
    // liga allowY e allowZ durante o parse do argumento e restaura.
    Id exprYZ() {
        const bool oldY = allowY, oldZ = allowZ;
        allowY = true; allowZ = true;
        Id r = expr();
        allowY = oldY; allowZ = oldZ;
        return r;
    }
    // Expressao com x e y1..yn (so os n 1os argumentos de odesysn):
    // liga allowU com o teto n durante o parse do argumento e restaura.
    Id exprU(int n) {
        const bool oldU = allowU;
        const int oldM = maxU;
        allowU = true; maxU = n;
        Id r = expr();
        allowU = oldU; maxU = oldM;
        return r;
    }
    // Equacao LHS=RHS com x e y (so os dois primeiros argumentos de
    // solve2): liga allowY durante o parse do argumento e restaura.
    Id equationY() {
        const bool old = allowY;
        allowY = true;
        Id r = equation();
        allowY = old;
        return r;
    }
    // Equacao LHS=RHS com x, y e z (so os argumentos de groebner):
    // liga allowY e allowZ durante o parse do argumento e restaura.
    Id equationYZ() {
        const bool oldY = allowY, oldZ = allowZ;
        allowY = true; allowZ = true;
        Id r = equation();
        allowY = oldY; allowZ = oldZ;
        return r;
    }
    Id expr() {
        Id l = term();
        for (;;) {
            char c = peek();
            if (c == '+') { ++p; l = e.add(l, term()); }
            else if (c == '-') { ++p; l = e.sub(l, term()); }
            else return l;
        }
    }
    Id term() {
        Id l = unary();
        for (;;) {
            char c = peek();
            if (c == '*') { ++p; l = e.mul(l, unary()); }
            else if (c == '/') { ++p; l = e.dv(l, unary()); }
            else return l;
        }
    }
    Id unary() {
        char c = peek();
        if (c == '-') { ++p; return e.ng(unary()); }
        if (c == '+') { ++p; return unary(); }
        return power();
    }
    Id power() {
        Id b = atom();
        if (peek() == '^') { ++p; return e.pw(b, unary()); }
        return b;
    }
    Id atom() {
        char c = peek();
        if ((c >= '0' && c <= '9') || c == '.') {
            char* end = nullptr;
            double v = std::strtod(s.c_str() + p, &end);
            p = static_cast<std::size_t>(end - s.c_str());
            return e.cst(v);
        }
        if (c == '(') { ++p; Id r = expr(); expect(')'); return r; }
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_') {
            std::size_t st = p;
            while (p < s.size() && ((s[p] >= 'a' && s[p] <= 'z') || (s[p] >= 'A' && s[p] <= 'Z') ||
                                    (s[p] >= '0' && s[p] <= '9') || s[p] == '_')) ++p;
            std::string name = s.substr(st, p - st);
            if (peek() != '(') {
                if (name == "x") return Engine::X;
                if (name == "y") {
                    if (!allowY) fail("identificador desconhecido: y (y so existe dentro de solve2, ode, ode2, odesys, factor, simplify, expand, pd, grad, hess, lap, jac, jacdet, div, curl, pint, int2, int3, cov2, cov3, polar, cyl, sph, lint, surf, crit, critval, critclass, lagr, lagrval, mtaylor, mtaylor3, mlimit, mlimit3, groebner, gsolve, gcsolve, nsolve2 e nsolve3)");
                    return Engine::Y;
                }
                if (name == "yp") {
                    if (!allowYp) fail("identificador desconhecido: yp (yp so existe dentro de ode2)");
                    return Engine::YP;
                }
                if (name == "z") {
                    if (!allowZ) fail("identificador desconhecido: z (z so existe dentro de odesys, groebner, gsolve, gcsolve, nsolve3, factor, simplify, expand, pd, grad, pint, int2, int3, cov2, cov3, polar, cyl, sph, lint e surf)");
                    return Engine::Z;
                }
                if (name[0] == 'y' && name.size() > 1 && name.size() <= 3) {
                    // y1..yn: variaveis de estado de odesysn (y sozinho
                    // continua sendo o de solve2/ode/ode2/odesys).
                    bool alld = true;
                    for (std::size_t j = 1; j < name.size(); ++j)
                        if (name[j] < '0' || name[j] > '9') alld = false;
                    if (alld) {
                        if (!allowU) fail("identificador desconhecido: " + name + " (y1..yn so existem dentro de odesysn)");
                        const int idx = std::stoi(name.substr(1));
                        if (idx < 1 || idx > maxU)
                            fail("odesysn: " + name + " fora de [1," + std::to_string(maxU) + "]");
                        return e.varU(idx - 1);
                    }
                }
                if (name == "pi") return e.cst(std::numbers::pi);
                if (name == "e") return e.cst(std::numbers::e);
                if (name == "inf") return e.cst(std::numeric_limits<double>::infinity());
                return e.param(name);  // symbolic parameter (part 1); y/yp/z/yN stay reserved above
            }
            ++p;
            if (name == "det") {
                // det(mat(r,c, a11,...,arc)): determinante de matriz
                // quadrada n x n. A matriz nao entra na arvore de
                // expressoes — parseMat le o literal mat(...) do fluxo
                // de tokens e o determinante resolve no parse e volta
                // como constante, compondo com o resto da linguagem
                // (det(...)+1, det(...)^2). Backlog item 5, parte 1:
                // literal de matriz + determinante (detMat, engine.hpp).
                std::vector<double> A;
                int r, c;
                parseMat(A, r, c);
                expect(')');
                if (r != c) fail("det: matriz deve ser quadrada");
                return e.cst(e.detMat(A, r));
            }
            if (name == "inv") {
                // inv(mat(r,c, a11,...,arc), i, j): elemento (i,j) da
                // inversa, indices 1..n (a linguagem e escalar: a
                // matriz nao entra na arvore, como no det — o elemento
                // resolve no parse e volta como constante, compondo
                // com o resto: inv(...)+1, inv(...)^2). Backlog item 5,
                // parte 2: inversa (invMat, engine.hpp) + traco.
                std::vector<double> A;
                int r, c;
                parseMat(A, r, c);
                if (r != c) fail("inv: matriz deve ser quadrada");
                if (peek() != ',') fail("inv(mat(...), i, j)");
                ++p;
                auto idx = [&](Id i, const char* what) -> int {
                    if (e.t[i].hasX || e.t[i].hasY) fail(std::string("inv: ") + what + " deve ser constante");
                    const double v = e.eval(i);
                    if (!std::isfinite(v) || v != std::floor(v) || v < 1 || v > r)
                        fail(std::string("inv: ") + what + " deve ser inteiro entre 1 e " + std::to_string(r));
                    return static_cast<int>(v);
                };
                const int ii = idx(expr(), "i");
                if (peek() != ',') fail("inv(mat(...), i, j)");
                ++p;
                const int jj = idx(expr(), "j");
                expect(')');
                std::vector<double> I;
                if (!e.invMat(A, r, I)) fail("inv: matriz singular (sem inversa)");
                return e.cst(I[static_cast<std::size_t>(ii - 1) * r + (jj - 1)]);
            }
            if (name == "trace") {
                // trace(mat(r,c, a11,...,arc)): soma da diagonal
                // principal (matriz quadrada). Resolve no parse como
                // constante, em long double. Backlog item 5, parte 2.
                std::vector<double> A;
                int r, c;
                parseMat(A, r, c);
                expect(')');
                if (r != c) fail("trace: matriz deve ser quadrada");
                long double tr = 0;
                for (int k = 0; k < r; ++k) tr += static_cast<long double>(A[static_cast<std::size_t>(k) * r + k]);
                return e.cst(static_cast<double>(tr));
            }
            if (name == "transpose") {
                // transpose(mat(r,c, a11,...,arc), i, j): elemento
                // (i,j) da transposta A^T, i.e. A[j][i]. A e r x c, A^T
                // e c x r, logo i em 1..c e j em 1..r. Resolve no parse
                // como constante, compondo com o resto da linguagem
                // (transpose(...)+1, transpose(...)^2). Backlog item 5,
                // parte 3: transposta + multiplicacao.
                std::vector<double> A;
                int r, c;
                parseMat(A, r, c);
                if (peek() != ',') fail("transpose(mat(...), i, j)");
                ++p;
                const int ii = matIdx(expr(), "transpose", "i", c);
                if (peek() != ',') fail("transpose(mat(...), i, j)");
                ++p;
                const int jj = matIdx(expr(), "transpose", "j", r);
                expect(')');
                return e.cst(A[static_cast<std::size_t>(jj - 1) * c + (ii - 1)]);
            }
            if (name == "mmul") {
                // mmul(mat(...), mat(...), i, j): elemento (i,j) do
                // produto A*B. A e r x m, B e m x s, C = A*B e r x s;
                // i em 1..r, j em 1..s. Soma em long double. Resolve no
                // parse como constante, compondo com o resto da
                // linguagem. Backlog item 5, parte 3.
                std::vector<double> A, B;
                int ra, ca, rb, cb;
                parseMat(A, ra, ca);
                if (peek() != ',') fail("mmul(mat(...), mat(...), i, j)");
                ++p;
                parseMat(B, rb, cb);
                if (ca != rb)
                    fail("mmul: dimensoes incompativeis (A e " + std::to_string(ra) + "x" +
                         std::to_string(ca) + ", B e " + std::to_string(rb) + "x" + std::to_string(cb) + ")");
                if (peek() != ',') fail("mmul(mat(...), mat(...), i, j)");
                ++p;
                const int ii = matIdx(expr(), "mmul", "i", ra);
                if (peek() != ',') fail("mmul(mat(...), mat(...), i, j)");
                ++p;
                const int jj = matIdx(expr(), "mmul", "j", cb);
                expect(')');
                long double s = 0;
                for (int k = 0; k < ca; ++k)
                    s += static_cast<long double>(A[static_cast<std::size_t>(ii - 1) * ca + k]) *
                         static_cast<long double>(B[static_cast<std::size_t>(k) * cb + (jj - 1)]);
                return e.cst(static_cast<double>(s));
            }
            if (name == "eig") {
                // eig(mat(r,c, a11,...,arc), k[,p]): k-esimo autovalor
                // (1..n, ordem decrescente por parte real, desempate
                // pela imaginaria) da matriz quadrada; p=1 -> parte
                // real (padrao), p=2 -> parte imaginaria (molde dos
                // complexos cadd/cmul). Frente autovalores, parte 1:
                // n=2 geral (formula estavel); parte 3 (esta): n=2 com
                // D<0 devolve o par conjugado tr/2 +- i*sqrt(-D)/2
                // (k=1 Im>0) via eigMatC em engine.hpp; n>=3 so
                // simetrica (Jacobi; assimetrica -> erro limpo, QR e
                // a parte seguinte). Resolve no parse como constante,
                // compondo com o resto (eig(...)+1, eig(...)^2).
                std::vector<double> A;
                int r, c;
                parseMat(A, r, c);
                if (r != c) fail("eig: matriz deve ser quadrada");
                if (peek() != ',') fail("eig(mat(...), k[,p])");
                ++p;
                const int kk = matIdx(expr(), "eig", "k", r);
                int pp = 1;
                if (peek() == ',') { ++p; pp = matIdx(expr(), "eig", "p", 2); }
                expect(')');
                std::vector<std::complex<long double>> vals;
                const int code = e.eigMatC(A, r, vals);
                if (code == 2) fail("eig: QR nao convergiu");
                if (code != 0) fail("eig: n deve estar entre 2 e 16");
                const long double out = pp == 1 ? vals[static_cast<std::size_t>(kk - 1)].real()
                                                : vals[static_cast<std::size_t>(kk - 1)].imag();
                return e.cst(static_cast<double>(out));
            }
            if (name == "eigvec") {
                // eigvec(mat(r,c, a11,...,arc), k, i[,p]): i-esima
                // componente do k-esimo autovetor (1..n, mesma ordem
                // do eig); p=1 -> parte real (padrao), p=2 -> parte
                // imaginaria. Vetor unitario; fase: componente
                // dominante real positiva. Frente autovalores, parte
                // 2: n=2 geral via (A - l*I); n>=3 simetrica via
                // Jacobi com V acumulado (eigVecMat, engine.hpp).
                // Parte 3 (esta): n=2 com D<0 devolve o autovetor
                // complexo do par conjugado via eigVecMatC (fase da
                // componente dominante = 0). Resolve no parse como
                // constante, compondo com o resto.
                std::vector<double> A;
                int r, c;
                parseMat(A, r, c);
                if (r != c) fail("eigvec: matriz deve ser quadrada");
                if (peek() != ',') fail("eigvec(mat(...), k, i[,p])");
                ++p;
                const int kk = matIdx(expr(), "eigvec", "k", r);
                if (peek() != ',') fail("eigvec(mat(...), k, i[,p])");
                ++p;
                const int ii = matIdx(expr(), "eigvec", "i", r);
                int pp = 1;
                if (peek() == ',') { ++p; pp = matIdx(expr(), "eigvec", "p", 2); }
                expect(')');
                std::vector<std::complex<long double>> vec;
                const int code = e.eigVecMatC(A, r, kk, vec);
                if (code == 2) fail("eigvec: QR nao convergiu");
                if (code != 0) fail("eigvec: n deve estar entre 2 e 16");
                const long double out = pp == 1 ? vec[static_cast<std::size_t>(ii - 1)].real()
                                                : vec[static_cast<std::size_t>(ii - 1)].imag();
                return e.cst(static_cast<double>(out));
            }
            if (name == "odesyslinf") {
                // odesyslinf(mat(n,n,...), f1..fn, x0, y01..y0n, x1[, k]):
                // PVI linear com termo forcado y' = A·y + f(x), y(x0)=y0,
                // A constante via mat(...) — devolve y_k(x1) (k=1..n,
                // padrao 1). As fi sao expressoes em x (sem y1..yn);
                // x0, y0..., x1 e k sao constantes comuns. Resolve no
                // parse como constante (molde do odesyslin). Rank 3,
                // partes 2-3: sistema aumentado com os modos do f
                // (polinomio grau <= 6, P(x)*e^(m*x+d),
                // P(x)*sin/cos(m*x+d), P(x)*sinh/cosh(m*x+d) ou soma;
                // odeSysLinFSolve em symbolic.hpp sobre o expm do
                // odeSysLinCore) — cobre ressonancia; outra forma de f
                // ou divergencia -> erro claro.
                std::vector<double> A;
                int r, c;
                parseMat(A, r, c);
                if (r != c) fail("odesyslinf: matriz deve ser quadrada");
                const int n = r;
                std::vector<Id> fs;
                for (int i = 0; i < n; ++i) {
                    if (peek() != ',') fail("odesyslinf(mat(...), f1..fn, x0, y01..y0n, x1[,k])");
                    ++p;
                    fs.push_back(expr());
                }
                std::vector<Id> args;
                for (int i = 0; i < n + 2; ++i) {
                    if (peek() != ',') fail("odesyslinf(mat(...), f1..fn, x0, y01..y0n, x1[,k])");
                    ++p;
                    args.push_back(expr());
                }
                int kk = 1;
                if (peek() == ',') { ++p; kk = matIdx(expr(), "odesyslinf", "k", n); }
                expect(')');
                for (Id id : fs)
                    if (e.t[id].hasY)
                        fail("odesyslinf: fi devem depender so de x");
                for (Id id : args)
                    if (e.t[id].hasX || e.t[id].hasY)
                        fail("odesyslinf: x0, y01..y0n e x1 devem ser constantes");
                const long double x0 = static_cast<long double>(e.eval(args[0]));
                std::vector<long double> y0(static_cast<std::size_t>(n));
                for (int i = 0; i < n; ++i)
                    y0[static_cast<std::size_t>(i)] =
                        static_cast<long double>(e.eval(args[static_cast<std::size_t>(1 + i)]));
                const long double x1 = static_cast<long double>(e.eval(args[static_cast<std::size_t>(n + 1)]));
                if (!std::isfinite(x0) || !std::isfinite(x1))
                    fail("odesyslinf: x0 e x1 devem ser finitos");
                for (int i = 0; i < n; ++i)
                    if (!std::isfinite(y0[static_cast<std::size_t>(i)]))
                        fail("odesyslinf: condicoes iniciais devem ser finitas");
                const auto res = e.odeSysLinFSolve(A, n, fs, x0, y0, x1);
                const long double rv = res[static_cast<std::size_t>(kk - 1)];
                if (!kPrecise && std::fabs(rv) > 1.7976931348623157e308L)
                    fail("odesyslinf: solucao diverge no intervalo (valor nao-finito)");
                return kPrecise ? e.cst(rv) : e.cst(static_cast<double>(rv));
            }
            if (name == "odesyslin") {
                // odesyslin(mat(n,n,...), x0, y01..y0n, x1[, k]): PVI
                // linear homogeneo y' = A·y, y(x0) = y0, com A constante
                // dada como literal mat(...) — devolve y_k(x1)
                // (k=1..n, padrao 1). O parse e proprio (como o do
                // odesysn): a matriz vem do parseMat (nao entra na
                // arvore), depois x0, as n condicoes iniciais, x1 e o
                // k opcional sao expressoes comuns constantes. Resolve
                // no parse como constante, compondo com o resto da
                // linguagem. Frente integracao geral + EDOs simbolicas
                // (rank 3), parte 1: forma fechada expm(A·dt)·y0 por
                // escala-e-quadratura em complex<long double>
                // (odeSysLinSolve, engine.hpp) — cobre autovalores
                // complexos e defeituosas (Jordan); x1 == x0 devolve
                // y0; x1 < x0 avalia para tras; divergencia -> erro claro.
                std::vector<double> A;
                int r, c;
                parseMat(A, r, c);
                if (r != c) fail("odesyslin: matriz deve ser quadrada");
                const int n = r;
                std::vector<Id> args;
                for (int i = 0; i < n + 2; ++i) {
                    if (peek() != ',') fail("odesyslin(mat(...), x0, y01..y0n, x1[,k])");
                    ++p;
                    args.push_back(expr());
                }
                int kk = 1;
                if (peek() == ',') { ++p; kk = matIdx(expr(), "odesyslin", "k", n); }
                expect(')');
                for (Id id : args)
                    if (e.t[id].hasX || e.t[id].hasY)
                        fail("odesyslin: x0, y01..y0n e x1 devem ser constantes");
                const long double x0 = static_cast<long double>(e.eval(args[0]));
                std::vector<long double> y0(static_cast<std::size_t>(n));
                for (int i = 0; i < n; ++i)
                    y0[static_cast<std::size_t>(i)] =
                        static_cast<long double>(e.eval(args[static_cast<std::size_t>(1 + i)]));
                const long double x1 = static_cast<long double>(e.eval(args[static_cast<std::size_t>(n + 1)]));
                if (!std::isfinite(x0) || !std::isfinite(x1))
                    fail("odesyslin: x0 e x1 devem ser finitos");
                for (int i = 0; i < n; ++i)
                    if (!std::isfinite(y0[static_cast<std::size_t>(i)]))
                        fail("odesyslin: condicoes iniciais devem ser finitas");
                const auto res = e.odeSysLinSolve(A, n, x0, y0, x1);
                // No modo preciso, guarda o long double; no padrao, o
                // cast reproduz o valor em double (molde de ode/odesysn).
                // Acima do alcance do double no modo padrao, o cast
                // viraria inf silencioso — erro claro de divergencia.
                const long double rv = res[static_cast<std::size_t>(kk - 1)];
                if (!kPrecise && std::fabs(rv) > 1.7976931348623157e308L)
                    fail("odesyslin: solucao diverge no intervalo (valor nao-finito)");
                return kPrecise ? e.cst(rv) : e.cst(static_cast<double>(rv));
            }
            if (name == "odesysn") {
                // odesysn(n, f1..fn, x0, y01..y0n, x1[, k]): o numero de
                // funcoes depende do 1o argumento, entao o parse dos
                // argumentos e proprio (nao cabe no laco generico
                // abaixo): n primeiro, depois as n funcoes com y1..yn
                // escopados (exprU), depois x0, as n condicoes
                // iniciais, x1 e o k opcional — todos expressoes comuns.
                if (peek() == ')') fail("odesysn(n, f1..fn, x0, y01..y0n, x1[,k])");
                std::vector<Id> args;
                args.push_back(expr());
                const Node nd0 = e.t[args[0]];
                if (nd0.op != Op::Const || nd0.v != std::floor(nd0.v) || nd0.v < 2 || nd0.v > 16)
                    fail("odesysn: n deve ser inteiro constante entre 2 e 16");
                const int nn = static_cast<int>(nd0.v);
                for (int i = 0; i < nn; ++i) {
                    if (peek() != ',') fail("odesysn(n, f1..fn, x0, y01..y0n, x1[,k])");
                    ++p;
                    args.push_back(exprU(nn));
                }
                for (int i = 0; i < nn + 2; ++i) {
                    if (peek() != ',') fail("odesysn(n, f1..fn, x0, y01..y0n, x1[,k])");
                    ++p;
                    args.push_back(expr());
                }
                if (peek() == ',') { ++p; args.push_back(expr()); }
                expect(')');
                return call(name, args);
            }
            std::vector<Id> args;
            if (peek() != ')') {
                // O 1o argumento de solve aceita equacao (LHS=RHS); os
                // dois primeiros de solve2 aceitam equacao com x e y;
                // os de groebner, gsolve e gcsolve aceitam equacao com
                // x, y e z; o 1o de ode aceita expressao com x e y; o 1o
                // de ode2 aceita expressao com x, y e yp (= y'); os dois
                // 1os de odesys e o 1o de factor e simplify aceitam
                // expressao com x, y e z; os demais sao expressoes comuns.
                args.push_back(name == "solve" || name == "findroot" ? equation() : name == "groebner" || name == "gsolve" || name == "gcsolve" || name == "nsolve3" ? equationYZ() : name == "solve2" || name == "nsolve2" ? equationY() : name == "ode" || name == "dsolve" ? exprY() : name == "ode2" ? exprYY() : name == "odesys" || name == "factor" || name == "simplify" || name == "expand" || name == "pd" || name == "grad" || name == "hess" || name == "lap" || name == "jac" || name == "jacdet" || name == "div" || name == "curl" || name == "pint" || name == "int2" || name == "int3" || name == "cov2" || name == "cov3" || name == "polar" || name == "cyl" || name == "sph" || name == "lint" || name == "surf" || name == "crit" || name == "critval" || name == "critclass" || name == "lagr" || name == "lagrval" || name == "mtaylor" || name == "mtaylor3" || name == "mlimit" || name == "mlimit3" ? exprYZ() : expr());
                while (peek() == ',') { ++p; args.push_back(name == "groebner" || name == "gsolve" || name == "gcsolve" || (name == "nsolve3" && args.size() <= 2) ? equationYZ() : ((name == "solve2" || name == "nsolve2") && args.size() == 1) ? equationY() : name == "odesys" && args.size() == 1 ? exprYZ() : name == "jac" || name == "jacdet" || name == "div" || name == "curl" || name == "pint" || name == "int2" || name == "int3" || name == "cov2" || name == "cov3" || name == "polar" || name == "cyl" || name == "sph" || name == "lint" || name == "surf" || name == "lagr" || name == "lagrval" ? exprYZ() : expr()); }
            }
            expect(')');
            return call(name, args);
        }
        fail("token inesperado");
    }
    int constInt(Id i, int lo, int hi) {
        const Node nd = e.t[i];
        if (nd.op != Op::Const || nd.v != std::floor(nd.v) || nd.v < lo || nd.v > hi)
            fail("ordem deve ser inteiro constante valido");
        return static_cast<int>(nd.v);
    }
    // isConstInt(i): versao sem falha do constInt — diz se o no e uma
    // constante inteira (sem checar faixa). Usada pela desambiguacao
    // de groebner/gsolve/gcsolve com 3+ argumentos (item 11, parte 9):
    // um inteiro constante no fim da lista e seletor (k/s/c), nao equacao.
    bool isConstInt(Id i) const {
        const Node nd = e.t[i];
        return nd.op == Op::Const && nd.v == std::floor(nd.v);
    }
    // matIdx(i, who, what, hi): indice de matriz 1..hi, aceitando
    // expressao constante (1+1 vale); recusa x/y e nao-inteiro, com
    // erro claro prefixado por who ("transpose"/"mmul"). Compartilhado
    // pelas partes do item 5 que indexam matrizes (transpose, mmul).
    int matIdx(Id i, const char* who, const char* what, int hi) {
        if (e.t[i].hasX || e.t[i].hasY) fail(std::string(who) + ": " + what + " deve ser constante");
        const double v = e.eval(i);
        if (!std::isfinite(v) || v != std::floor(v) || v < 1 || v > hi)
            fail(std::string(who) + ": " + what + " deve ser inteiro entre 1 e " + std::to_string(hi));
        return static_cast<int>(v);
    }
    // mat(r,c, a11,...,arc): literal de matriz, linha a linha. r e c
    // inteiros constantes 1..16; elementos constantes e finitos
    // (expressoes constantes valem: mat(2,2, 1+1,2, 3,4)). Le o literal
    // do fluxo de tokens, na posicao atual (que deve estar no 'm' de
    // mat). Compartilhado por det e pelas proximas partes do item 5
    // (inv, trace, ...): a matriz nao entra na arvore de expressoes.
    void parseMat(std::vector<double>& A, int& r, int& c) {
        ws();
        std::size_t st = p;
        while (p < s.size() && ((s[p] >= 'a' && s[p] <= 'z') || (s[p] >= 'A' && s[p] <= 'Z') ||
                                (s[p] >= '0' && s[p] <= '9') || s[p] == '_')) ++p;
        if (s.substr(st, p - st) != "mat") fail("esperado mat(r,c,...)");
        expect('(');
        auto dim = [&](Id i) -> int {
            const Node nd = e.t[i];
            if (nd.op != Op::Const || nd.v != std::floor(nd.v) || nd.v < 1 || nd.v > 16)
                fail("mat: r e c devem ser inteiros constantes entre 1 e 16");
            return static_cast<int>(nd.v);
        };
        const Id ri = expr();
        if (peek() != ',') fail("mat(r,c,...)");
        ++p;
        const Id ci = expr();
        r = dim(ri);
        c = dim(ci);
        const std::size_t m = static_cast<std::size_t>(r) * c;
        A.resize(m);
        for (std::size_t i = 0; i < m; ++i) {
            if (peek() != ',') fail("mat(r,c,...): esperados " + std::to_string(m) + " elementos");
            ++p;
            const Id ei = expr();
            if (e.t[ei].hasX || e.t[ei].hasY) fail("mat: elementos devem ser constantes");
            A[i] = e.eval(ei);
            if (!std::isfinite(A[i])) fail("mat: elementos devem ser finitos");
        }
        expect(')');
    }
    Id call(const std::string& name, const std::vector<Id>& a) {
        static constexpr std::pair<std::string_view, Op> fns[] = {
            {"sin", Op::Sin}, {"cos", Op::Cos}, {"tan", Op::Tan}, {"exp", Op::Exp},
            {"ln", Op::Ln}, {"log", Op::Ln}, {"sqrt", Op::Sqrt}, {"abs", Op::Abs},
            {"atan", Op::Atan}, {"sinh", Op::Sinh}, {"cosh", Op::Cosh}, {"tanh", Op::Tanh},
            {"asin", Op::Asin}, {"acos", Op::Acos}, {"erf", Op::Erf}, {"cbrt", Op::Cbrt},
            {"erfi", Op::Erfi}, {"ei", Op::Ei}, {"li", Op::Li},
            {"si", Op::Si}, {"ci", Op::Ci}, {"dilog", Op::Dilog}, {"clausen", Op::Clausen},
            {"fresnelc", Op::FresnelC}, {"fresnels", Op::FresnelS},
            {"asinh", Op::Asinh}, {"acosh", Op::Acosh}, {"atanh", Op::Atanh}, {"log1p", Op::Log1p},
            {"expm1", Op::Expm1}, {"floor", Op::Floor}};
        for (auto& [n, op] : fns)
            if (name == n) {
                if (a.size() != 1) fail(name + " leva 1 argumento");
                return e.mk(op, a[0]);
            }
        if (name == "hypot" || name == "atan2" || name == "max" || name == "min") {
            if (a.size() != 2) fail(name + " leva 2 argumentos");
            return e.mk(name == "hypot" ? Op::Hypot : name == "atan2" ? Op::Atan2 : name == "max" ? Op::Max : Op::Min,
                        a[0], a[1]);
        }
        if (name == "piecewise") {
            // piecewise(f, t, g) = f for x < t, g for x >= t (heavy
            // pass, item 1 scope (e)). The threshold t is x-free (it
            // may carry parameters / y / z); nest for more pieces:
            // piecewise(f, t1, piecewise(g, t2, h)). Evaluation reads
            // only the taken branch; d() is branchwise a.e.; int()
            // uses the continuous antiderivative when both branches
            // close. Domain: the taken branch's, plus t finite.
            if (a.size() != 3) fail("piecewise(f,t,g): f se x<t, g se x>=t");
            if (e.t[a[1]].hasX) fail("piecewise: limiar t nao pode depender de x");
            if (e.t[a[1]].op == Op::Const && std::isnan(static_cast<double>(e.t[a[1]].v)))
                fail("piecewise: limiar t nao pode ser nan");
            return e.piecewiseNode(a[0], a[1], a[2]);
        }
        if (name == "ceil") {  // ceil(x) = -floor(-x), no separate op
            if (a.size() != 1) fail("ceil leva 1 argumento");
            return e.ng(e.mk(Op::Floor, e.ng(a[0])));
        }
        if (name == "log10" || name == "log2") {
            if (a.size() != 1) fail(name + " leva 1 argumento");
            return e.dv(e.mk(Op::Ln, a[0]), e.cst(std::log(name == "log10" ? 10.0 : 2.0)));
        }
        if (name == "d") {
            if (a.empty() || a.size() > 2) fail("d(f[,n])");
            int n = a.size() > 1 ? constInt(a[1], 0, 64) : 1;
            Id r = a[0];
            for (int k = 0; k < n; ++k) {
                r = e.diff(r);
                e.dmap[r] = {a[0], k + 1};
                e.dnode[{a[0], k + 1}] = r;
            }
            return r;
        }
        if (name == "int") {
            // int(f) | int(f,n) ordem n | int(f,a,b) definida | int(f,n,a,b) ordem n de a ate b
            const std::size_t k = a.size();
            if (k == 0 || k > 4) fail("int(f) | int(f,n) | int(f,a,b) | int(f,n,a,b)");
            int n = 1;
            Id lo = e.cst(0), hi = Engine::X;
            if (k == 2) n = constInt(a[1], 1, 170);
            else if (k == 3) { lo = a[1]; hi = a[2]; }
            else if (k == 4) { n = constInt(a[1], 1, 170); lo = a[2]; hi = a[3]; }
            e.loDefault = (k <= 2);
            return e.integral(a[0], n, lo, hi);
        }
        if (name == "pint" || name == "int2" || name == "int3") {
            // Multivariable part 3: iterated definite integrals.
            //   pint(f,v,lo,hi)                 integral wrt v (1=x,2=y,3=z)
            //   int2(f,v1,lo1,hi1,v2,lo2,hi2)   inner wrt v1, then v2
            //   int3(f,v1,lo1,hi1,v2,lo2,hi2,v3,lo3,hi3)
            // Stage-k limits must be free of v1..vk (they may depend on
            // the remaining variables and on parameters; +-inf allowed).
            // Symbolic when the antiderivative closes, nested adaptive
            // quadrature otherwise (Engine::partialIntegral).
            const int stages = name == "pint" ? 1 : name == "int2" ? 2 : 3;
            if (static_cast<int>(a.size()) != 1 + 3 * stages)
                fail(name == "pint" ? "pint(f,v,lo,hi) com v em 1..3 (x,y,z)"
                     : name == "int2" ? "int2(f,v1,lo1,hi1,v2,lo2,hi2) com v1 != v2 em 1..3"
                                      : "int3(f,v1,lo1,hi1,v2,lo2,hi2,v3,lo3,hi3), v1,v2,v3 permutacao de 1,2,3");
            int vs[3];
            for (int sIdx = 0; sIdx < stages; ++sIdx) {
                const Node vn = e.t[a[1 + 3 * sIdx]];
                if (vn.op != Op::Const || vn.v != std::floor(vn.v) || vn.v < 1 || vn.v > 3)
                    fail(name + ": v deve ser 1, 2 ou 3 (x,y,z)");
                vs[sIdx] = static_cast<int>(vn.v) - 1;
                for (int q = 0; q < sIdx; ++q)
                    if (vs[q] == vs[sIdx]) fail(name + ": variaveis de integracao repetidas");
            }
            Id r = a[0];
            for (int sIdx = 0; sIdx < stages; ++sIdx) {
                const Id lo = a[2 + 3 * sIdx], hi = a[3 + 3 * sIdx];
                for (int q = 0; q <= sIdx; ++q) {
                    const Op vop = vs[q] == 0 ? Op::Var : vs[q] == 1 ? Op::VarY : Op::VarZ;
                    if (e.hasFreeVar(lo, vop) || e.hasFreeVar(hi, vop))
                        fail(name + ": limites da etapa " + std::to_string(sIdx + 1) +
                             " nao podem depender de " + std::string("xyz").substr(vs[q], 1));
                }
                r = e.partialIntegral(r, vs[sIdx], lo, hi);
            }
            return r;
        }
        if (name == "cov2" || name == "cov3" || name == "polar" || name == "cyl" ||
            name == "sph" || name == "lint" || name == "surf") {
            // Multivariable part 4: change of variables and line /
            // surface integrals, composed from int2/int3 (part 3),
            // jacdet (part 2) and simultaneous substitution. The new
            // variables reuse the x/y/z slots, inner stage first,
            // exactly as int2/int3:
            //   cov2(f,g1,g2,lo1,hi1,lo2,hi2)
            //     int int f(g1,g2) |det J(g)| dx dy, g = map (x,y)->(g1,g2)
            //   cov3(f,g1,g2,g3,lo1,hi1,lo2,hi2,lo3,hi3)  analogous
            //   polar(f,rlo,rhi,tlo,thi)  (r cos t, r sin t), r=x, t=y
            //   cyl(f,rlo,rhi,tlo,thi,zlo,zhi)  (r cos t, r sin t, z)
            //   sph(f,rlo,rhi,tlo,thi,plo,phi)  r=x, azimuth t=y,
            //     polar angle p=z from the +z axis:
            //     (r sin p cos t, r sin p sin t, r cos p)
            //   lint(F1,F2,px,py,lo,hi) / lint(F1,F2,F3,px,py,pz,lo,hi)
            //     int F(r(t)).r'(t) dt with t = x slot, p = curve in t
            //   surf(f,px,py,pz,lo1,hi1,lo2,hi2)
            //     scalar int int f(r) |r_u x r_v| du dv, u=x, v=y
            //   surf(F1,F2,F3,px,py,pz,lo1,hi1,lo2,hi2)
            //     flux int int F(r).(r_u x r_v) du dv; the sign is the
            //     parametrization's orientation
            // Stage limits follow int2/int3: stage k is free of
            // variables 1..k and may depend on the outer ones and on
            // parameters. The |det| / |r_u x r_v| factor keeps the
            // value right for any orientation or limit order (named
            // coordinates use their closed factor |r|, r^2 |sin p|);
            // symbolic when the substituted integrand closes
            // (partialIntegral), nested quadrature otherwise. Domain
            // conditions are the integrand's own.
            auto badLim = [&](Id lo, Id hi, int upto) {
                for (int q = 0; q <= upto; ++q) {
                    const Op vop = q == 0 ? Op::Var : q == 1 ? Op::VarY : Op::VarZ;
                    if (e.hasFreeVar(lo, vop) || e.hasFreeVar(hi, vop))
                        fail(name + ": limites nao podem depender de " +
                             std::string("xyz").substr(q, 1) + " nesta etapa");
                }
            };
            auto detJ = [&](const Id* g, int m) {
                Id d[3][3];
                for (int i = 0; i < m; ++i)
                    for (int j = 0; j < m; ++j) d[i][j] = e.diffWrt(g[i], j);
                if (m == 2)
                    return e.sub(e.mul(d[0][0], d[1][1]), e.mul(d[0][1], d[1][0]));
                return e.add(e.add(e.mul(d[0][0], e.sub(e.mul(d[1][1], d[2][2]),
                                                         e.mul(d[1][2], d[2][1]))),
                                   e.mul(d[0][1], e.sub(e.mul(d[1][2], d[2][0]),
                                                        e.mul(d[1][0], d[2][2])))),
                             e.mul(d[0][2], e.sub(e.mul(d[1][0], d[2][1]),
                                                  e.mul(d[1][1], d[2][0]))));
            };
            // factor == NIL: |det J(g)|; else the given closed factor.
            auto cov = [&](Id f, const Id* g, int m, const Id* lim, Id factor) {
                for (int sIdx = 0; sIdx < m; ++sIdx)
                    badLim(lim[2 * sIdx], lim[2 * sIdx + 1], sIdx);
                const Id repl[3] = {g[0], g[1], m == 3 ? g[2] : Engine::Z};
                if (factor == NIL)
                    factor = e.mk(Op::Abs, e.simplifyTree(detJ(g, m)));
                Id r = e.mul(e.substVars(f, repl, m == 2 ? 3 : 7), factor);
                for (int sIdx = 0; sIdx < m; ++sIdx)
                    r = e.partialIntegral(r, sIdx, lim[2 * sIdx], lim[2 * sIdx + 1]);
                return r;
            };
            const Id X = Engine::X, Y = Engine::Y, Z = Engine::Z;
            if (name == "cov2" || name == "cov3") {
                const int m = name == "cov2" ? 2 : 3;
                if (static_cast<int>(a.size()) != 1 + m + 2 * m)
                    fail(name == "cov2" ? "cov2(f,g1,g2,lo1,hi1,lo2,hi2)"
                                        : "cov3(f,g1,g2,g3,lo1,hi1,lo2,hi2,lo3,hi3)");
                return cov(a[0], &a[1], m, &a[1 + m], NIL);
            }
            if (name == "polar" || name == "cyl" || name == "sph") {
                const int m = name == "polar" ? 2 : 3;
                if (static_cast<int>(a.size()) != 1 + 2 * m)
                    fail(name == "polar" ? "polar(f,rlo,rhi,tlo,thi) (r=x, t=y)"
                         : name == "cyl" ? "cyl(f,rlo,rhi,tlo,thi,zlo,zhi) (r=x, t=y)"
                                         : "sph(f,rlo,rhi,tlo,thi,plo,phi) (r=x, t=y azimute, p=z polar)");
                const Id gPol[2] = {e.mul(X, e.mk(Op::Cos, Y)),
                                    e.mul(X, e.mk(Op::Sin, Y))};
                const Id gCyl[3] = {gPol[0], gPol[1], Z};
                const Id gSph[3] = {e.mul(e.mul(X, e.mk(Op::Sin, Z)), e.mk(Op::Cos, Y)),
                                    e.mul(e.mul(X, e.mk(Op::Sin, Z)), e.mk(Op::Sin, Y)),
                                    e.mul(X, e.mk(Op::Cos, Z))};
                const Id factor = name == "sph"
                    ? e.mul(e.ipw(X, 2), e.mk(Op::Abs, e.mk(Op::Sin, Z)))
                    : e.mk(Op::Abs, X);
                return cov(a[0], name == "polar" ? gPol : name == "cyl" ? gCyl : gSph,
                           m, &a[1], factor);
            }
            if (name == "lint") {
                if (a.size() != 6 && a.size() != 8)
                    fail("lint(F1,F2,px,py,lo,hi) ou lint(F1,F2,F3,px,py,pz,lo,hi) (t=x)");
                const int m = a.size() == 6 ? 2 : 3;
                const Id* F = &a[0];
                const Id* p = &a[m];
                for (int i = 0; i < m; ++i)
                    if (e.hasFreeVar(p[i], Op::VarY) || e.hasFreeVar(p[i], Op::VarZ))
                        fail("lint: a curva p(t) so pode depender de t=x");
                badLim(a[2 * m], a[2 * m + 1], 2);
                const Id repl[3] = {p[0], p[1], m == 3 ? p[2] : Engine::Z};
                Id r = e.cst(0);
                for (int i = 0; i < m; ++i)
                    r = e.add(r, e.mul(e.substVars(F[i], repl, m == 2 ? 3 : 7),
                                       e.diffWrt(p[i], 0)));
                return e.partialIntegral(e.simplifyTree(r), 0, a[2 * m], a[2 * m + 1]);
            }
            // surf
            if (a.size() != 8 && a.size() != 10)
                fail("surf(f,px,py,pz,lo1,hi1,lo2,hi2) escalar ou surf(F1,F2,F3,px,py,pz,lo1,hi1,lo2,hi2) fluxo (u=x, v=y)");
            const int mF = a.size() == 8 ? 1 : 3;
            const Id* F = &a[0];
            const Id* p = &a[mF];
            const Id* lim = &a[mF + 3];
            for (int i = 0; i < 3; ++i)
                if (e.hasFreeVar(p[i], Op::VarZ))
                    fail("surf: a parametrizacao p(u,v) so pode depender de u=x e v=y");
            badLim(lim[0], lim[1], 0);
            badLim(lim[2], lim[3], 1);
            Id ru[3], rv[3], cr[3];
            for (int i = 0; i < 3; ++i) {
                ru[i] = e.diffWrt(p[i], 0);
                rv[i] = e.diffWrt(p[i], 1);
            }
            for (int i = 0; i < 3; ++i) {
                const int u = (i + 1) % 3, v = (i + 2) % 3;
                cr[i] = e.sub(e.mul(ru[u], rv[v]), e.mul(ru[v], rv[u]));
            }
            const Id repl[3] = {p[0], p[1], p[2]};
            Id r;
            if (mF == 1) {
                Id n2 = e.cst(0);
                for (int i = 0; i < 3; ++i) n2 = e.add(n2, e.ipw(cr[i], 2));
                r = e.mul(e.substVars(F[0], repl, 7), e.mk(Op::Sqrt, n2));
            } else {
                r = e.cst(0);
                for (int i = 0; i < 3; ++i)
                    r = e.add(r, e.mul(e.substVars(F[i], repl, 7), cr[i]));
            }
            r = e.partialIntegral(e.simplifyTree(r), 0, lim[0], lim[1]);
            return e.partialIntegral(r, 1, lim[2], lim[3]);
        }
        if (name == "simplify") {
            // simplify(f): cancela fatores comuns de f(x) quando f e uma
            // funcao racional (item 11, parte 5: simplifyRat, MDC de
            // polinomios; parte 15: racional separavel em x, y, z,
            // simplifyRatSep3T, com o MDC por variavel). Devolve a
            // expressao simplificada como no, que avalia normalmente e
            // compoe com o resto da linguagem (simplify((x^2-1)/(x-1))
            // em x=1 vale 2; sem simplificar, a forma original da 0/0 =
            // nan). Se f nao e racional ou nao ha fator comum, devolve f
            // inalterado. No modo preciso usa a instancia long double
            // (simplifyRatL).
            if (a.size() != 1) fail("simplify(f)");
            return kPrecise ? e.simplifyRatL(a[0]) : e.simplifyRat(a[0]);
        }
        if (name == "expand") {
            // expand(f): expands f as a polynomial in x, y, z, symbolic
            // parameters and non-polynomial atoms, collecting like terms
            // and grouping by power of x (symbolic part 2). A general
            // quotient expands numerator and denominator separately.
            if (a.size() != 1) fail("expand(f)");
            return e.expandPoly(a[0]);
        }
        if (name == "pd") {
            // pd(f,v[,v...]): partial derivative of f(x,y,z) wrt the
            // variables v = 1 (x), 2 (y), 3 (z), applied in the order
            // given -- pd(f,2,1) is d/dx(d/dy f), pd(f,2,2) is d2/dy2.
            // Other variables and symbolic parameters are held
            // constant. Up to 8 differentiations (derivative blow-up
            // guard, as d(f,n) caps at 64 in 1D). The result is an
            // expression node and composes (expand(pd(...)),
            // int(pd(...),1), pd(pd(...),...)); with free y/z or an
            // unbound parameter the CLI prints it symbolically.
            // Multivariable front, part 1.
            if (a.size() < 2 || a.size() > 9) fail("pd(f,v[,v...]) com v em 1..3 (x,y,z), ate 8 derivacoes");
            Id r = a[0];
            for (std::size_t k = 1; k < a.size(); ++k) {
                const Node vn = e.t[a[k]];
                if (vn.op != Op::Const || vn.v != std::floor(vn.v) || vn.v < 1 || vn.v > 3)
                    fail("pd: v deve ser 1, 2 ou 3 (x,y,z)");
                r = e.diffWrt(r, static_cast<int>(vn.v) - 1);
            }
            return e.simplifyTree(r);
        }
        if (name == "grad") {
            // grad(f,k): k-th component (k = 1,2,3 for x,y,z) of the
            // gradient of f(x,y,z) -- the language is scalar, so the
            // vector is exposed by component, like factor(f,k) and
            // inv(mat(...),i,j). grad(f) without k is a clear error,
            // never a silent norm/component. Multivariable part 1.
            if (a.size() != 2) fail("grad(f,k) com k em 1..3 (componente x,y,z do gradiente)");
            const Node kn = e.t[a[1]];
            if (kn.op != Op::Const || kn.v != std::floor(kn.v) || kn.v < 1 || kn.v > 3)
                fail("grad: k deve ser 1, 2 ou 3 (x,y,z)");
            return e.simplifyTree(e.diffWrt(a[0], static_cast<int>(kn.v) - 1));
        }
        if (name == "hess" || name == "lap" || name == "jac" || name == "jacdet" ||
            name == "div" || name == "curl") {
            // Multivariable part 2: Hessian / Jacobian / divergence /
            // curl, exposed by scalar component like grad (part 1).
            //   hess(f,i,j)      d2f/(dv_i dv_j), i,j in 1..3 (x,y,z)
            //   lap(f)           Laplacian d2f/dx2+d2f/dy2+d2f/dz2
            //   jac(f1..fm,i,j)  entry (i,j) of the Jacobian of the map
            //                    (f1..fm), m in 1..3, i in 1..m, j in 1..3
            //   jacdet(f1,f2)    det of the 2x2 Jacobian wrt (x,y);
            //   jacdet(f1,f2,f3) det of the 3x3 Jacobian wrt (x,y,z)
            //                    (the change-of-variables factor, part 4)
            //   div(f1,f2)       2D divergence df1/dx+df2/dy (z constant)
            //   div(f1,f2,f3)    3D divergence
            //   curl(f1,f2)      2D scalar curl df2/dx-df1/dy
            //   curl(f1,f2,f3,k) k-th component (k in 1..3) of the 3D curl
            // Parameters are held constant, as in pd/grad. Domain is
            // that of the components (conditions printed by the CLI).
            auto sel = [&](Id id, int hi, const char* who) -> int {
                const Node nd = e.t[id];
                if (nd.op != Op::Const || nd.v != std::floor(nd.v) || nd.v < 1 || nd.v > hi)
                    fail(std::string(who) + ": indice deve ser inteiro entre 1 e " +
                         std::to_string(hi));
                return static_cast<int>(nd.v);
            };
            if (name == "hess") {
                if (a.size() != 3) fail("hess(f,i,j) com i,j em 1..3 (x,y,z)");
                const int i = sel(a[1], 3, "hess"), j = sel(a[2], 3, "hess");
                return e.simplifyTree(e.diffWrt(e.diffWrt(a[0], j - 1), i - 1));
            }
            if (name == "lap") {
                if (a.size() != 1) fail("lap(f)");
                Id r = e.diffWrt(e.diffWrt(a[0], 0), 0);
                r = e.add(r, e.diffWrt(e.diffWrt(a[0], 1), 1));
                r = e.add(r, e.diffWrt(e.diffWrt(a[0], 2), 2));
                return e.simplifyTree(r);
            }
            if (name == "jac") {
                if (a.size() < 3 || a.size() > 5)
                    fail("jac(f1[,f2[,f3]],i,j) com i=linha, j=coluna (1=x,2=y,3=z)");
                const int m = static_cast<int>(a.size()) - 2;
                const int i = sel(a[a.size() - 2], m, "jac");
                const int j = sel(a[a.size() - 1], 3, "jac");
                return e.simplifyTree(e.diffWrt(a[i - 1], j - 1));
            }
            if (name == "jacdet") {
                if (a.size() != 2 && a.size() != 3)
                    fail("jacdet(f1,f2) ou jacdet(f1,f2,f3)");
                const int m = static_cast<int>(a.size());
                Id d[3][3];
                for (int i = 0; i < m; ++i)
                    for (int j = 0; j < m; ++j) d[i][j] = e.diffWrt(a[i], j);
                Id r;
                if (m == 2) {
                    r = e.sub(e.mul(d[0][0], d[1][1]), e.mul(d[0][1], d[1][0]));
                } else {
                    r = e.add(e.add(e.mul(d[0][0], e.sub(e.mul(d[1][1], d[2][2]),
                                                         e.mul(d[1][2], d[2][1]))),
                                    e.mul(d[0][1], e.sub(e.mul(d[1][2], d[2][0]),
                                                         e.mul(d[1][0], d[2][2])))),
                              e.mul(d[0][2], e.sub(e.mul(d[1][0], d[2][1]),
                                                   e.mul(d[1][1], d[2][0]))));
                }
                return e.simplifyTree(r);
            }
            if (name == "div") {
                if (a.size() != 2 && a.size() != 3)
                    fail("div(f1,f2) ou div(f1,f2,f3)");
                Id r = e.add(e.diffWrt(a[0], 0), e.diffWrt(a[1], 1));
                if (a.size() == 3) r = e.add(r, e.diffWrt(a[2], 2));
                return e.simplifyTree(r);
            }
            // curl
            if (a.size() == 2)
                return e.simplifyTree(e.sub(e.diffWrt(a[1], 0), e.diffWrt(a[0], 1)));
            if (a.size() != 4)
                fail("curl(f1,f2) (2D escalar) ou curl(f1,f2,f3,k) com k em 1..3");
            const int k = sel(a[3], 3, "curl");
            const int u = k % 3, v = (k + 1) % 3;  // cyclic: dF_v/dv_u - dF_u/dv_v
            return e.simplifyTree(e.sub(e.diffWrt(a[v], u), e.diffWrt(a[u], v)));
        }
        if (name == "crit" || name == "critval" || name == "critclass" ||
            name == "lagr" || name == "lagrval") {
            // Multivariable part 5: unconstrained extrema (critical
            // points) and equality-constrained extrema (Lagrange),
            // lean first pass, scalar by component like grad/gsolve.
            //   crit(f[,s[,c]])   critical points of f(x,y) -- f(x,y,z)
            //                     when z occurs: s=0 count, s>=1 component
            //                     c (1=x,2=y,3=z) of the s-th point, order
            //                     by x, then y, then z; no s = x of 1st
            //   critval(f,s)      f at the s-th critical point
            //   critclass(f,s)    second-derivative test code at the
            //                     s-th point: 1 local min, -1 local max,
            //                     0 saddle, 2 inconclusive (a Hessian
            //                     eigenvalue ~0: monkey saddle, degenerate)
            //   lagr(f,g[,s[,c]]) stationary points of f(x,y) on g=0
            //                     (grad f = lambda grad g): s/c as crit,
            //                     c=3 is the multiplier lambda
            //   lagrval(f,g,s)    f at the s-th stationary point
            // Polynomial f (and g): the gradient / Lagrange system is
            // solved exactly by the gsolve machinery (Groebner, same
            // guards: degree <= 18 per variable, basis <= 16, finitely
            // many points). With symbolic parameters, crit accepts f
            // quadratic in the variables (affine gradient, Cramer
            // expression, condition det != 0); critclass with a
            // parameter and lagr with a parameter are clear errors
            // (bind with --set). Non-polynomial f, a line/plane of
            // critical points, and lagr in 3 variables (lambda reuses
            // the z slot) are clear errors in this lean pass. Lagrange
            // lists stationary points with grad g != 0; singular
            // points of the constraint (grad g = 0 on g=0) are not
            // listed unless grad f vanishes there too.
            auto selInt = [&](Id id, int lo, int hi, const char* what) -> int {
                const Node nd = e.t[id];
                if (nd.op != Op::Const || nd.v != std::floor(nd.v) || nd.v < lo || nd.v > hi)
                    fail(name + ": " + what + " deve ser inteiro entre " +
                         std::to_string(lo) + " e " + std::to_string(hi));
                return static_cast<int>(nd.v);
            };
            auto isZeroTree = [&](Id id) {
                return e.t[id].op == Op::Const && e.t[id].v == 0;
            };
            auto evalAt = [&](Id expr, long double px, long double py, long double pz) {
                const double oxv = e.xv;
                const long double oxvl = e.xvl, oyv = e.yv, ozv = e.zv;
                e.xv = static_cast<double>(px); e.xvl = px; e.yv = py; e.zv = pz;
                const long double r = kPrecise ? e.evalL(expr)
                                               : static_cast<long double>(e.eval(expr));
                e.xv = oxv; e.xvl = oxvl; e.yv = oyv; e.zv = ozv;
                return r;
            };
            if (name == "lagr" || name == "lagrval") {
                if (name == "lagr" ? (a.size() < 2 || a.size() > 4) : a.size() != 3)
                    fail(name == "lagr" ? "lagr(f,g[,s[,c]]) com c em 1..3 (1=x,2=y,3=lambda)"
                                        : "lagrval(f,g,s)");
                const Id f = a[0], g = a[1];
                const int s = a.size() >= 3 ? selInt(a[2], name == "lagr" ? 0 : 1, 144, "s") : -1;
                const int c = a.size() == 4 ? selInt(a[3], 1, 3, "c") : 1;
                if (e.hasVarZ(f) || e.hasVarZ(g))
                    fail("lagr: f e g em x,y nesta parte (lambda usa o slot z); 3 variaveis fica para a passada pesada");
                if (e.hasParam(f) || e.hasParam(g))
                    fail("lagr com parametro nao suportado nesta parte; ligue o parametro com --set");
                if (isZeroTree(e.simplifyTree(g)))
                    fail("lagr: restricao g identicamente nula (plano inteiro); use crit(f) para o extremo sem restricao");
                const Id lam = Engine::Z;
                const std::vector<Id> fs = {
                    e.simplifyTree(e.sub(e.diffWrt(f, 0), e.mul(lam, e.diffWrt(g, 0)))),
                    e.simplifyTree(e.sub(e.diffWrt(f, 1), e.mul(lam, e.diffWrt(g, 1)))),
                    g};
                const int n = kPrecise ? e.gsolveCountVL(fs) : e.gsolveCountV(fs);
                if (n < 0)
                    fail("lagr: f e g polinomiais com numero finito de pontos estacionarios (guardas do gsolve: grau <= 18/variavel, base <= 16); fora disso nao e suportado nesta parte");
                if (s == 0) return e.cst(static_cast<long double>(n));
                if (n == 0)
                    fail("lagr: nenhum ponto estacionario real (restricao vazia ou sem ponto com grad g != 0)");
                const int ss = s < 0 ? 1 : s;
                if (ss > n)
                    fail("lagr: so ha " + std::to_string(n) +
                         (n == 1 ? " ponto estacionario" : " pontos estacionarios"));
                auto coord = [&](int cc) {
                    const Id r = kPrecise ? e.gsolveRatVL(fs, ss, cc)
                                          : e.gsolveRatV(fs, ss, cc);
                    return e.t[r].v;
                };
                if (name == "lagr") return e.cst(coord(c));
                return e.cst(evalAt(f, coord(1), coord(2), 0));
            }
            // crit / critval / critclass
            if (name == "crit" ? (a.empty() || a.size() > 3) : a.size() != 2)
                fail(name == "crit" ? "crit(f[,s[,c]]) com c em 1..3 (x,y,z)"
                                    : name + "(f,s)");
            const Id f = a[0];
            const int dim = e.hasVarZ(f) ? 3 : 2;
            const int s = a.size() >= 2 ? selInt(a[1], name == "crit" ? 0 : 1, 144, "s") : -1;
            const int c = a.size() == 3 ? selInt(a[2], 1, dim, "c") : 1;
            Id grad[3];
            for (int i = 0; i < dim; ++i) {
                grad[i] = e.simplifyTree(e.diffWrt(f, i));
                if (isZeroTree(grad[i]))
                    fail("crit: f nao depende de " + std::string("xyz").substr(i, 1) +
                         ": os pontos criticos formam uma reta/plano ou nao existem; para 1 variavel use solve(d(f),a,b)");
            }
            if (e.hasParam(f)) {
                if (name == "critclass")
                    fail("critclass com parametro: a classificacao depende do sinal do parametro; ligue com --set");
                // Affine gradient (f quadratic in the variables):
                // A_ij = d(grad_i)/dv_j must be variable-free and the
                // reconstruction grad = A v + b must expand to zero.
                const Id vars[3] = {Engine::X, Engine::Y, Engine::Z};
                const Id zeros[3] = {e.cst(0), e.cst(0), e.cst(0)};
                std::vector<Id> A(static_cast<std::size_t>(dim) * dim), b(dim);
                bool affine = true;
                for (int i = 0; i < dim && affine; ++i) {
                    for (int j = 0; j < dim; ++j) {
                        A[static_cast<std::size_t>(i) * dim + j] =
                            e.simplifyTree(e.diffWrt(grad[i], j));
                        if (e.hasFreeVar(A[static_cast<std::size_t>(i) * dim + j], Op::Var) ||
                            e.hasFreeVar(A[static_cast<std::size_t>(i) * dim + j], Op::VarY) ||
                            e.hasFreeVar(A[static_cast<std::size_t>(i) * dim + j], Op::VarZ))
                            affine = false;
                    }
                    b[static_cast<std::size_t>(i)] =
                        e.simplifyTree(e.substVars(grad[i], zeros, 7));
                    Id recon = b[static_cast<std::size_t>(i)];
                    for (int j = 0; j < dim; ++j)
                        recon = e.add(recon, e.mul(A[static_cast<std::size_t>(i) * dim + j], vars[j]));
                    if (!isZeroTree(e.expandPoly(e.sub(grad[i], recon)))) affine = false;
                }
                if (!affine)
                    fail("crit com parametro: so f quadratica nas variaveis (gradiente afim); ligue o parametro com --set para o caminho polinomial");
                std::vector<Id> negb(dim);
                for (int i = 0; i < dim; ++i)
                    negb[static_cast<std::size_t>(i)] = e.simplifyTree(e.ng(b[static_cast<std::size_t>(i)]));
                if (s == 0) {  // register det != 0, then the unique point
                    (void)e.cramerParam(A, negb, dim, 1);
                    return e.cst(1);
                }
                if (s > 1)
                    fail("crit: com parametro (f quadratica) ha 1 ponto critico quando det != 0");
                if (name == "crit") return e.cramerParam(A, negb, dim, c);
                Id repl[3] = {e.cramerParam(A, negb, dim, 1),
                              e.cramerParam(A, negb, dim, 2, false),
                              dim == 3 ? e.cramerParam(A, negb, dim, 3, false) : Engine::Z};
                return e.simplifyTree(e.substVars(f, repl, 7));
            }
            const std::vector<Id> fs(grad, grad + dim);
            const int n = kPrecise ? e.gsolveCountVL(fs) : e.gsolveCountV(fs);
            if (n < 0)
                fail("crit: f polinomial com numero finito de pontos criticos (gradiente nos guardas do gsolve: grau <= 18/variavel, base <= 16); f nao-polinomial, reta/plano de pontos criticos ou fora dos guardas nao e suportado nesta parte");
            if (s == 0) return e.cst(static_cast<long double>(n));
            if (n == 0) fail("crit: f nao tem ponto critico real");
            const int ss = s < 0 ? 1 : s;
            if (ss > n)
                fail("crit: so ha " + std::to_string(n) +
                     (n == 1 ? " ponto critico" : " pontos criticos"));
            auto coord = [&](int cc) {
                const Id r = kPrecise ? e.gsolveRatVL(fs, ss, cc)
                                      : e.gsolveRatV(fs, ss, cc);
                return e.t[r].v;
            };
            if (name == "crit") return e.cst(coord(c));
            const long double px = coord(1), py = coord(2),
                              pz = dim == 3 ? coord(3) : 0;
            if (name == "critval") return e.cst(evalAt(f, px, py, pz));
            // critclass: signs of the Hessian eigenvalues (Jacobi
            // rotations on the symmetric dim x dim matrix).
            long double H[3][3] = {};
            long double scale = 0;
            for (int i = 0; i < dim; ++i)
                for (int j = 0; j < dim; ++j) {
                    H[i][j] = evalAt(e.diffWrt(e.diffWrt(f, j), i), px, py, pz);
                    scale = std::max(scale, std::fabs(H[i][j]));
                }
            for (int sweep = 0; sweep < 50; ++sweep) {
                int p = 0, q = 1;
                long double mx = 0;
                for (int i = 0; i < dim; ++i)
                    for (int j = i + 1; j < dim; ++j)
                        if (std::fabs(H[i][j]) > mx) { mx = std::fabs(H[i][j]); p = i; q = j; }
                if (mx == 0) break;
                const long double theta = (H[q][q] - H[p][p]) / (2 * H[p][q]);
                const long double t = (theta >= 0 ? 1 : -1) /
                                      (std::fabs(theta) + std::sqrt(theta * theta + 1));
                const long double cs = 1 / std::sqrt(t * t + 1), sn = t * cs;
                for (int k = 0; k < dim; ++k) {
                    const long double hkp = H[k][p], hkq = H[k][q];
                    H[k][p] = cs * hkp - sn * hkq;
                    H[k][q] = sn * hkp + cs * hkq;
                }
                for (int k = 0; k < dim; ++k) {
                    const long double hpk = H[p][k], hqk = H[q][k];
                    H[p][k] = cs * hpk - sn * hqk;
                    H[q][k] = sn * hpk + cs * hqk;
                }
            }
            const long double tol = 1e-9L * scale;
            bool pos = scale > 0, neg = scale > 0, mixed = false;
            for (int i = 0; i < dim; ++i) {
                if (H[i][i] <= tol) pos = false;
                if (H[i][i] >= -tol) neg = false;
            }
            for (int i = 0; i < dim; ++i)
                for (int j = 0; j < dim; ++j)
                    if (H[i][i] > tol && H[j][j] < -tol) mixed = true;
            return e.cst(pos ? 1 : neg ? -1 : mixed ? 0 : 2);
        }
        if (name == "mtaylor" || name == "mtaylor3" ||
            name == "mlimit" || name == "mlimit3") {
            // Multivariable part 6 (closes the lean front):
            //   mtaylor(f,ax,ay,n)     Taylor polynomial of f(x,y) about
            //                          (ax,ay), total degree <= n (0..8),
            //                          as an expression in x,y:
            //                          sum f^(i,j)(a)/(i!j!) (x-ax)^i (y-ay)^j
            //   mtaylor3(f,ax,ay,az,n) same in x,y,z
            //   mlimit(f,ax,ay)        limit of f(x,y) as (x,y)->(ax,ay)
            //   mlimit3(f,ax,ay,az)    same in x,y,z
            // mtaylor: coefficients are the mixed partials (diffWrt,
            // computed once each by DP over multi-indices) evaluated at
            // the centre; a symbolic parameter in f or in the centre
            // stays symbolic in the coefficients (conditions printed
            // by the CLI). A partial with no finite value at the
            // centre (pole, or a removable singularity of the
            // derivative form) is a clear error in this lean pass --
            // unlike 1D taylor, there is no limit fallback per
            // coefficient yet. The result composes (pd/expand/int of
            // it, evaluation at a point).
            // mlimit is numeric, like 1D limit: the 1D limit engine
            // (limitSeq/limitSeqL: geometric sequence + Richardson /
            // Aitken) runs along many paths t->0+ -- 16 straight
            // directions in 2D (26 in 3D) plus curved paths
            // (t, c t^2) / (c t^2, t), c = +-1, +-2 (c = +-1 in the
            // coordinate planes in 3D), which catch the classic
            // x^2 y/(x^4+y^2) (0 on every line, 1/2 on y=x^2). All
            // path limits must agree (1e-9 relative, 1e-12 precise);
            // disagreement, divergence or non-convergence on a path
            // is a clear error, never a silent value. A path where f
            // is undefined near the centre is skipped (limit relative
            // to the domain, e.g. sqrt(x*y) at the origin); if every
            // path is undefined, that is an error. This is a path
            // test, not a proof of existence: a function engineered
            // to misbehave only off the tested paths would pass --
            // documented lean scope, heavy pass can add epsilon-delta
            // / blow-up analysis. Unbound parameters are an error
            // (bind with --set); the centre must be finite numeric.
            const bool isTaylor = name == "mtaylor" || name == "mtaylor3";
            const int dim = (name == "mtaylor3" || name == "mlimit3") ? 3 : 2;
            const std::size_t want = static_cast<std::size_t>(dim) + (isTaylor ? 2 : 1);
            if (a.size() != want)
                fail(name == "mtaylor" ? "mtaylor(f,ax,ay,n) com n em 0..8"
                     : name == "mtaylor3" ? "mtaylor3(f,ax,ay,az,n) com n em 0..8"
                     : name == "mlimit" ? "mlimit(f,ax,ay)"
                                        : "mlimit3(f,ax,ay,az)");
            const Id f = a[0];
            if (dim == 2 && e.hasVarZ(f))
                fail(name + ": f tem z; use " + name + "3");
            Id centre[3] = {a[1], a[2], dim == 3 ? a[3] : e.cst(0)};
            for (int v = 0; v < dim; ++v)
                if (e.t[centre[v]].hasX || e.hasFreeVar(centre[v], Op::VarY) ||
                    e.hasFreeVar(centre[v], Op::VarZ))
                    fail(name + ": centro deve ser livre de x, y e z");
            if (isTaylor) {
                const Node nn = e.t[a[static_cast<std::size_t>(dim) + 1]];
                if (nn.op != Op::Const || nn.v != std::floor(nn.v) || nn.v < 0 || nn.v > 8)
                    fail(name + ": n deve ser inteiro entre 0 e 8");
                const int n = static_cast<int>(nn.v);
                // Mixed partials by DP: D[i][j][k] from a predecessor.
                static Id D[9][9][9];
                for (int i = 0; i <= n; ++i)
                    for (int j = 0; j + i <= n; ++j)
                        for (int k = 0; k + i + j <= n; ++k) {
                            if (i == 0 && j == 0 && k == 0) { D[0][0][0] = f; continue; }
                            if (dim == 2 && k > 0) continue;
                            const Id prev = i > 0 ? D[i - 1][j][k]
                                            : j > 0 ? D[i][j - 1][k] : D[i][j][k - 1];
                            const int var = i > 0 ? 0 : j > 0 ? 1 : 2;
                            D[i][j][k] = e.simplifyTree(e.diffWrt(prev, var));
                        }
                const Id varId[3] = {Engine::X, Engine::Y, Engine::Z};
                const int mask = dim == 3 ? 7 : 3;
                long double fact[9] = {1};
                for (int i = 1; i <= 8; ++i) fact[i] = fact[i - 1] * i;
                Id sum = e.cst(0);
                for (int tot = 0; tot <= n; ++tot)
                    for (int i = tot; i >= 0; --i)
                        for (int j = tot - i; j >= 0; --j) {
                            const int k = tot - i - j;
                            if (dim == 2 && k > 0) continue;
                            Id coef = e.simplifyTree(e.substVars(D[i][j][k], centre, mask));
                            if (!e.hasUnboundParam(coef)) {
                                const long double v = kPrecise
                                    ? e.evalL(coef)
                                    : static_cast<long double>(e.eval(coef));
                                if (!std::isfinite(v))
                                    fail(name + ": derivada parcial de ordem (" +
                                         std::to_string(i) + "," + std::to_string(j) +
                                         (dim == 3 ? "," + std::to_string(k) : "") +
                                         ") sem valor finito no centro (polo ou "
                                         "singularidade removivel nao tratada nesta parte)");
                                if (v == 0) continue;
                                coef = e.cst(v / (fact[i] * fact[j] * fact[k]));
                            } else {
                                coef = e.simplifyTree(
                                    e.dv(coef, e.cst(fact[i] * fact[j] * fact[k])));
                                if (e.t[coef].op == Op::Const && e.t[coef].v == 0) continue;
                            }
                            Id term = coef;
                            const int ex[3] = {i, j, k};
                            for (int v = 0; v < dim; ++v)
                                if (ex[v] > 0)
                                    term = e.mul(term, e.ipw(e.sub(varId[v], centre[v]), ex[v]));
                            sum = e.add(sum, term);
                        }
                return e.simplifyTree(sum);
            }
            // mlimit / mlimit3
            if (e.hasUnboundParam(f))
                fail(name + " com parametro nao ligado nao suportado; ligue com --set");
            long double cval[3] = {0, 0, 0};
            for (int v = 0; v < dim; ++v) {
                if (e.hasUnboundParam(centre[v]))
                    fail(name + ": centro deve ser numerico (parametro nao ligado)");
                cval[v] = e.evalL(centre[v]);
                if (!std::isfinite(cval[v]))
                    fail(name + ": centro deve ser finito");
            }
            // Paths: offset(t) for t -> 0+, stored as (kind, u, v, c, s):
            // kind 0: straight direction (u,v,w) in dir[]; kind 1:
            // curved, axis u gets s*t, axis v gets c*t^2.
            struct Path { int kind; long double d[3]; int u, v; long double c, s; };
            std::vector<Path> paths;
            if (dim == 2) {
                const long double pi = std::acos(-1.0L);
                for (int m = 0; m < 16; ++m) {
                    const long double th = pi * m / 8;
                    paths.push_back({0, {std::cos(th), std::sin(th), 0}, 0, 1, 0, 1});
                }
                for (long double c : {-2.0L, -1.0L, 1.0L, 2.0L})
                    for (long double s : {-1.0L, 1.0L}) {
                        paths.push_back({1, {0, 0, 0}, 0, 1, c, s});
                        paths.push_back({1, {0, 0, 0}, 1, 0, c, s});
                    }
            } else {
                for (int i = -1; i <= 1; ++i)
                    for (int j = -1; j <= 1; ++j)
                        for (int k = -1; k <= 1; ++k) {
                            if (i == 0 && j == 0 && k == 0) continue;
                            const long double norm =
                                std::sqrt(static_cast<long double>(i * i + j * j + k * k));
                            paths.push_back({0, {i / norm, j / norm, k / norm}, 0, 1, 0, 1});
                        }
                for (int u = 0; u < 3; ++u)
                    for (int v = 0; v < 3; ++v) {
                        if (u == v) continue;
                        for (long double c : {-1.0L, 1.0L})
                            for (long double s : {-1.0L, 1.0L})
                                paths.push_back({1, {0, 0, 0}, u, v, c, s});
                    }
            }
            const double oxv = e.xv;
            const long double oxvl = e.xvl, oyv = e.yv, ozv = e.zv;
            std::vector<long double> est;
            try {
                for (const Path& p : paths) {
                    auto F = [&](long double t) {
                        long double off[3] = {0, 0, 0};
                        if (p.kind == 0) {
                            for (int v = 0; v < 3; ++v) off[v] = t * p.d[v];
                        } else {
                            off[p.u] = p.s * t;
                            off[p.v] = p.c * t * t;
                        }
                        e.xvl = cval[0] + off[0];
                        e.xv = static_cast<double>(e.xvl);
                        e.yv = cval[1] + off[1];
                        e.zv = cval[2] + off[2];
                        return e.evalL(f);
                    };
                    try {
                        est.push_back(kPrecise
                            ? e.limitSeqL(F, 0.0L, +1, name.c_str())
                            : static_cast<long double>(e.limitSeq(
                                  [&](double t) { return F(static_cast<long double>(t)); },
                                  0.0, +1, name.c_str())));
                    } catch (const std::runtime_error& ex) {
                        // Undefined along this whole path: skip it
                        // (limit relative to the domain). Divergence /
                        // non-convergence on a defined path is fatal.
                        if (std::string(ex.what()).find("nao definida") == std::string::npos)
                            throw;
                    }
                }
            } catch (...) {
                e.xv = oxv; e.xvl = oxvl; e.yv = oyv; e.zv = ozv;
                throw;
            }
            e.xv = oxv; e.xvl = oxvl; e.yv = oyv; e.zv = ozv;
            if (est.empty())
                fail(name + ": f nao definida perto do centro em nenhum caminho testado");
            long double lo = est[0], hi = est[0], acc = 0;
            for (long double v : est) {
                lo = std::min(lo, v); hi = std::max(hi, v); acc += v;
            }
            const long double scale = 1.0L + std::max(std::fabs(lo), std::fabs(hi));
            if (hi - lo > (kPrecise ? 1e-12L : 1e-9L) * scale)
                fail(name + ": limite nao existe (caminhos dao valores diferentes, de " +
                     std::to_string(static_cast<double>(lo)) + " a " +
                     std::to_string(static_cast<double>(hi)) + ")");
            return e.cst(acc / static_cast<long double>(est.size()));
        }
        if (name == "normpdf" || name == "normcdf" || name == "norminv" ||
            name == "binompmf" || name == "binomcdf" || name == "binominv" ||
            name == "poispmf" || name == "poiscdf" || name == "poisinv" ||
            name == "exppdf" || name == "expcdf" || name == "expinv" ||
            name == "tpdf" || name == "tcdf" || name == "tinv" ||
            name == "chi2pdf" || name == "chi2cdf" || name == "chi2inv" ||
            name == "mean" || name == "var" || name == "varp" ||
            name == "sd" || name == "sdp" || name == "median" ||
            name == "corr" || name == "regresslope" || name == "regressintercept") {
            // Front 5, part 1: lean statistics. Numeric functions of
            // numeric arguments (x/y/z-free, parameters must be bound
            // with --set; expressions like normcdf(1+1) are fine),
            // evaluated in long double and returned as a constant, so
            // they compose arithmetically. Distributions:
            //   normpdf/normcdf(x[,mu,sigma])   norminv(p[,mu,sigma])
            //   binompmf/binomcdf(k,n,p)        binominv(p,n,prob)
            //   poispmf/poiscdf(k,lambda)       poisinv(p,lambda)
            //   exppdf/expcdf(x,lambda)         expinv(p,lambda)
            //   tpdf/tcdf(x,nu)                 tinv(p,nu)
            //   chi2pdf/chi2cdf(x,k)            chi2inv(p,k)
            // Discrete quantile = smallest integer k with CDF(k) >= p
            // (the scipy/R convention). Continuous quantile: p in
            // (0,1) strictly. Sample statistics over the arguments:
            // mean, var/sd (sample, n-1), varp/sdp (population, n),
            // median. Simple linear regression over pairs
            // (x1,y1,x2,y2,...): corr, regresslope, regressintercept
            // (least squares y = a + b x; slope is b, intercept is a).
            // Kernels: regularized incomplete gamma P/Q (series +
            // Lentz continued fraction) and incomplete beta I
            // (continued fraction), all in long double; normal CDF
            // via erfc, quantiles by bisection on the CDF (monotone,
            // bracket expanded geometrically), so no separate inverse
            // approximations to get wrong in the tails.
            std::vector<long double> v;
            for (Id arg : a) {
                if (e.t[arg].hasX || e.hasVarY(arg) || e.hasVarZ(arg))
                    fail(name + ": argumentos devem ser livres de x, y e z");
                if (e.hasUnboundParam(arg))
                    fail(name + " com parametro nao ligado nao suportado; ligue com --set");
                v.push_back(e.evalL(arg));
            }
            auto need = [&](std::size_t lo, std::size_t hi, const char* sig) {
                if (v.size() < lo || v.size() > hi) fail(sig);
            };
            auto fin = [&](long double t, const char* what) {
                if (!std::isfinite(t))
                    fail(name + ": " + what + " deve ser finito");
                return t;
            };
            auto prob = [&](long double p, bool open) {
                if (!(p >= 0 && p <= 1) || (open && (p == 0 || p == 1)))
                    fail(name + (open ? ": p deve estar em (0,1)"
                                      : ": p deve estar em [0,1]"));
                return p;
            };
            // Regularized incomplete gamma P(a,x) and Q(a,x) = 1-P.
            auto gammp = [](long double a, long double x) -> long double {
                if (x <= 0) return 0;
                if (std::isinf(x)) return 1;
                const long double gln = std::lgamma(a);
                if (x < a + 1) {  // series
                    long double ap = a, sum = 1 / a, del = sum;
                    for (int i = 0; i < 100000; ++i) {
                        ap += 1; del *= x / ap; sum += del;
                        if (std::fabs(del) < std::fabs(sum) * 1e-19L)
                            return sum * std::exp(-x + a * std::log(x) - gln);
                    }
                    // Honest cap, round 517 (see regGammaP_ld).
                    return std::numeric_limits<long double>::quiet_NaN();
                }
                // continued fraction for Q, P = 1 - Q
                const long double tiny = 1e-290L;
                long double b = x + 1 - a, c = 1 / tiny, d = 1 / b, h = d;
                for (int i = 1; i < 100000; ++i) {
                    const long double an = -static_cast<long double>(i) * (i - a);
                    b += 2;
                    d = an * d + b; if (std::fabs(d) < tiny) d = tiny;
                    c = b + an / c; if (std::fabs(c) < tiny) c = tiny;
                    d = 1 / d;
                    const long double del = d * c;
                    h *= del;
                    if (std::fabs(del - 1) < 1e-19L)
                        return 1 - std::exp(-x + a * std::log(x) - gln) * h;
                }
                return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
            };
            auto gammq = [&](long double a, long double x) -> long double {
                if (x <= 0) return 1;
                if (std::isinf(x)) return 0;
                // Direct Q in its accurate region, else 1 - P.
                if (x < a + 1) return 1 - gammp(a, x);
                const long double gln = std::lgamma(a), tiny = 1e-290L;
                long double b = x + 1 - a, c = 1 / tiny, d = 1 / b, h = d;
                for (int i = 1; i < 100000; ++i) {
                    const long double an = -static_cast<long double>(i) * (i - a);
                    b += 2;
                    d = an * d + b; if (std::fabs(d) < tiny) d = tiny;
                    c = b + an / c; if (std::fabs(c) < tiny) c = tiny;
                    d = 1 / d;
                    const long double del = d * c;
                    h *= del;
                    if (std::fabs(del - 1) < 1e-19L)
                        return std::exp(-x + a * std::log(x) - gln) * h;
                }
                return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
            };
            // Regularized incomplete beta I_x(a,b); xc = 1-x passed
            // separately when the caller knows it without cancellation
            // (t CDF near 0, binomial 1-p), else computed here.
            auto betai2 = [](long double a, long double b, long double x,
                             long double xc) -> long double {
                if (x <= 0) return 0;
                if (x >= 1) return 1;
                auto betacf = [](long double a, long double b, long double x) {
                    const long double tiny = 1e-290L;
                    const long double qab = a + b, qap = a + 1, qam = a - 1;
                    long double c = 1, d = 1 - qab * x / qap;
                    if (std::fabs(d) < tiny) d = tiny;
                    d = 1 / d;
                    long double h = d;
                    for (int m = 1; m < 100000; ++m) {
                        const int m2 = 2 * m;
                        long double aa = static_cast<long double>(m) * (b - m) * x /
                                         ((qam + m2) * (a + m2));
                        d = 1 + aa * d; if (std::fabs(d) < tiny) d = tiny;
                        c = 1 + aa / c; if (std::fabs(c) < tiny) c = tiny;
                        d = 1 / d; h *= d * c;
                        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2));
                        d = 1 + aa * d; if (std::fabs(d) < tiny) d = tiny;
                        c = 1 + aa / c; if (std::fabs(c) < tiny) c = tiny;
                        d = 1 / d;
                        const long double del = d * c;
                        h *= del;
                        if (std::fabs(del - 1) < 3e-19L) return h;
                    }
                    return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
                };
                const long double bt = std::exp(std::lgamma(a + b) - std::lgamma(a) -
                                                std::lgamma(b) + a * std::log(x) +
                                                b * std::log(xc));
                if (x < (a + 1) / (a + b + 2)) return bt * betacf(a, b, x) / a;
                return 1 - bt * betacf(b, a, xc) / b;
            };
            auto betai = [&](long double a, long double b, long double x) {
                return betai2(a, b, x, 1 - x);
            };
            // Bisection quantile of a monotone CDF on [lo,hi],
            // expanding the bracket geometrically until it straddles p.
            auto quantile = [&](auto&& cdf, long double p, long double lo, long double hi) {
                long double step = hi - lo;
                for (int i = 0; i < 200 && cdf(lo) > p; ++i) { hi = lo; lo -= step; step *= 2; }
                step = hi - lo;
                for (int i = 0; i < 200 && cdf(hi) < p; ++i) { lo = hi; hi += step; step *= 2; }
                for (int i = 0; i < 300; ++i) {
                    const long double mid = lo + (hi - lo) / 2;
                    if (mid == lo || mid == hi) break;
                    const long double cm = cdf(mid);
                    if (std::isnan(cm))  // honest cap upstream, round 517
                        return std::numeric_limits<long double>::quiet_NaN();
                    if (cm < p) lo = mid; else hi = mid;
                }
                return lo + (hi - lo) / 2;
            };
            const long double pi = std::acos(-1.0L);
            long double r = 0;
            if (name.rfind("norm", 0) == 0) {
                need(1, 3, (name + "(x[,mu,sigma])").c_str());
                const long double mu = v.size() > 1 ? fin(v[1], "mu") : 0;
                const long double sg = v.size() > 2 ? fin(v[2], "sigma") : 1;
                if (!(sg > 0)) fail(name + ": sigma deve ser > 0");
                auto cdf = [&](long double x) {
                    return 0.5L * std::erfc(-(x - mu) / (sg * std::sqrt(2.0L)));
                };
                if (name == "normpdf") {
                    const long double z = (fin(v[0], "x") - mu) / sg;
                    r = std::exp(-z * z / 2) / (sg * std::sqrt(2 * pi));
                } else if (name == "normcdf") {
                    r = cdf(v[0]);
                } else {
                    r = quantile(cdf, prob(v[0], true), mu - sg, mu + sg);
                }
            } else if (name.rfind("binom", 0) == 0) {
                need(3, 3, (name + "(k,n,p) / binominv(p,n,prob)").c_str());
                const long double n = fin(v[1], "n");
                if (n != std::floor(n) || n < 0 || n > 1e7L)
                    fail(name + ": n deve ser inteiro entre 0 e 10000000");
                auto cdfk = [&](long double k, long double p) -> long double {
                    if (k < 0) return 0;
                    if (k >= n) return 1;
                    if (p == 0) return 1;
                    if (p == 1) return 0;
                    return betai2(n - k, k + 1, 1 - p, p);
                };
                if (name == "binominv") {
                    const long double p = prob(v[0], false), pr = prob(fin(v[2], "prob"), false);
                    long long lo = -1, hi = static_cast<long long>(n);
                    while (hi - lo > 1) {
                        const long long mid = lo + (hi - lo) / 2;
                        if (cdfk(static_cast<long double>(mid), pr) >= p) hi = mid;
                        else lo = mid;
                    }
                    r = static_cast<long double>(hi);
                } else {
                    const long double k = fin(v[0], "k"), p = prob(fin(v[2], "p"), false);
                    if (name == "binomcdf") {
                        r = cdfk(std::floor(k), p);
                    } else {  // pmf: 0 outside integer 0..n
                        if (k != std::floor(k) || k < 0 || k > n) r = 0;
                        else if (p == 0) r = k == 0 ? 1 : 0;
                        else if (p == 1) r = k == n ? 1 : 0;
                        else r = std::exp(std::lgamma(n + 1) - std::lgamma(k + 1) -
                                          std::lgamma(n - k + 1) + k * std::log(p) +
                                          (n - k) * std::log(1 - p));
                    }
                }
            } else if (name.rfind("pois", 0) == 0) {
                need(2, 2, (name + "(k,lambda) / poisinv(p,lambda)").c_str());
                const long double lam = fin(v[1], "lambda");
                if (!(lam > 0)) fail(name + ": lambda deve ser > 0");
                auto cdfk = [&](long double k) -> long double {
                    if (k < 0) return 0;
                    return gammq(std::floor(k) + 1, lam);
                };
                if (name == "poisinv") {
                    const long double p = prob(v[0], false);
                    long long lo = -1, hi = 1;
                    while (cdfk(static_cast<long double>(hi)) < p) { lo = hi; hi *= 2; }
                    while (hi - lo > 1) {
                        const long long mid = lo + (hi - lo) / 2;
                        if (cdfk(static_cast<long double>(mid)) >= p) hi = mid;
                        else lo = mid;
                    }
                    r = static_cast<long double>(hi);
                } else if (name == "poiscdf") {
                    r = cdfk(v[0]);
                } else {
                    const long double k = fin(v[0], "k");
                    r = (k != std::floor(k) || k < 0)
                            ? 0
                            : std::exp(-lam + k * std::log(lam) - std::lgamma(k + 1));
                }
            } else if (name.rfind("exp", 0) == 0 && name != "expand") {
                need(2, 2, (name + "(x,lambda) / expinv(p,lambda)").c_str());
                const long double lam = fin(v[1], "lambda");
                if (!(lam > 0)) fail(name + ": lambda deve ser > 0");
                if (name == "exppdf") r = v[0] < 0 ? 0 : lam * std::exp(-lam * v[0]);
                else if (name == "expcdf") r = v[0] < 0 ? 0 : -std::expm1(-lam * v[0]);
                else r = -std::log(1 - prob(v[0], true)) / lam;
            } else if (name == "tpdf" || name == "tcdf" || name == "tinv") {
                need(2, 2, (name + "(x,nu) / tinv(p,nu)").c_str());
                const long double nu = fin(v[1], "nu");
                if (!(nu > 0)) fail(name + ": nu deve ser > 0");
                auto cdf = [&](long double x) -> long double {
                    // I_y(1/2,nu/2) with y = x^2/(nu+x^2), complement
                    // known exactly: no cancellation near x = 0 or inf.
                    const long double y = x * x / (nu + x * x);
                    const long double yc = nu / (nu + x * x);
                    const long double ib = betai2(0.5L, nu / 2, y, yc);
                    return x >= 0 ? 0.5L + ib / 2 : 0.5L - ib / 2;
                };
                if (name == "tpdf") {
                    const long double x = fin(v[0], "x");
                    r = std::exp(std::lgamma((nu + 1) / 2) - std::lgamma(nu / 2)) /
                        std::sqrt(nu * pi) *
                        std::pow(1 + x * x / nu, -(nu + 1) / 2);
                } else if (name == "tcdf") r = cdf(v[0]);
                else r = quantile(cdf, prob(v[0], true), -1, 1);
            } else if (name.rfind("chi2", 0) == 0) {
                need(2, 2, (name + "(x,k) / chi2inv(p,k)").c_str());
                const long double k = fin(v[1], "k");
                if (!(k > 0)) fail(name + ": k deve ser > 0");
                auto cdf = [&](long double x) { return gammp(k / 2, x / 2); };
                if (name == "chi2pdf") {
                    const long double x = v[0];
                    if (x < 0) r = 0;
                    else if (x == 0) r = k < 2 ? std::numeric_limits<long double>::infinity()
                                        : k == 2 ? 0.5L : 0;
                    else r = std::exp((k / 2 - 1) * std::log(x) - x / 2 -
                                      (k / 2) * std::log(2.0L) - std::lgamma(k / 2));
                } else if (name == "chi2cdf") r = cdf(v[0]);
                else r = quantile(cdf, prob(v[0], true), 0, std::max(1.0L, k));
            } else if (name == "mean" || name == "var" || name == "varp" ||
                       name == "sd" || name == "sdp" || name == "median") {
                need(1, 100000, (name + "(x1,x2,...) com ao menos 1 valor").c_str());
                for (long double t : v) fin(t, "valor");
                if (name == "median") {
                    std::vector<long double> s = v;
                    std::sort(s.begin(), s.end());
                    const std::size_t m = s.size();
                    r = m % 2 ? s[m / 2] : (s[m / 2 - 1] + s[m / 2]) / 2;
                } else {
                    long double mu = 0;
                    for (long double t : v) mu += t;
                    mu /= static_cast<long double>(v.size());
                    if (name == "mean") r = mu;
                    else {
                        if ((name == "var" || name == "sd") && v.size() < 2)
                            fail(name + " amostral exige ao menos 2 valores (use " +
                                 name + "p para populacional)");
                        long double ss = 0;
                        for (long double t : v) ss += (t - mu) * (t - mu);
                        const long double denom = static_cast<long double>(
                            (name == "var" || name == "sd") ? v.size() - 1 : v.size());
                        r = ss / denom;
                        if (name == "sd" || name == "sdp") r = std::sqrt(r);
                    }
                }
            } else {  // corr / regresslope / regressintercept over pairs
                need(4, 100000, (name + "(x1,y1,x2,y2,...) pares").c_str());
                if (v.size() % 2) fail(name + ": numero par de argumentos (pares x,y)");
                const std::size_t m = v.size() / 2;
                long double mx = 0, my = 0;
                for (std::size_t i = 0; i < m; ++i) {
                    fin(v[2 * i], "x"); fin(v[2 * i + 1], "y");
                    mx += v[2 * i]; my += v[2 * i + 1];
                }
                mx /= static_cast<long double>(m);
                my /= static_cast<long double>(m);
                long double sxx = 0, syy = 0, sxy = 0;
                for (std::size_t i = 0; i < m; ++i) {
                    const long double dx = v[2 * i] - mx, dy = v[2 * i + 1] - my;
                    sxx += dx * dx; syy += dy * dy; sxy += dx * dy;
                }
                if (sxx == 0) fail(name + ": todos os x iguais (sem variancia em x)");
                if (name == "regresslope") r = sxy / sxx;
                else if (name == "regressintercept") r = my - (sxy / sxx) * mx;
                else {
                    if (syy == 0) fail(name + ": todos os y iguais (sem variancia em y)");
                    r = sxy / std::sqrt(sxx * syy);
                }
            }
            if (std::isnan(r)) fail(name + ": resultado indefinido para esses argumentos");
            return e.cst(r);
        }
        if (name == "gamma" || name == "lgamma" || name == "digamma" ||
            name == "trigamma" || name == "erfc" || name == "zeta" ||
            name == "beta" || name == "gammainc" || name == "gammaincu" ||
            name == "gammap" || name == "gammaq" || name == "betainc" ||
            name == "besselj" || name == "bessely" || name == "besseli" ||
            name == "besselk" || name == "polylog") {
            // Front 5, part 6: special functions, numeric arguments
            // (x/y/z-free, parameters bound with --set), evaluated in
            // long double and returned as a constant, like the
            // statistics functions. Kernels in common.hpp; Bessel
            // J/Y/I/K via the standard library's long double
            // cyl_bessel_*/cyl_neumann. Conventions: lgamma = ln|Gamma|
            // (C convention), gammainc/gammaincu = lower/upper
            // unregularized incomplete gamma, gammap/gammaq = the
            // regularized P/Q, betainc = regularized I_x(a,b)
            // (scipy convention), polylog(s,z) real with z in [-1,1].
            std::vector<long double> v;
            for (Id arg : a) {
                if (e.t[arg].hasX || e.hasVarY(arg) || e.hasVarZ(arg))
                    fail(name + ": argumentos devem ser livres de x, y e z (funcao especial numerica; parametro exige --set)");
                if (e.hasUnboundParam(arg))
                    fail(name + " com parametro nao ligado nao suportado; ligue com --set");
                v.push_back(e.evalL(arg));
            }
            auto need = [&](std::size_t n, const char* sig) {
                if (v.size() != n) fail(sig);
            };
            auto fin = [&](long double t, const char* what) {
                if (!std::isfinite(t))
                    fail(name + ": " + what + " deve ser finito");
                return t;
            };
            auto pole = [&](long double t) {
                return t <= 0 && t == std::floor(t);
            };
            long double r = 0;
            if (name == "gamma" || name == "lgamma" || name == "digamma" ||
                name == "trigamma" || name == "erfc" || name == "zeta") {
                need(1, (name + "(x)").c_str());
                const long double x = fin(v[0], "x");
                if (name == "erfc") r = std::erfc(x);
                else if (name == "zeta") {
                    if (x == 1) fail("zeta: polo em s = 1");
                    if (x < -100) fail("zeta: s deve ser >= -100 (escopo enxuto)");
                    r = zeta_ld(x);
                } else {
                    if (pole(x)) fail(name + ": polo em x inteiro <= 0");
                    if (name == "gamma") r = std::tgamma(x);
                    else if (name == "lgamma") r = std::lgamma(x);
                    else if (name == "digamma") r = digamma_ld(x);
                    else r = trigamma_ld(x);
                }
            } else if (name == "betainc") {
                need(3, "betainc(a,b,x)");
                const long double aa = fin(v[0], "a"), bb = fin(v[1], "b"),
                                  x = fin(v[2], "x");
                if (!(aa > 0) || !(bb > 0)) fail("betainc: a e b devem ser > 0");
                if (x < 0 || x > 1) fail("betainc: x deve estar em [0,1]");
                r = regBetaI_ld(aa, bb, x);
            } else {
                need(2, (name + "(a,b)").c_str());
                const long double aa = fin(v[0], "primeiro argumento"),
                                  bb = v[1];
                if (name == "beta") {
                    fin(bb, "b");
                    if (pole(aa) || pole(bb))
                        fail("beta: polo com a ou b inteiro <= 0");
                    if (pole(aa + bb)) r = 0;  // Gamma(a+b) pole in denominator
                    else {
                        auto gsign = [](long double t) {
                            if (t > 0) return 1.0L;
                            return std::fmod(std::floor(-t), 2.0L) == 0 ? -1.0L : 1.0L;
                        };
                        r = gsign(aa) * gsign(bb) * gsign(aa + bb) *
                            std::exp(std::lgamma(aa) + std::lgamma(bb) -
                                     std::lgamma(aa + bb));
                    }
                } else if (name.rfind("gamma", 0) == 0) {
                    if (!(aa > 0)) fail(name + ": a deve ser > 0");
                    if (!(bb >= 0)) fail(name + ": x deve ser >= 0");
                    const bool upper = name == "gammaincu" || name == "gammaq";
                    const long double reg = upper ? regGammaQ_ld(aa, bb)
                                                  : regGammaP_ld(aa, bb);
                    if (name == "gammap" || name == "gammaq") r = reg;
                    else if (reg == 0) r = 0;
                    else r = std::exp(std::log(reg) + std::lgamma(aa));
                } else if (name == "polylog") {
                    fin(bb, "z");
                    if (aa < -30 || aa > 100)
                        fail("polylog: s deve estar em [-30,100] (escopo enxuto)");
                    if (bb < -1 || bb > 1)
                        fail("polylog: z deve estar em [-1,1] (fora disso e complexo/continuacao analitica)");
                    if (bb == 1 && aa <= 1)
                        fail("polylog: diverge em z = 1 com s <= 1");
                    r = polylog_ld(aa, bb);
                } else {  // Bessel J/Y/I/K, order nu = aa, argument x = bb
                    fin(bb, "x");
                    if (std::fabs(aa) > 1000)
                        fail(name + ": |nu| deve ser <= 1000 (escopo enxuto)");
                    if ((name == "besselj" || name == "besseli") && bb < 0)
                        fail(name + ": x deve ser >= 0");
                    if ((name == "bessely" || name == "besselk") && !(bb > 0))
                        fail(name + ": x deve ser > 0");
                    // The standard library requires nu >= 0; negative
                    // order via J_-nu = cos(nu pi) J_nu - sin(nu pi) Y_nu,
                    // Y_-nu = sin(nu pi) J_nu + cos(nu pi) Y_nu,
                    // I_-nu = I_nu + (2/pi) sin(nu pi) K_nu, K_-nu = K_nu
                    // (nu = |order| here; integer order reduces to the
                    // usual parity, sin term vanishes).
                    const long double nu = std::fabs(aa);
                    const long double pi = std::numbers::pi_v<long double>;
                    if (name == "besselj") {
                        r = std::cyl_bessel_j(nu, bb);
                        if (aa < 0 && bb > 0)
                            r = std::cos(nu * pi) * r -
                                std::sin(nu * pi) * std::cyl_neumann(nu, bb);
                        else if (aa < 0)  // x = 0: J_-n(0) = 0 integer n >= 1;
                            // non-integer order diverges like x^-nu/Gamma(1-nu)
                            r = nu == std::floor(nu)
                                    ? 0
                                    : std::copysign(
                                          std::numeric_limits<long double>::infinity(),
                                          std::tgamma(1 - nu));
                    } else if (name == "bessely") {
                        r = std::cyl_neumann(nu, bb);
                        if (aa < 0)
                            r = std::sin(nu * pi) * std::cyl_bessel_j(nu, bb) +
                                std::cos(nu * pi) * r;
                    } else if (name == "besseli") {
                        r = std::cyl_bessel_i(nu, bb);
                        if (aa < 0 && bb > 0)
                            r += (2 / pi) * std::sin(nu * pi) *
                                 std::cyl_bessel_k(nu, bb);
                        else if (aa < 0)
                            r = nu == std::floor(nu)
                                    ? 0
                                    : std::copysign(
                                          std::numeric_limits<long double>::infinity(),
                                          std::tgamma(1 - nu));
                    } else {
                        r = std::cyl_bessel_k(nu, bb);
                    }
                }
            }
            if (std::isnan(r))
                fail(name + ": resultado indefinido para esses argumentos");
            return e.cst(r);
        }
        if (name == "laplace" || name == "ilaplace" || name == "fourier" ||
            name == "ifourier" || name == "ztrans" || name == "iztrans") {
            // Front 5, part 2: lean transforms (Engine methods in
            // symbolic.hpp). x plays every role: laplace(f) reads f
            // in t >= 0 and returns F(s) in x (= s); ilaplace(F) the
            // reverse; fourier(f[,p]) uses F(w) = int f(t) e^{-i w t}
            // dt, p = 1 real part (default), p = 2 imaginary part;
            // ifourier(F[,p]) the reverse with 1/(2pi); ztrans(f)
            // reads a sequence in x (= n >= 0) and returns
            // sum f[n] z^{-n} in x (= z); iztrans(F) the reverse.
            // Numeric coefficients (parameters must be bound with
            // --set); outside the documented scope: clear error.
            const bool sel = name == "fourier" || name == "ifourier";
            if (a.size() != 1 && !(sel && a.size() == 2))
                fail(name + (sel ? "(f[,p]) com p = 1 (real) ou 2 (imag)"
                                 : "(f)"));
            if (e.hasVarY(a[0]) || e.hasVarZ(a[0]))
                fail(name + ": f deve depender so de x");
            if (e.hasUnboundParam(a[0]))
                fail(name + " com parametro nao ligado nao suportado; ligue com --set");
            Id r = NIL;
            if (name == "laplace") r = e.laplaceT(a[0]);
            else if (name == "ilaplace") r = e.ilaplaceT(a[0]);
            else if (name == "ztrans") r = e.ztransT(a[0]);
            else if (name == "iztrans") r = e.iztransT(a[0]);
            else {
                const int p = a.size() == 2 ? constInt(a[1], 1, 2) : 1;
                const auto pr = e.fourierT(a[0], name == "ifourier");
                r = p == 1 ? pr.first : pr.second;
            }
            if (r == NIL)
                fail(name + ": fora do escopo enxuto (ver --help / README: somas de cf*x^n*exp(a*x)*trig, racional propria na inversa, pares classicos de Fourier, cf*n^k*r^n*trig no Z)");
            return r;
        }
        if (name == "heat" || name == "heatn" || name == "heatb" ||
            name == "wave" || name == "laprect") {
            // Front 5, part 3: lean PDEs by separation of variables
            // (Engine::pdeSeries/pdePoint in symbolic.hpp).
            // heat(f,L,alpha): u_t=alpha u_xx, u=0 at x=0,L, u(x,0)=f;
            // heatn: insulated ends; heatb(f,L,alpha,u0,u1): Dirichlet
            // boundary values; wave(f,g,L,c): u_tt=c^2 u_xx, u=0 at the
            // ends, u(x,0)=f, u_t(x,0)=g; laprect(f,L,H): Laplace on
            // [0,L]x[0,H], u=0 on x=0,L and y=0, u(x,H)=f. The result
            // is the series in x and y (y=t for heat/wave), truncated
            // after N terms (optional last argument, default 50), or
            // the numeric value at (x0,y0) with two extra arguments.
            const int kind = name == "heat" || name == "heatb" ? 0
                             : name == "heatn" ? 1
                             : name == "wave" ? 2 : 3;
            // heat/heatn/laprect take (f,L,par); wave (f,g,L,c);
            // heatb (f,L,alpha,u0,u1). Optional: N, or (x0,y0).
            const std::size_t need0 = name == "heatb" ? 5 : kind == 2 ? 4 : 3;
            if (a.size() != need0 && a.size() != need0 + 1 &&
                a.size() != need0 + 2)
                fail(name + (kind == 2 ? "(f,g,L,c[,N|x0,t0])"
                             : name == "heatb" ? "(f,L,alpha,u0,u1[,N|x0,t0])"
                             : kind == 3 ? "(f,L,H[,N|x0,y0])"
                                         : "(f,L,alpha[,N|x0,t0])"));
            auto num = [&](std::size_t i, const char* what) -> long double {
                if (e.t[a[i]].hasX || e.hasVarY(a[i]) || e.hasVarZ(a[i]) ||
                    e.hasUnboundParam(a[i]))
                    fail(name + ": " + what +
                         " deve ser numerico (parametro exige --set)");
                const long double v = e.evalL(a[i]);
                if (!std::isfinite(v))
                    fail(name + ": " + what + " deve ser finito");
                return v;
            };
            if (e.hasVarY(a[0]) || e.hasVarZ(a[0]) ||
                (kind == 2 && (e.hasVarY(a[1]) || e.hasVarZ(a[1]))))
                fail(name + ": f" + (kind == 2 ? " e g" : "") +
                     " devem depender so de x");
            if (e.hasUnboundParam(a[0]) ||
                (kind == 2 && e.hasUnboundParam(a[1])))
                fail(name + " com parametro nao ligado nao suportado; ligue com --set");
            const std::size_t io = kind == 2 ? 1 : 0;  // offset of L
            const long double L = num(io + 1, "L");
            const long double par = num(io + 2, kind == 3 ? "H"
                                                : kind == 2 ? "c" : "alpha");
            if (!(L > 0)) fail(name + ": L deve ser > 0");
            if (!(par > 0))
                fail(name + (kind == 3 ? ": H deve ser > 0"
                             : kind == 2 ? ": c deve ser > 0"
                                         : ": alpha deve ser > 0"));
            long double u0 = 0, u1 = 0;
            if (name == "heatb") {
                u0 = num(3, "u0");
                u1 = num(4, "u1");
            }
            const Id g = kind == 2 ? a[1] : a[0];
            if (a.size() == need0 + 2) {  // numeric value at (x0,y0)
                const long double x0 = num(need0, "x0");
                const long double y0 = num(need0 + 1, kind == 3 ? "y0" : "t0");
                if (x0 < 0 || x0 > L)
                    fail(name + ": x0 fora de [0,L]");
                if (kind == 3 ? (y0 < 0 || y0 > par) : y0 < 0)
                    fail(name + (kind == 3 ? ": y0 fora de [0,H]"
                                           : ": t0 deve ser >= 0"));
                bool ok;
                const long double r =
                    e.pdePoint(kind, a[0], g, L, par, u0, u1, x0, y0, ok);
                if (!ok)
                    fail(name + ": f" + (kind == 2 ? "/g" : "") +
                         " nao finita em [0,L] (fora do escopo enxuto)");
                return e.cst(r);
            }
            const int N = a.size() == need0 + 1 ? constInt(a[need0], 1, 500)
                                                : 50;
            const Id r = e.pdeSeries(kind, a[0], g, L, par, u0, u1, N);
            if (r == NIL)
                fail(name + ": f" + (kind == 2 ? "/g" : "") +
                     " nao finita em [0,L] (fora do escopo enxuto)");
            return r;
        }
        if (name == "dsolve") {
            // dsolve(f[,x0,y0]): general solution of y' = f(x,y) as an
            // expression in x with arbitrary constant C1, for f linear
            // in y with x-free coefficient (symbolic part 5); with an
            // IC, the particular solution through y(x0) = y0 (x0, y0 may
            // be parameters). Outside that scope: clear error.
            if (a.size() != 1 && a.size() != 3) fail("dsolve(f[,x0,y0])");
            if (a.size() == 3 && (e.t[a[1]].hasX || e.t[a[2]].hasX ||
                                  e.hasVarY(a[1]) || e.hasVarY(a[2])))
                fail("dsolve: x0 e y0 devem ser livres de x e y");
            const Id r = e.dsolve1(a[0], a.size() == 3,
                                   a.size() == 3 ? a[1] : e.cst(0),
                                   a.size() == 3 ? a[2] : e.cst(0));
            if (r == NIL)
                fail("dsolve: so y'=A*y+g(x) com A livre de x e g polinomio/elementar integravel");
            return r;
        }
        if (name == "dsolve2") {
            // dsolve2(a,b,g[,x0,y0,dy0]): general solution of
            // y''+a*y'+b*y=g(x) with C1, C2 (a, b x-free, parameters
            // allowed; g = 0, x-free, or polynomial of degree <= 3),
            // or the IC solution. Outside that scope: clear error.
            if (a.size() != 3 && a.size() != 6) fail("dsolve2(a,b,g[,x0,y0,dy0])");
            for (std::size_t i = 3; i < a.size(); ++i)
                if (e.t[a[i]].hasX || e.hasVarY(a[i]))
                    fail("dsolve2: x0, y0 e dy0 devem ser livres de x e y");
            const Id r = e.dsolve2(a[0], a[1], a[2], a.size() == 6,
                                   a.size() == 6 ? a[3] : e.cst(0),
                                   a.size() == 6 ? a[4] : e.cst(0),
                                   a.size() == 6 ? a[5] : e.cst(0));
            if (r == NIL)
                fail("dsolve2: a,b livres de x; g nulo, livre de x ou polinomio de grau <= 3");
            return r;
        }
        if (name == "factor") {
            // factor(f[,k]): fatora um polinomio sobre os reais em
            // fatores irredutiveis monicos (item 11, parte 6: factorRat,
            // Yun + Durand-Kerner; parte 15: polinomio separavel em
            // x, y, z, factorRatSep3T — fatora por variavel). Sem k,
            // devolve o produto lc * fatores como no (avalia igual a f
            // e compoe com o resto da linguagem); k=0 devolve o numero
            // de fatores (contando multiplicidade); k>=1 devolve o
            // k-esimo fator monico — em cada variavel, lineares por raiz
            // crescente, depois quadraticos por parte real crescente, na
            // ordem x, depois y, depois z. Se f nao e polinomio de grau
            // 1..20 fatoravel, sem k devolve f inalterado (como o
            // simplify) e com k da erro claro com a contagem. No modo
            // preciso usa a instancia long double (factorRatL).
            if (a.size() != 1 && a.size() != 2) fail("factor(f[,k])");
            const int k = a.size() == 2 ? constInt(a[1], 0, 64) : -1;
            if (k >= 0) {
                const int n = kPrecise ? e.factorCountL(a[0]) : e.factorCount(a[0]);
                if (n < 0) fail("factor: f precisa ser um polinomio de grau 1..20 fatoravel sobre os reais");
                if (k > n) fail("factor: so ha " + std::to_string(n) + (n == 1 ? " fator" : " fatores"));
            }
            Id r = kPrecise ? e.factorRatL(a[0], k) : e.factorRat(a[0], k);
            if (r == NIL) fail("factor: fatoracao falhou");
            return r;
        }
        if (name == "groebner") {
            // groebner(f1,f2,...[,k]): base de Groebner (ordem lex x>y)
            // do ideal <f1,f2,...> em 2 variaveis (item 11, parte 7:
            // groebnerBasisT, Buchberger; parte 9: 2..4 geradores;
            // parte 11: geradores em x, y e z (Buchberger 3D, ordem
            // lex x>y>z, groebnerBasis3T; sem z, segue o caminho 2D).
            // Os geradores sao polinomios em x, y e z — aceitam
            // sintaxe de equacao (Parser::equationYZ, como solve2:
            // x^2+y^2+z^2=1 vale x^2+y^2+z^2-1). Sem k, devolve o 1o
            // polinomio da base; k=0 devolve o numero de polinomios da
            // base; k>=1 devolve o k-esimo polinomio monico, em ordem
            // de monomio lider lex decrescente. Desambiguacao: com 3+
            // argumentos, o ultimo e k se for inteiro constante
            // (0..64); senao todos sao geradores — um gerador
            // constante inteiro tem de vir nas duas primeiras posicoes
            // (ex.: groebner(5,f1,f2)). O no devolvido e um polinomio
            // em x, y e z: na avaliacao do CLI, y e z valem 0
            // (Engine::yv/zv); compoe com o resto da linguagem
            // (d(groebner(...)) e int(groebner(...),1) tratam y e z
            // como constantes). No modo preciso usa a instancia long
            // double (groebnerRatVL). Se algum fi nao e polinomio
            // (grau <= 18 em cada variavel) ou o Buchberger nao
            // convergir nos guardas (grau total <= 20, base <= 16),
            // erro claro.
            if (a.size() < 2 || a.size() > 5) fail("groebner(f1,f2,...[,k])");
            std::vector<Id> fs(a.begin(), a.end());
            int k = -1;
            if (a.size() >= 3 && isConstInt(a.back())) { k = constInt(a.back(), 0, 64); fs.pop_back(); }
            if (fs.size() < 2 || fs.size() > 4) fail("groebner(f1,f2,...[,k])");
            if (k >= 0) {
                const int n = kPrecise ? e.groebnerCountVL(fs) : e.groebnerCountV(fs);
                if (n < 0) fail("groebner: os geradores precisam ser polinomios em x, y e z de grau <= 18 em cada variavel, com base de Groebner dentro dos limites (grau total <= 20, base <= 16)");
                if (k > n) fail("groebner: so ha " + std::to_string(n) + (n == 1 ? " polinomio" : " polinomios") + " na base");
            }
            Id r = kPrecise ? e.groebnerRatVL(fs, k) : e.groebnerRatV(fs, k);
            if (r == NIL) fail("groebner: base de Groebner falhou");
            return r;
        }
        if (name == "gsolve") {
            // gsolve(f1,f2,...[,s[,c]]): resolve o sistema polinomial
            // f1=0, f2=0, ... em x e y (item 11, parte 8: base de
            // Groebner lex x>y do groebnerBasisT + raizes reais da
            // univariada em y + retro-substituicao, gsolveSolT; parte
            // 9: 2..4 equacoes; parte 12: em x, y e z — tres bases lex
            // + produto cartesiano filtrado pelo residuo, gsolveSol3T).
            // As equacoes aceitam sintaxe de equacao
            // (Parser::equationYZ, como groebner/solve2). Sem s,
            // devolve o x da 1a solucao real (ordem por x crescente,
            // depois y, depois z); s=0 devolve o numero de solucoes
            // reais; s>=1 devolve a componente c (1=x, padrao; 2=y;
            // 3=z, so em 3 variaveis) da s-esima solucao. Desambiguacao:
            // os seletores sao os inteiros constantes no fim da lista
            // (ate 2: s e depois c); o resto sao equacoes — uma equacao
            // constante inteira tem de vir nas duas primeiras posicoes
            // (ex.: gsolve(5,f1,f2)). Resolve no parse e devolve
            // constante — compoe com o resto da linguagem
            // (gsolve(...)+1, gsolve(...)^2). No modo preciso usa a
            // instancia long double (gsolveRatVL). Erros claros:
            // nao-polinomio, Buchberger fora dos guardas, sistema com
            // infinitas solucoes, sem solucao real, s alem da contagem.
            if (a.size() < 2 || a.size() > 6) fail("gsolve(f1,f2,...[,s[,c]])");
            std::vector<Id> fs(a.begin(), a.end());
            std::vector<Id> sel;
            while (fs.size() > 2 && sel.size() < 2 && isConstInt(fs.back())) {
                sel.push_back(fs.back());
                fs.pop_back();
            }
            if (fs.size() < 2 || fs.size() > 4) fail("gsolve(f1,f2,...[,s[,c]])");
            bool z3 = false;
            for (const Id& f : fs) if (e.hasVarZ(f)) z3 = true;
            const int s = sel.size() >= 2 ? constInt(sel[1], 0, 144) : sel.size() == 1 ? constInt(sel[0], 0, 144) : -1;
            const int c = sel.size() == 2 ? constInt(sel[0], 1, z3 ? 3 : 2) : 1;
            if (s >= 0) {
                const int n = kPrecise ? e.gsolveCountVL(fs) : e.gsolveCountV(fs);
                if (n < 0) fail(std::string("gsolve: as equacoes precisam ser polinomios em ") + (z3 ? "x, y e z" : "x e y") + " de grau <= 18 em cada variavel, com base de Groebner dentro dos limites (grau total <= 20, base <= 16) e sistema com numero finito de solucoes");
                if (s > n) fail("gsolve: so ha " + std::to_string(n) + (n == 1 ? " solucao real" : " solucoes reais"));
            }
            Id r = kPrecise ? e.gsolveRatVL(fs, s, c) : e.gsolveRatV(fs, s, c);
            if (r == NIL) fail("gsolve: sistema sem solucao real");
            return r;
        }
        if (name == "gcsolve") {
            // gcsolve(f1,f2,...[,s[,k]]): TODAS as solucoes (reais e
            // complexas) do sistema polinomial f1=0, f2=0, ... em x e y
            // (item 11, parte 10: duas bases de Groebner — lex x>y para
            // as raizes y e lex y>x para as raizes x — + pareamento com
            // verificacao de residuo, gcsolveSolT; parte 12: em x, y e
            // z — tres bases lex + produto cartesiano, gcsolveSol3T).
            // As equacoes aceitam sintaxe de equacao
            // (Parser::equationYZ, como groebner/gsolve). Sem s, devolve
            // o Re(x) da 1a solucao (ordem por Re(x), Im(x), Re(y),
            // Im(y), Re(z), Im(z)); s=0 devolve o numero de solucoes
            // (reais + complexas, distintas); s>=1 devolve a componente
            // k da s-esima solucao — 1=Re(x), padrao; 2=Im(x); 3=Re(y);
            // 4=Im(y); 5=Re(z), 6=Im(z) (so em 3 variaveis) (molde do
            // csolve, item 6). Desambiguacao: os seletores sao os
            // inteiros constantes no fim da lista (ate 2: s e depois k);
            // o resto sao equacoes — uma equacao constante inteira tem
            // de vir nas duas primeiras posicoes (ex.: gcsolve(5,f1,f2)).
            // Resolve no parse e devolve constante — compoe com o resto
            // da linguagem (gcsolve(...)+1, gcsolve(...)^2). No modo
            // preciso usa a instancia long double (gcsolveRatVL). Erros
            // claros: nao-polinomio, Buchberger fora dos guardas,
            // sistema com infinitas solucoes, sem solucao, s alem da
            // contagem.
            if (a.size() < 2 || a.size() > 6) fail("gcsolve(f1,f2,...[,s[,k]])");
            std::vector<Id> fs(a.begin(), a.end());
            std::vector<Id> sel;
            while (fs.size() > 2 && sel.size() < 2 && isConstInt(fs.back())) {
                sel.push_back(fs.back());
                fs.pop_back();
            }
            if (fs.size() < 2 || fs.size() > 4) fail("gcsolve(f1,f2,...[,s[,k]])");
            bool z3 = false;
            for (const Id& f : fs) if (e.hasVarZ(f)) z3 = true;
            const int s = sel.size() >= 2 ? constInt(sel[1], 0, 144) : sel.size() == 1 ? constInt(sel[0], 0, 144) : -1;
            const int k = sel.size() == 2 ? constInt(sel[0], 1, z3 ? 6 : 4) : 1;
            if (s >= 0) {
                const int n = kPrecise ? e.gcsolveCountVL(fs) : e.gcsolveCountV(fs);
                if (n < 0) fail(std::string("gcsolve: as equacoes precisam ser polinomios em ") + (z3 ? "x, y e z" : "x e y") + " de grau <= 18 em cada variavel, com bases de Groebner dentro dos limites (grau total <= 20, base <= 16) e sistema com numero finito de solucoes");
                if (s > n) fail("gcsolve: so ha " + std::to_string(n) + (n == 1 ? " solucao" : " solucoes"));
            }
            Id r = kPrecise ? e.gcsolveRatVL(fs, s, k) : e.gcsolveRatV(fs, s, k);
            if (r == NIL) fail("gcsolve: sistema sem solucao");
            return r;
        }
        if (name == "seriesum" || name == "seriesconv") {
            // Front 5, part 5 (series): seriesum(f,a[,b]) sums f(x)
            // over integer x=a..b (b omitted or inf = infinite sum;
            // closed forms for geometric/arith-geometric, p-series,
            // alternating p-series and telescoping families, Euler
            // transform for alternating series, Euler-Maclaurin tail
            // otherwise -- engine seriesSumInf). seriesconv(f,a) is
            // 1 (converges) / 0 (diverges), clear error when the
            // numeric tests are inconclusive. Numeric coefficients
            // only (parameter requires --set); result is a constant
            // and composes.
            if (name == "seriesconv" ? a.size() != 2
                                     : (a.size() != 2 && a.size() != 3))
                fail(name == "seriesconv" ? "seriesconv(f,a)" : "seriesum(f,a[,b])");
            if (e.hasUnboundParam(a[0]))
                fail(name + " com parametro nao ligado nao suportado; ligue com --set");
            if (e.hasVarY(a[0]) || e.hasVarZ(a[0]))
                fail(name + ": termo deve ser funcao so de x (o indice)");
            auto idx = [&](std::size_t i, const char* what) -> long double {
                if (e.t[a[i]].hasX || e.hasVarY(a[i]) || e.hasVarZ(a[i]) ||
                    e.hasUnboundParam(a[i]))
                    fail(name + ": " + what + " deve ser numerico (parametro exige --set)");
                return e.evalL(a[i]);
            };
            const long double av = idx(1, "a");
            if (!std::isfinite(av) || av != std::floor(av) ||
                av < -1000000.0L || av > 1000000.0L)
                fail(name + ": a deve ser inteiro entre -1000000 e 1000000");
            const long long ai = static_cast<long long>(av);
            if (name == "seriesconv") return e.cst(e.seriesConv(a[0], ai));
            long double r;
            if (a.size() == 2) {
                r = e.seriesSumInf(a[0], ai);
            } else {
                const long double bv = idx(2, "b");
                if (std::isinf(bv) && bv > 0) {
                    r = e.seriesSumInf(a[0], ai);
                } else {
                    if (!std::isfinite(bv) || bv != std::floor(bv) ||
                        bv < -1000000.0L || bv > 10000000.0L)
                        fail("seriesum: b deve ser inteiro (ou inf)");
                    const long long bi = static_cast<long long>(bv);
                    if (bi < ai - 1) fail("seriesum: b < a-1 (soma vazia e b=a-1)");
                    if (bi - ai + 1 > 5000000LL)
                        fail("seriesum: soma finita com mais de 5000000 termos");
                    r = bi < ai ? 0.0L : e.seriesSumFinite(a[0], ai, bi);
                }
            }
            return e.cst(kPrecise ? r : static_cast<long double>(static_cast<double>(r)));
        }
        if (name == "findroot" || name == "nsolve2" || name == "nsolve3") {
            // Front 5, part 4 (general equations): findroot(f,x0) one
            // real root near the guess (damped Newton, engine findRoot);
            // nsolve2(f,g,x0,y0[,k]) / nsolve3(f,g,h,x0,y0,z0[,k])
            // nonlinear system from a guess (Levenberg-Marquardt damped
            // Newton, engine nsolveSys), k = component (1=x, 2=y, 3=z).
            // Equations accept LHS=RHS. Numeric coefficients only
            // (parameter requires --set); result is a constant and
            // composes. No convergence from the guess is a clear error,
            // never a large-|x| or pole pseudo-root.
            const int n = name == "findroot" ? 1 : name == "nsolve2" ? 2 : 3;
            if (a.size() != static_cast<std::size_t>(2 * n) &&
                !(n > 1 && a.size() == static_cast<std::size_t>(2 * n + 1)))
                fail(name == "findroot" ? "findroot(f,x0)"
                     : n == 2 ? "nsolve2(f,g,x0,y0[,k])"
                              : "nsolve3(f,g,h,x0,y0,z0[,k])");
            for (int i = 0; i < n; ++i) {
                if (e.hasUnboundParam(a[static_cast<std::size_t>(i)]))
                    fail(name + " com parametro nao ligado nao suportado; ligue com --set");
                if ((n < 3 && e.hasVarZ(a[static_cast<std::size_t>(i)])) ||
                    (n < 2 && e.hasVarY(a[static_cast<std::size_t>(i)])))
                    fail(name + ": equacoes fora das variaveis do sistema");
            }
            auto num = [&](std::size_t i) -> long double {
                if (e.t[a[i]].hasX || e.hasVarY(a[i]) || e.hasVarZ(a[i]) ||
                    e.hasUnboundParam(a[i]))
                    fail(name + ": chute deve ser numerico (parametro exige --set)");
                const long double v = e.evalL(a[i]);
                if (!std::isfinite(v)) fail(name + ": chute deve ser finito");
                return v;
            };
            if (n == 1) {
                const long double r = e.findRoot(a[0], num(1));
                return e.cst(kPrecise ? r : static_cast<long double>(static_cast<double>(r)));
            }
            std::vector<Id> fs(a.begin(), a.begin() + n);
            std::vector<long double> guess;
            for (int i = 0; i < n; ++i) guess.push_back(num(static_cast<std::size_t>(n + i)));
            const int k = a.size() == static_cast<std::size_t>(2 * n + 1)
                              ? constInt(a[static_cast<std::size_t>(2 * n)], 1, n) : 1;
            const std::vector<long double> sol = e.nsolveSys(fs, guess);
            const long double r = sol[static_cast<std::size_t>(k) - 1];
            return e.cst(kPrecise ? r : static_cast<long double>(static_cast<double>(r)));
        }
        if (name == "solve") {
            // solve(f,a,b[,k]): k-esima raiz de f(x)=0 em [a,b], a e b
            // constantes, k inteiro constante >= 1 (padrao 1). Resolve no
            // parse e devolve a raiz como constante — compoe com o resto
            // da linguagem (solve(...)+1, solve(...)^2, d(solve(...))).
            // Backlog item 3, parte 1: raiz isolada por troca de sinal
            // (varredura + Newton salvaguardado); sem troca de sinal, erro.
            // Parte 2: polinomio de grau <= 2 resolve pela formula exata
            // (solvePoly) antes do caminho numerico — cobre raiz de
            // multiplicidade par (D == 0) e e exata (sqrt arredondado).
            // Parte 3: k > 1 devolve a k-esima raiz do intervalo
            // (solvePoly com k, ou varredura completa em solveRootK);
            // erro claro quando ha menos de k raizes.
            // Parte 4: o 1o argumento aceita equacao LHS=RHS, que resolve
            // como LHS-RHS = 0 (ex.: solve(x^2=2,0,2) = sqrt(2),
            // solve(sin(x)=0.5,0,2) = pi/6); vale tambem com k.
            if (a.size() != 3 && a.size() != 4) fail("solve(f,a,b[,k])");
            if (e.t[a[1]].hasX || e.t[a[2]].hasX) fail("solve: limites a,b devem ser constantes");
            if (e.hasParam(a[0]) || e.hasParam(a[1]) || e.hasParam(a[2])) {
                // Symbolic parameters (part 4): polynomial of degree
                // <= 2 with symbolic coefficients returns the root as
                // an expression (solveParamPoly; k = branch, conditions
                // c1 != 0 / c2 != 0, D >= 0 registered there). Part 6
                // (conditional results) also accepts a finite interval:
                // "lo <= root <= hi" is registered as a condition, shown
                // with the symbolic result and enforced as a clear error
                // when bound values put the root outside -- never a root
                // silently outside [a,b]. The numeric path below must
                // never see a Param (it reads v = 0 as a value).
                const bool wholeLine =
                    e.t[a[1]].op == Op::Const && std::isinf(static_cast<double>(e.t[a[1]].v)) && e.t[a[1]].v < 0 &&
                    e.t[a[2]].op == Op::Const && std::isinf(static_cast<double>(e.t[a[2]].v)) && e.t[a[2]].v > 0;
                const int kk = a.size() == 4 ? constInt(a[3], 1, 2) : 1;
                const Id r = e.solveParamPoly(a[0], kk);
                if (r == NIL)
                    fail("solve com parametro: so polinomio de grau 1 ou 2 em x (k=1,2 = ramo da formula)");
                if (!wholeLine) e.addCond(3, r, a[1], a[2]);
                return r;
            }
            const double lo = e.eval(a[1]), hi = e.eval(a[2]);
            if (!std::isfinite(lo) || !std::isfinite(hi)) fail("solve: limites devem ser finitos");
            const int k = a.size() == 4 ? constInt(a[3], 1, 64) : 1;
            if (kPrecise) {  // item 9, parte 5: solve em long double
                // (limites em long double via evalL; a raiz sai com
                // ~19 digitos — o caminho double abaixo cortaria para
                // ~16). Mesma logica do caminho padrao, com solvePolyL/
                // solveRootL/solveRootKL.
                const long double loL = e.evalL(a[1]), hiL = e.evalL(a[2]);
                if (!std::isfinite(loL) || !std::isfinite(hiL)) fail("solve: limites devem ser finitos");
                long double rL;
                if (k == 1) {
                    if (e.solvePolyL(a[0], loL, hiL, rL)) return e.cst(rL);
                    return e.cst(e.solveRootL(a[0], loL, hiL));
                }
                const int nL = e.countPolyRootsL(a[0], loL, hiL);
                if (nL >= 0) {
                    if (k > nL) fail("solve: so ha " + std::to_string(nL) + (nL == 1 ? " raiz" : " raizes") + " em [a,b]");
                    if (e.solvePolyL(a[0], loL, hiL, rL, k)) return e.cst(rL);
                    fail("solve: raiz nao encontrada");
                }
                return e.cst(e.solveRootKL(a[0], loL, hiL, k));
            }
            double r;
            if (k == 1) {
                if (e.solvePoly(a[0], lo, hi, r)) return e.cst(r);
                return e.cst(e.solveRoot(a[0], lo, hi));
            }
            // k > 1: polinomio de grau <= 2 conta exato (inclui raiz
            // dupla); o caminho numerico subcontaria esse caso.
            const int n = e.countPolyRoots(a[0], lo, hi);
            if (n >= 0) {
                if (k > n) fail("solve: so ha " + std::to_string(n) + (n == 1 ? " raiz" : " raizes") + " em [a,b]");
                if (e.solvePoly(a[0], lo, hi, r, k)) return e.cst(r);
                fail("solve: raiz nao encontrada");
            }
            return e.cst(e.solveRootK(a[0], lo, hi, k));
        }
        if (name == "limit") {
            // limit(f,a[,s]): limite de f(x) quando x -> a; s = -1 limite
            // a esquerda, +1 a direita, 0 (padrao) bilateral — os dois
            // laterais precisam concordar. a pode ser inf/-inf (limite
            // no infinito; s nao se aplica). Resolve no parse e devolve
            // como constante — compoe com o resto da linguagem
            // (limit(...)+1, limit(...)^2, d(limit(...))). Backlog item 7,
            // parte 1: motor numerico em engine.hpp (limitAt/limitInf):
            // sequencia geometrica h -> 0 com Richardson (Neville) +
            // Aitken; erros claros para limite infinito, laterais que
            // diferem, f nao definida do lado, ou sequencia que nao
            // converge (ex.: sin(1/x) em 0).
            if (a.size() != 2 && a.size() != 3) fail("limit(f,a[,s])");
            if (e.t[a[1]].hasX || e.t[a[1]].hasY) fail("limit: a deve ser constante");
            const double av = e.eval(a[1]);
            if (std::isinf(av)) {
                if (a.size() == 3) fail("limit: s nao se aplica a a = inf");
                if (kPrecise) return e.cst(e.limitInfL(a[0], av > 0 ? 1 : -1));
                return e.cst(e.limitInf(a[0], av > 0 ? 1 : -1));
            }
            if (!std::isfinite(av)) fail("limit: a deve ser finito ou inf");
            int s = 0;
            if (a.size() == 3) {
                if (e.t[a[2]].hasX || e.t[a[2]].hasY) fail("limit: s deve ser constante");
                const double sv = e.eval(a[2]);
                if (sv != -1.0 && sv != 0.0 && sv != 1.0)
                    fail("limit: s deve ser -1 (esquerda), 0 (bilateral) ou +1 (direita)");
                s = static_cast<int>(sv);
            }
            if (kPrecise) {  // item 9, parte 6: limite em long double
                const long double avL = e.evalL(a[1]);
                return e.cst(e.limitAtL(a[0], avL, s));
            }
            return e.cst(e.limitAt(a[0], av, s));
        }
        if (name == "taylor") {
            // taylor(f,a,n,k): k-esimo coeficiente da serie de Taylor de
            // f em torno de a (f(x) = sum_k c_k (x-a)^k, c_k =
            // f^(k)(a)/k!), com 0 <= k <= n <= 32. Resolve no parse e
            // devolve como constante — compoe com o resto da linguagem
            // (taylor(...)+1, taylor(...)^2, d(taylor(...))); o
            // polinomio truncado se monta somando os coeficientes, ex.:
            // sum taylor(sin(x),0,5,k)*x^k. Backlog item 7, parte 2:
            // motor em engine.hpp (taylorCoef): derivada simbolica de
            // ordem k (diff, o mesmo de d(f,k)) avaliada em long double;
            // singularidade removivel na derivada cai no motor de
            // limites (limitAt). Erros claros: a nao-constante ou nao
            // finito, n fora de [0,32], k fora de [0,n], derivada sem
            // valor finito em a (polo, laterais que diferem).
            if (a.size() != 4) fail("taylor(f,a,n,k)");
            if (e.t[a[1]].hasX || e.t[a[1]].hasY) fail("taylor: a deve ser constante");
            const double av = e.eval(a[1]);
            if (!std::isfinite(av)) fail("taylor: a deve ser finito");
            const int n = constInt(a[2], 0, 32);
            const int k = constInt(a[3], 0, n);
            // Modo preciso (item 9, parte 10b): o coeficiente sai em
            // long double (taylorCoefL); no padrao, o caminho double
            // reproduz o antigo.
            if (kPrecise) return e.cst(e.taylorCoefL(a[0], e.evalL(a[1]), k));
            return e.cst(e.taylorCoef(a[0], av, k));
        }
        if (name == "lsolve2") {
            // lsolve2(a1,b1,c1,a2,b2,c2[,k]): sistema linear 2x2
            //   a1*x + b1*y = c1, a2*x + b2*y = c2
            // k = 1 devolve x, k = 2 devolve y (padrao 1). Coeficientes
            // constantes; resolve no parse e devolve a incognita como
            // constante — compoe com o resto da linguagem
            // (lsolve2(...)+1, lsolve2(...)^2). Backlog item 4, parte 1:
            // eliminacao de Gauss com pivoteamento completo (solveLin2,
            // engine.hpp); sistema singular da erro claro, distinguindo
            // sem solucao de infinitas solucoes.
            if (a.size() != 6 && a.size() != 7) fail("lsolve2(a1,b1,c1,a2,b2,c2[,k])");
            for (int i = 0; i < 6; ++i)
                if (e.t[a[i]].hasX) fail("lsolve2: coeficientes devem ser constantes");
            if (e.hasParam(a[0]) || e.hasParam(a[1]) || e.hasParam(a[2]) ||
                e.hasParam(a[3]) || e.hasParam(a[4]) || e.hasParam(a[5])) {
                // Symbolic parameters (part 4): Cramer expression,
                // condition det != 0 (see cramerParam).
                const int kk = a.size() == 7 ? constInt(a[6], 1, 2) : 1;
                return e.cramerParam({a[0], a[1], a[3], a[4]}, {a[2], a[5]}, 2, kk);
            }
            double c[6];
            for (int i = 0; i < 6; ++i) {
                c[i] = e.eval(a[i]);
                if (!std::isfinite(c[i])) fail("lsolve2: coeficientes devem ser finitos");
            }
            const int k = a.size() == 7 ? constInt(a[6], 1, 2) : 1;
            return e.cst(e.solveLin2(c[0], c[1], c[2], c[3], c[4], c[5], k));
        }
        if (name == "lsolve3") {
            // lsolve3(a1,b1,c1,d1, a2,b2,c2,d2, a3,b3,c3,d3[,k]): sistema
            // linear 3x3
            //   a1*x + b1*y + c1*z = d1, a2*x + b2*y + c2*z = d2,
            //   a3*x + b3*y + c3*z = d3
            // k = 1 devolve x, k = 2 devolve y, k = 3 devolve z
            // (padrao 1). Coeficientes constantes; resolve no parse e
            // devolve a incognita como constante — compoe com o resto
            // da linguagem (lsolve3(...)+1, lsolve3(...)^2). Backlog
            // item 4, parte 2: eliminacao de Gauss com pivoteamento
            // completo generica n x n (solveLinN, engine.hpp); sistema
            // singular da erro claro, distinguindo sem solucao de
            // infinitas solucoes.
            if (a.size() != 12 && a.size() != 13) fail("lsolve3(a1,b1,c1,d1,a2,b2,c2,d2,a3,b3,c3,d3[,k])");
            for (int i = 0; i < 12; ++i)
                if (e.t[a[i]].hasX) fail("lsolve3: coeficientes devem ser constantes");
            {
                bool anyParam = false;
                for (int i = 0; i < 12; ++i) anyParam = anyParam || e.hasParam(a[i]);
                if (anyParam) {  // symbolic parameters (part 4): Cramer, det != 0
                    const int kk = a.size() == 13 ? constInt(a[12], 1, 3) : 1;
                    return e.cramerParam({a[0], a[1], a[2], a[4], a[5], a[6], a[8], a[9], a[10]},
                                         {a[3], a[7], a[11]}, 3, kk);
                }
            }
            std::vector<double> c(12);
            for (int i = 0; i < 12; ++i) {
                c[static_cast<std::size_t>(i)] = e.eval(a[static_cast<std::size_t>(i)]);
                if (!std::isfinite(c[static_cast<std::size_t>(i)])) fail("lsolve3: coeficientes devem ser finitos");
            }
            const int k = a.size() == 13 ? constInt(a[12], 1, 3) : 1;
            std::vector<double> A = {c[0], c[1], c[2], c[4], c[5], c[6], c[8], c[9], c[10]};
            std::vector<double> b = {c[3], c[7], c[11]};
            return e.cst(e.solveLinN(A, b, 3, k, "lsolve3"));
        }
        if (name == "lsolve4") {
            // lsolve4(a1,b1,c1,d1,e1, a2,b2,c2,d2,e2, a3,b3,c3,d3,e3,
            //         a4,b4,c4,d4,e4[,k]): sistema linear 4x4
            //   a1*x + b1*y + c1*z + d1*w = e1, ... (4 equacoes)
            // k = 1 devolve x, k = 2 devolve y, k = 3 devolve z,
            // k = 4 devolve w (padrao 1). Coeficientes constantes;
            // resolve no parse e devolve a incognita como constante —
            // compoe com o resto da linguagem (lsolve4(...)+1,
            // lsolve4(...)^2). Backlog item 4, parte 3: o motor
            // solveLinN (engine.hpp) ja cobre n <= 16 — falta so este
            // ramo do parser; sistema singular da erro claro,
            // distinguindo sem solucao de infinitas solucoes.
            if (a.size() != 20 && a.size() != 21) fail("lsolve4(a1,b1,c1,d1,e1,a2,b2,c2,d2,e2,a3,b3,c3,d3,e3,a4,b4,c4,d4,e4[,k])");
            for (int i = 0; i < 20; ++i)
                if (e.t[a[i]].hasX) fail("lsolve4: coeficientes devem ser constantes");
            {
                bool anyParam = false;
                for (int i = 0; i < 20; ++i) anyParam = anyParam || e.hasParam(a[i]);
                if (anyParam) {  // symbolic parameters (part 4): Cramer, det != 0
                    const int kk = a.size() == 21 ? constInt(a[20], 1, 4) : 1;
                    return e.cramerParam({a[0], a[1], a[2], a[3], a[5], a[6], a[7], a[8],
                                          a[10], a[11], a[12], a[13], a[15], a[16], a[17], a[18]},
                                         {a[4], a[9], a[14], a[19]}, 4, kk);
                }
            }
            std::vector<double> c(20);
            for (int i = 0; i < 20; ++i) {
                c[static_cast<std::size_t>(i)] = e.eval(a[static_cast<std::size_t>(i)]);
                if (!std::isfinite(c[static_cast<std::size_t>(i)])) fail("lsolve4: coeficientes devem ser finitos");
            }
            const int k = a.size() == 21 ? constInt(a[20], 1, 4) : 1;
            std::vector<double> A = {c[0], c[1], c[2], c[3], c[5], c[6], c[7], c[8], c[10], c[11], c[12], c[13], c[15], c[16], c[17], c[18]};
            std::vector<double> b = {c[4], c[9], c[14], c[19]};
            return e.cst(e.solveLinN(A, b, 4, k, "lsolve4"));
        }
        if (name == "lsolve") {
            // lsolve(n, a11,...,a1n,b1, a21,...,a2n,b2, ..., an1,...,ann,bn[,k]):
            // sistema linear n x n generico, n = 2..16 (o motor solveLinN
            // ja cobre n <= 16; lsolve2/3/4 sao atalhos para n = 2, 3, 4).
            // Linha i: n coeficientes + o termo independente bi, na ordem
            // da linha. k = 1..n devolve a k-esima incognita (padrao 1).
            // Coeficientes constantes; resolve no parse e devolve a
            // incognita como constante — compoe com o resto da linguagem
            // (lsolve(...)+1, lsolve(...)^2). Backlog item 4, parte 4:
            // expoe sistemas 5x5+ no CLI com um so ramo do parser, sem
            // tocar no motor; sistema singular da erro claro,
            // distinguindo sem solucao de infinitas solucoes.
            if (a.empty()) fail("lsolve(n,a11,...,a1n,b1,...,an1,...,ann,bn[,k])");
            const Node ndn = e.t[a[0]];
            if (ndn.op != Op::Const || ndn.v != std::floor(ndn.v) || ndn.v < 2 || ndn.v > 16)
                fail("lsolve: n deve ser inteiro constante entre 2 e 16");
            const int n = static_cast<int>(ndn.v);
            const std::size_t m = static_cast<std::size_t>(n) * (n + 1);
            if (a.size() != 1 + m && a.size() != 2 + m)
                fail("lsolve(n,...): esperados " + std::to_string(m) + " coeficientes (n*(n+1))");
            for (std::size_t i = 1; i <= m; ++i)
                if (e.t[a[i]].hasX) fail("lsolve: coeficientes devem ser constantes");
            {
                bool anyParam = false;
                for (std::size_t i = 1; i <= m; ++i) anyParam = anyParam || e.hasParam(a[i]);
                if (anyParam) {  // symbolic parameters (part 4): Cramer, det != 0, n <= 4
                    if (n > 4) fail("lsolve com parametro: so n <= 4 (Cramer simbolico)");
                    const int kk = a.size() == 2 + m ? constInt(a[1 + m], 1, n) : 1;
                    std::vector<Id> A(static_cast<std::size_t>(n) * n), b(static_cast<std::size_t>(n));
                    for (int i = 0; i < n; ++i) {
                        for (int j = 0; j < n; ++j)
                            A[static_cast<std::size_t>(i) * n + j] = a[1 + static_cast<std::size_t>(i) * (n + 1) + j];
                        b[static_cast<std::size_t>(i)] = a[1 + static_cast<std::size_t>(i) * (n + 1) + n];
                    }
                    return e.cramerParam(A, b, n, kk);
                }
            }
            std::vector<double> c(m);
            for (std::size_t i = 1; i <= m; ++i) {
                c[i - 1] = e.eval(a[i]);
                if (!std::isfinite(c[i - 1])) fail("lsolve: coeficientes devem ser finitos");
            }
            const int k = a.size() == 2 + m ? constInt(a[1 + m], 1, n) : 1;
            std::vector<double> A(static_cast<std::size_t>(n) * n);
            std::vector<double> b(static_cast<std::size_t>(n));
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j)
                    A[static_cast<std::size_t>(i) * n + j] = c[static_cast<std::size_t>(i) * (n + 1) + j];
                b[static_cast<std::size_t>(i)] = c[static_cast<std::size_t>(i) * (n + 1) + n];
            }
            return e.cst(e.solveLinN(A, b, n, k, "lsolve"));
        }
        if (name == "solve2") {
            // solve2(eq1,eq2[,k]): sistema linear 2x2 em sintaxe de
            // equacao com duas variaveis
            //   eq1: a1*x + b1*y = c1, eq2: a2*x + b2*y = c2
            // k = 1 devolve x, k = 2 devolve y (padrao 1). As equacoes
            // chegam como LHS-RHS = 0 (Parser::equationY, com y ligado);
            // linCoef2 (engine.hpp) extrai (a, b, c) de cada uma e o
            // motor solveLinN resolve (pivoteamento completo, long
            // double). Coeficientes constantes nas equacoes: qualquer
            // termo nao-linear (x*y, x^2, sin(x), x/y, ...) da erro
            // claro. Resolve no parse e devolve a incognita como
            // constante — compoe com o resto da linguagem
            // (solve2(...)+1, solve2(...)^2). Backlog item 4, parte 5:
            // sintaxe de equacao com duas variaveis; sistema singular
            // da erro claro, distinguindo sem solucao de infinitas
            // solucoes (via solveLinN, como lsolve2/3/4).
            if (a.size() != 2 && a.size() != 3) fail("solve2(eq1,eq2[,k])");
            const std::array<double, 3> c1 = e.linCoef2(a[0]);
            const std::array<double, 3> c2 = e.linCoef2(a[1]);
            const int k = a.size() == 3 ? constInt(a[2], 1, 2) : 1;
            std::vector<double> A = {c1[0], c1[1], c2[0], c2[1]};
            std::vector<double> b = {-c1[2], -c2[2]};
            return e.cst(e.solveLinN(A, b, 2, k, "solve2"));
        }
        if (name == "ode") {
            // ode(f,x0,y0,x1): PVI y' = f(x,y), y(x0) = y0 — devolve
            // y(x1). f e expressao em x e y (y escopado, como em
            // solve2: Parser::exprY liga allowY no 1o argumento);
            // x0, y0 e x1 constantes (expressoes constantes valem).
            // Resolve no parse e devolve como constante — compoe com
            // o resto da linguagem (ode(...)+1, ode(...)^2). Backlog
            // item 8, parte 4: RK4 com duplicacao de passo e passo
            // adaptativo em long double (odeSolve, engine.hpp).
            // x1 == x0 devolve y0; x1 < x0 integra para tras; solucao
            // que diverge ou singularidade no intervalo da erro claro.
            if (a.size() != 4) fail("ode(f,x0,y0,x1)");
            for (int i = 1; i < 4; ++i)
                if (e.t[a[i]].hasX || e.t[a[i]].hasY) fail("ode: x0, y0 e x1 devem ser constantes");
            const long double x0 = static_cast<long double>(e.eval(a[1]));
            const long double y0 = static_cast<long double>(e.eval(a[2]));
            const long double x1 = static_cast<long double>(e.eval(a[3]));
            if (!std::isfinite(x0) || !std::isfinite(y0) || !std::isfinite(x1))
                fail("ode: x0, y0 e x1 devem ser finitos");
            const long double r = e.odeSolve(a[0], x0, y0, x1);
            // Item 9, parte 4: no modo preciso, guarda o long double
            // (sem o cast para double, que limitava a ~1e-16); no
            // padrao, o cast reproduz exatamente o valor de antes.
            return kPrecise ? e.cst(r) : e.cst(static_cast<double>(r));
        }
        if (name == "ode2") {
            // ode2(f,x0,y0,dy0,x1[,k]): PVI y'' = f(x,y,y'), y(x0) = y0,
            // y'(x0) = dy0 — devolve y(x1) (k=1, padrao) ou y'(x1)
            // (k=2). f e expressao em x, y e yp (= y', escopado, como
            // o y de ode: Parser::exprYY liga allowY/allowYp no 1o
            // argumento); x0, y0, dy0 e x1 constantes (expressoes
            // constantes valem). Resolve no parse e devolve como
            // constante — compoe com o resto da linguagem
            // (ode2(...)+1, ode2(...)^2). Backlog item 8, parte 5:
            // reducao a sistema de 1a ordem (u=y, v=y') com o mesmo
            // RK4 com duplicacao de passo e passo adaptativo em long
            // double do odeSolve (ode2Solve, engine.hpp). x1 == x0
            // devolve (y0, dy0); x1 < x0 integra para tras; solucao
            // que diverge ou singularidade no intervalo da erro claro.
            if (a.size() != 5 && a.size() != 6) fail("ode2(f,x0,y0,dy0,x1[,k])");
            for (int i = 1; i < 5; ++i)
                if (e.t[a[i]].hasX || e.t[a[i]].hasY) fail("ode2: x0, y0, y'0 e x1 devem ser constantes");
            const long double x0 = static_cast<long double>(e.eval(a[1]));
            const long double y0 = static_cast<long double>(e.eval(a[2]));
            const long double dy0 = static_cast<long double>(e.eval(a[3]));
            const long double x1 = static_cast<long double>(e.eval(a[4]));
            if (!std::isfinite(x0) || !std::isfinite(y0) || !std::isfinite(dy0) || !std::isfinite(x1))
                fail("ode2: x0, y0, y'0 e x1 devem ser finitos");
            const int k = a.size() == 6 ? constInt(a[5], 1, 2) : 1;
            const auto r = e.ode2Solve(a[0], x0, y0, dy0, x1);
            // Item 9, parte 4: no modo preciso, guarda o long double
            // (sem o cast para double); no padrao, o cast reproduz
            // exatamente o valor de antes.
            return kPrecise ? e.cst(k == 1 ? r.first : r.second)
                            : e.cst(static_cast<double>(k == 1 ? r.first : r.second));
        }
        if (name == "odesys") {
            // odesys(f1,f2,x0,y0,z0,x1[,k]): PVI do sistema 2x2 de 1a
            // ordem y' = f1(x,y,z), z' = f2(x,y,z), y(x0) = y0,
            // z(x0) = z0 — devolve y(x1) (k=1, padrao) ou z(x1) (k=2).
            // f1 e f2 sao expressoes em x, y e z (z escopado, como o y
            // de ode: Parser::exprYZ liga allowY/allowZ nos dois 1os
            // argumentos); x0, y0, z0 e x1 constantes (expressoes
            // constantes valem). Resolve no parse e devolve como
            // constante — compoe com o resto da linguagem
            // (odesys(...)+1, odesys(...)^2). Backlog item 8, parte 6:
            // mesmo RK4 com duplicacao de passo e passo adaptativo em
            // long double do ode2Solve, com duas funcoes do usuario
            // (odeSysSolve, engine.hpp). x1 == x0 devolve (y0, z0);
            // x1 < x0 integra para tras; solucao que diverge ou
            // singularidade no intervalo da erro claro.
            if (a.size() != 6 && a.size() != 7) fail("odesys(f1,f2,x0,y0,z0,x1[,k])");
            for (int i = 2; i < 6; ++i)
                if (e.t[a[i]].hasX || e.t[a[i]].hasY) fail("odesys: x0, y0, z0 e x1 devem ser constantes");
            const long double x0 = static_cast<long double>(e.eval(a[2]));
            const long double y0 = static_cast<long double>(e.eval(a[3]));
            const long double z0 = static_cast<long double>(e.eval(a[4]));
            const long double x1 = static_cast<long double>(e.eval(a[5]));
            if (!std::isfinite(x0) || !std::isfinite(y0) || !std::isfinite(z0) || !std::isfinite(x1))
                fail("odesys: x0, y0, z0 e x1 devem ser finitos");
            const int k = a.size() == 7 ? constInt(a[6], 1, 2) : 1;
            const auto r = e.odeSysSolve(a[0], a[1], x0, y0, z0, x1);
            // Item 9, parte 4: no modo preciso, guarda o long double
            // (sem o cast para double); no padrao, o cast reproduz
            // exatamente o valor de antes.
            return kPrecise ? e.cst(k == 1 ? r.first : r.second)
                            : e.cst(static_cast<double>(k == 1 ? r.first : r.second));
        }
        if (name == "odesysn") {
            // odesysn(n, f1..fn, x0, y01..y0n, x1[,k]): PVI do sistema
            // n x n de 1a ordem y_i' = f_i(x,y1..yn), y_i(x0) = y0_i —
            // devolve y_k(x1) (k=1..n, padrao 1). As f_i sao expressoes
            // em x e y1..yn (y1..yn escopados, como o y de ode:
            // Parser::exprU liga allowU/maxU nos n 1os argumentos);
            // n, x0, y0_i e x1 constantes (expressoes constantes
            // valem). Resolve no parse e devolve como constante —
            // compoe com o resto da linguagem (odesysn(...)+1,
            // odesysn(...)^2). Backlog item 8, parte 7: generaliza o
            // odesys (2x2) para n x n — mesmo RK4 com duplicacao de
            // passo e passo adaptativo em long double do odeSysSolve,
            // com n funcoes do usuario (odeSysNSolve, engine.hpp).
            // x1 == x0 devolve y0; x1 < x0 integra para tras; solucao
            // que diverge ou singularidade no intervalo da erro claro.
            // n = 2 com f1 = f(y,z), f2 = g(y,z) reproduz o odesys
            // (y1 = y, y2 = z).
            if (a.empty()) fail("odesysn(n, f1..fn, x0, y01..y0n, x1[,k])");
            const Node nd0 = e.t[a[0]];
            if (nd0.op != Op::Const || nd0.v != std::floor(nd0.v) || nd0.v < 2 || nd0.v > 16)
                fail("odesysn: n deve ser inteiro constante entre 2 e 16");
            const int n = static_cast<int>(nd0.v);
            if (a.size() != static_cast<std::size_t>(2 * n + 3) &&
                a.size() != static_cast<std::size_t>(2 * n + 4))
                fail("odesysn(n, f1..fn, x0, y01..y0n, x1[,k])");
            for (int i = n + 1; i < 2 * n + 3; ++i)
                if (e.t[a[i]].hasX || e.t[a[i]].hasY) fail("odesysn: x0, y01..y0n e x1 devem ser constantes");
            const long double x0 = static_cast<long double>(e.eval(a[static_cast<std::size_t>(n + 1)]));
            std::vector<long double> y0(static_cast<std::size_t>(n));
            for (int i = 0; i < n; ++i)
                y0[static_cast<std::size_t>(i)] =
                    static_cast<long double>(e.eval(a[static_cast<std::size_t>(n + 2 + i)]));
            const long double x1 = static_cast<long double>(e.eval(a[static_cast<std::size_t>(2 * n + 2)]));
            if (!std::isfinite(x0) || !std::isfinite(x1))
                fail("odesysn: x0 e x1 devem ser finitos");
            for (int i = 0; i < n; ++i)
                if (!std::isfinite(y0[static_cast<std::size_t>(i)]))
                    fail("odesysn: condicoes iniciais devem ser finitas");
            int k = 1;
            if (a.size() == static_cast<std::size_t>(2 * n + 4)) {
                const Node nk = e.t[a[static_cast<std::size_t>(2 * n + 3)]];
                if (nk.op != Op::Const || nk.v != std::floor(nk.v) || nk.v < 1 || nk.v > n)
                    fail("odesysn: k deve ser inteiro entre 1 e n");
                k = static_cast<int>(nk.v);
            }
            std::vector<Id> fs(a.begin() + 1, a.begin() + 1 + n);
            const auto r = e.odeSysNSolve(fs, x0, y0, x1);
            // Item 9, parte 4: no modo preciso, guarda o long double
            // (sem o cast para double); no padrao, o cast reproduz
            // exatamente o valor de antes.
            return kPrecise ? e.cst(r[static_cast<std::size_t>(k - 1)])
                            : e.cst(static_cast<double>(r[static_cast<std::size_t>(k - 1)]));
        }
        if (name == "odelin") {
            // odelin(a,b,f,x0,y0,dy0,x1[,k]): PVI y'' + a*y' + b*y = f(x),
            // y(x0) = y0, y'(x0) = dy0 — devolve y(x1) (k=1, padrao) ou
            // y'(x1) (k=2). f e expressao em x (o laco generico a parseia
            // com expr()); a, b, x0, y0, dy0 e x1 constantes (expressoes
            // constantes valem). Resolve no parse e devolve como
            // constante — compoe com o resto da linguagem
            // (odelin(...)+1, odelin(...)^2). Backlog item 8, parte 8:
            // forma fechada analitica (equacao caracteristica +
            // coeficientes indeterminados, odeLinSolve, symbolic.hpp) —
            // sem quadratura e sem o RK4 do ode2. x1 == x0 devolve
            // (y0, dy0); x1 < x0 avalia a forma fechada para tras;
            // f polinomio (grau <= 6), c*e^(m*x+d), c*sin/cos(m*x+d) ou
            // soma desses (com ressonancia); outra forma da erro claro.
            if (a.size() != 7 && a.size() != 8) fail("odelin(a,b,f,x0,y0,dy0,x1[,k])");
            for (int i = 0; i < 7; ++i) {
                if (i == 2) continue;
                if (e.t[a[i]].hasX || e.t[a[i]].hasY) fail("odelin: a, b, x0, y0, y'0 e x1 devem ser constantes");
            }
            const long double aa = static_cast<long double>(e.eval(a[0]));
            const long double bb = static_cast<long double>(e.eval(a[1]));
            const long double x0 = static_cast<long double>(e.eval(a[3]));
            const long double y0 = static_cast<long double>(e.eval(a[4]));
            const long double dy0 = static_cast<long double>(e.eval(a[5]));
            const long double x1 = static_cast<long double>(e.eval(a[6]));
            if (!std::isfinite(aa) || !std::isfinite(bb) || !std::isfinite(x0) || !std::isfinite(y0) ||
                !std::isfinite(dy0) || !std::isfinite(x1))
                fail("odelin: a, b, x0, y0, y'0 e x1 devem ser finitos");
            const int k = a.size() == 8 ? constInt(a[7], 1, 2) : 1;
            const auto r = e.odeLinSolve(a[2], aa, bb, x0, y0, dy0, x1);
            // Item 9, parte 4: no modo preciso, guarda o long double
            // (a forma fechada ja e calculada em long double; o cast
            // para double a limitava a ~1e-16); no padrao, o cast
            // reproduz exatamente o valor de antes.
            return kPrecise ? e.cst(k == 1 ? r.first : r.second)
                            : e.cst(static_cast<double>(k == 1 ? r.first : r.second));
        }
        if (name == "cabs" || name == "carg") {
            // cabs(re,im): |re + i*im|; carg(re,im): arg(re + i*im) em
            // (-pi, pi]. Argumentos constantes; resolve no parse e
            // devolve a parte real como constante — compoe com o resto
            // da linguagem (cabs(...)^2, cabs(...)+1). Backlog item 6,
            // parte 1: aritmetica complexa basica em forma de par
            // (re,im); a linguagem continua escalar, sem valores
            // complexos na arvore — como det/inv (item 5), cada funcao
            // devolve um escalar. Calculo em long double.
            if (a.size() != 2) fail(name + "(re,im)");
            for (int i = 0; i < 2; ++i)
                if (e.t[a[i]].hasX || e.t[a[i]].hasY) fail(name + ": argumentos devem ser constantes");
            const long double re = e.eval(a[0]), im = e.eval(a[1]);
            if (!std::isfinite(static_cast<double>(re)) || !std::isfinite(static_cast<double>(im)))
                fail(name + ": argumentos devem ser finitos");
            if (name == "cabs") return e.cst(static_cast<double>(std::hypot(re, im)));
            if (re == 0 && im == 0) fail("carg: argumento de 0 indefinido");
            return e.cst(static_cast<double>(std::atan2(im, re)));
        }
        if (name == "appellf1") {
            // Appell F1(a;b1,b2;c;u,v), c = a+1 slice, a > 0, real
            // parameters; u/v may depend on x (Op::AppellF1 node,
            // round 494), constant u/v fold through the kernel.
            // Real domain u, v < 1 (appellf1_ld in common.hpp).
            if (a.size() != 6) fail(name + "(a,b1,b2,c,u,v)");
            std::vector<long double> v(4, 0.0L);
            for (int i = 0; i < 4; ++i) {
                if (e.t[a[i]].hasX || e.hasVarY(a[i]) || e.hasVarZ(a[i]))
                    fail(name + ": parametros devem ser livres de x, y e z (parametro exige --set)");
                if (e.hasUnboundParam(a[i]))
                    fail(name + " com parametro nao ligado nao suportado; ligue com --set");
                v[static_cast<std::size_t>(i)] = e.evalL(a[i]);
                if (!std::isfinite(v[static_cast<std::size_t>(i)]))
                    fail(name + ": argumentos devem ser finitos");
            }
            if (v[0] <= 0.0L || v[0] > 100.0L ||
                std::fabs(v[1]) > 100.0L || std::fabs(v[2]) > 100.0L)
                fail(name + ": a em (0,100], |b1| e |b2| <= 100 (escopo enxuto)");
            if (std::fabs(v[3] - (v[0] + 1.0L)) >
                1e-12L * (1.0L + std::fabs(v[3])))
                fail(name + ": so a fatia c = a+1 nesta parte");
            for (int i = 4; i < 6; ++i)
                if (e.hasVarY(a[i]) || e.hasVarZ(a[i]) || e.hasUnboundParam(a[i]))
                    fail(name + ": u e v devem ser livres de y, z e parametro nao ligado");
            if (!e.t[a[4]].hasX && !e.t[a[5]].hasX) {
                const long double uu = e.evalL(a[4]), vv = e.evalL(a[5]);
                if (!std::isfinite(uu) || !std::isfinite(vv) ||
                    uu >= 1.0L || vv >= 1.0L)
                    fail(name + ": dominio real u, v < 1 nesta parte");
            }
            return e.appellNode({v[0], v[1], v[2], v[3]}, a[4], a[5]);
        }
        if (name == "cgammainc") {
            // Lower incomplete gamma gamma(a,z), a and z real, value
            // complex on the principal branch (z < 0 from above);
            // k = 1 real part (default), k = 2 imaginary part.
            // a must be x-free (symbolic parameters allowed), z may
            // depend on x (Op::CGammaInc node, round 506); constant
            // arguments fold. For real a > 0, z >= 0 the value is
            // the gammainc(a,z) of the numeric special functions.
            if (a.size() != 2 && a.size() != 3) fail(name + "(a,z[,k])");
            if (e.t[a[0]].hasX || e.hasVarY(a[0]) || e.hasVarZ(a[0]))
                fail(name + ": a deve ser livre de x, y e z");
            if (e.hasVarY(a[1]) || e.hasVarZ(a[1]))
                fail(name + ": z deve ser livre de y e z");
            int k = 1;
            if (a.size() == 3) {
                if (e.t[a[2]].hasX || e.hasVarY(a[2])) fail(name + ": k deve ser constante");
                const double kv = e.eval(a[2]);
                if (!std::isfinite(kv) || kv != std::floor(kv) || kv < 1 || kv > 2)
                    fail(name + ": k deve ser 1 (parte real) ou 2 (parte imaginaria)");
                k = static_cast<int>(kv);
            }
            return e.cgammaincNode(a[0], a[1], k);
        }
        if (name == "cdilog") {
            // Complex dilogarithm Li2(z), z = zr + i*zi, k = 1 real
            // part (default), k = 2 imaginary part; principal branch,
            // cut [1,+inf) (real z > 1 from below). z may depend on
            // x (Op::CDilog node, round 491); constant z folds.
            if (a.size() != 2 && a.size() != 3) fail(name + "(zr,zi[,k])");
            for (int i = 0; i < 2; ++i)
                if (e.hasVarY(a[i]) || e.hasVarZ(a[i]) || e.hasUnboundParam(a[i]))
                    fail(name + ": z deve ser livre de y, z e parametro nao ligado");
            int k = 1;
            if (a.size() == 3) {
                if (e.t[a[2]].hasX || e.hasVarY(a[2])) fail(name + ": k deve ser constante");
                const double kv = e.eval(a[2]);
                if (!std::isfinite(kv) || kv != std::floor(kv) || kv < 1 || kv > 2)
                    fail(name + ": k deve ser 1 (parte real) ou 2 (parte imaginaria)");
                k = static_cast<int>(kv);
            }
            return e.cdilogNode(a[0], a[1], k);
        }
        if (name == "hyp2f1" || name == "chyp2f1" || name == "schyp2f1") {
            // Gauss hypergeometric 2F1(a,b;c;z), principal branch
            // (cut [1,+inf); real z > 1 = limit from below, as in
            // mpmath/Mathematica), numeric
            // constant arguments, long double kernel hyp2f1_cld in
            // common.hpp (analytic continuation by Taylor stepping
            // of the hypergeometric ODE -- covers |z| = 1 and
            // c-a-b a negative integer, the e^x*R(trig) wall case).
            //   hyp2f1(a,b,c,z): real parameters/argument; a complex
            //     value (z > 1) is a clear error pointing at chyp2f1
            //   chyp2f1(ar,ai,br,bi,cr,ci,zr,zi[,k]): complex pairs,
            //     k = 1 real part (default), k = 2 imaginary part,
            //     same convention as cadd/cmul
            // Heavy pass item 2, wall part 1: evaluation core;
            // part 2 (round 486) adds the x-dependent-z node.
            const bool cx = name != "hyp2f1";
            const bool scx = name == "schyp2f1";
            const std::size_t narg = cx ? 8 : 4;
            if (a.size() != narg && !(cx && a.size() == narg + 1))
                fail(name + (cx ? "(ar,ai,br,bi,cr,ci,zr,zi[,k])"
                                : "(a,b,c,z)"));
            // Round 486 (wall part 2): chyp2f1 also accepts an
            // x-dependent z = zr(x) + i*zi(x) and builds an
            // Op::Hyp2F1 node (parameters stay constant); constant z
            // keeps the numeric path below. hyp2f1 with x-dependent z
            // is refused (the value can be complex for z > 1; use
            // chyp2f1 with zi = 0 and k = 1/2).
            // Round 499 (post-705 part 2): hyp2f1 also accepts
            // symbolic (x-free) real parameters and/or an
            // x-dependent z, building an Op::SHyp2F1 node that
            // prints back as hyp2f1(a,b,c,z); bound values evaluate
            // through the kernel, a complex value (z > 1) is NaN
            // (the real node; chyp2f1 is the complex route). Fully
            // constant arguments keep the numeric path below.
            if (!cx && (e.t[a[3]].hasX || e.hasUnboundParam(a[0]) ||
                        e.hasUnboundParam(a[1]) || e.hasUnboundParam(a[2]) ||
                        e.hasUnboundParam(a[3]))) {
                for (int i = 0; i < 3; ++i)
                    if (e.t[a[i]].hasX || e.hasVarY(a[i]) || e.hasVarZ(a[i]))
                        fail(name + ": parametros devem ser livres de x, y e z");
                if (e.hasVarY(a[3]) || e.hasVarZ(a[3]))
                    fail(name + ": z deve ser livre de y e z");
                return e.shypNode(a[0], a[1], a[2], a[3]);
            }
            // Round 508 (post-705 part 2): schyp2f1 is the complex
            // analogue with symbolic (x-free) parameter pairs and/or
            // an x-dependent z, building an Op::SCHyp2F1 node that
            // prints back as schyp2f1(ar,ai,br,bi,cr,ci,zr,zi,k);
            // bound values evaluate through the kernel. Fully
            // constant arguments keep the numeric path below.
            if (scx && (e.t[a[6]].hasX || e.t[a[7]].hasX ||
                        e.hasUnboundParam(a[0]) || e.hasUnboundParam(a[1]) ||
                        e.hasUnboundParam(a[2]) || e.hasUnboundParam(a[3]) ||
                        e.hasUnboundParam(a[4]) || e.hasUnboundParam(a[5]) ||
                        e.hasUnboundParam(a[6]) || e.hasUnboundParam(a[7]))) {
                for (int i = 0; i < 6; ++i)
                    if (e.t[a[i]].hasX || e.hasVarY(a[i]) || e.hasVarZ(a[i]))
                        fail(name + ": parametros devem ser livres de x, y e z");
                if (e.hasVarY(a[6]) || e.hasVarZ(a[6]) ||
                    e.hasVarY(a[7]) || e.hasVarZ(a[7]))
                    fail(name + ": z deve ser livre de y e z");
                int k = 1;
                if (a.size() == narg + 1) {
                    if (e.t[a[narg]].hasX || e.hasVarY(a[narg]) ||
                        e.hasUnboundParam(a[narg]))
                        fail(name + ": k deve ser constante");
                    const double kv = e.eval(a[narg]);
                    if (!std::isfinite(kv) || kv != std::floor(kv) ||
                        kv < 1 || kv > 2)
                        fail(name + ": k deve ser 1 (parte real) ou 2 (parte imaginaria)");
                    k = static_cast<int>(kv);
                }
                return e.schypNode({a[0], a[1], a[2], a[3], a[4], a[5]},
                                   a[6], a[7], k);
            }
            const bool zFree = cx && (e.t[a[6]].hasX || e.t[a[7]].hasX);
            std::vector<long double> v(narg, 0.0L);
            for (std::size_t i = 0; i < narg; ++i) {
                if (zFree && i >= 6) {
                    if (e.hasVarY(a[i]) || e.hasVarZ(a[i]) ||
                        e.hasUnboundParam(a[i]))
                        fail(name + ": z deve ser livre de y, z e parametro nao ligado");
                    continue;
                }
                if (e.t[a[i]].hasX || e.hasVarY(a[i]) || e.hasVarZ(a[i]))
                    fail(name + (cx ? ": parametros devem ser livres de x, y e z (parametro exige --set)"
                                    : ": argumentos devem ser livres de x, y e z; para z(x) use chyp2f1(ar,ai,br,bi,cr,ci,zr,zi[,k])"));
                if (e.hasUnboundParam(a[i]))
                    fail(name + " com parametro nao ligado nao suportado; ligue com --set");
                v[i] = e.evalL(a[i]);
                if (!std::isfinite(v[i]))
                    fail(name + ": argumentos devem ser finitos");
            }
            int k = 1;
            if (cx && a.size() == narg + 1) {
                if (e.t[a[narg]].hasX || e.hasVarY(a[narg]))
                    fail(name + ": k deve ser constante");
                const double kv = e.eval(a[narg]);
                if (!std::isfinite(kv) || kv != std::floor(kv) || kv < 1 || kv > 2)
                    fail(name + ": k deve ser 1 (parte real) ou 2 (parte imaginaria)");
                k = static_cast<int>(kv);
            }
            using CL = std::complex<long double>;
            const CL pa = cx ? CL(v[0], v[1]) : CL(v[0], 0.0L);
            const CL pb = cx ? CL(v[2], v[3]) : CL(v[1], 0.0L);
            const CL pc = cx ? CL(v[4], v[5]) : CL(v[2], 0.0L);
            const CL pz = cx ? CL(v[6], v[7]) : CL(v[3], 0.0L);
            if (std::abs(pa) > 100 || std::abs(pb) > 100 || std::abs(pc) > 100)
                fail(name + ": |a|, |b| e |c| devem ser <= 100 (escopo enxuto)");
            auto nonposInt = [](CL w) {
                return w.imag() == 0 && w.real() <= 0 &&
                       w.real() == std::floor(w.real());
            };
            const bool term = nonposInt(pa) || nonposInt(pb);
            const long double deg = term
                ? (nonposInt(pa) && nonposInt(pb)
                       ? std::min(-pa.real(), -pb.real())
                       : (nonposInt(pa) ? -pa.real() : -pb.real()))
                : 0;
            if (nonposInt(pc) && !(term && deg < 1 - pc.real()))
                fail(name + ": polo com c inteiro <= 0 (salvo serie terminante de grau < 1-c)");
            if (zFree) return e.hypNode({v[0], v[1], v[2], v[3], v[4], v[5]},
                                        a[6], a[7], k);
            if (pz == CL(1.0L, 0.0L) && !term)
                fail(name + ": z = 1 nao suportado nesta parte (soma de Gauss / divergencia); use z != 1");
            const CL r = hyp2f1_cld(pa, pb, pc, pz);
            if (!std::isfinite(r.real()) || !std::isfinite(r.imag()))
                fail(name + ": resultado nao finito para esses argumentos");
            if (!cx && std::fabs(r.imag()) >
                           1e-12L * std::max(1.0L, std::abs(r)))
                fail("hyp2f1: valor complexo (z > 1, corte [1,inf)); use chyp2f1(ar,ai,br,bi,cr,ci,zr,zi[,k])");
            return e.cst(k == 1 ? r.real() : r.imag());
        }
        if (name == "cadd" || name == "csub" || name == "cmul" || name == "cdiv" || name == "cinv" ||
            name == "cconj") {
            // Aritmetica complexa em pares (re,im), com k = 1 -> parte
            // real, k = 2 -> parte imaginaria (padrao 1), no mesmo
            // molde do k de lsolve2/solve2:
            //   cadd(a,b,c,d[,k]): (a+bi)+(c+di)
            //   csub(a,b,c,d[,k]): (a+bi)-(c+di)
            //   cmul(a,b,c,d[,k]): (a+bi)*(c+di) = (ac-bd, ad+bc)
            //   cdiv(a,b,c,d[,k]): (a+bi)/(c+di), divisor zero -> erro
            //   cinv(a,b[,k]): 1/(a+bi), zero -> erro
            //   cconj(a,b[,k]): (a,-b)
            // Argumentos constantes (expressoes constantes valem:
            // cmul(1,2, 3,4, 1+1)); resolve no parse e devolve o
            // escalar como constante — compoe com o resto da linguagem
            // (cmul(...)+cdiv(...), cmul(...)^2). Calculo em long
            // double. Backlog item 6, parte 1.
            const bool one = (name == "cinv" || name == "cconj");
            const std::size_t narg = one ? 2 : 4;
            if (a.size() != narg && a.size() != narg + 1)
                fail(name + (one ? "(a,b[,k])" : "(a,b,c,d[,k])"));
            for (std::size_t i = 0; i < narg; ++i)
                if (e.t[a[i]].hasX || e.t[a[i]].hasY) fail(name + ": argumentos devem ser constantes");
            std::vector<long double> v(narg);
            for (std::size_t i = 0; i < narg; ++i) {
                v[i] = e.eval(a[i]);
                if (!std::isfinite(static_cast<double>(v[i]))) fail(name + ": argumentos devem ser finitos");
            }
            int k = 1;
            if (a.size() == narg + 1) {
                if (e.t[a[narg]].hasX || e.t[a[narg]].hasY) fail(name + ": k deve ser constante");
                const double kv = e.eval(a[narg]);
                if (!std::isfinite(kv) || kv != std::floor(kv) || kv < 1 || kv > 2)
                    fail(name + ": k deve ser 1 (parte real) ou 2 (parte imaginaria)");
                k = static_cast<int>(kv);
            }
            long double re = 0, im = 0;
            if (name == "cadd") { re = v[0] + v[2]; im = v[1] + v[3]; }
            else if (name == "csub") { re = v[0] - v[2]; im = v[1] - v[3]; }
            else if (name == "cmul") { re = v[0] * v[2] - v[1] * v[3]; im = v[0] * v[3] + v[1] * v[2]; }
            else if (name == "cdiv") {
                const long double den = v[2] * v[2] + v[3] * v[3];
                if (den == 0) fail("cdiv: divisor zero");
                re = (v[0] * v[2] + v[1] * v[3]) / den;
                im = (v[1] * v[2] - v[0] * v[3]) / den;
            } else if (name == "cinv") {
                const long double den = v[0] * v[0] + v[1] * v[1];
                if (den == 0) fail("cinv: inverso de 0 indefinido");
                re = v[0] / den;
                im = -v[1] / den;
            } else {  // cconj
                re = v[0];
                im = -v[1];
            }
            return e.cst(static_cast<double>(k == 1 ? re : im));
        }
        if (name == "cexp" || name == "clog" || name == "csqrt" || name == "csin" ||
            name == "ccos" || name == "ctan" || name == "cpow" || name == "csinh" ||
            name == "ccosh" || name == "ctanh") {
            // Funcoes elementares complexas em pares (re,im), com k = 1
            // -> parte real, k = 2 -> parte imaginaria (padrao 1), no
            // mesmo molde do k de cadd/cmul/lsolve2:
            //   cexp(a,b[,k]): e^(a+bi) = e^a*(cos b + i*sin b)
            //   clog(a,b[,k]): ln(a+bi) = ln|z| + i*arg(z); z = 0 -> erro
            //   csqrt(a,b[,k]): raiz principal, formula estavel
            //     re = sqrt((r+a)/2), im = sgn(b)*sqrt((r-a)/2), r = |z|
            //     (b = 0, a < 0 -> +i*sqrt|a|, ramo principal)
            //   csin(a,b[,k]): sin a*cosh b + i*cos a*sinh b
            //   ccos(a,b[,k]): cos a*cosh b - i*sin a*sinh b
            //   ctan(a,b[,k]): sin(2a)/(cos(2a)+cosh(2b))
            //     + i*sinh(2b)/(cos(2a)+cosh(2b)); denominador 0 -> polo
            //   csinh(a,b[,k]): sinh a*cos b + i*cosh a*sin b
            //   ccosh(a,b[,k]): cosh a*cos b + i*sinh a*sin b
            //   ctanh(a,b[,k]): sinh(2a)/(cosh(2a)+cos(2b))
            //     + i*sin(2b)/(cosh(2a)+cos(2b)); denominador 0 -> polo
            //     (a = 0, b = pi/2 + k*pi)
            //   cpow(a,b,c,d[,k]): (a+bi)^(c+di) = exp((c+di)*log(a+bi));
            //     base 0 so vale com expoente real positivo (-> 0)
            // Argumentos constantes (expressoes constantes valem);
            // resolve no parse e devolve o escalar como constante —
            // compoe com o resto da linguagem (cexp(...)+1,
            // csqrt(...)^2). Calculo em long double (std::exp/log/sqrt/
            // sin/cos/sinh/cosh sao as sobrecargas long double; as
            // versoes *l nao existem nesse libstdc++, cf. rodada 65).
            // Resultado nao finito (overflow, ex.: cexp(20000,0)) da
            // erro claro em vez de inf silencioso. Backlog item 6,
            // parte 2: funcoes elementares complexas; parte 3: as
            // hiperbolicas complexas csinh/ccosh/ctanh.
            const bool two = (name == "cpow");
            const std::size_t narg = two ? 4 : 2;
            if (a.size() != narg && a.size() != narg + 1)
                fail(name + (two ? "(a,b,c,d[,k])" : "(a,b[,k])"));
            for (std::size_t i = 0; i < narg; ++i)
                if (e.t[a[i]].hasX || e.t[a[i]].hasY) fail(name + ": argumentos devem ser constantes");
            std::vector<long double> v(narg);
            for (std::size_t i = 0; i < narg; ++i) {
                v[i] = e.eval(a[i]);
                if (!std::isfinite(static_cast<double>(v[i]))) fail(name + ": argumentos devem ser finitos");
            }
            int k = 1;
            if (a.size() == narg + 1) {
                if (e.t[a[narg]].hasX || e.t[a[narg]].hasY) fail(name + ": k deve ser constante");
                const double kv = e.eval(a[narg]);
                if (!std::isfinite(kv) || kv != std::floor(kv) || kv < 1 || kv > 2)
                    fail(name + ": k deve ser 1 (parte real) ou 2 (parte imaginaria)");
                k = static_cast<int>(kv);
            }
            long double re = 0, im = 0;
            if (name == "cexp") {
                const long double ea = std::exp(v[0]);
                re = ea * std::cos(v[1]);
                im = ea * std::sin(v[1]);
            } else if (name == "clog") {
                if (v[0] == 0 && v[1] == 0) fail("clog: log de 0 indefinido");
                re = std::log(std::hypot(v[0], v[1]));
                im = std::atan2(v[1], v[0]);
            } else if (name == "csqrt") {
                const long double r = std::hypot(v[0], v[1]);
                re = std::sqrt((r + v[0]) / 2);
                im = (v[1] < 0 ? -1 : 1) * std::sqrt((r - v[0]) / 2);
            } else if (name == "csin") {
                re = std::sin(v[0]) * std::cosh(v[1]);
                im = std::cos(v[0]) * std::sinh(v[1]);
            } else if (name == "ccos") {
                re = std::cos(v[0]) * std::cosh(v[1]);
                im = -std::sin(v[0]) * std::sinh(v[1]);
            } else if (name == "ctan") {
                const long double den = std::cos(2 * v[0]) + std::cosh(2 * v[1]);
                if (den == 0) fail("ctan: polo (tangente indefinida)");
                re = std::sin(2 * v[0]) / den;
                im = std::sinh(2 * v[1]) / den;
            } else if (name == "csinh") {
                re = std::sinh(v[0]) * std::cos(v[1]);
                im = std::cosh(v[0]) * std::sin(v[1]);
            } else if (name == "ccosh") {
                re = std::cosh(v[0]) * std::cos(v[1]);
                im = std::sinh(v[0]) * std::sin(v[1]);
            } else if (name == "ctanh") {
                const long double den = std::cosh(2 * v[0]) + std::cos(2 * v[1]);
                if (den == 0) fail("ctanh: polo (tangente hiperbolica indefinida)");
                re = std::sinh(2 * v[0]) / den;
                im = std::sin(2 * v[1]) / den;
            } else {  // cpow
                if (v[0] == 0 && v[1] == 0) {
                    if (v[2] > 0 && v[3] == 0) { re = 0; im = 0; }
                    else fail("cpow: base 0 indefinida para esse expoente");
                } else {
                    const long double l = std::log(std::hypot(v[0], v[1]));
                    const long double t = std::atan2(v[1], v[0]);
                    const long double u = v[2] * l - v[3] * t;
                    const long double w = v[3] * l + v[2] * t;
                    const long double eu = std::exp(u);
                    re = eu * std::cos(w);
                    im = eu * std::sin(w);
                }
            }
            const double out = static_cast<double>(k == 1 ? re : im);
            if (!std::isfinite(re) || !std::isfinite(im) || !std::isfinite(out))
                fail(name + ": resultado fora do alcance (overflow)");
            return e.cst(out);
        }
        if (name == "csolve") {
            // csolve(a,b,c[,k]): raizes (reais ou complexas) de
            // a*x^2 + b*x + c = 0, coeficientes reais constantes; k = 1
            // -> Re(raiz 1), k = 2 -> Im(raiz 1), k = 3 -> Re(raiz 2),
            // k = 4 -> Im(raiz 2) (padrao 1). Raiz 1 e a de menor parte
            // real (D >= 0: a menor raiz real, como solve/solvePoly);
            // D < 0: raizes conjugadas, raiz 1 com Im > 0. D >= 0 usa a
            // formula estavel (q = -(b+sgn(b)*sqrt(D))/2, raizes q/a e
            // c/q), a mesma de solvePoly — evita o cancelamento de
            // (-b+sqrt(D))/2a. D < 0: re = -b/(2a), im = +-sqrt|D|/(2|a|)
            // (D < 0 aqui e exato nos coeficientes dados; sem a
            // tolerancia de raiz dupla de solvePoly, que existe para
            // polinomios extraidos de expressao). a = 0 da erro claro
            // (nao e quadratica). Argumentos constantes (expressoes
            // constantes valem); resolve no parse e devolve o escalar
            // como constante — compoe com o resto da linguagem
            // (csolve(...)+1, csolve(...)^2, cabs(csolve(...),...)).
            // Calculo em long double. Backlog item 6, parte 3: raizes
            // complexas de polinomios (solve com D < 0).
            if (a.size() != 3 && a.size() != 4) fail("csolve(a,b,c[,k])");
            for (int i = 0; i < 3; ++i)
                if (e.t[a[i]].hasX || e.t[a[i]].hasY) fail("csolve: coeficientes devem ser constantes");
            std::vector<long double> v(3);
            for (int i = 0; i < 3; ++i) {
                v[i] = e.eval(a[i]);
                if (!std::isfinite(static_cast<double>(v[i]))) fail("csolve: coeficientes devem ser finitos");
            }
            int k = 1;
            if (a.size() == 4) {
                if (e.t[a[3]].hasX || e.t[a[3]].hasY) fail("csolve: k deve ser constante");
                const double kv = e.eval(a[3]);
                if (!std::isfinite(kv) || kv != std::floor(kv) || kv < 1 || kv > 4)
                    fail("csolve: k deve ser 1 (Re raiz 1), 2 (Im raiz 1), 3 (Re raiz 2) ou 4 (Im raiz 2)");
                k = static_cast<int>(kv);
            }
            if (v[0] == 0) fail("csolve: a deve ser diferente de 0 (equacao quadratica)");
            const long double ca = v[0], cb = v[1], cc = v[2];
            const long double D = cb * cb - 4.0L * ca * cc;
            long double r1re = 0, r1im = 0, r2re = 0, r2im = 0;
            if (D >= 0) {
                const long double s = std::sqrt(D);
                const long double q = -0.5L * (cb + std::copysign(s, cb));
                long double r1 = q / ca;
                long double r2 = (q == 0.0L) ? -cb / ca - r1 : cc / q;  // q==0 so se b==0 e c==0
                if (r1 > r2) std::swap(r1, r2);
                r1re = r1;
                r2re = r2;
            } else {
                const long double re = -cb / (2.0L * ca);
                const long double im = std::sqrt(-D) / (2.0L * std::abs(ca));
                r1re = re; r1im = im;
                r2re = re; r2im = -im;
            }
            const long double out = (k == 1) ? r1re : (k == 2) ? r1im : (k == 3) ? r2re : r2im;
            double o = static_cast<double>(out);
            if (!std::isfinite(o)) fail("csolve: resultado fora do alcance (overflow)");
            if (o == 0.0) o = 0.0;  // evita -0
            return e.cst(o);
        }
        if (name == "mat") fail("mat(r,c,...) so existe dentro de det(...), inv(...), trace(...), transpose(...), mmul(...), eig(...) ou eigvec(...)");
        fail("funcao desconhecida: " + name);
    }
};


}  // namespace
