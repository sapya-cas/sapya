// sym_core.hpp -- inline definitions of struct Engine members declared
// in symbolic.hpp (split phase 2, round 510).
// Affine/polynomial helpers, exact solve up to degree 2, parametric solve/lsolve.
// Included by symbolic.hpp after the class definition; not a standalone header.
// ---------- integração simbólica ----------
// a x + b ? Template em T (item 9, parte 8): no modo preciso extrai
// a, b em long double direto do Node::v (long double desde a parte 1);
// no padrão, a instanciação double reproduz exatamente o antigo.
template <typename T> inline bool Engine::linT(Id i, T& a, T& b) const {
    const Node nd = t[i];
    T a1, b1, a2, b2;
    switch (nd.op) {
        case Op::Const: a = T(0); b = static_cast<T>(nd.v); return true;
        case Op::Var: a = T(1); b = T(0); return true;
        case Op::Neg:
            if (!linT<T>(nd.a, a1, b1)) return false;
            a = -a1; b = -b1; return true;
        case Op::Add:
            if (!linT<T>(nd.a, a1, b1) || !linT<T>(nd.b, a2, b2)) return false;
            a = a1 + a2; b = b1 + b2; return true;
        case Op::Sub:
            if (!linT<T>(nd.a, a1, b1) || !linT<T>(nd.b, a2, b2)) return false;
            a = a1 - a2; b = b1 - b2; return true;
        case Op::Mul:
            if (!linT<T>(nd.a, a1, b1) || !linT<T>(nd.b, a2, b2)) return false;
            if (a1 == 0) { a = b1 * a2; b = b1 * b2; return true; }
            if (a2 == 0) { a = a1 * b2; b = b1 * b2; return true; }
            return false;
        case Op::Div:
            if (!linT<T>(nd.a, a1, b1) || !linT<T>(nd.b, a2, b2) || a2 != 0 || b2 == 0) return false;
            a = a1 / b2; b = b1 / b2; return true;
        default: return false;
    }
}
inline bool Engine::lin(Id i, double& a, double& b) const { return linT<double>(i, a, b); }
inline bool Engine::linL(Id i, long double& a, long double& b) const { return linT<long double>(i, a, b); }
// a*var + b ? (rodada 342: mesma recursao do linT, mas a "variavel"
// e um no arbitrario — o U = ln(w) da substituicao logaritmica).
template <typename T> inline bool Engine::affineInT(Id i, Id var, T& a, T& b) const {
    if (i == var) { a = T(1); b = T(0); return true; }
    const Node nd = t[i];
    T a1, b1, a2, b2;
    switch (nd.op) {
        case Op::Const: a = T(0); b = static_cast<T>(nd.v); return true;
        case Op::Neg:
            if (!affineInT<T>(nd.a, var, a1, b1)) return false;
            a = -a1; b = -b1; return true;
        case Op::Add:
            if (!affineInT<T>(nd.a, var, a1, b1) || !affineInT<T>(nd.b, var, a2, b2)) return false;
            a = a1 + a2; b = b1 + b2; return true;
        case Op::Sub:
            if (!affineInT<T>(nd.a, var, a1, b1) || !affineInT<T>(nd.b, var, a2, b2)) return false;
            a = a1 - a2; b = b1 - b2; return true;
        case Op::Mul:
            if (!affineInT<T>(nd.a, var, a1, b1) || !affineInT<T>(nd.b, var, a2, b2)) return false;
            if (a1 == 0) { a = b1 * a2; b = b1 * b2; return true; }
            if (a2 == 0) { a = a1 * b2; b = b1 * b2; return true; }
            return false;
        case Op::Div:
            if (!affineInT<T>(nd.a, var, a1, b1) || !affineInT<T>(nd.b, var, a2, b2) || a2 != 0 || b2 == 0) return false;
            a = a1 / b2; b = b1 / b2; return true;
        default: return false;
    }
}
// c * x^k, k >= 1 ? (item 9, parte 3: template em T para a camada
// racional em long double no modo preciso; o wrapper double reproduz
// exatamente o comportamento antigo, bit a bit.)
template <typename T> inline bool Engine::monoT(Id i, T& c, int& k) const {
    const Node nd = t[i];
    T c1, c2;
    int k1, k2;
    switch (nd.op) {
        case Op::Var: c = T(1); k = 1; return true;
        case Op::PowI:
            if (t[nd.a].op == Op::Var && nd.n >= 2) { c = T(1); k = nd.n; return true; }
            return false;
        case Op::Neg:
            if (monoT<T>(nd.a, c, k)) { c = -c; return true; }
            return false;
        case Op::Mul:
            if (!t[nd.a].hasX && monoT<T>(nd.b, c2, k2)) { c = t[nd.a].v * c2; k = k2; return true; }
            if (!t[nd.b].hasX && monoT<T>(nd.a, c1, k1)) { c = t[nd.b].v * c1; k = k1; return true; }
            if (monoT<T>(nd.a, c1, k1) && monoT<T>(nd.b, c2, k2)) { c = c1 * c2; k = k1 + k2; return true; }
            return false;
        case Op::Div:
            if (!t[nd.b].hasX && monoT<T>(nd.a, c, k)) { c /= t[nd.b].v; return true; }
            return false;
        default: return false;
    }
}
inline bool Engine::mono(Id i, double& c, int& k) const { return monoT<double>(i, c, k); }
inline bool Engine::monoL(Id i, long double& c, int& k) const { return monoT<long double>(i, c, k); }
// coeficientes de polinômio em x (menor grau primeiro). Template em T
// (item 9, parte 3): no modo preciso extrai em long double direto do
// Node::v (long double desde a parte 1); no padrão, a instanciação
// double reproduz exatamente o comportamento antigo.
template <typename T> inline bool Engine::polyCoefT(Id i, std::vector<T>& c, int depth) const {
    if (depth > 40) return false;
    const Node nd = t[i];
    std::vector<T> p, q;
    switch (nd.op) {
        case Op::Const: c = {static_cast<T>(nd.v)}; return true;
        case Op::Var: c = {T(0), T(1)}; return true;
        case Op::Neg:
            if (!polyCoefT<T>(nd.a, c, depth + 1)) return false;
            for (T& v : c) v = -v;
            return true;
        case Op::Add: case Op::Sub:
            if (!polyCoefT<T>(nd.a, p, depth + 1) || !polyCoefT<T>(nd.b, q, depth + 1)) return false;
            c.assign(std::max(p.size(), q.size()), T(0));
            for (std::size_t k = 0; k < p.size(); ++k) c[k] += p[k];
            for (std::size_t k = 0; k < q.size(); ++k) c[k] += nd.op == Op::Add ? q[k] : -q[k];
            return true;
        case Op::Mul:
            if (!polyCoefT<T>(nd.a, p, depth + 1) || !polyCoefT<T>(nd.b, q, depth + 1)) return false;
            if (p.size() + q.size() > 66) return false;
            c.assign(p.size() + q.size() - 1, T(0));
            for (std::size_t j = 0; j < p.size(); ++j)
                for (std::size_t k = 0; k < q.size(); ++k) c[j + k] += p[j] * q[k];
            return true;
        case Op::PowI: {
            if (nd.n < 0 || nd.n > 32 || !polyCoefT<T>(nd.a, p, depth + 1)) return false;
            c = {T(1)};
            for (int k = 0; k < nd.n; ++k) {
                std::vector<T> r(c.size() + p.size() - 1, T(0));
                for (std::size_t a2 = 0; a2 < c.size(); ++a2)
                    for (std::size_t b2 = 0; b2 < p.size(); ++b2) r[a2 + b2] += c[a2] * p[b2];
                c = std::move(r);
            }
            return c.size() <= 66;
        }
        case Op::Div:
            if (!t[nd.b].hasX && polyCoefT<T>(nd.a, c, depth + 1)) {
                for (T& v : c) v /= t[nd.b].v;
                return true;
            }
            return false;
        default: return false;
    }
}
inline bool Engine::polyCoef(Id i, std::vector<double>& c, int depth) const { return polyCoefT<double>(i, c, depth); }
inline bool Engine::polyCoefL(Id i, std::vector<long double>& c, int depth) const { return polyCoefT<long double>(i, c, depth); }
template <typename T> inline Id Engine::fromCoefT(const std::vector<T>& c, int shift) {
    Id r = NIL;
    for (std::size_t k = 0; k < c.size(); ++k) {
        if (c[k] == 0) continue;
        const int pk = static_cast<int>(k) + shift;
        const T cf = shift ? c[k] / T(pk) : c[k];
        Id term = pk == 0 ? cst(cf) : mul(cst(cf), ipw(X, pk));
        r = r == NIL ? term : add(r, term);
    }
    return r == NIL ? cst(0) : r;
}
inline Id Engine::fromCoef(const std::vector<double>& c, int shift) { return fromCoefT<double>(c, shift); }
inline Id Engine::fromCoefL(const std::vector<long double>& c, int shift) { return fromCoefT<long double>(c, shift); }
// ---------- solve exato para polinomio de grau <= 2 (backlog item 3, parte 2) ----------
// Se f(x) e polinomio de grau 1 ou 2 (polyCoef), resolve pela formula
// fechada e devolve a k-esima raiz em [a,b] (k = 1: a menor; parte 3:
// k > 1 devolve a k-esima, para `solve(f,a,b,k)`). Linear: -c0/c1.
// Quadratica: formula estavel (q = -(c1+sgn(c1)*sqrt(D))/2, raizes
// q/c2 e c0/q), que evita o cancelamento de (-c1+sqrt(D))/2c2.
// Devolve false quando f nao e polinomio de grau <= 2 ou tem menos de
// k raizes no intervalo — o chamador cai no solveRoot numerico (mesmo
// erro de antes). Cobre o caso que a parte 1 nao detectava: raiz de
// multiplicidade par (D == 0, sem troca de sinal), como x^2 em 0 ou
// (x-1)^2 em 1. So D == 0 exato vira raiz dupla: D < 0 (mesmo por 1
// ulp de arredondamento dos coeficientes) significa sem raiz real e
// cai no caminho numerico, que erra como antes.
inline bool Engine::solvePoly(Id f, double a, double b, double& r, int k) const {
    std::vector<double> c;
    if (!polyCoef(f, c)) return false;
    while (c.size() > 1 && c.back() == 0.0) c.pop_back();
    const int deg = static_cast<int>(c.size()) - 1;
    if (deg < 1 || deg > 2) return false;
    auto in = [&](double v) { return std::isfinite(v) && v >= a && v <= b; };
    if (deg == 1) {
        if (k != 1) return false;
        r = -c[0] / c[1];
        if (r == 0.0) r = 0.0;  // evita -0
        return in(r);
    }
    const double c0 = c[0], c1 = c[1], c2 = c[2];
    const double D = c1 * c1 - 4.0 * c2 * c0;
    if (D < 0.0 || !std::isfinite(D)) return false;
    std::vector<double> roots;
    if (D == 0.0 || D <= 1e-14 * (c1 * c1 + 4.0 * std::abs(c2 * c0))) {
        // Raiz dupla (exata ou desprezivel frente a escala — ver
        // comentario da parte 2): uma so raiz distinta.
        double rd = -c1 / (2.0 * c2);
        if (rd == 0.0) rd = 0.0;
        if (in(rd)) roots.push_back(rd);
    } else {
        const double s = std::sqrt(D);
        const double q = -0.5 * (c1 + std::copysign(s, c1));
        double r1 = q / c2;
        double r2 = q == 0.0 ? -c1 / c2 - r1 : c0 / q;  // q==0 so se c0==0
        if (r1 == 0.0) r1 = 0.0;
        if (r2 == 0.0) r2 = 0.0;
        if (r1 > r2) std::swap(r1, r2);
        if (in(r1)) roots.push_back(r1);
        if (in(r2)) roots.push_back(r2);
    }
    if (static_cast<int>(roots.size()) < k) return false;
    r = roots[static_cast<std::size_t>(k) - 1];
    return true;
}
// f e polinomio de grau 1 ou 2? (para o caminho exato de solve)
inline bool Engine::isPolyLE2(Id f) const {
    std::vector<double> c;
    if (!polyCoef(f, c)) return false;
    while (c.size() > 1 && c.back() == 0.0) c.pop_back();
    const int deg = static_cast<int>(c.size()) - 1;
    return deg >= 1 && deg <= 2;
}
// Numero de raizes distintas de um polinomio de grau <= 2 em [a,b]
// (0..2; -1 quando f nao e polinomio de grau <= 2). Reusa solvePoly,
// entao a contagem inclui raiz dupla sem troca de sinal — o caminho
// numerico nao a veria e subcontaria (ex.: (x-1)^2 em [0.1,1.9]).
inline int Engine::countPolyRoots(Id f, double a, double b) const {
    if (!isPolyLE2(f)) return -1;
    double r;
    int n = 0;
    if (solvePoly(f, a, b, r, 1)) ++n;
    if (solvePoly(f, a, b, r, 2)) ++n;
    return n;
}
// ---------- solve exato em long double (item 9, parte 5: modo preciso) ----------
// Mesma formula estavel de solvePoly, mas com os coeficientes em
// long double (polyCoefL, parte 3) e a raiz em long double: no modo
// preciso solve(x^2=2,0,2) sai com ~19 digitos, nao cortado para
// double. O limiar de raiz dupla e 1e-17 relativo (o eps do long
// double e ~1e-19, entao ha folga de ~100x); no padrao solvePoly
// segue em double, bit-identico.
inline bool Engine::solvePolyL(Id f, long double a, long double b, long double& r, int k) const {
    std::vector<long double> c;
    if (!polyCoefL(f, c)) return false;
    while (c.size() > 1 && c.back() == 0.0L) c.pop_back();
    const int deg = static_cast<int>(c.size()) - 1;
    if (deg < 1 || deg > 2) return false;
    auto in = [&](long double v) { return std::isfinite(v) && v >= a && v <= b; };
    if (deg == 1) {
        if (k != 1) return false;
        r = -c[0] / c[1];
        if (r == 0.0L) r = 0.0L;
        return in(r);
    }
    const long double c0 = c[0], c1 = c[1], c2 = c[2];
    const long double D = c1 * c1 - 4.0L * c2 * c0;
    if (D < 0.0L || !std::isfinite(D)) return false;
    std::vector<long double> roots;
    if (D == 0.0L || D <= 1e-17L * (c1 * c1 + 4.0L * std::fabs(c2 * c0))) {
        long double rd = -c1 / (2.0L * c2);
        if (rd == 0.0L) rd = 0.0L;
        if (in(rd)) roots.push_back(rd);
    } else {
        const long double s = std::sqrt(D);
        const long double q = -0.5L * (c1 + std::copysign(s, c1));
        long double r1 = q / c2;
        long double r2 = q == 0.0L ? -c1 / c2 - r1 : c0 / q;
        if (r1 == 0.0L) r1 = 0.0L;
        if (r2 == 0.0L) r2 = 0.0L;
        if (r1 > r2) std::swap(r1, r2);
        if (in(r1)) roots.push_back(r1);
        if (in(r2)) roots.push_back(r2);
    }
    if (static_cast<int>(roots.size()) < k) return false;
    r = roots[static_cast<std::size_t>(k) - 1];
    return true;
}
inline bool Engine::isPolyLE2L(Id f) const {
    std::vector<long double> c;
    if (!polyCoefL(f, c)) return false;
    while (c.size() > 1 && c.back() == 0.0L) c.pop_back();
    const int deg = static_cast<int>(c.size()) - 1;
    return deg >= 1 && deg <= 2;
}
inline int Engine::countPolyRootsL(Id f, long double a, long double b) const {
    if (!isPolyLE2L(f)) return -1;
    long double r;
    int n = 0;
    if (solvePolyL(f, a, b, r, 1)) ++n;
    if (solvePolyL(f, a, b, r, 2)) ++n;
    return n;
}
// ---------- symbolic parameters, part 4: solve/lsolve ----------
// Coefficients of f as a polynomial in x of degree <= 2 whose
// coefficients are x-free expressions (parameters included), via
// the part-2 polyOf. False outside that scope (degree > 2,
// negative powers, x inside an atom such as sin(a*x)).
inline bool Engine::polyCoefExpr(Id f, std::vector<Id>& c) {
    PolyMap p;
    std::unordered_map<std::string, Id> atoms;
    atoms.emplace("x", X);
    if (!polyOf(f, p, atoms)) return false;
    std::map<int, Id> byDeg;
    for (const auto& [m, cf] : p) {
        MonoKey rest = m;
        int xe = 0;
        for (const auto& [key, e] : m) {
            if (key == "x") { xe = e; continue; }
            auto it = atoms.find(key);
            if (it == atoms.end() || t[it->second].hasX) return false;
        }
        if (xe < 0 || xe > 2) return false;
        rest.erase("x");
        bool neg = false;
        const Id mn = monoNode(rest, cf, atoms, neg);
        const Id term = neg ? ng(mn) : mn;
        auto it = byDeg.find(xe);
        byDeg[xe] = it == byDeg.end() ? term : add(it->second, term);
    }
    if (byDeg.empty()) return false;
    const int deg = byDeg.rbegin()->first;
    if (deg < 1) return false;
    c.assign(static_cast<std::size_t>(deg) + 1, cst(0));
    for (const auto& [xe, id] : byDeg) c[static_cast<std::size_t>(xe)] = id;
    return true;
}
// Root of a degree-1/2 polynomial with symbolic coefficients, as
// an expression (bindings evaluate it later). k selects the
// branch: 1 = (-c1 - sqrt(D))/(2*c2), 2 = (-c1 + sqrt(D))/(2*c2)
// -- branch order, not sorted order (sorting needs the sign of
// c2, a condition). Conditions are registered explicitly (part
// 6): c1 != 0 (linear), c2 != 0 and D >= 0 for a real root
// (quadratic); the CLI displays them and a bound value violating
// one is a clear error. NIL outside the scope; the parser turns
// that into a clear error, never a silently wrong number (the
// numeric path read a Param's v = 0).
inline Id Engine::solveParamPoly(Id f, int k) {
    std::vector<Id> c;
    if (!polyCoefExpr(f, c)) return NIL;
    if (c.size() == 2) {
        if (k != 1) return NIL;
        addCond(0, c[1]);
        return simplifyTree(dv(ng(c[0]), c[1]));
    }
    if (k < 1 || k > 2) return NIL;
    addCond(0, c[2]);
    if (isC(c[1], 0)) {  // x^2 = a form: +-sqrt(-c0/c2), no 4*a/2 noise
        const Id arg = simplifyTree(dv(ng(c[0]), c[2]));
        addCond(1, arg);
        const Id r = mk(Op::Sqrt, arg);
        return simplifyTree(k == 1 ? ng(r) : r);
    }
    const Id D = sub(ipw(c[1], 2), mul(mul(cst(4), c[2]), c[0]));
    addCond(1, D);
    const Id num = k == 1 ? sub(ng(c[1]), mk(Op::Sqrt, D))
                          : sub(mk(Op::Sqrt, D), c[1]);
    return simplifyTree(dv(num, mul(cst(2), c[2])));
}
// Cramer solution of A*x = b with symbolic entries (lsolve2/3/4
// and lsolve with parameters, n <= 4): det(A_k)/det(A) by cofactor
// expansion. Condition det(A) != 0 is registered explicitly (part
// 6) unless regCond is false -- internal dsolve2 uses pass false,
// since there the denominator already shows the condition (b*b,
// the Wronskian) in cleaner form. Exact rational expression in
// the entries -- bound values evaluate to the same solution the
// numeric Gauss path gives.
inline Id Engine::detExpr(const std::vector<Id>& A, int n) {
    if (n == 1) return A[0];
    if (n == 2) return sub(mul(A[0], A[3]), mul(A[1], A[2]));
    Id r = 0;
    bool have = false;
    for (int j = 0; j < n; ++j) {
        std::vector<Id> minor;
        for (int i = 1; i < n; ++i)
            for (int jj = 0; jj < n; ++jj)
                if (jj != j) minor.push_back(A[static_cast<std::size_t>(i) * n + jj]);
        const Id term = mul(A[static_cast<std::size_t>(j)], detExpr(minor, n - 1));
        r = !have ? term : (j % 2 ? sub(r, term) : add(r, term));
        have = true;
    }
    return r;
}
inline Id Engine::cramerParam(const std::vector<Id>& A, const std::vector<Id>& b, int n, int k,
               bool regCond) {
    std::vector<Id> Ak = A;
    for (int i = 0; i < n; ++i) Ak[static_cast<std::size_t>(i) * n + (k - 1)] = b[static_cast<std::size_t>(i)];
    const Id det = detExpr(A, n);
    if (regCond) addCond(0, det);
    return simplifyTree(dv(detExpr(Ak, n), det));
}
