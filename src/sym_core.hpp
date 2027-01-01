// sym_core.hpp -- inline definitions of struct Engine members declared
// in symbolic.hpp (split phase 2, round 510).
// Affine/polynomial helpers, exact solve up to degree 2, parametric solve/lsolve.
// Included by symbolic.hpp after the class definition; not a standalone header.
// ---------- symbolic integration ----------
// a x + b ? Template in T (item 9, part 8): in precise mode extracts
// a, b in long double straight from Node::v (long double since part 1);
// in the default, the double instantiation reproduces the old one exactly.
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
// a*var + b ? (round 342: same recursion as linT, but the "variable"
// is an arbitrary node — the U = ln(w) of the logarithmic substitution).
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
// c * x^k, k >= 1 ? (item 9, part 3: template in T for the rational
// layer in long double in precise mode; the double wrapper reproduces
// the old behaviour exactly, bit for bit.)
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
// coefficients of a polynomial in x (lowest degree first). Template in T
// (item 9, part 3): in precise mode extracts in long double straight from
// Node::v (long double since part 1); in the default, the double
// instantiation reproduces the old behaviour exactly.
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
        case Op::Add: case Op::Sub: {
            // (r675) Flatten the left spine: an expanded dense
            // polynomial is a long left-associated sum, and counting
            // each '+' as recursion depth refused it past depth 40
            // (43-term quartic x quartic in x,y; dense degree 40 in
            // x) although the same polynomial in product or balanced
            // form factored. Terms accumulate in the original
            // left-to-right order, so coefficients are bit-identical;
            // genuine nesting (right children, PowI bases) still
            // counts depth. Same flattening in polyCoef2T/3T.
            std::vector<std::pair<Id, bool>> steps;  // (term, positive)
            Id cur = i;
            bool pos = true;
            while (true) {
                const Node cn = t[cur];
                if (cn.op == Op::Neg) { pos = !pos; cur = cn.a; continue; }
                if (cn.op != Op::Add && cn.op != Op::Sub) break;
                steps.emplace_back(cn.b, pos == (cn.op == Op::Add));
                cur = cn.a;
            }
            if (!polyCoefT<T>(cur, c, depth + 1)) return false;
            if (!pos) for (T& v : c) v = -v;
            for (std::size_t s = steps.size(); s-- > 0;) {
                if (!polyCoefT<T>(steps[s].first, q, depth + 1)) return false;
                if (q.size() > c.size()) c.resize(q.size(), T(0));
                for (std::size_t k = 0; k < q.size(); ++k) c[k] += steps[s].second ? q[k] : -q[k];
            }
            return true;
        }
        case Op::Mul: {
            // (r675) Same left-spine flattening for products:
            // (x+1)(x+2)...(x+40) is a 40-deep left chain.
            std::vector<Id> factors;
            Id cur = i;
            bool neg = false;
            while (true) {
                const Node cn = t[cur];
                if (cn.op == Op::Neg) { neg = !neg; cur = cn.a; continue; }
                if (cn.op != Op::Mul) break;
                factors.push_back(cn.b);
                cur = cn.a;
            }
            if (!polyCoefT<T>(cur, c, depth + 1)) return false;
            for (std::size_t s = factors.size(); s-- > 0;) {
                if (!polyCoefT<T>(factors[s], q, depth + 1)) return false;
                if (c.size() + q.size() > 66) return false;
                p.assign(c.size() + q.size() - 1, T(0));
                for (std::size_t j = 0; j < c.size(); ++j)
                    for (std::size_t k = 0; k < q.size(); ++k) p[j + k] += c[j] * q[k];
                c = std::move(p);
            }
            if (neg) for (T& v : c) v = -v;
            return true;
        }
        case Op::PowI: {
            // (r675) Exponent cap 32 -> 65: a dense expanded degree-36
            // polynomial has an x^36 term, and factor supports degree
            // up to 40; the size cap below is the real bound (checked
            // each step so a wide base cannot blow up the loop).
            if (nd.n < 0 || nd.n > 65 || !polyCoefT<T>(nd.a, p, depth + 1)) return false;
            c = {T(1)};
            for (int k = 0; k < nd.n; ++k) {
                std::vector<T> r(c.size() + p.size() - 1, T(0));
                for (std::size_t a2 = 0; a2 < c.size(); ++a2)
                    for (std::size_t b2 = 0; b2 < p.size(); ++b2) r[a2 + b2] += c[a2] * p[b2];
                c = std::move(r);
                if (c.size() > 66) return false;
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
// ---------- exact solve for a polynomial of degree <= 2 (backlog item 3, part 2) ----------
// If f(x) is a polynomial of degree 1 or 2 (polyCoef), solves by the closed
// formula and returns the k-th root in [a,b] (k = 1: the smallest; part 3:
// k > 1 returns the k-th, for `solve(f,a,b,k)`). Linear: -c0/c1.
// Quadratic: stable formula (q = -(c1+sgn(c1)*sqrt(D))/2, roots
// q/c2 and c0/q), which avoids the cancellation of (-c1+sqrt(D))/2c2.
// Returns false when f is not a polynomial of degree <= 2 or has fewer than
// k roots in the interval — the caller falls back to the numeric solveRoot (same
// error as before). Covers the case part 1 did not detect: a root of
// even multiplicity (D == 0, no sign change), such as x^2 at 0 or
// (x-1)^2 at 1. Only exact D == 0 becomes a double root: D < 0 (even by 1
// ulp of coefficient rounding) means no real root and
// falls to the numeric path, which errors as before.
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
        if (r == 0.0) r = 0.0;  // avoids -0
        return in(r);
    }
    // Round 1138: scale the coefficients by an exact power of two
    // first. Unscaled, D underflows to 0 for tiny coefficients
    // (solve(1e-200*(x^2-2),0,2) returned the double root 0) and
    // overflows for huge ones. Scaling is exact, so roots and the
    // relative double-root threshold below are unchanged in the
    // normal range.
    int esc = 0;
    std::frexp(std::max({std::fabs(c[0]), std::fabs(c[1]), std::fabs(c[2])}), &esc);
    const double c0 = std::ldexp(c[0], -esc), c1 = std::ldexp(c[1], -esc),
                 c2 = std::ldexp(c[2], -esc);
    const double D = c1 * c1 - 4.0 * c2 * c0;
    if (D < 0.0 || !std::isfinite(D)) return false;
    std::vector<double> roots;
    if (D == 0.0 || D <= 1e-14 * (c1 * c1 + 4.0 * std::abs(c2 * c0))) {
        // Double root (exact or negligible against the scale — see
        // the part 2 comment): a single distinct root.
        double rd = -c1 / (2.0 * c2);
        if (rd == 0.0) rd = 0.0;
        if (in(rd)) roots.push_back(rd);
    } else {
        const double s = std::sqrt(D);
        const double q = -0.5 * (c1 + std::copysign(s, c1));
        double r1 = q / c2;
        double r2 = q == 0.0 ? -c1 / c2 - r1 : c0 / q;  // q==0 only if c0==0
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
// is f a polynomial of degree 1 or 2? (for the exact solve path)
inline bool Engine::isPolyLE2(Id f) const {
    std::vector<double> c;
    if (!polyCoef(f, c)) return false;
    while (c.size() > 1 && c.back() == 0.0) c.pop_back();
    const int deg = static_cast<int>(c.size()) - 1;
    return deg >= 1 && deg <= 2;
}
// Number of distinct roots of a polynomial of degree <= 2 in [a,b]
// (0..2; -1 when f is not a polynomial of degree <= 2). Reuses solvePoly,
// so the count includes a double root with no sign change — the numeric
// path would not see it and would undercount (e.g. (x-1)^2 on [0.1,1.9]).
inline int Engine::countPolyRoots(Id f, double a, double b) const {
    if (!isPolyLE2(f)) return -1;
    double r;
    int n = 0;
    if (solvePoly(f, a, b, r, 1)) ++n;
    if (solvePoly(f, a, b, r, 2)) ++n;
    return n;
}
// ---------- exact solve in long double (item 9, part 5: precise mode) ----------
// Same stable formula as solvePoly, but with the coefficients in
// long double (polyCoefL, part 3) and the root in long double: in precise
// mode solve(x^2=2,0,2) comes out with ~19 digits, not cut down to
// double. The double-root threshold is 1e-17 relative (the long double
// eps is ~1e-19, so there is ~100x headroom); in the default solvePoly
// stays in double, bit-identical.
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
    // Exact power-of-two coefficient scaling, as in solvePoly
    // (round 1138): precise solve(1e-3000*(x^2-2),0,2) returned 0.
    int esc = 0;
    std::frexp(std::max({std::fabs(c[0]), std::fabs(c[1]), std::fabs(c[2])}), &esc);
    const long double c0 = std::ldexp(c[0], -esc), c1 = std::ldexp(c[1], -esc),
                      c2 = std::ldexp(c[2], -esc);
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
