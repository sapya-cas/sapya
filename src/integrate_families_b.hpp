// integrate_families_b.hpp -- inline definitions of struct Engine
// members declared in symbolic.hpp (split phase 2, round 526).
// Later integration families (first half). Included after the
// class body by symbolic.hpp; not a standalone header.
template <typename TT> inline Id Engine::fracPowRatAntiderT(Id i) {
    struct Atom { TT a, b; int p, q; };
    std::vector<Atom> atoms;
    auto ratExp = [](long double ev, int& p, int& q) -> bool {
        for (int qq = 1; qq <= 12; ++qq) {
            const long double pp = roundl(ev * qq);
            if (fabsl(ev - pp / qq) <= 1e-12L * std::max(1.0L, fabsl(ev))) {
                if (fabsl(pp) > 36.0L) return false;
                p = static_cast<int>(pp); q = qq;
                const int g = std::gcd(p < 0 ? -p : p, q);
                if (g > 1) { p /= g; q /= g; }
                return true;
            }
        }
        return false;
    };
    std::function<bool(Id, int)> walk = [&](Id f, int depth) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX || fn.op == Op::Var) return true;
        switch (fn.op) {
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                return walk(fn.a, depth + 1) && walk(fn.b, depth + 1);
            case Op::Neg: return walk(fn.a, depth + 1);
            case Op::PowI:
                return fn.n >= -12 && fn.n <= 12 && walk(fn.a, depth + 1);
            case Op::Sqrt: case Op::Cbrt: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                atoms.push_back({a, b, 1, fn.op == Op::Sqrt ? 2 : 3});
                return true;
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                int p, q;
                if (!ratExp(static_cast<long double>(t[fn.b].v), p, q)) return false;
                if (q == 1) return p >= -12 && p <= 12 && walk(fn.a, depth + 1);
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                atoms.push_back({a, b, p, q});
                return true;
            }
            default: return false;
        }
    };
    if (!walk(i, 0) || atoms.empty()) return NIL;
    const TT a0 = atoms[0].a, b0 = atoms[0].b;
    long long L = 1;
    for (const Atom& at : atoms) {
        const TT c = at.a / a0;
        if (!(c > TT(0)) || fabsl(static_cast<long double>(at.b - c * b0)) >
                1e-12L * std::max(1.0L, fabsl(static_cast<long double>(at.b))))
            return NIL;
        L = L / std::gcd(L, (long long)at.q) * at.q;
        if (L > 30) return NIL;
    }
    using Poly = std::vector<TT>;
    struct Rat { Poly N, D; };
    auto trim = [](Poly& p) { while (p.size() > 1 && p.back() == TT(0)) p.pop_back(); };
    std::function<bool(Rat&)> norm = [&](Rat& r) -> bool {
        trim(r.N); trim(r.D);
        if (r.N.empty() || r.D.empty()) return false;
        if (r.D.size() == 1 && r.D[0] == TT(0)) return false;
        std::size_t sN = 0, sD = 0;
        while (sN < r.N.size() && r.N[sN] == TT(0)) ++sN;
        while (sD < r.D.size() && r.D[sD] == TT(0)) ++sD;
        if (sN == r.N.size()) return false;
        const std::size_t s = std::min(sN, sD);
        if (s > 0) {
            r.N.erase(r.N.begin(), r.N.begin() + static_cast<long>(s));
            r.D.erase(r.D.begin(), r.D.begin() + static_cast<long>(s));
        }
        if (r.N.size() > 221 || r.D.size() > 221) return false;
        for (TT v : r.N) if (!std::isfinite(static_cast<double>(v))) return false;
        for (TT v : r.D) if (!std::isfinite(static_cast<double>(v))) return false;
        return true;
    };
    auto mulP = [&](const Poly& p, const Poly& q) {
        if (p.empty() || q.empty() || p.size() + q.size() > 222) return Poly{};
        Poly r(p.size() + q.size() - 1, TT(0));
        for (std::size_t x = 0; x < p.size(); ++x)
            for (std::size_t y = 0; y < q.size(); ++y) r[x + y] += p[x] * q[y];
        return r;
    };
    auto addP = [&](const Poly& p, const Poly& q, TT sgn) {
        Poly r(std::max(p.size(), q.size()), TT(0));
        for (std::size_t x = 0; x < p.size(); ++x) r[x] += p[x];
        for (std::size_t x = 0; x < q.size(); ++x) r[x] += sgn * q[x];
        return r;
    };
    std::function<bool(Id, int, Rat&)> conv = [&](Id f, int depth, Rat& out) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v1 = evalAtL(f, 0.37L), v2 = evalAtL(f, 1.91L);
            if (!std::isfinite(static_cast<double>(v1)) || v1 != v2) return false;
            out = Rat{{static_cast<TT>(v1)}, {TT(1)}};
            return v1 != 0.0L;
        }
        if (fn.op == Op::Var) {  // x = (u^L - b0)/a0
            out.N.assign(static_cast<std::size_t>(L) + 1, TT(0));
            out.N[0] = -b0 / a0;
            out.N[static_cast<std::size_t>(L)] = TT(1) / a0;
            out.D = {TT(1)};
            return norm(out);
        }
        Rat A, B;
        switch (fn.op) {
            case Op::Neg:
                if (!conv(fn.a, depth + 1, out)) return false;
                for (TT& v : out.N) v = -v;
                return true;
            case Op::Add: case Op::Sub:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                out.N = addP(mulP(A.N, B.D), mulP(B.N, A.D), fn.op == Op::Add ? TT(1) : TT(-1));
                out.D = mulP(A.D, B.D);
                return norm(out);
            case Op::Mul:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                out.N = mulP(A.N, B.N);
                out.D = mulP(A.D, B.D);
                return norm(out);
            case Op::Div:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                out.N = mulP(A.N, B.D);
                out.D = mulP(A.D, B.N);
                return norm(out);
            case Op::PowI: case Op::Pow: {
                int p, q;
                if (fn.op == Op::PowI) { p = fn.n; q = 1; }
                else if (!ratExp(static_cast<long double>(t[fn.b].v), p, q)) return false;
                if (q > 1) {  // atom (c*(a0 x+b0))^(p/q)
                    TT a, b;
                    if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                    const long double c = static_cast<long double>(a / a0);
                    const int e = p * static_cast<int>(L / q);
                    const TT cf = static_cast<TT>(powl(c, (long double)p / q));
                    out.N.assign(static_cast<std::size_t>(e > 0 ? e : 0) + 1, TT(0));
                    out.D.assign(static_cast<std::size_t>(e < 0 ? -e : 0) + 1, TT(0));
                    out.N[static_cast<std::size_t>(e > 0 ? e : 0)] = cf;
                    out.D[static_cast<std::size_t>(e < 0 ? -e : 0)] = TT(1);
                    return norm(out);
                }
                if (!conv(fn.a, depth + 1, A)) return false;
                if (p == 0) { out = Rat{{TT(1)}, {TT(1)}}; return true; }
                Rat base = p > 0 ? A : Rat{A.D, A.N};
                out = Rat{{TT(1)}, {TT(1)}};
                for (int e = 0; e < (p > 0 ? p : -p); ++e) {
                    out.N = mulP(out.N, base.N);
                    out.D = mulP(out.D, base.D);
                    if (!norm(out)) return false;
                }
                return true;
            }
            case Op::Sqrt: case Op::Cbrt: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                const int q = fn.op == Op::Sqrt ? 2 : 3;
                const long double c = static_cast<long double>(a / a0);
                const int e = static_cast<int>(L / q);
                out.N.assign(static_cast<std::size_t>(e) + 1, TT(0));
                out.N[static_cast<std::size_t>(e)] =
                    static_cast<TT>(powl(c, 1.0L / q));
                out.D = {TT(1)};
                return norm(out);
            }
            default: return false;
        }
    };
    Rat R;
    if (!conv(i, 0, R)) return NIL;
    // dx = L*u^(L-1)/a0 du
    Poly N2(R.N.size() + static_cast<std::size_t>(L) - 1, TT(0));
    for (std::size_t x = 0; x < R.N.size(); ++x)
        N2[x + static_cast<std::size_t>(L) - 1] = R.N[x] * TT(L) / a0;
    R.N = N2;
    if (!norm(R)) return NIL;
    Id G;
    if (R.D.size() == 1) {
        Poly Nc = R.N;
        for (TT& v : Nc) v /= R.D[0];
        G = fromCoefT<TT>(Nc, 1);
    } else {
        if (R.N.size() > 21 || R.D.size() > 21) return NIL;
        G = ratIntegrateT<TT>(R.N, R.D);
    }
    if (G == NIL) return NIL;
    const Id lin0 = linNodeT<TT>(a0, b0);
    const Id uNode = L == 2 ? mk(Op::Sqrt, lin0)
                   : L == 3 ? mk(Op::Cbrt, lin0)
                            : mk(Op::Pow, lin0, cst(1.0L / (long double)L));
    // Substitute u back, rewriting u^k (k >= L) as
    // (a0*x+b0)^(k/L)*u^(k mod L): evaluating ipw(cbrt(.),7)
    // amplifies the root's rounding ~7x (selftest cbrt case
    // degraded 1.4e-16 -> 1.1e-15 without this).
    std::unordered_map<Id, Id> memo;
    std::function<Id(Id)> subst = [&](Id f) -> Id {
        if (!t[f].hasX) return f;
        if (t[f].op == Op::Var) return uNode;
        if (auto it = memo.find(f); it != memo.end()) return it->second;
        const Node n = t[f];
        Id r;
        if (n.op == Op::PowI && t[n.a].op == Op::Var && n.n >= L) {
            r = ipw(lin0, n.n / static_cast<int>(L));
            const int rem = n.n % static_cast<int>(L);
            if (rem) r = mul(r, ipw(uNode, rem));
        } else if (n.op == Op::PowI) {
            r = mk(Op::PowI, subst(n.a), 0, 0, n.n);
        } else if (n.op == Op::Add || n.op == Op::Sub || n.op == Op::Mul ||
                   n.op == Op::Div || n.op == Op::Pow) {
            r = mk(n.op, subst(n.a), subst(n.b));
        } else if (n.op == Op::Int) {
            return NIL;
        } else {
            r = mk(n.op, subst(n.a));
        }
        memo[f] = r;
        return r;
    };
    return subst(G);
}

// Round 369 (rank 3, general integration, part 32): exp times a
// trig-rational quotient of the special form
//   cf * exp(k*x+c0) * (p + q*V) / (d + e*U),
// {U,V} = {sin,cos} of the same linear argument L = a*x+b,
// |e| = |d| (tau = e/d = +-1). With rho = tau (U=cos) or -tau
// (U=sin), R0 = rho*V/(1+tau*U) satisfies R0' = a/(1+tau*U), so
// (exp(k*x+c0)*R0)' = exp(k*x+c0)*(a + k*rho*V)/(1+tau*U).
// Hence the integral is elementary exactly when (p,q) is
// proportional to (a, k*rho), p = lam*a, q = lam*k*rho, and then
// equals cf*lam*rho*exp(k*x+c0)*V/(d+e*U). This closes 4 of the
// 12 Timofeev e^x*(1+-sin/cos)/(1+-cos/sin) cases
// ((1+sin)/(1+cos), (1-sin)/(1-cos), (1+cos)/(1-sin),
// (1-cos)/(1+sin)); the other 8 (incl. e^x/(1+-sin x)) do not
// satisfy the proportionality and stay in quadrature (no
// rational-trig R with R'+R = target exists for them).
// Domain/branch: valid on any interval where the denominator
// d+e*U does not vanish (its zeros are poles of the integrand).
template <typename TT> inline Id Engine::expTrigRatAntiderT(Id i) {
    TT cf = TT(1);
    Id expNode = NIL, numNode = NIL, denNode = NIL;
    int expSign = 1;
    std::function<bool(Id, int, int)> collect = [&](Id f, int sign, int depth) -> bool {
        if (depth > 20) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L) return false;
            cf *= sign > 0 ? static_cast<TT>(v) : TT(1) / static_cast<TT>(v);
            return true;
        }
        switch (fn.op) {
            case Op::Mul: return collect(fn.a, sign, depth + 1) && collect(fn.b, sign, depth + 1);
            case Op::Div: return collect(fn.a, sign, depth + 1) && collect(fn.b, -sign, depth + 1);
            case Op::Neg:
                cf = -cf;
                return collect(fn.a, sign, depth + 1);
            case Op::Exp:
                if (expNode != NIL) return false;
                expNode = f; expSign = sign;
                return true;
            case Op::Add: case Op::Sub: {
                Id& slot = sign > 0 ? numNode : denNode;
                if (slot != NIL) return false;
                slot = f;
                return true;
            }
            default: return false;
        }
    };
    if (!collect(i, 1, 0) || expNode == NIL || numNode == NIL || denNode == NIL) return NIL;
    TT k, c0;
    if (!linT<TT>(t[expNode].a, k, c0) || k == TT(0)) return NIL;
    k *= TT(expSign);
    // Parse p + q*Trig(L): returns trig op and L node, or NIL.
    auto parseAffineTrig = [&](Id f, TT& p, TT& q, Op& top, Id& larg) -> bool {
        p = TT(0); q = TT(0); top = Op::Const; larg = NIL;
        std::function<bool(Id, TT, int)> rec = [&](Id g, TT sgn, int depth) -> bool {
            if (depth > 20) return false;
            const Node gn = t[g];
            if (!gn.hasX) {
                const long double v = evalAtL(g, 0.37L);
                if (!std::isfinite(static_cast<double>(v))) return false;
                p += sgn * static_cast<TT>(v);
                return true;
            }
            switch (gn.op) {
                case Op::Add: return rec(gn.a, sgn, depth + 1) && rec(gn.b, sgn, depth + 1);
                case Op::Sub: return rec(gn.a, sgn, depth + 1) && rec(gn.b, -sgn, depth + 1);
                case Op::Neg: return rec(gn.a, -sgn, depth + 1);
                case Op::Mul: {
                    // constant * trig, either order
                    for (int s2 = 0; s2 < 2; ++s2) {
                        const Id u = s2 == 0 ? gn.a : gn.b, v = s2 == 0 ? gn.b : gn.a;
                        if (!t[u].hasX && (t[v].op == Op::Sin || t[v].op == Op::Cos)) {
                            const long double cv = evalAtL(u, 0.37L);
                            if (!std::isfinite(static_cast<double>(cv)) || cv == 0.0L) return false;
                            if (top != Op::Const && (top != t[v].op || larg != t[v].a)) return false;
                            top = t[v].op; larg = t[v].a;
                            q += sgn * static_cast<TT>(cv);
                            return true;
                        }
                    }
                    return false;
                }
                case Op::Sin: case Op::Cos:
                    if (top != Op::Const && (top != gn.op || larg != gn.a)) return false;
                    top = gn.op; larg = gn.a;
                    q += sgn;
                    return true;
                default: return false;
            }
        };
        return rec(f, TT(1), 0) && top != Op::Const && q != TT(0);
    };
    TT p, q, d, e;
    Op vop, uop;
    Id largV, largU;
    if (!parseAffineTrig(numNode, p, q, vop, largV)) return NIL;
    if (!parseAffineTrig(denNode, d, e, uop, largU)) return NIL;
    if (vop == uop || largV != largU || d == TT(0)) return NIL;
    const TT tau = e / d;
    if (fabsl(static_cast<long double>(tau) - 1.0L) > 1e-12L &&
        fabsl(static_cast<long double>(tau) + 1.0L) > 1e-12L) return NIL;
    const TT tauS = tau > TT(0) ? TT(1) : TT(-1);
    TT a, b;
    if (!linT<TT>(largU, a, b) || a == TT(0)) return NIL;
    const TT rho = uop == Op::Cos ? tauS : -tauS;
    const TT lam = p / a;
    if (lam == TT(0)) return NIL;
    const long double want = static_cast<long double>(lam * k * rho);
    const long double got = static_cast<long double>(q);
    if (fabsl(got - want) > 1e-12L * std::max({1.0L, fabsl(got), fabsl(want)})) return NIL;
    const Id vNode = mk(vop, largV);
    Id r = dv(mul(cst(static_cast<long double>(cf * lam * rho)), vNode), denNode);
    return mul(r, expSign > 0 ? expNode : dv(cst(1), expNode));
}

// Round 370 (general integration, part 33): cf*[exp(k*x+c0)] /
// sqrt(alpha*exp(2*k*x+d) + C). With U = exp(k*x+d/2) the radicand
// is alpha*U^2+C. Numerator present: (cf*exp(c0-d/2)/(k*sqrt(alpha)))
// * ln(sqrt(alpha)*U + sqrt(Q)) for alpha>0, and the asin form
// (cf*exp(c0-d/2)/(k*sqrt(-alpha))) * asin(sqrt(-alpha)*U/sqrt(C))
// for alpha<0<C. No numerator: C>0 gives
// -(cf/(k*sqrt(C)))*ln((sqrt(C)+sqrt(Q))/(sqrt(|alpha|)*U));
// C<0<alpha gives (cf/(k*sqrt(-C)))*atan(sqrt(Q)/sqrt(-C)).
// Domain: wherever Q>0 (asin branch: Q>=0); no branch jump, the
// ln argument is positive on the domain in every case above.
// Exp-like factors: Exp(lin), Pow(const base>0, lin), PowI(Exp(lin),n).
template <typename TT> inline Id Engine::expSqrtQuadAntiderT(Id i) {
    auto expLike = [&](Id f, TT& slope, TT& icept) -> bool {
        const Node fn = t[f];
        if (fn.op == Op::Exp) return linT<TT>(fn.a, slope, icept);
        if (fn.op == Op::Pow && !t[fn.a].hasX) {
            const long double base = evalAtL(fn.a, 0.37L);
            if (!(base > 0.0L) || base == 1.0L || !std::isfinite(static_cast<double>(base))) return false;
            TT a, b;
            if (!linT<TT>(fn.b, a, b)) return false;
            const TT lb = static_cast<TT>(logl(base));
            slope = a * lb; icept = b * lb;
            return true;
        }
        if (fn.op == Op::PowI && fn.n != 0 && t[fn.a].op == Op::Exp) {
            TT a, b;
            if (!linT<TT>(t[fn.a].a, a, b)) return false;
            slope = a * TT(fn.n); icept = b * TT(fn.n);
            return true;
        }
        return false;
    };
    TT cf = TT(1);
    Id qNode = NIL;
    bool haveNum = false;
    TT numSlope = TT(0), numIce = TT(0);
    std::function<bool(Id, int, int)> collect = [&](Id f, int sign, int depth) -> bool {
        if (depth > 20) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L) return false;
            cf *= sign > 0 ? static_cast<TT>(v) : TT(1) / static_cast<TT>(v);
            return true;
        }
        switch (fn.op) {
            case Op::Mul: return collect(fn.a, sign, depth + 1) && collect(fn.b, sign, depth + 1);
            case Op::Div: return collect(fn.a, sign, depth + 1) && collect(fn.b, -sign, depth + 1);
            case Op::Neg: cf = -cf; return collect(fn.a, sign, depth + 1);
            case Op::Sqrt:
                if (sign > 0 || qNode != NIL) return false;
                qNode = fn.a; return true;
            case Op::Pow: {
                if (!t[fn.b].hasX) {
                    const long double e = evalAtL(fn.b, 0.37L);
                    if (fabsl(e - 0.5L) < 1e-12L && sign < 0 && qNode == NIL) { qNode = fn.a; return true; }
                    if (fabsl(e + 0.5L) < 1e-12L && sign > 0 && qNode == NIL) { qNode = fn.a; return true; }
                }
                [[fallthrough]];
            }
            default: {
                if (sign < 0 || haveNum) return false;
                if (!expLike(f, numSlope, numIce)) return false;
                haveNum = true;
                return true;
            }
        }
    };
    if (!collect(i, 1, 0) || qNode == NIL) return NIL;
    // Q = C + alpha*exp(s*x+d)
    TT C = TT(0), alpha = TT(0), s = TT(0), d = TT(0);
    bool haveE = false;
    std::function<bool(Id, TT, int)> parseQ = [&](Id g, TT sgn, int depth) -> bool {
        if (depth > 20) return false;
        const Node gn = t[g];
        if (!gn.hasX) {
            const long double v = evalAtL(g, 0.37L);
            if (!std::isfinite(static_cast<double>(v))) return false;
            C += sgn * static_cast<TT>(v);
            return true;
        }
        switch (gn.op) {
            case Op::Add: return parseQ(gn.a, sgn, depth + 1) && parseQ(gn.b, sgn, depth + 1);
            case Op::Sub: return parseQ(gn.a, sgn, depth + 1) && parseQ(gn.b, -sgn, depth + 1);
            case Op::Neg: return parseQ(gn.a, -sgn, depth + 1);
            case Op::Mul: {
                for (int s2 = 0; s2 < 2; ++s2) {
                    const Id u = s2 == 0 ? gn.a : gn.b, v = s2 == 0 ? gn.b : gn.a;
                    TT sl, ic;
                    if (!t[u].hasX && expLike(v, sl, ic)) {
                        const long double cv = evalAtL(u, 0.37L);
                        if (!std::isfinite(static_cast<double>(cv)) || cv == 0.0L) return false;
                        if (haveE && (sl != s || ic != d)) return false;
                        haveE = true; s = sl; d = ic;
                        alpha += sgn * static_cast<TT>(cv);
                        return true;
                    }
                }
                return false;
            }
            default: {
                TT sl, ic;
                if (!expLike(g, sl, ic)) return false;
                if (haveE && (sl != s || ic != d)) return false;
                haveE = true; s = sl; d = ic;
                alpha += sgn;
                return true;
            }
        }
    };
    if (!parseQ(qNode, TT(1), 0) || !haveE || alpha == TT(0) || s == TT(0)) return NIL;
    const TT k = s / TT(2);
    const Id U = mk(Op::Exp, linNodeT<TT>(k, d / TT(2)));
    const Id SQ = mk(Op::Sqrt, qNode);
    const TT aabs = alpha > TT(0) ? alpha : -alpha;
    const TT sa = static_cast<TT>(sqrtl(static_cast<long double>(aabs)));
    if (haveNum) {
        const long double ds = fabsl(static_cast<long double>(numSlope - k));
        if (ds > 1e-12L * std::max(1.0L, fabsl(static_cast<long double>(k)))) return NIL;
        const TT gain = cf * static_cast<TT>(expl(static_cast<long double>(numIce - d / TT(2)))) / (k * sa);
        if (alpha > TT(0))
            return mul(cst(static_cast<long double>(gain)),
                       mk(Op::Ln, add(mul(cst(static_cast<long double>(sa)), U), SQ)));
        if (C <= TT(0)) return NIL;
        const TT sc = static_cast<TT>(sqrtl(static_cast<long double>(C)));
        return mul(cst(static_cast<long double>(gain)),
                   mk(Op::Asin, dv(mul(cst(static_cast<long double>(sa)), U),
                                   cst(static_cast<long double>(sc)))));
    }
    if (C == TT(0)) return NIL;
    if (C > TT(0)) {
        const TT sc = static_cast<TT>(sqrtl(static_cast<long double>(C)));
        const Id arg = dv(add(cst(static_cast<long double>(sc)), SQ),
                          mul(cst(static_cast<long double>(sa)), U));
        return mul(cst(static_cast<long double>(-cf / (k * sc))), mk(Op::Ln, arg));
    }
    if (alpha < TT(0)) return NIL;
    const TT sm = static_cast<TT>(sqrtl(static_cast<long double>(-C)));
    return mul(cst(static_cast<long double>(cf / (k * sm))),
               mk(Op::Atan, dv(SQ, cst(static_cast<long double>(sm)))));
}


// Round 372 (integration, madrugada 12/12, part 35):
// cf * exp(m*x+c0) * (A + B*exp(k*x+d))^(p/q), p/q reduced,
// q >= 2, A,B,k != 0, and r = m/k an integer (|r| <= 6; m = 0
// allowed). With t = (A + B*exp(k*x+d))^(1/q) one has
// exp(k*x+d) = (t^q-A)/B and dx = q*t^(q-1)/(k*(t^q-A)) dt, so
// the integral is gain * int t^(p+q-1) (t^q-A)^(r-1) dt with
// gain = cf*exp(c0-r*d)*q/(k*B^r): a polynomial for r >= 1 and
// p >= 1-q, else rational via ratIntegrateT. Closes e.g.
// (1-2*exp(x/3))^(1/4), (2+3*exp(3x))^(5/7) and
// exp(2x)/(3-exp(x/2))^(3/4) (the last is a polynomial in t).
// Domain/branch: wherever the integrand is real (even q needs
// A+B*exp(k*x+d) >= 0; odd q uses the real-root Pow/Cbrt);
// at poles returns the antiderivative difference, as elsewhere.
// Guards: q <= 12, |p| <= 24, final degrees <= 24.
template <typename TT> inline Id Engine::expFracPowAntiderT(Id i) {
    auto expLike = [&](Id f, TT& slope, TT& icept) -> bool {
        const Node fn = t[f];
        if (fn.op == Op::Exp) return linT<TT>(fn.a, slope, icept);
        if (fn.op == Op::Pow && !t[fn.a].hasX) {
            const long double base = evalAtL(fn.a, 0.37L);
            if (!(base > 0.0L) || base == 1.0L || !std::isfinite(static_cast<double>(base))) return false;
            TT a, b;
            if (!linT<TT>(fn.b, a, b)) return false;
            const TT lb = static_cast<TT>(logl(base));
            slope = a * lb; icept = b * lb;
            return true;
        }
        if (fn.op == Op::PowI && fn.n != 0 && t[fn.a].op == Op::Exp) {
            TT a, b;
            if (!linT<TT>(t[fn.a].a, a, b)) return false;
            slope = a * TT(fn.n); icept = b * TT(fn.n);
            return true;
        }
        return false;
    };
    auto ratExp = [](long double ev, int& p, int& q) -> bool {
        for (int qq = 2; qq <= 12; ++qq) {
            const long double pp = roundl(ev * qq);
            if (fabsl(ev - pp / qq) <= 1e-12L * std::max(1.0L, fabsl(ev))) {
                if (fabsl(pp) > 24.0L || pp == 0.0L) return false;
                p = static_cast<int>(pp); q = qq;
                const int g = std::gcd(p < 0 ? -p : p, q);
                if (g > 1) { p /= g; q /= g; }
                return q >= 2;
            }
        }
        return false;
    };
    TT cf = TT(1), m = TT(0), c0 = TT(0);
    Id baseNode = NIL;
    int P = 0, Q = 1;
    std::function<bool(Id, int, int, int)> setAtom = [&](Id base, int p, int q, int sign) -> bool {
        if (baseNode == NIL) { baseNode = base; P = sign * p; Q = q; return true; }
        if (base != baseNode) return false;
        // add sign*p/q to P/Q
        const int np = P * q + sign * p * Q, nq = Q * q;
        if (nq > 12 || np == 0) return false;
        const int g = std::gcd(np < 0 ? -np : np, nq);
        P = np / g; Q = nq / g;
        return Q >= 2;
    };
    std::function<bool(Id, int, int)> collect = [&](Id f, int sign, int depth) -> bool {
        if (depth > 20) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L) return false;
            cf *= sign > 0 ? static_cast<TT>(v) : TT(1) / static_cast<TT>(v);
            return true;
        }
        switch (fn.op) {
            case Op::Mul: return collect(fn.a, sign, depth + 1) && collect(fn.b, sign, depth + 1);
            case Op::Div: return collect(fn.a, sign, depth + 1) && collect(fn.b, -sign, depth + 1);
            case Op::Neg: cf = -cf; return collect(fn.a, sign, depth + 1);
            case Op::Sqrt: return setAtom(fn.a, 1, 2, sign);
            case Op::Cbrt: return setAtom(fn.a, 1, 3, sign);
            case Op::PowI: {
                const Node an = t[fn.a];
                if (an.op == Op::Sqrt) return setAtom(an.a, fn.n, 2, sign);
                if (an.op == Op::Cbrt) return setAtom(an.a, fn.n, 3, sign);
                if (an.op == Op::Pow && !t[an.b].hasX) {
                    int p, q;
                    if (ratExp(evalAtL(an.b, 0.37L), p, q))
                        return setAtom(an.a, p * fn.n, q, sign);
                }
                [[fallthrough]];
            }
            case Op::Pow: {
                if (fn.op == Op::Pow && !t[fn.b].hasX) {
                    int p, q;
                    if (ratExp(evalAtL(fn.b, 0.37L), p, q))
                        return setAtom(fn.a, p, q, sign);
                }
                TT sl, ic;
                if (!expLike(f, sl, ic)) return false;
                m += TT(sign) * sl; c0 += TT(sign) * ic;
                return true;
            }
            default: {
                TT sl, ic;
                if (!expLike(f, sl, ic)) return false;
                m += TT(sign) * sl; c0 += TT(sign) * ic;
                return true;
            }
        }
    };
    if (!collect(i, 1, 0) || baseNode == NIL) return NIL;
    // base = A + B*exp(k*x+d)
    TT A = TT(0), B = TT(0), k = TT(0), d = TT(0);
    bool haveE = false;
    std::function<bool(Id, TT, int)> parseBase = [&](Id g, TT sgn, int depth) -> bool {
        if (depth > 20) return false;
        const Node gn = t[g];
        if (!gn.hasX) {
            const long double v = evalAtL(g, 0.37L);
            if (!std::isfinite(static_cast<double>(v))) return false;
            A += sgn * static_cast<TT>(v);
            return true;
        }
        switch (gn.op) {
            case Op::Add: return parseBase(gn.a, sgn, depth + 1) && parseBase(gn.b, sgn, depth + 1);
            case Op::Sub: return parseBase(gn.a, sgn, depth + 1) && parseBase(gn.b, -sgn, depth + 1);
            case Op::Neg: return parseBase(gn.a, -sgn, depth + 1);
            case Op::Mul: {
                for (int s2 = 0; s2 < 2; ++s2) {
                    const Id u = s2 == 0 ? gn.a : gn.b, v = s2 == 0 ? gn.b : gn.a;
                    TT sl, ic;
                    if (!t[u].hasX && expLike(v, sl, ic)) {
                        const long double cv = evalAtL(u, 0.37L);
                        if (!std::isfinite(static_cast<double>(cv)) || cv == 0.0L) return false;
                        if (haveE && (sl != k || ic != d)) return false;
                        haveE = true; k = sl; d = ic;
                        B += sgn * static_cast<TT>(cv);
                        return true;
                    }
                }
                return false;
            }
            default: {
                TT sl, ic;
                if (!expLike(g, sl, ic)) return false;
                if (haveE && (sl != k || ic != d)) return false;
                haveE = true; k = sl; d = ic;
                B += sgn;
                return true;
            }
        }
    };
    if (!parseBase(baseNode, TT(1), 0) || !haveE || A == TT(0) || B == TT(0) || k == TT(0))
        return NIL;
    const long double rr = static_cast<long double>(m / k);
    if (fabsl(rr - roundl(rr)) > 1e-12L * std::max(1.0L, fabsl(rr))) return NIL;
    const int r = static_cast<int>(roundl(rr));
    if (r < -6 || r > 6) return NIL;
    const int e = P + Q - 1;
    using Poly = std::vector<TT>;
    auto mulP = [](const Poly& p, const Poly& q) {
        Poly out(p.size() + q.size() - 1, TT(0));
        for (std::size_t x = 0; x < p.size(); ++x)
            for (std::size_t y = 0; y < q.size(); ++y) out[x + y] += p[x] * q[y];
        return out;
    };
    Poly N{TT(1)}, D{TT(1)};
    if (e > 0) { N.assign(static_cast<std::size_t>(e) + 1, TT(0)); N[static_cast<std::size_t>(e)] = TT(1); }
    if (e < 0) { D.assign(static_cast<std::size_t>(-e) + 1, TT(0)); D[static_cast<std::size_t>(-e)] = TT(1); }
    Poly tqA(static_cast<std::size_t>(Q) + 1, TT(0));
    tqA[0] = -A; tqA[static_cast<std::size_t>(Q)] = TT(1);
    for (int j = 0; j < r - 1; ++j) N = mulP(N, tqA);
    for (int j = 0; j < 1 - r; ++j) D = mulP(D, tqA);
    if (N.size() > 25 || D.size() > 21) return NIL;
    Id G;
    if (D.size() == 1) {
        Poly Nc = N;
        for (TT& v : Nc) v /= D[0];
        G = fromCoefT<TT>(Nc, 1);
    } else {
        G = ratIntegrateT<TT>(N, D);
    }
    if (G == NIL) return NIL;
    const Id tNode = Q == 2 ? mk(Op::Sqrt, baseNode)
                   : Q == 3 ? mk(Op::Cbrt, baseNode)
                            : mk(Op::Pow, baseNode, cst(1.0L / (long double)Q));
    // Substitute t back, rewriting t^n (n >= Q) as
    // base^(n/Q)*t^(n mod Q) to avoid amplifying the root's
    // rounding (as in round 368).
    std::unordered_map<Id, Id> memo;
    std::function<Id(Id)> subst = [&](Id f) -> Id {
        if (!t[f].hasX) return f;
        if (t[f].op == Op::Var) return tNode;
        if (auto it = memo.find(f); it != memo.end()) return it->second;
        const Node n = t[f];
        Id res;
        if (n.op == Op::PowI && t[n.a].op == Op::Var && n.n >= Q) {
            res = ipw(baseNode, n.n / Q);
            const int rem = n.n % Q;
            if (rem) res = mul(res, ipw(tNode, rem));
        } else if (n.op == Op::PowI) {
            res = mk(Op::PowI, subst(n.a), 0, 0, n.n);
        } else if (n.op == Op::Add || n.op == Op::Sub || n.op == Op::Mul ||
                   n.op == Op::Div || n.op == Op::Pow) {
            res = mk(n.op, subst(n.a), subst(n.b));
        } else if (n.op == Op::Int) {
            return NIL;
        } else {
            res = mk(n.op, subst(n.a));
        }
        memo[f] = res;
        return res;
    };
    const Id res = subst(G);
    if (res == NIL) return NIL;
    const TT gain = cf * static_cast<TT>(expl(static_cast<long double>(c0 - TT(r) * d))) *
                    TT(Q) / (k * static_cast<TT>(powl(static_cast<long double>(B), (long double)r)));
    return mul(cst(static_cast<long double>(gain)), res);
}

// Round 374 (integration, madrugada 12/12, part 37): Chebyshev
// binomial differential, case 1: cf * x^m * (A + B*x^n)^(p/q),
// m integer, n >= 1, (m+1) divisible by n, A,B != 0, q >= 2.
// Round 379 (part 42) generalises m and n to rationals (n may
// also be negative, e.g. A + B/x): the same substitutions work
// whenever (m+1)/n (case 1) or (m+1)/n + p/q (case 2) is an
// integer. Closes e.g. (1+x^(1/4))^(1/3)/sqrt(x),
// (1-2*x^(1/3))^(3/4)/x, x/(3-2*sqrt(x))^(3/4),
// (2*sqrt(x)-1)^(5/4)/x^2, 1/(x^2*(1-3/x)^(4/3)).
// Domain/branch: x > 0 for fractional m/n (x != 0 otherwise),
// and wherever the integrand is real.
// With u = A + B*x^n and t = u^(1/q): x^m dx =
// ((u-A)/B)^k du/(n*B), k = (m+1)/n - 1, so the integral is
// rational in t: cf*Q/(n*B)*B^(-k) * int (t^q-A)^k t^(p+q-1) dt
// via ratIntegrateT (or a polynomial when k >= 0 and p+q-1 >= 0),
// t substituted back (t^n rewritten as u^(n/q)*t^(n mod q)).
// Closes e.g. x^6/(x^7+1)^(5/3), (x^7+1)^(2/3)/x^8,
// 1/(x*(x^2-2)^(5/2)), (x^2-10)^(5/2)/x, x^3*(1+x^2)^(9/14),
// x^5/(x^2-4)^(13/6). Domain/branch: wherever the integrand is
// real (even q needs A+B*x^n >= 0; odd q uses the real-root
// Pow/Cbrt); at poles returns the antiderivative difference,
// as elsewhere. Guards: n <= 12, |m| <= 24, |k| <= 6,
// |p| <= 24, q <= 16, final degrees <= 25/21 (64 if polynomial).
template <typename TT> inline Id Engine::binomDiffAntiderT(Id i) {
    auto ratExp = [](long double ev, int& p, int& q) -> bool {
        for (int qq = 2; qq <= 16; ++qq) {
            const long double pp = roundl(ev * qq);
            if (fabsl(ev - pp / qq) <= 1e-12L * std::max(1.0L, fabsl(ev))) {
                if (fabsl(pp) > 24.0L || pp == 0.0L) return false;
                p = static_cast<int>(pp); q = qq;
                const int g = std::gcd(p < 0 ? -p : p, q);
                if (g > 1) { p /= g; q /= g; }
                return q >= 2;
            }
        }
        return false;
    };
    auto ratExpAny = [](long double ev, int& p, int& q) -> bool {
        for (int qq = 1; qq <= 12; ++qq) {
            const long double pp = roundl(ev * qq);
            if (fabsl(ev - pp / qq) <= 1e-12L * std::max(1.0L, fabsl(ev))) {
                if (fabsl(pp) > 288.0L) return false;
                p = static_cast<int>(pp); q = qq;
                const int g = std::gcd(p < 0 ? -p : p, q);
                if (g > 1) { p /= g; q /= g; }
                return true;
            }
        }
        return false;
    };
    TT cf = TT(1);
    int mNum = 0, mDen = 1;
    auto addM = [&](int p, int q) -> bool {
        const int np = mNum * q + p * mDen, nq = mDen * q;
        if (nq > 144) return false;
        const int g = std::gcd(np < 0 ? -np : np, nq);
        mNum = np / g; mDen = nq / g;
        return mDen <= 12;
    };
    Id baseNode = NIL;
    int P = 0, Q = 1;
    std::function<bool(Id, int, int, int)> setAtom = [&](Id base, int p, int q, int sign) -> bool {
        if (baseNode == NIL) { baseNode = base; P = sign * p; Q = q; return true; }
        if (base != baseNode) return false;
        const int np = P * q + sign * p * Q, nq = Q * q;
        if (nq > 16 || np == 0) return false;
        const int g = std::gcd(np < 0 ? -np : np, nq);
        P = np / g; Q = nq / g;
        return Q >= 2;
    };
    std::function<bool(Id, int, int)> collect = [&](Id f, int sign, int depth) -> bool {
        if (depth > 20) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L) return false;
            cf *= sign > 0 ? static_cast<TT>(v) : TT(1) / static_cast<TT>(v);
            return true;
        }
        switch (fn.op) {
            case Op::Mul: return collect(fn.a, sign, depth + 1) && collect(fn.b, sign, depth + 1);
            case Op::Div: return collect(fn.a, sign, depth + 1) && collect(fn.b, -sign, depth + 1);
            case Op::Neg: cf = -cf; return collect(fn.a, sign, depth + 1);
            case Op::Var: return addM(sign, 1);
            case Op::Sqrt:
                if (t[fn.a].op == Op::Var) return addM(sign, 2);
                return setAtom(fn.a, 1, 2, sign);
            case Op::Cbrt:
                if (t[fn.a].op == Op::Var) return addM(sign, 3);
                return setAtom(fn.a, 1, 3, sign);
            case Op::PowI: {
                const Node an = t[fn.a];
                if (an.op == Op::Var) return addM(sign * fn.n, 1);
                if (an.op == Op::Sqrt && t[an.a].op == Op::Var)
                    return addM(sign * fn.n, 2);
                if (an.op == Op::Cbrt && t[an.a].op == Op::Var)
                    return addM(sign * fn.n, 3);
                if (an.op == Op::Sqrt) return setAtom(an.a, fn.n, 2, sign);
                if (an.op == Op::Cbrt) return setAtom(an.a, fn.n, 3, sign);
                if (an.op == Op::Pow && !t[an.b].hasX) {
                    int p, q;
                    if (t[an.a].op == Op::Var) {
                        if (ratExpAny(evalAtL(an.b, 0.37L), p, q))
                            return addM(sign * fn.n * p, q);
                        return false;
                    }
                    if (ratExp(evalAtL(an.b, 0.37L), p, q))
                        return setAtom(an.a, p * fn.n, q, sign);
                }
                return false;
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = evalAtL(fn.b, 0.37L);
                if (t[fn.a].op == Op::Var) {
                    int p, q;
                    if (!ratExpAny(ev, p, q)) return false;
                    return addM(sign * p, q);
                }
                if ((t[fn.a].op == Op::Sqrt || t[fn.a].op == Op::Cbrt) &&
                    t[t[fn.a].a].op == Op::Var) {
                    int p, q;
                    if (!ratExpAny(ev, p, q)) return false;
                    return addM(sign * p, q * (t[fn.a].op == Op::Sqrt ? 2 : 3));
                }
                int p, q;
                if (!ratExp(ev, p, q)) return false;
                return setAtom(fn.a, p, q, sign);
            }
            default: return false;
        }
    };
    if (!collect(i, 1, 0) || baseNode == NIL) return NIL;
    if (mNum < -24 * mDen || mNum > 24 * mDen) return NIL;
    // base = A + B*x^n
    TT A = TT(0), B = TT(0);
    int nNum = 0, nDen = 1;
    auto setN = [&](int p, int q, TT sgn) -> bool {
        if (p == 0) return false;
        const int g = std::gcd(p < 0 ? -p : p, q);
        p /= g; q /= g;
        if (nNum != 0 && (p != nNum || q != nDen)) return false;
        nNum = p; nDen = q; B += sgn;
        return true;
    };
    std::function<bool(Id, int&, int&)> termExp = [&](Id g, int& p, int& q) -> bool {
        const Node gn = t[g];
        switch (gn.op) {
            case Op::Var: p = 1; q = 1; return true;
            case Op::Sqrt:
                if (t[gn.a].op != Op::Var) return false;
                p = 1; q = 2; return true;
            case Op::Cbrt:
                if (t[gn.a].op != Op::Var) return false;
                p = 1; q = 3; return true;
            case Op::PowI: {
                int p0, q0;
                if (!termExp(gn.a, p0, q0)) return false;
                p = p0 * gn.n; q = q0;
                const int gg = std::gcd(p < 0 ? -p : p, q);
                if (gg > 1) { p /= gg; q /= gg; }
                return true;
            }
            case Op::Pow:
                if (t[gn.a].op != Op::Var || t[gn.b].hasX) return false;
                return ratExpAny(evalAtL(gn.b, 0.37L), p, q);
            default: return false;
        }
    };
    std::function<bool(Id, TT, int)> parseBase = [&](Id g, TT sgn, int depth) -> bool {
        if (depth > 20) return false;
        const Node gn = t[g];
        if (!gn.hasX) {
            const long double v = evalAtL(g, 0.37L);
            if (!std::isfinite(static_cast<double>(v))) return false;
            A += sgn * static_cast<TT>(v);
            return true;
        }
        switch (gn.op) {
            case Op::Add: return parseBase(gn.a, sgn, depth + 1) && parseBase(gn.b, sgn, depth + 1);
            case Op::Sub: return parseBase(gn.a, sgn, depth + 1) && parseBase(gn.b, -sgn, depth + 1);
            case Op::Neg: return parseBase(gn.a, -sgn, depth + 1);
            case Op::Var: return setN(1, 1, sgn);
            case Op::Sqrt:
            case Op::Cbrt:
            case Op::PowI:
            case Op::Pow: {
                int p, q;
                if (!termExp(g, p, q)) return false;
                return setN(p, q, sgn);
            }
            case Op::Div: {
                int p, q;
                if (!t[gn.a].hasX && termExp(gn.b, p, q)) {
                    const long double cv = evalAtL(gn.a, 0.37L);
                    if (!std::isfinite(static_cast<double>(cv)) || cv == 0.0L)
                        return false;
                    return setN(-p, q, sgn * static_cast<TT>(cv));
                }
                if (!t[gn.b].hasX && termExp(gn.a, p, q)) {
                    const long double cv = evalAtL(gn.b, 0.37L);
                    if (!std::isfinite(static_cast<double>(cv)) || cv == 0.0L)
                        return false;
                    return setN(p, q, sgn / static_cast<TT>(cv));
                }
                return false;
            }
            case Op::Mul: {
                for (int s2 = 0; s2 < 2; ++s2) {
                    const Id u = s2 == 0 ? gn.a : gn.b, v = s2 == 0 ? gn.b : gn.a;
                    if (t[u].hasX) continue;
                    const long double cv = evalAtL(u, 0.37L);
                    if (!std::isfinite(static_cast<double>(cv)) || cv == 0.0L) return false;
                    const TT saveB = B;
                    const int saveNNum = nNum, saveNDen = nDen;
                    if (parseBase(v, sgn * static_cast<TT>(cv), depth + 1)) return true;
                    B = saveB; nNum = saveNNum; nDen = saveNDen;
                }
                return false;
            }
            default: return false;
        }
    };
    if (!parseBase(baseNode, TT(1), 0) || nNum == 0 ||
        nNum < -12 * nDen || nNum > 12 * nDen || nDen > 12 ||
        A == TT(0) || B == TT(0))
        return NIL;
    // Case 1 (round 374): (m+1) % n == 0, k = (m+1)/n - 1.
    // Case 2 (round 378): s = (m+1)/n + P/Q an integer; with
    // t^Q = (A+B*x^n)/x^n the integral is
    // -(cf*Q*A^s/n) * int t^(P+Q-1)/(t^Q-B)^(s+1) dt.
    // Domain/branch: x != 0 and wherever the integrand is real
    // (even Q needs (A+B*x^n)/x^n >= 0 for the real t).
    // (m+1)/n as a fraction rNum/rDen.
    const int rNum = (mNum + mDen) * nDen, rDen = mDen * nNum;
    const bool case1 = rNum % rDen == 0;
    const int sNum = rNum * Q + P * rDen, sDen = rDen * Q;
    const bool case2 = !case1 && sNum % sDen == 0;
    if (!case1 && !case2) return NIL;
    const int k = case1 ? rNum / rDen - 1 : sNum / sDen;
    if (k < -6 || k > 6) return NIL;
    const int e = P + Q - 1;
    using Poly = std::vector<TT>;
    auto mulP = [](const Poly& p, const Poly& q) {
        Poly out(p.size() + q.size() - 1, TT(0));
        for (std::size_t x = 0; x < p.size(); ++x)
            for (std::size_t y = 0; y < q.size(); ++y) out[x + y] += p[x] * q[y];
        return out;
    };
    Poly N{TT(1)}, D{TT(1)};
    if (e > 0) { N.assign(static_cast<std::size_t>(e) + 1, TT(0)); N[static_cast<std::size_t>(e)] = TT(1); }
    if (e < 0) { D.assign(static_cast<std::size_t>(-e) + 1, TT(0)); D[static_cast<std::size_t>(-e)] = TT(1); }
    Poly tqA(static_cast<std::size_t>(Q) + 1, TT(0));
    tqA[0] = case1 ? -A : -B; tqA[static_cast<std::size_t>(Q)] = TT(1);
    if (case1) {
        for (int j = 0; j < k; ++j) N = mulP(N, tqA);
        for (int j = 0; j < -k; ++j) D = mulP(D, tqA);
    } else {
        for (int j = 0; j < k + 1; ++j) D = mulP(D, tqA);
        for (int j = 0; j < -(k + 1); ++j) N = mulP(N, tqA);
    }
    if (N.size() > (D.size() == 1 ? 64u : 25u) || D.size() > 21) return NIL;
    Id G;
    if (D.size() == 1) {
        Poly Nc = N;
        for (TT& v : Nc) v /= D[0];
        G = fromCoefT<TT>(Nc, 1);
    } else {
        G = ratIntegrateT<TT>(N, D);
    }
    if (G == NIL) return NIL;
    Id xPowN;
    if (nDen == 1 && nNum > 0) xPowN = ipw(X, nNum);
    else if (nNum == 1 && nDen == 2) xPowN = mk(Op::Sqrt, X);
    else if (nNum == 1 && nDen == 3) xPowN = mk(Op::Cbrt, X);
    else xPowN = mk(Op::Pow, X, cst((long double)nNum / (long double)nDen));
    const Id tBase = case1 ? baseNode : mk(Op::Div, baseNode, xPowN);
    const Id tNode = Q == 2 ? mk(Op::Sqrt, tBase)
                   : Q == 3 ? mk(Op::Cbrt, tBase)
                            : mk(Op::Pow, tBase, cst(1.0L / (long double)Q));
    std::unordered_map<Id, Id> memo;
    std::function<Id(Id)> subst = [&](Id f) -> Id {
        if (!t[f].hasX) return f;
        if (t[f].op == Op::Var) return tNode;
        if (auto it = memo.find(f); it != memo.end()) return it->second;
        const Node nd = t[f];
        Id res;
        if (nd.op == Op::PowI && t[nd.a].op == Op::Var && nd.n >= Q) {
            res = ipw(tBase, nd.n / Q);
            const int rem = nd.n % Q;
            if (rem) res = mul(res, ipw(tNode, rem));
        } else if (nd.op == Op::PowI) {
            res = mk(Op::PowI, subst(nd.a), 0, 0, nd.n);
        } else if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                   nd.op == Op::Div || nd.op == Op::Pow) {
            res = mk(nd.op, subst(nd.a), subst(nd.b));
        } else if (nd.op == Op::Int) {
            return NIL;
        } else {
            res = mk(nd.op, subst(nd.a));
        }
        memo[f] = res;
        return res;
    };
    const Id res = subst(G);
    if (res == NIL) return NIL;
    const TT nTT = TT(nNum) / TT(nDen);
    TT gain;
    if (case1) {
        gain = cf * TT(Q) / (nTT * B);
        for (int j = 0; j < k; ++j) gain /= B;
        for (int j = 0; j < -k; ++j) gain *= B;
    } else {
        gain = -cf * TT(Q) / nTT;
        for (int j = 0; j < k; ++j) gain *= A;
        for (int j = 0; j < -k; ++j) gain /= A;
    }
    return mul(cst(static_cast<long double>(gain)), res);
}

// Round 386 (integration, madrugada 12/12, part 49): half-angle
// powers cf * (A + B*trig(L))^(k/2), trig in {sin,cos},
// L = a*x+b (a != 0), A > 0, |B| = A, k odd, |k| <= 5.
// A(1+cos L) = 2A cos(L/2)^2, A(1-cos L) = 2A sin(L/2)^2,
// A(1+sin L) = 2A cos(L/2-pi/4)^2, A(1-sin L) = 2A sin(pi/4-L/2)^2,
// so with v = L/2 (cos) or L/2-pi/4 (sin) the integral is
// cf*(2A)^(k/2)*(2/a) * int cos(v)^k dv or int sin(v)^k dv,
// elementary for odd k (sec/csc reductions for k < 0).
// Closes e.g. sqrt(1+sin(2x)), sqrt(1-sin(2x)), 1/sqrt(1+cos(2x)),
// 1/sqrt(1-cos(2x)), 1/(1-cos(3x))^(3/2), (1-sin(2x/3))^(5/2).
// Domain/branch: the |cos(v)|/|sin(v)| from (w^2)^(k/2) is dropped,
// so the form is valid where cos(v) > 0 (cos case) or sin(v) > 0
// (sin case); at poles returns the antiderivative difference,
// as elsewhere.
template <typename TT> inline Id Engine::halfTrigPowAntiderT(Id i) {
    TT cf = TT(1);
    Id baseNode = NIL;
    int e2 = 0;
    auto setAtom = [&](Id base, int de2) -> bool {
        if (baseNode == NIL) { baseNode = base; e2 = de2; return true; }
        if (base != baseNode) return false;
        e2 += de2;
        return e2 != 0 && e2 >= -5 && e2 <= 5;
    };
    auto halfOdd = [](long double ev, int& out) -> bool {
        const long double v = 2.0L * ev;
        const long double r = roundl(v);
        if (fabsl(v - r) > 1e-12L * std::max(1.0L, fabsl(v))) return false;
        out = static_cast<int>(r);
        return out != 0 && (out & 1) != 0 && out >= -5 && out <= 5;
    };
    std::function<bool(Id, int, int)> collect = [&](Id f, int sign, int depth) -> bool {
        if (depth > 20) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L) return false;
            cf *= sign > 0 ? static_cast<TT>(v) : TT(1) / static_cast<TT>(v);
            return true;
        }
        switch (fn.op) {
            case Op::Mul: return collect(fn.a, sign, depth + 1) && collect(fn.b, sign, depth + 1);
            case Op::Div: return collect(fn.a, sign, depth + 1) && collect(fn.b, -sign, depth + 1);
            case Op::Neg: cf = -cf; return collect(fn.a, sign, depth + 1);
            case Op::Sqrt: return setAtom(fn.a, sign);
            case Op::PowI: {
                const Node an = t[fn.a];
                if (an.op == Op::Sqrt) return setAtom(an.a, sign * fn.n);
                if (an.op == Op::Pow && !t[an.b].hasX) {
                    int h;
                    if (halfOdd(evalAtL(an.b, 0.37L) * fn.n, h))
                        return setAtom(an.a, sign * h);
                }
                return false;
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = evalAtL(fn.b, 0.37L);
                if (t[fn.a].op == Op::Sqrt) {
                    const long double r = roundl(ev);
                    if (fabsl(ev - r) > 1e-12L) return false;
                    return setAtom(t[fn.a].a, sign * static_cast<int>(r));
                }
                int h;
                if (!halfOdd(ev, h)) return false;
                return setAtom(fn.a, sign * h);
            }
            default: return false;
        }
    };
    if (!collect(i, 1, 0) || baseNode == NIL) return NIL;
    if (e2 == 0 || (e2 & 1) == 0 || e2 < -5 || e2 > 5) return NIL;
    // base = A + B*trig(L), single trig leaf
    TT A = TT(0), B = TT(0);
    Op trigOp = Op::Sin;
    Id trigArg = NIL;
    std::function<bool(Id, TT, int)> parseBase = [&](Id g, TT sgn, int depth) -> bool {
        if (depth > 20) return false;
        const Node gn = t[g];
        if (!gn.hasX) {
            const long double v = evalAtL(g, 0.37L);
            if (!std::isfinite(static_cast<double>(v))) return false;
            A += sgn * static_cast<TT>(v);
            return true;
        }
        switch (gn.op) {
            case Op::Add: return parseBase(gn.a, sgn, depth + 1) && parseBase(gn.b, sgn, depth + 1);
            case Op::Sub: return parseBase(gn.a, sgn, depth + 1) && parseBase(gn.b, -sgn, depth + 1);
            case Op::Neg: return parseBase(gn.a, -sgn, depth + 1);
            case Op::Sin: case Op::Cos: {
                if (trigArg == NIL) { trigOp = gn.op; trigArg = gn.a; }
                else if (gn.op != trigOp || gn.a != trigArg) return false;
                B += sgn;
                return true;
            }
            case Op::Mul: {
                for (int s2 = 0; s2 < 2; ++s2) {
                    const Id u = s2 == 0 ? gn.a : gn.b, v = s2 == 0 ? gn.b : gn.a;
                    if (t[u].hasX) continue;
                    const long double cv = evalAtL(u, 0.37L);
                    if (!std::isfinite(static_cast<double>(cv)) || cv == 0.0L) return false;
                    const TT saveA = A, saveB = B;
                    const Id saveArg = trigArg; const Op saveOp = trigOp;
                    if (parseBase(v, sgn * static_cast<TT>(cv), depth + 1)) return true;
                    A = saveA; B = saveB; trigArg = saveArg; trigOp = saveOp;
                }
                return false;
            }
            case Op::Div: {
                if (t[gn.b].hasX) return false;
                const long double cv = evalAtL(gn.b, 0.37L);
                if (!std::isfinite(static_cast<double>(cv)) || cv == 0.0L) return false;
                return parseBase(gn.a, sgn / static_cast<TT>(cv), depth + 1);
            }
            default: return false;
        }
    };
    if (!parseBase(baseNode, TT(1), 0) || trigArg == NIL) return NIL;
    if (A <= TT(0) || B == TT(0)) return NIL;
    const long double aLd = static_cast<long double>(A), bLd = static_cast<long double>(B);
    if (fabsl(fabsl(bLd) - aLd) > 1e-12L * aLd) return NIL;
    TT aL, bL;
    if (!linT<TT>(trigArg, aL, bL) || aL == TT(0)) return NIL;
    const bool useCos = B > TT(0);
    const long double shift = trigOp == Op::Sin ? acosl(-1.0L) / 4.0L : 0.0L;
    // sin with B < 0: use v = pi/4 - L/2 (same sin(v)^2) so that
    // sin(v) > 0 near L = 0, at the cost of a sign in the gain.
    const bool flip = trigOp == Op::Sin && B < TT(0);
    const Id v = flip ? linNodeT<TT>(-aL / TT(2),
                                     static_cast<TT>(shift) - bL / TT(2))
                      : linNodeT<TT>(aL / TT(2),
                                     bL / TT(2) - static_cast<TT>(shift));
    const Id sinV = mk(Op::Sin, v), cosV = mk(Op::Cos, v);
    Id F = NIL;
    if (useCos) {
        const Id secV = dv(cst(1.0L), cosV), tanV = mk(Op::Tan, v);
        const Id lnST = mk(Op::Ln, mk(Op::Abs, add(secV, tanV)));
        switch (e2) {
            case 1: F = sinV; break;
            case 3: F = sub(sinV, mul(cst(1.0L / 3.0L), ipw(sinV, 3))); break;
            case 5: F = add(sub(sinV, mul(cst(2.0L / 3.0L), ipw(sinV, 3))),
                            mul(cst(1.0L / 5.0L), ipw(sinV, 5))); break;
            case -1: F = lnST; break;
            case -3: F = mul(cst(0.5L), add(mul(secV, tanV), lnST)); break;
            case -5: F = add(add(mul(cst(0.25L), mul(ipw(secV, 3), tanV)),
                                 mul(cst(3.0L / 8.0L), mul(secV, tanV))),
                             mul(cst(3.0L / 8.0L), lnST)); break;
            default: return NIL;
        }
    } else {
        const Id cscV = dv(cst(1.0L), sinV), cotV = dv(cosV, sinV);
        const Id lnCC = mk(Op::Ln, mk(Op::Abs, sub(cscV, cotV)));
        switch (e2) {
            case 1: F = ng(cosV); break;
            case 3: F = add(ng(cosV), mul(cst(1.0L / 3.0L), ipw(cosV, 3))); break;
            case 5: F = sub(add(ng(cosV), mul(cst(2.0L / 3.0L), ipw(cosV, 3))),
                            mul(cst(1.0L / 5.0L), ipw(cosV, 5))); break;
            case -1: F = lnCC; break;
            case -3: F = add(mul(cst(-0.5L), mul(cscV, cotV)),
                             mul(cst(0.5L), lnCC)); break;
            case -5: F = add(add(mul(cst(-0.25L), mul(ipw(cscV, 3), cotV)),
                                 mul(cst(-3.0L / 8.0L), mul(cscV, cotV))),
                             mul(cst(3.0L / 8.0L), lnCC)); break;
            default: return NIL;
        }
    }
    const long double gain = (flip ? -1.0L : 1.0L) *
        static_cast<long double>(cf) *
        powl(2.0L * aLd, static_cast<long double>(e2) / 2.0L) *
        2.0L / static_cast<long double>(aL);
    if (!std::isfinite(static_cast<double>(gain)) || gain == 0.0L) return NIL;
    return mul(cst(gain), F);
}

// Round 385 (integration, madrugada 12/12, part 48):
// cf * tan(L) * (A + B*tan(L)^2)^(p/q), L = a*x+b (a != 0),
// A,B != 0, q >= 2. With u = cos(L): tan(L) dx = -du/(a*u) and
// A + B*tan(L)^2 = (B + (A-B)*u^2)/u^2, so the integral is
// -(cf/a) * int u^(-1-2p/q) * (B + (A-B)*u^2)^(p/q) du, a
// Chebyshev binomial differential (round 374/378/379, case 2
// with s = 0 always) delegated on a synthetic node, then
// substX back with u = cos(L). A == B is the sec^2 case,
// done directly. Closes e.g. tan(x)/(1+5*tan(x)^2)^(5/2),
// (1+5*tan(x)^2)^(5/2)*tan(x), tan(x)/(8+27*tan(x)^2)^(1/3),
// (1-7*tan(x)^2)^(2/3)*tan(x).
// Domain/branch: cos(L) > 0 and A + B*tan(L)^2 > 0 (the
// u^(-2p/q) factor drops the |cos(L)| of (1/cos(L)^2)^(p/q));
// at poles returns the antiderivative difference, as elsewhere.
template <typename TT> inline Id Engine::tanQuadFracPowAntiderT(Id i) {
    TT cf = TT(1);
    Id tanNode = NIL, baseNode = NIL;
    int P = 0, Q = 1;
    auto setAtom = [&](Id base, int p, int q, int sign) -> bool {
        if (baseNode == NIL) { baseNode = base; P = sign * p; Q = q; return true; }
        if (base != baseNode) return false;
        const int np = P * q + sign * p * Q, nq = Q * q;
        if (nq > 16 || np == 0) return false;
        const int g = std::gcd(np < 0 ? -np : np, nq);
        P = np / g; Q = nq / g;
        return Q >= 2;
    };
    auto ratExp = [](long double ev, int& p, int& q) -> bool {
        for (int qq = 2; qq <= 16; ++qq) {
            const long double pp = roundl(ev * qq);
            if (fabsl(ev - pp / qq) <= 1e-12L * std::max(1.0L, fabsl(ev))) {
                if (fabsl(pp) > 24.0L || pp == 0.0L) return false;
                p = static_cast<int>(pp); q = qq;
                const int g = std::gcd(p < 0 ? -p : p, q);
                if (g > 1) { p /= g; q /= g; }
                return q >= 2;
            }
        }
        return false;
    };
    std::function<bool(Id, int, int)> collect = [&](Id f, int sign, int depth) -> bool {
        if (depth > 20) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L) return false;
            cf *= sign > 0 ? static_cast<TT>(v) : TT(1) / static_cast<TT>(v);
            return true;
        }
        switch (fn.op) {
            case Op::Mul: return collect(fn.a, sign, depth + 1) && collect(fn.b, sign, depth + 1);
            case Op::Div: return collect(fn.a, sign, depth + 1) && collect(fn.b, -sign, depth + 1);
            case Op::Neg: cf = -cf; return collect(fn.a, sign, depth + 1);
            case Op::Tan:
                if (sign > 0 && tanNode == NIL) { tanNode = f; return true; }
                return false;
            case Op::Sqrt: return setAtom(fn.a, 1, 2, sign);
            case Op::Cbrt: return setAtom(fn.a, 1, 3, sign);
            case Op::PowI: {
                const Node an = t[fn.a];
                if (an.op == Op::Sqrt) return setAtom(an.a, fn.n, 2, sign);
                if (an.op == Op::Cbrt) return setAtom(an.a, fn.n, 3, sign);
                if (an.op == Op::Pow && !t[an.b].hasX) {
                    int p, q;
                    if (ratExp(evalAtL(an.b, 0.37L), p, q))
                        return setAtom(an.a, p * fn.n, q, sign);
                }
                return false;
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                int p, q;
                if (!ratExp(evalAtL(fn.b, 0.37L), p, q)) return false;
                return setAtom(fn.a, p, q, sign);
            }
            default: return false;
        }
    };
    if (!collect(i, 1, 0) || tanNode == NIL || baseNode == NIL) return NIL;
    TT aL, bL;
    if (!linT<TT>(t[tanNode].a, aL, bL) || aL == TT(0)) return NIL;
    // base = A + B*tan(L)^2
    TT A = TT(0), B = TT(0);
    std::function<bool(Id, TT, int)> parseBase = [&](Id g, TT sgn, int depth) -> bool {
        if (depth > 20) return false;
        const Node gn = t[g];
        if (!gn.hasX) {
            const long double v = evalAtL(g, 0.37L);
            if (!std::isfinite(static_cast<double>(v))) return false;
            A += sgn * static_cast<TT>(v);
            return true;
        }
        switch (gn.op) {
            case Op::Add: return parseBase(gn.a, sgn, depth + 1) && parseBase(gn.b, sgn, depth + 1);
            case Op::Sub: return parseBase(gn.a, sgn, depth + 1) && parseBase(gn.b, -sgn, depth + 1);
            case Op::Neg: return parseBase(gn.a, -sgn, depth + 1);
            case Op::PowI: {
                if (gn.n != 2 || t[gn.a].op != Op::Tan) return false;
                TT a2, b2;
                if (!linT<TT>(t[gn.a].a, a2, b2) || a2 != aL || b2 != bL) return false;
                B += sgn;
                return true;
            }
            case Op::Pow: {
                if (t[gn.b].hasX || evalAtL(gn.b, 0.37L) != 2.0L ||
                    t[gn.a].op != Op::Tan) return false;
                TT a2, b2;
                if (!linT<TT>(t[gn.a].a, a2, b2) || a2 != aL || b2 != bL) return false;
                B += sgn;
                return true;
            }
            case Op::Mul: {
                for (int s2 = 0; s2 < 2; ++s2) {
                    const Id u = s2 == 0 ? gn.a : gn.b, v = s2 == 0 ? gn.b : gn.a;
                    if (t[u].hasX) continue;
                    const long double cv = evalAtL(u, 0.37L);
                    if (!std::isfinite(static_cast<double>(cv)) || cv == 0.0L) return false;
                    const TT saveA = A, saveB = B;
                    if (parseBase(v, sgn * static_cast<TT>(cv), depth + 1)) return true;
                    A = saveA; B = saveB;
                }
                return false;
            }
            case Op::Div: {
                if (t[gn.b].hasX) return false;
                const long double cv = evalAtL(gn.b, 0.37L);
                if (!std::isfinite(static_cast<double>(cv)) || cv == 0.0L) return false;
                return parseBase(gn.a, sgn / static_cast<TT>(cv), depth + 1);
            }
            default: return false;
        }
    };
    if (!parseBase(baseNode, TT(1), 0) || A == TT(0) || B == TT(0)) return NIL;
    const long double r = (long double)P / (long double)Q;
    const Id cosL = mk(Op::Cos, linNodeT<TT>(aL, bL));
    if (A == B) {  // cf*tan(L)*(A*sec(L)^2)^(p/q), A > 0
        if (A < TT(0)) return NIL;
        const TT gain = cf * static_cast<TT>(powl(static_cast<long double>(A), r)) /
                        (aL * TT(2) * static_cast<TT>(r));
        return mul(cst(static_cast<long double>(gain)),
                   mk(Op::Pow, cosL, cst(-2.0L * r)));
    }
    const Id synthBase = add(cst(static_cast<long double>(B)),
                             mul(cst(static_cast<long double>(A - B)), ipw(X, 2)));
    const Id synth = mul(mk(Op::Pow, X, cst(-1.0L - 2.0L * r)),
                         mk(Op::Pow, synthBase, cst(r)));
    const Id G = binomDiffAntiderT<TT>(synth);
    if (G == NIL) return NIL;
    std::unordered_map<Id, Id> memo;
    const Id res = substX(G, cosL, memo);
    if (res == NIL) return NIL;
    return mul(cst(static_cast<long double>(-cf / aL)), res);
}


// Round 387 (integration, madrugada 12/12, part 50):
// cf * sin(L)*cos(L) * (A + B*T(L)^2)^(p/q) and the sin(2L)
// variant, T = sin or cos, L = a*x+b (a != 0), B != 0, q >= 2.
// With S = T(L)^2, dS = +/-2a*sin(L)*cos(L) dx = +/-a*sin(2L) dx
// (+ for T=sin, - for T=cos), so the integral is elementary:
// gain * (A+B*S)^(p/q+1)/(B*(p/q+1)). Closes e.g.
// sin(2x)/(4-4*sin(x)^2)^(1/3) (Timofeev) and
// sin(x)*cos(x)/(1+sin(x)^2)^(1/3). Half-integer exponents were
// already covered by round 373 (called earlier); this adds the
// other denominators. Domain/branch: A + B*T(L)^2 > 0; at poles
// returns the antiderivative difference, as elsewhere.
template <typename TT> inline Id Engine::sinCosQuadFracPowAntiderT(Id i) {
    TT cf = TT(1);
    Id baseNode = NIL, sinNode = NIL, cosNode = NIL;
    int P = 0, Q = 1, nSin = 0, nCos = 0;
    auto setAtom = [&](Id base, int p, int q, int sign) -> bool {
        if (baseNode == NIL) { baseNode = base; P = sign * p; Q = q; return true; }
        if (base != baseNode) return false;
        const int np = P * q + sign * p * Q, nq = Q * q;
        if (nq > 16 || np == 0) return false;
        const int g = std::gcd(np < 0 ? -np : np, nq);
        P = np / g; Q = nq / g;
        return Q >= 2;
    };
    auto ratExp = [](long double ev, int& p, int& q) -> bool {
        for (int qq = 2; qq <= 16; ++qq) {
            const long double pp = roundl(ev * qq);
            if (fabsl(ev - pp / qq) <= 1e-12L * std::max(1.0L, fabsl(ev))) {
                if (fabsl(pp) > 24.0L || pp == 0.0L) return false;
                p = static_cast<int>(pp); q = qq;
                const int g = std::gcd(p < 0 ? -p : p, q);
                if (g > 1) { p /= g; q /= g; }
                return q >= 2;
            }
        }
        return false;
    };
    std::function<bool(Id, int, int)> collect = [&](Id f, int sign, int depth) -> bool {
        if (depth > 20) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L) return false;
            cf *= sign > 0 ? static_cast<TT>(v) : TT(1) / static_cast<TT>(v);
            return true;
        }
        switch (fn.op) {
            case Op::Mul: return collect(fn.a, sign, depth + 1) && collect(fn.b, sign, depth + 1);
            case Op::Div: return collect(fn.a, sign, depth + 1) && collect(fn.b, -sign, depth + 1);
            case Op::Neg: cf = -cf; return collect(fn.a, sign, depth + 1);
            case Op::Sin:
                if (sign < 0 || ++nSin > 1) return false;
                sinNode = f; return true;
            case Op::Cos:
                if (sign < 0 || ++nCos > 1) return false;
                cosNode = f; return true;
            case Op::Sqrt: return setAtom(fn.a, 1, 2, sign);
            case Op::Cbrt: return setAtom(fn.a, 1, 3, sign);
            case Op::PowI: {
                const Node an = t[fn.a];
                if (fn.n == 1 && (an.op == Op::Sin || an.op == Op::Cos))
                    return collect(fn.a, sign, depth + 1);
                if (an.op == Op::Sqrt) return setAtom(an.a, fn.n, 2, sign);
                if (an.op == Op::Cbrt) return setAtom(an.a, fn.n, 3, sign);
                if (an.op == Op::Pow && !t[an.b].hasX) {
                    int p, q;
                    if (ratExp(evalAtL(an.b, 0.37L), p, q))
                        return setAtom(an.a, p * fn.n, q, sign);
                }
                return false;
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = evalAtL(fn.b, 0.37L);
                if (ev == 1.0L && (t[fn.a].op == Op::Sin || t[fn.a].op == Op::Cos))
                    return collect(fn.a, sign, depth + 1);
                int p, q;
                if (!ratExp(ev, p, q)) return false;
                return setAtom(fn.a, p, q, sign);
            }
            default: return false;
        }
    };
    if (!collect(i, 1, 0) || baseNode == NIL || nSin != 1 || nCos > 1) return NIL;
    // base = A + B*T(L)^2, T in {sin, cos}
    TT A = TT(0), B = TT(0), aL = TT(0), bL = TT(0);
    Op trigOp = Op::Sin;
    bool haveT = false;
    std::function<bool(Id, TT, int)> parseBase = [&](Id g, TT sgn, int depth) -> bool {
        if (depth > 20) return false;
        const Node gn = t[g];
        if (!gn.hasX) {
            const long double v = evalAtL(g, 0.37L);
            if (!std::isfinite(static_cast<double>(v))) return false;
            A += sgn * static_cast<TT>(v);
            return true;
        }
        switch (gn.op) {
            case Op::Add: return parseBase(gn.a, sgn, depth + 1) && parseBase(gn.b, sgn, depth + 1);
            case Op::Sub: return parseBase(gn.a, sgn, depth + 1) && parseBase(gn.b, -sgn, depth + 1);
            case Op::Neg: return parseBase(gn.a, -sgn, depth + 1);
            case Op::PowI: case Op::Pow: {
                const bool isPowI = gn.op == Op::PowI;
                if (isPowI ? gn.n != 2
                           : (t[gn.b].hasX || evalAtL(gn.b, 0.37L) != 2.0L))
                    return false;
                const Node an = t[gn.a];
                if (an.op != Op::Sin && an.op != Op::Cos) return false;
                TT a2, b2;
                if (!linT<TT>(an.a, a2, b2) || a2 == TT(0)) return false;
                if (!haveT) { haveT = true; trigOp = an.op; aL = a2; bL = b2; }
                else if (an.op != trigOp || a2 != aL || b2 != bL) return false;
                B += sgn;
                return true;
            }
            case Op::Mul: {
                for (int s2 = 0; s2 < 2; ++s2) {
                    const Id u = s2 == 0 ? gn.a : gn.b, v = s2 == 0 ? gn.b : gn.a;
                    if (t[u].hasX) continue;
                    const long double cv = evalAtL(u, 0.37L);
                    if (!std::isfinite(static_cast<double>(cv)) || cv == 0.0L) return false;
                    const TT saveA = A, saveB = B, saveAL = aL, saveBL = bL;
                    const bool saveHave = haveT; const Op saveOp = trigOp;
                    if (parseBase(v, sgn * static_cast<TT>(cv), depth + 1)) return true;
                    A = saveA; B = saveB; aL = saveAL; bL = saveBL;
                    haveT = saveHave; trigOp = saveOp;
                }
                return false;
            }
            case Op::Div: {
                if (t[gn.b].hasX) return false;
                const long double cv = evalAtL(gn.b, 0.37L);
                if (!std::isfinite(static_cast<double>(cv)) || cv == 0.0L) return false;
                return parseBase(gn.a, sgn / static_cast<TT>(cv), depth + 1);
            }
            default: return false;
        }
    };
    if (!parseBase(baseNode, TT(1), 0) || !haveT || B == TT(0)) return NIL;
    TT aS, bS;
    if (!linT<TT>(t[sinNode].a, aS, bS)) return NIL;
    long double denom;  // dS = signS * denom * (trig factor) dx
    if (nCos == 1) {  // sin(L)*cos(L)
        TT aC, bC;
        if (!linT<TT>(t[cosNode].a, aC, bC)) return NIL;
        if (aS != aL || bS != bL || aC != aL || bC != bL) return NIL;
        denom = 2.0L * static_cast<long double>(aL);
    } else if (aS == 2 * aL && bS == 2 * bL) {  // sin(2L)
        denom = static_cast<long double>(aL);
    } else if ((aS == 4 * aL && bS == 4 * bL) ||
               (aS == 6 * aL && bS == 6 * bL)) {
        // Round 388 (integration, madrugada 12/12, part 51):
        // sin(4L) / sin(6L) variant. With S = T(L)^2,
        // sin(2kL) = 2*sin(L)*cos(L)*F(S), k = 2,3, where
        // F = 2*(1-2S) (T=sin) or 2*(2S-1) (T=cos) for k=2 and
        // F = 3-16S+16S^2 (either T) for k=3, and
        // dS = +/-2a*sin(L)*cos(L) dx, so the integral is
        // (cf*signS/a) * int F(S)*(A+B*S)^(p/q) dS, elementary
        // by expanding F((w-A)/B)/B in w = A+B*S (r+m+1 != 0
        // since q >= 2 reduced). Closes e.g.
        // (2-3*sin(x)^2)^(3/5)*sin(4*x) (Timofeev).
        // Domain/branch: A + B*T(L)^2 > 0; at poles returns
        // the antiderivative difference, as elsewhere.
        const bool k3 = aS == 6 * aL;
        long double c[3] = {0.0L, 0.0L, 0.0L};
        int deg;
        if (k3) { c[0] = 3.0L; c[1] = -16.0L; c[2] = 16.0L; deg = 2; }
        else if (trigOp == Op::Sin) { c[0] = 2.0L; c[1] = -4.0L; deg = 1; }
        else { c[0] = -2.0L; c[1] = 4.0L; deg = 1; }
        const long double r = (long double)P / (long double)Q;
        const long double Ald = static_cast<long double>(A);
        const long double Bld = static_cast<long double>(B);
        // pw[m] = coeff of w^m in F((w-A)/B)/B
        long double pw[3] = {0.0L, 0.0L, 0.0L};
        long double binom[3][3] = {{1,0,0},{1,1,0},{1,2,1}};
        for (int j = 0; j <= deg; ++j) {
            long double Bj = 1.0L;
            for (int e = 0; e < j; ++e) Bj *= Bld;
            for (int m = 0; m <= j; ++m) {
                long double Am = 1.0L;
                for (int e = 0; e < j - m; ++e) Am *= -Ald;
                pw[m] += c[j] * binom[j][m] * Am / (Bj * Bld);
            }
        }
        const long double signS = trigOp == Op::Sin ? 1.0L : -1.0L;
        const long double gain = static_cast<long double>(cf) * signS /
            static_cast<long double>(aL);
        if (!std::isfinite(static_cast<double>(gain)) || gain == 0.0L)
            return NIL;
        Id sum = NIL;
        for (int m = 0; m <= deg; ++m) {
            if (pw[m] == 0.0L) continue;
            const long double coef = gain * pw[m] / (r + m + 1.0L);
            if (!std::isfinite(static_cast<double>(coef))) return NIL;
            const Id term = mul(cst(coef),
                                mk(Op::Pow, baseNode, cst(r + m + 1.0L)));
            sum = sum == NIL ? term : add(sum, term);
        }
        return sum;
    } else return NIL;
    const long double r = (long double)P / (long double)Q;
    const long double signS = trigOp == Op::Sin ? 1.0L : -1.0L;
    const long double gain = static_cast<long double>(cf) * signS /
        (denom * static_cast<long double>(B) * (r + 1.0L));
    if (!std::isfinite(static_cast<double>(gain)) || gain == 0.0L) return NIL;
    return mul(cst(gain), mk(Op::Pow, baseNode, cst(r + 1.0L)));
}

// Round 371 (integration, madrugada 12/12, part 34): odd polynomial
// times a half-integer power of a biquadratic,
// int cf * P(x) * (A + B x^4)^(h/2) dx, P odd (P(x) = x R(x^2),
// deg R <= 6), h odd, |h| <= 7, A,B != 0. Substitution u = x^2
// gives (cf/2) int R(u) (A + B u^2)^(h/2) du, delegated to the
// round-355 (h > 0) / round-358 (h < 0) quadratic rules on a
// synthetic node, then substX back with u = x^2 (their
// cancellation guards apply unchanged). Closes e.g.
// x/sqrt(16-x^4) = (1/2) asin(x^2/4). Domain/branch: wherever
// A + B x^4 > 0 (real sqrt in the delegated forms); at poles
// returns the antiderivative difference, as elsewhere.
template <typename TT> inline Id Engine::oddPolyQuarticSqrtAntiderT(Id i) {
    TT cf = TT(1);
    std::vector<TT> P{TT(1)};
    Id Qnode = NIL;
    int qExp2 = 0;
    bool haveQ = false;
    auto setQ = [&](int e2, Id q) -> bool {
        if (haveQ) {
            if (q != Qnode) return false;
            qExp2 += e2;
            return true;
        }
        haveQ = true; Qnode = q; qExp2 = e2; return true;
    };
    auto mulPoly = [&](Id f) -> bool {
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        if (P.size() + pc.size() - 1 > 14) return false;
        std::vector<TT> nc(P.size() + pc.size() - 1, TT(0));
        for (std::size_t j = 0; j < P.size(); ++j)
            for (std::size_t k = 0; k < pc.size(); ++k) nc[j + k] += P[j] * pc[k];
        P = std::move(nc);
        return true;
    };
    std::function<bool(Id, int, int)> collect = [&](Id f, int sgn, int depth) -> bool {
        if (depth > 20) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L) return false;
            cf *= sgn > 0 ? static_cast<TT>(v) : TT(1) / static_cast<TT>(v);
            return true;
        }
        switch (fn.op) {
            case Op::Neg: cf = -cf; return collect(fn.a, sgn, depth + 1);
            case Op::Mul: return collect(fn.a, sgn, depth + 1) && collect(fn.b, sgn, depth + 1);
            case Op::Div: return collect(fn.a, sgn, depth + 1) && collect(fn.b, -sgn, depth + 1);
            case Op::Sqrt: return setQ(sgn > 0 ? 1 : -1, fn.a);
            case Op::PowI: {
                if (t[fn.a].op == Op::Sqrt) return setQ(sgn > 0 ? fn.n : -fn.n, t[fn.a].a);
                return sgn > 0 && mulPoly(f);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = evalAtL(fn.b, 0.37L);
                if (t[fn.a].op == Op::Sqrt) {
                    const long double e2 = ev * sgn;
                    if (fabsl(e2 - roundl(e2)) > 1e-12L) return false;
                    return setQ(static_cast<int>(roundl(e2)), t[fn.a].a);
                }
                const long double e2 = 2.0L * ev * sgn;
                if (fabsl(e2 - roundl(e2)) <= 1e-12L && static_cast<long long>(roundl(e2)) % 2 != 0)
                    return setQ(static_cast<int>(roundl(e2)), fn.a);
                return sgn > 0 && mulPoly(f);
            }
            default: return sgn > 0 && mulPoly(f);
        }
    };
    if (!collect(i, 1, 0) || !haveQ) return NIL;
    if (qExp2 == 0 || qExp2 % 2 == 0 || qExp2 < -7 || qExp2 > 7) return NIL;
    TT pmax = TT(0);
    for (TT v : P) pmax = std::max(pmax, v < TT(0) ? -v : v);
    if (pmax == TT(0)) return NIL;
    std::vector<TT> R;
    for (std::size_t k = 0; k < P.size(); ++k) {
        if (k % 2 == 0) {
            if (fabsl(static_cast<long double>(P[k])) > 1e-12L * static_cast<long double>(pmax)) return NIL;
        } else R.push_back(P[k]);
    }
    if (R.empty() || R.size() > 7) return NIL;
    std::vector<TT> qc;
    if (!polyCoefT<TT>(Qnode, qc) || qc.size() > 5) return NIL;
    qc.resize(5, TT(0));
    TT qmax = TT(0);
    for (TT v : qc) qmax = std::max(qmax, v < TT(0) ? -v : v);
    if (qmax == TT(0)) return NIL;
    for (int k = 1; k <= 3; ++k)
        if (fabsl(static_cast<long double>(qc[k])) > 1e-12L * static_cast<long double>(qmax)) return NIL;
    const TT A = qc[0], B = qc[4];
    if (A == TT(0) || B == TT(0)) return NIL;
    const Id Rnode = fromCoefT<TT>(R, 0);
    const Id quad = add(cst(static_cast<long double>(A)),
                        mul(cst(static_cast<long double>(B)), ipw(X, 2)));
    const Id sq = mk(Op::Sqrt, quad);
    const Id synth = qExp2 > 0 ? mul(Rnode, ipw(sq, qExp2)) : dv(Rnode, ipw(sq, -qExp2));
    const Id G = qExp2 > 0 ? polySqrtQuadAntiderT<TT>(synth)
                           : polyInvSqrtQuadAntiderT<TT>(synth);
    if (G == NIL) return NIL;
    std::unordered_map<Id, Id> memo;
    const Id res = substX(G, ipw(X, 2), memo);
    if (res == NIL) return NIL;
    return mul(cst(static_cast<long double>(cf / TT(2))), res);
}

// Round 373 (integration, madrugada 12/12, part 36):
// cf * P(sin L, cos L) * Q^(h/2), L = a*x+b (a != 0),
// Q = alpha + beta*sin^2(L) + gamma*cos^2(L) (cos(2L) included
// as cos^2-sin^2), h odd, |h| <= 7, P a polynomial in sin/cos
// of (integer) multiples of L with a sin(L) factor (all sin
// exponents odd) or a cos(L) factor (all cos exponents odd).
// Substitution u = cos(L) (resp. sin(L)): the leftover factor
// becomes P1(u) via sin^2 = 1-u^2 (resp. cos^2 = 1-u^2),
// Q becomes A + B*u^2, and sin(L) dx = -du/a (resp.
// cos(L) dx = du/a), so the integral delegates to the
// round-355 (h > 0) / round-358 (h < 0) quadratic rules on a
// synthetic node, then substX back with u = cos(L)/sin(L)
// (their cancellation guards apply unchanged). Closes e.g.
// sin(x)*(2cos^2(x)+1)^(5/2), sin(5x)/(5cos^2(x)+9sin^2(x))^(5/2),
// cos(2x)*cos(x)/(2-5sin^2(x))^(3/2), sqrt(cos(2x))*cos(x).
// Domain/branch: wherever Q > 0 (real sqrt in the delegated
// forms); at poles returns the antiderivative difference, as
// elsewhere.
template <typename TT> inline Id Engine::trigQuadPowAntiderT(Id i) {
    using PolySC = std::map<std::pair<int, int>, TT>;
    // Base linear argument L: sin/cos node with smallest |slope|.
    TT a0 = TT(0), b0 = TT(0);
    bool haveL = false;
    // Arity-aware walk with a visited set: absent children are 0
    // (not NIL) and node 0 self-references, so recursing on both
    // children unconditionally is exponential (2^depth).
    std::unordered_map<Id, char> seen;
    std::function<void(Id, int)> scan = [&](Id f, int depth) {
        if (depth > 40 || !seen.emplace(f, 1).second) return;
        const Node fn = t[f];
        if (fn.op == Op::Sin || fn.op == Op::Cos) {
            TT a, b;
            if (linT<TT>(fn.a, a, b) && a != TT(0) &&
                (!haveL || fabsl((long double)a) < fabsl((long double)a0))) {
                haveL = true; a0 = a; b0 = b;
            }
        }
        switch (fn.op) {
            case Op::Const: case Op::Var: case Op::VarY:
            case Op::VarYp: case Op::VarZ: case Op::VarU:
                return;
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
            case Op::Pow: case Op::Hypot: case Op::Atan2:
            case Op::Max: case Op::Min:
                scan(fn.a, depth + 1);
                scan(fn.b, depth + 1);
                return;
            default:
                scan(fn.a, depth + 1);
                return;
        }
    };
    scan(i, 0);
    if (!haveL) return NIL;
    auto mulSC = [](const PolySC& p, const PolySC& q, PolySC& out) -> bool {
        out.clear();
        for (const auto& [kp, vp] : p)
            for (const auto& [kq, vq] : q) {
                const int si = kp.first + kq.first, cj = kp.second + kq.second;
                if (si + cj > 10) return false;
                out[{si, cj}] += vp * vq;
            }
        for (auto it = out.begin(); it != out.end();)
            if (it->second == TT(0)) it = out.erase(it); else ++it;
        return !out.empty();
    };
    auto addSC = [](PolySC& p, const PolySC& q, TT sgn) {
        for (const auto& [k, v] : q) {
            p[k] += sgn * v;
            if (p[k] == TT(0)) p.erase(k);
        }
    };
    // Polynomial in s = sin(L), c = cos(L) for a subexpression,
    // or false. sin(kL)/cos(kL), |k| <= 8, by angle addition.
    std::function<bool(Id, PolySC&, int)> trigPoly =
        [&](Id f, PolySC& out, int depth) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite((double)v)) return false;
            out = {{{0, 0}, (TT)v}};
            return true;
        }
        switch (fn.op) {
            case Op::Neg:
                if (!trigPoly(fn.a, out, depth + 1)) return false;
                for (auto& [k, v] : out) v = -v;
                return true;
            case Op::Add: case Op::Sub: {
                PolySC q;
                if (!trigPoly(fn.a, out, depth + 1) ||
                    !trigPoly(fn.b, q, depth + 1)) return false;
                addSC(out, q, fn.op == Op::Add ? TT(1) : TT(-1));
                return !out.empty();
            }
            case Op::Mul: {
                PolySC p, q;
                return trigPoly(fn.a, p, depth + 1) &&
                       trigPoly(fn.b, q, depth + 1) && mulSC(p, q, out);
            }
            case Op::Div: {
                if (t[fn.b].hasX) return false;
                const long double v = evalAtL(fn.b, 0.37L);
                if (!std::isfinite((double)v) || v == 0.0L) return false;
                if (!trigPoly(fn.a, out, depth + 1)) return false;
                for (auto& [k, val] : out) val /= (TT)v;
                return true;
            }
            case Op::PowI: {
                if (fn.n < 0 || fn.n > 8) return false;
                PolySC base;
                if (!trigPoly(fn.a, base, depth + 1)) return false;
                out = {{{0, 0}, TT(1)}};
                for (int e = 0; e < fn.n; ++e) {
                    PolySC tmp;
                    if (!mulSC(out, base, tmp)) return false;
                    out = tmp;
                }
                return true;
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = evalAtL(fn.b, 0.37L);
                if (fabsl(ev - roundl(ev)) > 1e-12L || ev < 0 || ev > 8) return false;
                PolySC base;
                if (!trigPoly(fn.a, base, depth + 1)) return false;
                out = {{{0, 0}, TT(1)}};
                for (int e = 0; e < (int)roundl(ev); ++e) {
                    PolySC tmp;
                    if (!mulSC(out, base, tmp)) return false;
                    out = tmp;
                }
                return true;
            }
            case Op::Sin: case Op::Cos: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                const long double kr = (long double)(a / a0);
                if (fabsl(kr - roundl(kr)) > 1e-12L * std::max(1.0L, fabsl(kr)))
                    return false;
                const int k = (int)roundl(kr);
                if (k == 0 || k > 8 || k < -8) return false;
                if (fabsl((long double)(b - TT(k) * b0)) >
                    1e-12L * (1.0L + fabsl((long double)b))) return false;
                // sin(kL), cos(kL) by recurrence from (sin L, cos L)
                PolySC sn{{{1, 0}, TT(1)}}, cs{{{0, 1}, TT(1)}};
                if (k < 0) sn = {{{1, 0}, TT(-1)}};
                const int ak = k < 0 ? -k : k;
                PolySC curS = sn, curC = cs;
                if (ak == 0) { curS = {{{0, 0}, TT(0)}}; curC = {{{0, 0}, TT(1)}}; }
                for (int e = 1; e < ak; ++e) {
                    PolySC ns, nc, t1, t2;
                    // sin((e+1)L) = sin(eL)c + cos(eL)s (sign in curS)
                    if (!mulSC(curS, cs, t1) || !mulSC(curC, sn, t2)) return false;
                    ns = t1; addSC(ns, t2, TT(1));
                    if (!mulSC(curC, cs, t1) || !mulSC(curS, sn, t2)) return false;
                    nc = t1; addSC(nc, t2, TT(-1));
                    curS = ns; curC = nc;
                }
                out = fn.op == Op::Sin ? curS : curC;
                return !out.empty();
            }
            default: return false;
        }
    };
    TT cf = TT(1);
    PolySC P{{{0, 0}, TT(1)}};
    TT alpha = TT(0), beta = TT(0), gamma = TT(0);
    int h = 0;
    bool haveQ = false;
    auto setQ = [&](int e2, const PolySC& q) -> bool {
        TT al = TT(0), be = TT(0), ga = TT(0);
        for (const auto& [k, v] : q) {
            if (k == std::pair<int, int>{0, 0}) al = v;
            else if (k == std::pair<int, int>{2, 0}) be = v;
            else if (k == std::pair<int, int>{0, 2}) ga = v;
            else return false;
        }
        if (be == TT(0) && ga == TT(0)) return false;
        if (haveQ) {
            const long double tol = 1e-12L * (1.0L + fabsl((long double)al) +
                fabsl((long double)be) + fabsl((long double)ga));
            if (fabsl((long double)(al - alpha)) > tol ||
                fabsl((long double)(be - beta)) > tol ||
                fabsl((long double)(ga - gamma)) > tol) return false;
        } else {
            haveQ = true; alpha = al; beta = be; gamma = ga;
        }
        h += e2;
        return true;
    };
    std::function<bool(Id, int, int)> collect = [&](Id f, int sgn, int depth) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite((double)v) || v == 0.0L) return false;
            cf *= sgn > 0 ? (TT)v : TT(1) / (TT)v;
            return std::isfinite((double)cf) && cf != TT(0);
        }
        switch (fn.op) {
            case Op::Neg: cf = -cf; return collect(fn.a, sgn, depth + 1);
            case Op::Mul:
                return collect(fn.a, sgn, depth + 1) && collect(fn.b, sgn, depth + 1);
            case Op::Div:
                return collect(fn.a, sgn, depth + 1) && collect(fn.b, -sgn, depth + 1);
            case Op::Sqrt: {
                PolySC q;
                return trigPoly(fn.a, q, depth + 1) && setQ(sgn, q);
            }
            case Op::PowI: {
                if (t[fn.a].op == Op::Sqrt) {
                    PolySC q;
                    return trigPoly(t[fn.a].a, q, depth + 1) && setQ(sgn * fn.n, q);
                }
                if (sgn < 0) return false;
                PolySC p, tmp;
                return trigPoly(f, p, depth + 1) && mulSC(P, p, tmp) &&
                       (P = tmp, true);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = evalAtL(fn.b, 0.37L);
                const long double e2d = 2.0L * ev * sgn;
                if (fabsl(e2d - roundl(e2d)) <= 1e-12L &&
                    ((long long)roundl(e2d) % 2 != 0)) {
                    PolySC q;
                    const Id base = t[fn.a].op == Op::Sqrt ? t[fn.a].a : fn.a;
                    const int e2 = t[fn.a].op == Op::Sqrt
                        ? (int)roundl(ev * sgn) : (int)roundl(e2d);
                    return trigPoly(base, q, depth + 1) && setQ(e2, q);
                }
                if (sgn < 0) return false;
                PolySC p, tmp;
                return trigPoly(f, p, depth + 1) && mulSC(P, p, tmp) &&
                       (P = tmp, true);
            }
            default: {
                if (sgn < 0) return false;
                PolySC p, tmp;
                return trigPoly(f, p, depth + 1) && mulSC(P, p, tmp) &&
                       (P = tmp, true);
            }
        }
    };
    if (!collect(i, 1, 0) || !haveQ) return NIL;
    if (h == 0 || h % 2 == 0 || h < -7 || h > 7) return NIL;
    if (cf == TT(0) || !std::isfinite((double)cf)) return NIL;
    // mode 0: u = cos(L), P = sin(L) * P1(u); mode 1: u = sin(L).
    for (int mode = 0; mode < 2; ++mode) {
        std::vector<TT> P1{TT(0)};
        bool ok = true;
        for (const auto& [k, v] : P) {
            const int odd = mode == 0 ? k.first : k.second;
            const int rest = mode == 0 ? k.second : k.first;
            if (odd % 2 == 0) { ok = false; break; }
            const int m = (odd - 1) / 2;
            if (P1.size() < (std::size_t)(rest + 2 * m + 1))
                P1.resize((std::size_t)(rest + 2 * m + 1), TT(0));
            // v * u^rest * (1-u^2)^m
            TT binom = TT(1);
            for (int j = 0; j <= m; ++j) {
                P1[(std::size_t)(rest + 2 * j)] +=
                    v * binom * (j % 2 ? TT(-1) : TT(1));
                binom = binom * TT(m - j) / TT(j + 1);
            }
        }
        if (!ok) continue;
        while (P1.size() > 1 && P1.back() == TT(0)) P1.pop_back();
        if (P1.size() > 7) continue;
        bool p1zero = true;
        for (TT v : P1) if (v != TT(0)) p1zero = false;
        if (p1zero) continue;
        const TT A = mode == 0 ? alpha + beta : alpha + gamma;
        const TT B = mode == 0 ? gamma - beta : beta - gamma;
        if (B == TT(0)) continue;
        const Id P1node = fromCoefT<TT>(P1, 0);
        const Id Qnode = add(cst((long double)A),
                             mul(cst((long double)B), ipw(X, 2)));
        const Id sq = mk(Op::Sqrt, Qnode);
        const Id synth = h > 0 ? mul(P1node, ipw(sq, h))
                               : dv(P1node, ipw(sq, -h));
        const Id G = h > 0 ? polySqrtQuadAntiderT<TT>(synth)
                           : polyInvSqrtQuadAntiderT<TT>(synth);
        if (G == NIL) continue;
        const Id Lnode = linNodeT<TT>(a0, b0);
        const Id unode = mk(mode == 0 ? Op::Cos : Op::Sin, Lnode);
        std::unordered_map<Id, Id> memo;
        const Id res = substX(G, unode, memo);
        if (res == NIL) continue;
        const TT gain = cf * (mode == 0 ? TT(-1) : TT(1)) / a0;
        return mul(cst((long double)gain), res);
    }
    return NIL;
}

// Round 381 (integration, madrugada 12/12, part 44): hyperbolic
// mirror of round 373: cf * P(sinh L, cosh L) *
// Q^(h/2), L = a*x+b (a != 0), Q = alpha + beta*sinh^2(L) +
// gamma*cosh^2(L) (cosh(2L) included as sinh^2+cosh^2), h odd,
// |h| <= 7, P a polynomial in sinh/cosh of (integer) multiples
// of L with a sinh(L) factor (all sinh exponents odd) or a
// cosh(L) factor (all cosh exponents odd). Substitution
// u = cosh(L) (resp. sinh(L)): sinh^2 = u^2-1 (resp.
// cosh^2 = 1+u^2), Q becomes A + B*u^2 with B = beta+gamma,
// and sinh(L) dx = du/a (resp. cosh(L) dx = du/a), delegating
// to rounds 355/358 on a synthetic node, then substX back.
// Closes e.g. sinh(x)/(4cosh^2(x)-9)^(5/2),
// cosh(x)/sqrt(cosh(2x)), sinh^3(x)/sqrt(1+cosh^2(x)).
// Domain/branch: wherever Q > 0 (real sqrt in the delegated
// forms); at poles returns the antiderivative difference, as
// elsewhere.
template <typename TT> inline Id Engine::hypQuadPowAntiderT(Id i) {
    using PolySC = std::map<std::pair<int, int>, TT>;
    TT a0 = TT(0), b0 = TT(0);
    bool haveL = false;
    std::unordered_map<Id, char> seen;
    std::function<void(Id, int)> scan = [&](Id f, int depth) {
        if (depth > 40 || !seen.emplace(f, 1).second) return;
        const Node fn = t[f];
        if (fn.op == Op::Sinh || fn.op == Op::Cosh) {
            TT a, b;
            if (linT<TT>(fn.a, a, b) && a != TT(0) &&
                (!haveL || fabsl((long double)a) < fabsl((long double)a0))) {
                haveL = true; a0 = a; b0 = b;
            }
        }
        switch (fn.op) {
            case Op::Const: case Op::Var: case Op::VarY:
            case Op::VarYp: case Op::VarZ: case Op::VarU:
                return;
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
            case Op::Pow: case Op::Hypot: case Op::Atan2:
            case Op::Max: case Op::Min:
                scan(fn.a, depth + 1);
                scan(fn.b, depth + 1);
                return;
            default:
                scan(fn.a, depth + 1);
                return;
        }
    };
    scan(i, 0);
    if (!haveL) return NIL;
    auto mulSC = [](const PolySC& p, const PolySC& q, PolySC& out) -> bool {
        out.clear();
        for (const auto& [kp, vp] : p)
            for (const auto& [kq, vq] : q) {
                const int si = kp.first + kq.first, cj = kp.second + kq.second;
                if (si + cj > 10) return false;
                out[{si, cj}] += vp * vq;
            }
        for (auto it = out.begin(); it != out.end();)
            if (it->second == TT(0)) it = out.erase(it); else ++it;
        return !out.empty();
    };
    auto addSC = [](PolySC& p, const PolySC& q, TT sgn) {
        for (const auto& [k, v] : q) {
            p[k] += sgn * v;
            if (p[k] == TT(0)) p.erase(k);
        }
    };
    std::function<bool(Id, PolySC&, int)> hypPoly =
        [&](Id f, PolySC& out, int depth) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite((double)v)) return false;
            out = {{{0, 0}, (TT)v}};
            return true;
        }
        switch (fn.op) {
            case Op::Neg:
                if (!hypPoly(fn.a, out, depth + 1)) return false;
                for (auto& [k, v] : out) v = -v;
                return true;
            case Op::Add: case Op::Sub: {
                PolySC q;
                if (!hypPoly(fn.a, out, depth + 1) ||
                    !hypPoly(fn.b, q, depth + 1)) return false;
                addSC(out, q, fn.op == Op::Add ? TT(1) : TT(-1));
                return !out.empty();
            }
            case Op::Mul: {
                PolySC p, q;
                return hypPoly(fn.a, p, depth + 1) &&
                       hypPoly(fn.b, q, depth + 1) && mulSC(p, q, out);
            }
            case Op::Div: {
                if (t[fn.b].hasX) return false;
                const long double v = evalAtL(fn.b, 0.37L);
                if (!std::isfinite((double)v) || v == 0.0L) return false;
                if (!hypPoly(fn.a, out, depth + 1)) return false;
                for (auto& [k, val] : out) val /= (TT)v;
                return true;
            }
            case Op::PowI: {
                if (fn.n < 0 || fn.n > 8) return false;
                PolySC base;
                if (!hypPoly(fn.a, base, depth + 1)) return false;
                out = {{{0, 0}, TT(1)}};
                for (int e = 0; e < fn.n; ++e) {
                    PolySC tmp;
                    if (!mulSC(out, base, tmp)) return false;
                    out = tmp;
                }
                return true;
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = evalAtL(fn.b, 0.37L);
                if (fabsl(ev - roundl(ev)) > 1e-12L || ev < 0 || ev > 8) return false;
                PolySC base;
                if (!hypPoly(fn.a, base, depth + 1)) return false;
                out = {{{0, 0}, TT(1)}};
                for (int e = 0; e < (int)roundl(ev); ++e) {
                    PolySC tmp;
                    if (!mulSC(out, base, tmp)) return false;
                    out = tmp;
                }
                return true;
            }
            case Op::Sinh: case Op::Cosh: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                const long double kr = (long double)(a / a0);
                if (fabsl(kr - roundl(kr)) > 1e-12L * std::max(1.0L, fabsl(kr)))
                    return false;
                const int k = (int)roundl(kr);
                if (k == 0 || k > 8 || k < -8) return false;
                if (fabsl((long double)(b - TT(k) * b0)) >
                    1e-12L * (1.0L + fabsl((long double)b))) return false;
                PolySC sn{{{1, 0}, TT(1)}}, cs{{{0, 1}, TT(1)}};
                if (k < 0) sn = {{{1, 0}, TT(-1)}};
                const int ak = k < 0 ? -k : k;
                PolySC curS = sn, curC = cs;
                for (int e = 1; e < ak; ++e) {
                    PolySC ns, nc, t1, t2;
                    if (!mulSC(curS, cs, t1) || !mulSC(curC, sn, t2)) return false;
                    ns = t1; addSC(ns, t2, TT(1));
                    if (!mulSC(curC, cs, t1) || !mulSC(curS, sn, t2)) return false;
                    nc = t1; addSC(nc, t2, TT(1));
                    curS = ns; curC = nc;
                }
                out = fn.op == Op::Sinh ? curS : curC;
                return !out.empty();
            }
            default: return false;
        }
    };
    TT cf = TT(1);
    PolySC P{{{0, 0}, TT(1)}};
    TT alpha = TT(0), beta = TT(0), gamma = TT(0);
    int h = 0;
    bool haveQ = false;
    auto setQ = [&](int e2, const PolySC& q) -> bool {
        TT al = TT(0), be = TT(0), ga = TT(0);
        for (const auto& [k, v] : q) {
            if (k == std::pair<int, int>{0, 0}) al = v;
            else if (k == std::pair<int, int>{2, 0}) be = v;
            else if (k == std::pair<int, int>{0, 2}) ga = v;
            else return false;
        }
        if (be == TT(0) && ga == TT(0)) return false;
        if (haveQ) {
            const long double tol = 1e-12L * (1.0L + fabsl((long double)al) +
                fabsl((long double)be) + fabsl((long double)ga));
            if (fabsl((long double)(al - alpha)) > tol ||
                fabsl((long double)(be - beta)) > tol ||
                fabsl((long double)(ga - gamma)) > tol) return false;
        } else {
            haveQ = true; alpha = al; beta = be; gamma = ga;
        }
        h += e2;
        return true;
    };
    std::function<bool(Id, int, int)> collect = [&](Id f, int sgn, int depth) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite((double)v) || v == 0.0L) return false;
            cf *= sgn > 0 ? (TT)v : TT(1) / (TT)v;
            return std::isfinite((double)cf) && cf != TT(0);
        }
        switch (fn.op) {
            case Op::Neg: cf = -cf; return collect(fn.a, sgn, depth + 1);
            case Op::Mul:
                return collect(fn.a, sgn, depth + 1) && collect(fn.b, sgn, depth + 1);
            case Op::Div:
                return collect(fn.a, sgn, depth + 1) && collect(fn.b, -sgn, depth + 1);
            case Op::Sqrt: {
                PolySC q;
                return hypPoly(fn.a, q, depth + 1) && setQ(sgn, q);
            }
            case Op::PowI: {
                if (t[fn.a].op == Op::Sqrt) {
                    PolySC q;
                    return hypPoly(t[fn.a].a, q, depth + 1) && setQ(sgn * fn.n, q);
                }
                if (sgn < 0) return false;
                PolySC p, tmp;
                return hypPoly(f, p, depth + 1) && mulSC(P, p, tmp) &&
                       (P = tmp, true);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = evalAtL(fn.b, 0.37L);
                const long double e2d = 2.0L * ev * sgn;
                if (fabsl(e2d - roundl(e2d)) <= 1e-12L &&
                    ((long long)roundl(e2d) % 2 != 0)) {
                    PolySC q;
                    const Id base = t[fn.a].op == Op::Sqrt ? t[fn.a].a : fn.a;
                    const int e2 = t[fn.a].op == Op::Sqrt
                        ? (int)roundl(ev * sgn) : (int)roundl(e2d);
                    return hypPoly(base, q, depth + 1) && setQ(e2, q);
                }
                if (sgn < 0) return false;
                PolySC p, tmp;
                return hypPoly(f, p, depth + 1) && mulSC(P, p, tmp) &&
                       (P = tmp, true);
            }
            default: {
                if (sgn < 0) return false;
                PolySC p, tmp;
                return hypPoly(f, p, depth + 1) && mulSC(P, p, tmp) &&
                       (P = tmp, true);
            }
        }
    };
    if (!collect(i, 1, 0) || !haveQ) return NIL;
    if (h == 0 || h % 2 == 0 || h < -7 || h > 7) return NIL;
    if (cf == TT(0) || !std::isfinite((double)cf)) return NIL;
    // mode 0: u = cosh(L), P = sinh(L) * P1(u), sinh^2 = u^2-1;
    // mode 1: u = sinh(L), P = cosh(L) * P1(u), cosh^2 = 1+u^2.
    for (int mode = 0; mode < 2; ++mode) {
        std::vector<TT> P1{TT(0)};
        bool ok = true;
        for (const auto& [k, v] : P) {
            const int odd = mode == 0 ? k.first : k.second;
            const int rest = mode == 0 ? k.second : k.first;
            if (odd % 2 == 0) { ok = false; break; }
            const int m = (odd - 1) / 2;
            if (P1.size() < (std::size_t)(rest + 2 * m + 1))
                P1.resize((std::size_t)(rest + 2 * m + 1), TT(0));
            TT binom = TT(1);
            for (int j = 0; j <= m; ++j) {
                // mode 0: (u^2-1)^m; mode 1: (1+u^2)^m
                const TT sgn = (mode == 0 && ((m - j) % 2)) ? TT(-1) : TT(1);
                P1[(std::size_t)(rest + 2 * j)] += v * binom * sgn;
                binom = binom * TT(m - j) / TT(j + 1);
            }
        }
        if (!ok) continue;
        while (P1.size() > 1 && P1.back() == TT(0)) P1.pop_back();
        if (P1.size() > 7) continue;
        bool p1zero = true;
        for (TT v : P1) if (v != TT(0)) p1zero = false;
        if (p1zero) continue;
        const TT A = mode == 0 ? alpha - beta : alpha + gamma;
        const TT B = beta + gamma;
        if (B == TT(0)) continue;
        const Id P1node = fromCoefT<TT>(P1, 0);
        const Id Qnode = add(cst((long double)A),
                             mul(cst((long double)B), ipw(X, 2)));
        const Id sq = mk(Op::Sqrt, Qnode);
        const Id synth = h > 0 ? mul(P1node, ipw(sq, h))
                               : dv(P1node, ipw(sq, -h));
        const Id G = h > 0 ? polySqrtQuadAntiderT<TT>(synth)
                           : polyInvSqrtQuadAntiderT<TT>(synth);
        if (G == NIL) continue;
        const Id Lnode = linNodeT<TT>(a0, b0);
        const Id unode = mk(mode == 0 ? Op::Cosh : Op::Sinh, Lnode);
        std::unordered_map<Id, Id> memo;
        const Id res = substX(G, unode, memo);
        if (res == NIL) continue;
        return mul(cst((long double)(cf / a0)), res);
    }
    return NIL;
}


// Heavy pass, item 1, part 1 (round 430): branch correction for
// tan-substitution antiderivatives. When G(u) (u = tan(L) or
// tan(h*x/2)) contains terms coeff*atan(alpha*u+beta), each such
// term jumps by -sign(slope)*pi*coeff*sign(alpha) as u crosses its
// pole (L = pi/2 mod pi, resp. h*x = pi mod 2*pi), even when the
// integrand is smooth there -- the measured blind spot (39/602
// Timofeev cases wrong on some smooth subinterval beyond pi/2/pi).
// Adding pi*S*floor((L+pi/2)/pi) resp. pi*S*floor((h*x+pi)/(2*pi)),
// with S = sum coeff*sign(alpha), cancels the jump exactly: the
// floor term jumps by sign(slope) at the same points and its
// derivative is 0 a.e., so d(F)/dx is unchanged and definite
// integrals on intervals not crossing a pole are unchanged.
// ln|.| and polynomial terms in u need no correction (same limit
// from both sides, or a genuine pole of the integrand). If an atan
// term is not of the affine form above, no correction is applied
// (the previous behaviour) rather than a guessed one.
inline bool Engine::atanJumpCoef(Id g, long double& S) {
    S = 0;
    long double sumAbs = 0;
    std::unordered_map<Id, char> memo;
    std::function<bool(Id, int)> hasAtan = [&](Id i, int depth) -> bool {
        if (depth > 64 || !t[i].hasX) return false;
        if (auto it = memo.find(i); it != memo.end()) return it->second;
        const Node nd = t[i];
        bool r = nd.op == Op::Atan;
        if (!r && nd.op != Op::Const && nd.op != Op::Var) {
            r = hasAtan(nd.a, depth + 1);
            if (!r && (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                       nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
                       nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min))
                r = hasAtan(nd.b, depth + 1);
        }
        memo[i] = r ? 1 : 0;
        return r;
    };
    auto constVal = [&](Id i, long double& v) -> bool {
        if (t[i].hasX || t[i].hasY) return false;
        v = evalAtL(i, 0.0L);
        return std::isfinite(static_cast<double>(v));
    };
    std::function<bool(Id, long double, int)> walk =
        [&](Id i, long double coeff, int depth) -> bool {
        if (depth > 64) return false;
        if (!t[i].hasX) return true;
        const Node nd = t[i];
        long double v;
        switch (nd.op) {
            case Op::Add: return walk(nd.a, coeff, depth + 1) && walk(nd.b, coeff, depth + 1);
            case Op::Sub: return walk(nd.a, coeff, depth + 1) && walk(nd.b, -coeff, depth + 1);
            case Op::Neg: return walk(nd.a, -coeff, depth + 1);
            case Op::Mul:
                if (constVal(nd.a, v)) return walk(nd.b, coeff * v, depth + 1);
                if (constVal(nd.b, v)) return walk(nd.a, coeff * v, depth + 1);
                return !hasAtan(i, 0);
            case Op::Div:
                if (constVal(nd.b, v) && v != 0.0L) return walk(nd.a, coeff / v, depth + 1);
                return !hasAtan(i, 0);
            case Op::Atan: {
                long double alpha, beta;
                if (!linT<long double>(nd.a, alpha, beta) || alpha == 0.0L) return false;
                S += coeff * (alpha > 0.0L ? 1.0L : -1.0L);
                sumAbs += fabsl(coeff);
                return true;
            }
            default: return !hasAtan(i, 0);
        }
    };
    if (!walk(g, 1.0L, 0)) return false;
    if (fabsl(S) <= 1e-13L * sumAbs) S = 0;  // exact cancellation, up to rounding
    return true;
}
// res + pi*S*floor(floorArg), or res unchanged when S == 0 / unknown.
inline Id Engine::atanBranchCorr(Id res, Id g, Id floorArg) {
    long double S;
    if (!atanJumpCoef(g, S) || S == 0.0L) return res;
    const long double C = std::numbers::pi_v<long double> * S;
    return add(res, mul(cst(C), mk(Op::Floor, floorArg)));
}

// Round 380 (integration, madrugada 12/12, part 43): rational
// functions of tan(L), L = a*x+b, plus sin/cos of even multiples
// of L and even powers of sin/cos(L) (sec^2 = 1+u^2, sin^2 =
// u^2/(1+u^2), sin(2L) = 2u/(1+u^2), cos(2L) = (1-u^2)/(1+u^2),
// u = tan(L)). dx = du/(a*(1+u^2)), so the integral is
// (1/a)*ratIntegrate(R(u)/(1+u^2)) with u = tan(L) substituted
// back. This reaches repeated-root cases the Weierstrass rule
// (round 367) refuses by degree, e.g.
// (5-tan(x)-6*tan(x)^2)/(1+3*tan(x))^3 (root u=-1/3 triple,
// exact rational). A repeated (1+u^2) factor in the final
// denominator is refused (repeated +-i root: partial fractions
// blow up, measured ~1e205 on (2/cos^2-sin(2x))^2*(cot^3+1)).
// Domain/branch: valid where cos(L) != 0; the atan(tan(L)) jump at
// L = pi/2 mod pi is cancelled by the floor correction of round
// 430, so definite integrals across pi/2 are correct where the
// integrand is smooth. Guards:
// final degrees <= 16, integer powers |n| <= 12, even multiple
// |k| <= 8; a tan atom is required (pure sin/cos stays with
// round 367); anything else rejects (quadrature fallback).
template <typename TT> inline Id Engine::tanRatAntiderT(Id i) {
    struct Atom { Op op; TT a, b; };
    std::vector<Atom> atoms;
    std::function<bool(Id, int)> walk = [&](Id f, int depth) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) return true;
        switch (fn.op) {
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                return walk(fn.a, depth + 1) && walk(fn.b, depth + 1);
            case Op::Neg: return walk(fn.a, depth + 1);
            case Op::PowI:
                return fn.n >= -12 && fn.n <= 12 && walk(fn.a, depth + 1);
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                if (fabsl(ev - roundl(ev)) > 1e-12L || fabsl(ev) > 12.0L) return false;
                return walk(fn.a, depth + 1);
            }
            case Op::Tan: case Op::Sin: case Op::Cos: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                atoms.push_back({fn.op, a, b});
                return true;
            }
            default: return false;
        }
    };
    if (!walk(i, 0) || atoms.empty()) return NIL;
    TT a0 = TT(0), b0 = TT(0);
    for (const Atom& at : atoms)
        if (at.op == Op::Tan && (a0 == TT(0) || fabsl((long double)at.a) < fabsl((long double)a0))) {
            a0 = at.a; b0 = at.b;
        }
    if (a0 == TT(0)) return NIL;  // need a tan atom
    auto multOf = [&](const Atom& at, int& k) -> bool {
        const long double kd = (long double)(at.a / a0);
        const long double kr = roundl(kd);
        if (fabsl(kd - kr) > 1e-9L || kr == 0.0L || fabsl(kr) > 8.0L) return false;
        if (fabsl((long double)at.b - kr * (long double)b0) >
            1e-9L * (1.0L + fabsl((long double)at.b))) return false;
        k = static_cast<int>(kr);
        return true;
    };
    for (const Atom& at : atoms) {
        int k;
        if (!multOf(at, k)) return NIL;
        if (at.op == Op::Tan && k != 1) return NIL;
    }
    using Poly = std::vector<TT>;
    struct Rat { Poly N, D; };
    auto trim = [](Poly& p) { while (p.size() > 1 && p.back() == TT(0)) p.pop_back(); };
    std::function<bool(Rat&)> norm = [&](Rat& r) -> bool {
        trim(r.N); trim(r.D);
        if (r.N.empty() || r.D.empty()) return false;
        if (r.D.size() == 1 && r.D[0] == TT(0)) return false;
        std::size_t sN = 0, sD = 0;
        while (sN < r.N.size() && r.N[sN] == TT(0)) ++sN;
        while (sD < r.D.size() && r.D[sD] == TT(0)) ++sD;
        if (sN == r.N.size()) return false;
        const std::size_t s = std::min(sN, sD);
        if (s > 0) {
            r.N.erase(r.N.begin(), r.N.begin() + static_cast<long>(s));
            r.D.erase(r.D.begin(), r.D.begin() + static_cast<long>(s));
        }
        if (r.N.size() > 17 || r.D.size() > 17) return false;
        for (TT v : r.N) if (!std::isfinite(static_cast<double>(v))) return false;
        for (TT v : r.D) if (!std::isfinite(static_cast<double>(v))) return false;
        return true;
    };
    auto mulP = [&](const Poly& p, const Poly& q) {
        Poly r(p.size() + q.size() - 1, TT(0));
        for (std::size_t x = 0; x < p.size(); ++x)
            for (std::size_t y = 0; y < q.size(); ++y) r[x + y] += p[x] * q[y];
        return r;
    };
    auto addP = [&](const Poly& p, const Poly& q, TT sgn) {
        Poly r(std::max(p.size(), q.size()), TT(0));
        for (std::size_t x = 0; x < p.size(); ++x) r[x] += p[x];
        for (std::size_t x = 0; x < q.size(); ++x) r[x] += sgn * q[x];
        return r;
    };
    auto powRat = [&](Rat base, int n, Rat& out) -> bool {
        if (n == 0) { out = Rat{{TT(1)}, {TT(1)}}; return true; }
        if (n < 0) { std::swap(base.N, base.D); n = -n; }
        out = Rat{{TT(1)}, {TT(1)}};
        for (int e = 0; e < n; ++e) {
            out.N = mulP(out.N, base.N);
            out.D = mulP(out.D, base.D);
            if (!norm(out)) return false;
        }
        return true;
    };
    // sin(kL)/cos(kL) for even k != 0 as rational in u = tan(L):
    // (1+iu)^|k| = Re + i*Im, cos(kL) = Re/(1+u^2)^(|k|/2),
    // sin(kL) = sign(k)*Im/(1+u^2)^(|k|/2).
    auto sinCosEven = [&](Op op, int k, Rat& out) -> bool {
        const int m = k > 0 ? k : -k;
        Poly re{TT(1)}, im{TT(0)};
        for (int e = 0; e < m; ++e) {  // multiply by (1 + i u)
            Poly nre(re.size() + 1, TT(0)), nim(im.size() + 1, TT(0));
            for (std::size_t x = 0; x < re.size(); ++x) nre[x] += re[x];
            for (std::size_t x = 0; x < im.size(); ++x) nre[x + 1] -= im[x];
            for (std::size_t x = 0; x < im.size(); ++x) nim[x] += im[x];
            for (std::size_t x = 0; x < re.size(); ++x) nim[x + 1] += re[x];
            re = nre; im = nim;
        }
        out.N = op == Op::Cos ? re : im;
        if (op == Op::Sin && k < 0) for (TT& v : out.N) v = -v;
        out.D = Poly{TT(1)};
        for (int e = 0; e < m / 2; ++e) out.D = mulP(out.D, Poly{TT(1), TT(0), TT(1)});
        return norm(out);
    };
    std::function<bool(Id, int, Rat&)> conv = [&](Id f, int depth, Rat& out) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v1 = evalAtL(f, 0.37L), v2 = evalAtL(f, 1.91L);
            if (!std::isfinite(static_cast<double>(v1)) || v1 != v2) return false;
            out = Rat{{static_cast<TT>(v1)}, {TT(1)}};
            return v1 != 0.0L;
        }
        Rat A, B;
        switch (fn.op) {
            case Op::Neg:
                if (!conv(fn.a, depth + 1, out)) return false;
                for (TT& v : out.N) v = -v;
                return true;
            case Op::Add: case Op::Sub:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                out.N = addP(mulP(A.N, B.D), mulP(B.N, A.D), fn.op == Op::Add ? TT(1) : TT(-1));
                out.D = mulP(A.D, B.D);
                return norm(out);
            case Op::Mul:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                out.N = mulP(A.N, B.N);
                out.D = mulP(A.D, B.D);
                return norm(out);
            case Op::Div:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                out.N = mulP(A.N, B.D);
                out.D = mulP(A.D, B.N);
                return norm(out);
            case Op::PowI: case Op::Pow: {
                int n;
                if (fn.op == Op::PowI) n = fn.n;
                else n = static_cast<int>(roundl(static_cast<long double>(t[fn.b].v)));
                const Node bn = t[fn.a];
                if ((bn.op == Op::Sin || bn.op == Op::Cos) && n % 2 == 0) {
                    TT a, b; int k;
                    if (!linT<TT>(bn.a, a, b) || !multOf({bn.op, a, b}, k)) return false;
                    Rat sq;
                    if (k % 2 == 0) {
                        if (!sinCosEven(bn.op, k, A)) return false;
                        sq.N = mulP(A.N, A.N); sq.D = mulP(A.D, A.D);
                    } else if (k == 1 || k == -1) {
                        // sin^2(L) = u^2/(1+u^2), cos^2(L) = 1/(1+u^2)
                        sq = bn.op == Op::Sin
                            ? Rat{{TT(0), TT(0), TT(1)}, {TT(1), TT(0), TT(1)}}
                            : Rat{{TT(1)}, {TT(1), TT(0), TT(1)}};
                    } else return false;
                    if (!norm(sq)) return false;
                    return powRat(sq, n / 2, out);
                }
                if (!conv(fn.a, depth + 1, A)) return false;
                return powRat(A, n, out);
            }
            case Op::Tan:
                out = Rat{{TT(0), TT(1)}, {TT(1)}};
                return true;
            case Op::Sin: case Op::Cos: {
                TT a, b; int k;
                if (!linT<TT>(fn.a, a, b) || !multOf({fn.op, a, b}, k)) return false;
                if (k % 2 != 0) return false;  // odd multiple: sqrt factor
                return sinCosEven(fn.op, k, out);
            }
            default: return false;
        }
    };
    Rat R;
    if (!conv(i, 0, R)) return NIL;
    Poly Df = mulP(R.D, Poly{TT(1), TT(0), TT(1)});  // R(u)/(1+u^2)
    // cancel common (1+u^2) factors (sec^2-heavy integrands)
    auto divBy1pu2 = [&](Poly p, Poly& q) -> bool {
        if (p.size() < 3) return false;
        q.assign(p.size() - 2, TT(0));
        for (long x = static_cast<long>(p.size()) - 1; x >= 2; --x) {
            const TT c = p[static_cast<std::size_t>(x)];
            q[static_cast<std::size_t>(x - 2)] = c;
            p[static_cast<std::size_t>(x)] = TT(0);
            p[static_cast<std::size_t>(x - 2)] -= c;
        }
        long double mx = 0;
        for (TT v : q) mx = std::max(mx, fabsl((long double)v));
        return fabsl((long double)p[0]) <= 1e-12L * (1.0L + mx) &&
               fabsl((long double)p[1]) <= 1e-12L * (1.0L + mx);
    };
    for (;;) {
        Poly qn, qd;
        if (!divBy1pu2(R.N, qn) || !divBy1pu2(Df, qd)) break;
        R.N = qn; Df = qd;
    }
    trim(R.N); trim(Df);
    if (R.N.size() > 17 || Df.size() > 17) return NIL;
    // Repeated +-i root in Df: numeric partial fractions blow up
    // (measured: (2/cos^2-sin(2x))^2*(cot^3+1) gave ~1e205).
    // A single (1+u^2) factor (the dx factor) is fine, as are
    // repeated rational real roots ((1+3u)^3 above).
    { Poly qd, qd2; if (divBy1pu2(Df, qd) && divBy1pu2(qd, qd2)) return NIL; }  // repeated (1+u^2) only; single dx factor is fine (round 381 fix)
    Id G;
    if (Df.size() == 1) {
        Poly Nc = R.N;
        for (TT& v : Nc) v /= Df[0];
        G = fromCoefT<TT>(Nc, 1);
    } else {
        G = ratIntegrateT<TT>(R.N, Df);
    }
    if (G == NIL) return NIL;
    const Id uNode = mk(Op::Tan, linNodeT<TT>(a0, b0));
    std::unordered_map<Id, Id> memo;
    Id res = substX(G, uNode, memo);
    if (res == NIL) return NIL;
    {   // branch correction (round 430): floor((L+pi/2)/pi), L = a0*x+b0
        const long double pi = std::numbers::pi_v<long double>;
        const Id fArg = dv(add(linNodeT<TT>(a0, b0), cst(pi / 2.0L)), cst(pi));
        res = atanBranchCorr(res, G, fArg);
    }
    return mul(cst(static_cast<long double>(TT(1) / a0)), res);
}



// Round 487 (heavy pass item 2, part 21): Clausen/Ti2 monomials
// theta*sin^m(theta)*cos^n(theta) with a negative exponent, and
// the direct asin(x)/acos(x) algebraic substitution that feeds
// them.  Base forms (theta in (-pi,pi), poles excluded):
//   S1 = int theta*csc = theta*ln|tan(theta/2)| + 2*Cl2(theta)
//        - (1/2)*Cl2(2*theta)
//   C1 = int theta*sec = theta*ln|sec+tan| + 2*Cl2(pi/2+theta)
//        - (1/2)*Cl2(pi+2*theta)
//   int theta*cot = theta*ln|sin| + (1/2)*Cl2(2*theta)
//        + theta*ln 2
//   int theta*tan = -theta*ln|cos| + (1/2)*Cl2(pi-2*theta)
//        - theta*ln 2
// Reductions: S_n/C_n (n>=3) by parts from int csc^n/sec^n,
//   S_n = -theta*cot*csc^(n-2)/(n-1) - csc^(n-2)/((n-1)(n-2))
//         + ((n-2)/(n-1))*S_(n-2),  C_n symmetric;
// both exponents negative via sin^m*cos^n =
// sin^(m+2)*cos^n + sin^m*cos^(n+2); one negative exponent via
// cos^(2e) = (1-sin^2)^e resp. sin^(2e) = (1-cos^2)^e, and an
// odd nonnegative exponent via parts on theta*cos*sin^k resp.
// theta*sin*cos^k (k=-1 is the cot/tan Clausen form above).
// Nonnegative exponents stay with the generic rules (Fourier
// here only for the pieces the reductions produce).
// Domain/branch: valid on each interval where sin/cos do not
// vanish as required by the exponents; ln|.| and the Clausen
// node are the real branches, no jump correction at poles
// (the integrand itself is singular there).
template <typename TT> inline Id Engine::thetaTrigClausenAntiderT(Id i, int depth) {
    (void)depth;
    auto constVal = [&](Id f, long double& v) -> bool {
        if (t[f].hasX || hasUnboundParam(f) || hasFreeYZ(f))
            return false;
        v = evalAtL(f, 0.37L);
        return std::isfinite(static_cast<double>(v)) &&
               v == evalAtL(f, 1.91L);
    };
    struct Acc { TT cf; int th, m, n; bool ok; };
    std::function<Acc(Id, int)> collect = [&](Id f, int d) -> Acc {
        if (d > 40) return {TT(0), 0, 0, 0, false};
        const Node fn = t[f];
        if (!fn.hasX) {
            long double v;
            if (!constVal(f, v)) return {TT(0), 0, 0, 0, false};
            return {static_cast<TT>(v), 0, 0, 0, true};
        }
        switch (fn.op) {
            case Op::Var: return {TT(1), 1, 0, 0, true};
            case Op::Sin:
                if (t[fn.a].op == Op::Var)
                    return {TT(1), 0, 1, 0, true};
                break;
            case Op::Cos:
                if (t[fn.a].op == Op::Var)
                    return {TT(1), 0, 0, 1, true};
                break;
            case Op::Tan:
                if (t[fn.a].op == Op::Var)
                    return {TT(1), 0, 1, -1, true};
                break;
            case Op::Neg: {
                Acc a = collect(fn.a, d + 1);
                a.cf = -a.cf;
                return a;
            }
            case Op::Mul: {
                Acc a = collect(fn.a, d + 1);
                Acc b = collect(fn.b, d + 1);
                if (!a.ok || !b.ok) break;
                return {a.cf * b.cf, a.th + b.th, a.m + b.m,
                        a.n + b.n, true};
            }
            case Op::Div: {
                Acc a = collect(fn.a, d + 1);
                Acc b = collect(fn.b, d + 1);
                if (!a.ok || !b.ok || b.cf == TT(0)) break;
                return {a.cf / b.cf, a.th - b.th, a.m - b.m,
                        a.n - b.n, true};
            }
            case Op::PowI: {
                if (fn.n < -12 || fn.n > 12) break;
                Acc a = collect(fn.a, d + 1);
                if (!a.ok) break;
                TT cf = TT(1);
                for (int e = 0; e < (fn.n >= 0 ? fn.n : -fn.n); ++e)
                    cf *= a.cf;
                if (fn.n < 0) {
                    if (cf == TT(0)) break;
                    cf = TT(1) / cf;
                }
                return {cf, a.th * fn.n, a.m * fn.n, a.n * fn.n,
                        true};
            }
            case Op::Pow: {
                if (t[fn.b].hasX) break;
                const long double ev =
                    static_cast<long double>(t[fn.b].v);
                if (fabsl(ev - roundl(ev)) > 1e-12L ||
                    fabsl(ev) > 12.0L) break;
                Acc a = collect(fn.a, d + 1);
                if (!a.ok) break;
                const int e = static_cast<int>(roundl(ev));
                TT cf = TT(1);
                for (int q = 0; q < (e >= 0 ? e : -e); ++q)
                    cf *= a.cf;
                if (e < 0) {
                    if (cf == TT(0)) break;
                    cf = TT(1) / cf;
                }
                return {cf, a.th * e, a.m * e, a.n * e, true};
            }
            default: break;
        }
        return {TT(0), 0, 0, 0, false};
    };
    const Acc acc = collect(i, 0);
    if (!acc.ok || acc.cf == TT(0) || acc.th != 1 ||
        acc.m < -12 || acc.m > 12 || acc.n < -12 || acc.n > 12 ||
        (acc.m >= 0 && acc.n >= 0))
        return NIL;
    const Id sinX = mk(Op::Sin, X), cosX = mk(Op::Cos, X);
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    auto powTree = [&](Id base, int a) -> Id {
        if (a == 0) return cst(1.0L);
        if (a > 0) return ipw(base, a);
        return dv(cst(1.0L), ipw(base, -a));
    };
    auto addTo = [&](Id& r, Id term) {
        if (term == NIL) return;
        r = r == NIL ? term : add(r, term);
    };
    const long double pi = std::numbers::pi_v<long double>;
    const Id ln2 = cstP(std::log(2.0), std::log(2.0L));
    // Fourier coefficients of sin^m*cos^n (m,n >= 0) in e^{ijx}.
    auto fourierCoef = [&](int m, int n) {
        using Cx = std::complex<TT>;
        std::map<int, Cx> poly{{{0, Cx(TT(1), TT(0))}}};
        auto mulFactor = [&](Cx up, Cx down) {
            std::map<int, Cx> np;
            for (const auto& [j, v] : poly) {
                np[j + 1] += v * up;
                np[j - 1] += v * down;
            }
            poly = np;
        };
        for (int e = 0; e < m; ++e)
            mulFactor(Cx(TT(0), TT(-1) / TT(2)),
                      Cx(TT(0), TT(1) / TT(2)));
        for (int e = 0; e < n; ++e)
            mulFactor(Cx(TT(1) / TT(2), TT(0)),
                      Cx(TT(1) / TT(2), TT(0)));
        return poly;
    };
    // int x*sin^m*cos^n, m,n >= 0, by Fourier.
    std::function<Id(int, int)> fourierTheta = [&](int m, int n) -> Id {
        using Cx = std::complex<TT>;
        const auto poly = fourierCoef(m, n);
        std::map<std::pair<int, int>, Cx> S;
        Id res = NIL;
        for (const auto& [j, cj] : poly) {
            if (j == 0) {
                if (cj.real() != TT(0))
                    addTo(res, mul(C(cj.real() / TT(2)), ipw(X, 2)));
                continue;
            }
            S[{1, j}] += cj * Cx(TT(0), TT(-1) / TT(j));
            S[{0, j}] += cj / TT(j * j);
        }
        for (const auto& [key, v] : S) {
            const int pp = key.first, j = key.second;
            if (j < 0) continue;
            const auto it = S.find({pp, -j});
            const Cx vm = it == S.end() ? Cx(TT(0), TT(0))
                                        : it->second;
            const Cx cosC = v + vm;
            const Cx sinC = Cx(TT(0), TT(1)) * (v - vm);
            const Id thp = pp == 0 ? cst(1.0L) : X;
            if (cosC.real() != TT(0))
                addTo(res, mul(C(cosC.real()),
                               mul(thp, mk(Op::Cos,
                                           mul(cst((long double)j),
                                               X)))));
            if (sinC.real() != TT(0))
                addTo(res, mul(C(sinC.real()),
                               mul(thp, mk(Op::Sin,
                                           mul(cst((long double)j),
                                               X)))));
        }
        return res == NIL ? cst(0.0L) : res;
    };
    // int sin^p resp. cos^p, any integer p (reduction for p < 0).
    std::function<Id(bool, int)> trigPowInt =
        [&](bool isSin, int p) -> Id {
        if (p >= 0) {
            using Cx = std::complex<TT>;
            const auto poly = isSin ? fourierCoef(p, 0)
                                    : fourierCoef(0, p);
            std::map<int, Cx> S;
            Id res = NIL;
            for (const auto& [j, cj] : poly) {
                if (j == 0) {
                    if (cj.real() != TT(0))
                        addTo(res, mul(C(cj.real()), X));
                    continue;
                }
                S[j] += cj / Cx(TT(0), TT(j));
            }
            for (const auto& [j, v] : S) {
                if (j < 0) continue;
                const auto it = S.find(-j);
                const Cx vm = it == S.end() ? Cx(TT(0), TT(0))
                                            : it->second;
                const Cx cosC = v + vm;
                const Cx sinC = Cx(TT(0), TT(1)) * (v - vm);
                if (cosC.real() != TT(0))
                    addTo(res, mul(C(cosC.real()),
                                   mk(Op::Cos,
                                      mul(cst((long double)j), X))));
                if (sinC.real() != TT(0))
                    addTo(res, mul(C(sinC.real()),
                                   mk(Op::Sin,
                                      mul(cst((long double)j), X))));
            }
            return res == NIL ? cst(0.0L) : res;
        }
        const int nn = -p;
        if (isSin) {
            if (nn == 1)
                return lnAbs(dv(sinX, add(cst(1.0L), cosX)));
            if (nn == 2) return ng(dv(cosX, sinX));
            Id r = ng(mul(dv(cosX, sinX),
                          mul(C(TT(1) / TT(nn - 1)),
                              powTree(sinX, -(nn - 2)))));
            return add(r, mul(C(TT(nn - 2) / TT(nn - 1)),
                              trigPowInt(true, p + 2)));
        }
        if (nn == 1)
            return lnAbs(dv(add(cst(1.0L), sinX), cosX));
        if (nn == 2) return dv(sinX, cosX);
        Id r = mul(C(TT(1) / TT(nn - 1)),
                   dv(sinX, ipw(cosX, nn - 1)));
        return add(r, mul(C(TT(nn - 2) / TT(nn - 1)),
                          trigPowInt(false, p + 2)));
    };
    // S_n = int x*csc^n, C_n = int x*sec^n, n >= 1.
    std::function<Id(int)> cscTheta = [&](int nn) -> Id {
        if (nn == 1) {
            Id r = mul(X, lnAbs(dv(sinX, add(cst(1.0L), cosX))));
            r = add(r, mul(cst(2.0L), mk(Op::Clausen, X)));
            return sub(r, mul(cst(0.5L),
                              mk(Op::Clausen, mul(cst(2.0L), X))));
        }
        if (nn == 2)
            return add(ng(mul(X, dv(cosX, sinX))), lnAbs(sinX));
        Id r = ng(mul(C(TT(1) / TT(nn - 1)),
                      mul(X, dv(cosX, ipw(sinX, nn - 1)))));
        r = sub(r, mul(C(TT(1) / TT((nn - 1) * (nn - 2))),
                       powTree(sinX, -(nn - 2))));
        return add(r, mul(C(TT(nn - 2) / TT(nn - 1)),
                          cscTheta(nn - 2)));
    };
    std::function<Id(int)> secTheta = [&](int nn) -> Id {
        if (nn == 1) {
            Id r = mul(X, lnAbs(dv(add(cst(1.0L), sinX), cosX)));
            r = add(r, mul(cst(2.0L),
                           mk(Op::Clausen,
                              add(cst(pi / 2.0L), X))));
            return sub(r, mul(cst(0.5L),
                              mk(Op::Clausen,
                                 add(cst(pi),
                                     mul(cst(2.0L), X)))));
        }
        if (nn == 2)
            return add(mul(X, dv(sinX, cosX)), lnAbs(cosX));
        Id r = mul(C(TT(1) / TT(nn - 1)),
                   mul(X, dv(sinX, ipw(cosX, nn - 1))));
        r = sub(r, mul(C(TT(1) / TT((nn - 1) * (nn - 2))),
                       powTree(cosX, -(nn - 2))));
        return add(r, mul(C(TT(nn - 2) / TT(nn - 1)),
                          secTheta(nn - 2)));
    };
    // int x*cos*sin^k and int x*sin*cos^k, any integer k.
    auto cosSinK = [&](int k) -> Id {
        if (k == -1) {
            Id r = add(mul(X, lnAbs(sinX)),
                       mul(cst(0.5L),
                           mk(Op::Clausen, mul(cst(2.0L), X))));
            return add(r, mul(X, ln2));
        }
        Id r = mul(C(TT(1) / TT(k + 1)),
                   mul(X, powTree(sinX, k + 1)));
        return sub(r, mul(C(TT(1) / TT(k + 1)),
                          trigPowInt(true, k + 1)));
    };
    auto sinCosK = [&](int k) -> Id {
        if (k == -1) {
            Id r = sub(ng(mul(X, lnAbs(cosX))),
                       mul(X, ln2));
            return add(r, mul(cst(0.5L),
                              mk(Op::Clausen,
                                 sub(cst(pi),
                                     mul(cst(2.0L), X)))));
        }
        Id r = ng(mul(C(TT(1) / TT(k + 1)),
                      mul(X, powTree(cosX, k + 1))));
        return add(r, mul(C(TT(1) / TT(k + 1)),
                          trigPowInt(false, k + 1)));
    };
    auto binom = [](int nn, int kk) {
        TT r = TT(1);
        for (int e = 0; e < kk; ++e)
            r = r * TT(nn - e) / TT(e + 1);
        return r;
    };
    std::map<std::pair<int, int>, Id> memo;
    int calls = 0;
    std::function<Id(int, int)> solve = [&](int m, int n) -> Id {
        if (m >= 0 && n >= 0) return fourierTheta(m, n);
        const auto key = std::make_pair(m, n);
        if (auto it = memo.find(key); it != memo.end())
            return it->second;
        if (++calls > 400) return NIL;
        Id res = NIL;
        if (m < 0 && n < 0) {
            const Id a = solve(m + 2, n);
            const Id b = a == NIL ? NIL : solve(m, n + 2);
            if (a != NIL && b != NIL) res = add(a, b);
        } else if (m < 0) {  // n >= 0
            if (n % 2 != 0) {
                const int e = (n - 1) / 2;
                for (int j = 0; j <= e; ++j) {
                    const TT cf = (j % 2 ? -binom(e, j)
                                         : binom(e, j));
                    addTo(res, mul(C(cf), cosSinK(m + 2 * j)));
                }
            } else {
                const int e = n / 2;
                for (int j = 0; j <= e; ++j) {
                    const TT cf = (j % 2 ? -binom(e, j)
                                         : binom(e, j));
                    const int p = m + 2 * j;
                    const Id piece = p >= 0 ? fourierTheta(p, 0)
                                            : cscTheta(-p);
                    addTo(res, mul(C(cf), piece));
                }
            }
        } else {  // n < 0, m >= 0
            if (m % 2 != 0) {
                const int e = (m - 1) / 2;
                for (int j = 0; j <= e; ++j) {
                    const TT cf = (j % 2 ? -binom(e, j)
                                         : binom(e, j));
                    addTo(res, mul(C(cf), sinCosK(n + 2 * j)));
                }
            } else {
                const int e = m / 2;
                for (int j = 0; j <= e; ++j) {
                    const TT cf = (j % 2 ? -binom(e, j)
                                         : binom(e, j));
                    const int p = n + 2 * j;
                    const Id piece = p >= 0 ? fourierTheta(0, p)
                                            : secTheta(-p);
                    addTo(res, mul(C(cf), piece));
                }
            }
        }
        if (res != NIL) memo[key] = res;
        return res;
    };
    const Id unit = solve(acc.m, acc.n);
    if (unit == NIL) return NIL;
    return acc.cf == TT(1) ? unit : mul(C(acc.cf), unit);
}

// Round 487 (continued): direct substitution theta = asin(x)
// resp. acos(x) for integrands built from theta, x and
// sqrt(1-x^2) (half-integer powers of a*(1-x^2) included) by
// +,-,*,/ and integer powers.  x = sin(theta) resp. cos(theta),
// sqrt(1-x^2) = cos(theta) >= 0 resp. sin(theta) >= 0 on the
// principal ranges, dx = cos(theta) dtheta resp.
// -sin(theta) dtheta, so no sign pair is needed (contrast the
// reciprocal rule 475).  The dummy form is a sum of monomials
// theta^k*sin^m*cos^n with k <= 1, integrated by the generic
// rules plus the Clausen monomial rule above, then theta is
// substituted back.  Domain/branch: -1 < x < 1 (endpoints by
// continuity where the form is finite); poles inside, e.g.
// x = 0 for asin(x)/x, split the interval as usual.
template <typename TT> inline Id Engine::invTrigDirectAntiderT(Id i, int depth) {
    Op kind = Op::Const;
    Id atomNode = NIL;
    bool mixed = false;
    {
        std::unordered_map<Id, char> seen;
        std::vector<Id> stack{i};
        std::size_t cnt = 0;
        while (!stack.empty() && !mixed) {
            const Id f = stack.back(); stack.pop_back();
            if (!seen.emplace(f, 1).second) continue;
            if (++cnt > 4000) return NIL;
            const Node fn = t[f];
            if (!fn.hasX) continue;
            if (fn.op == Op::Asin || fn.op == Op::Acos) {
                if (t[fn.a].op != Op::Var) return NIL;
                if (kind == Op::Const) {
                    kind = fn.op; atomNode = f;
                } else if (kind != fn.op) {
                    mixed = true;
                }
                continue;
            }
            if (fn.op == Op::Const || fn.op == Op::Var ||
                fn.op == Op::Param) continue;
            stack.push_back(fn.a);
            switch (fn.op) {
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min:
                    stack.push_back(fn.b); break;
                case Op::Pw:
                    stack.push_back(fn.b); stack.push_back(fn.c);
                    break;
                default: break;
            }
        }
    }
    if (kind == Op::Const || mixed) return NIL;
    const bool isAsin = kind == Op::Asin;
    const Id sinX = mk(Op::Sin, X), cosX = mk(Op::Cos, X);
    const Id xUnit = isAsin ? sinX : cosX;
    const Id sqrtUnit = isAsin ? cosX : sinX;
    auto constVal = [&](Id f, long double& v) -> bool {
        if (t[f].hasX || hasUnboundParam(f) || hasFreeYZ(f))
            return false;
        v = evalAtL(f, 0.37L);
        return std::isfinite(static_cast<double>(v)) &&
               v == evalAtL(f, 1.91L);
    };
    // a*(1-x^2) recognition, a > 0.
    auto quadInfo = [&](Id f, TT& a) -> bool {
        std::vector<TT> co;
        if (!polyCoefT<TT>(f, co) || co.size() != 3) return false;
        if (co[0] <= TT(0) || co[2] >= TT(0)) return false;
        const long double scale =
            1.0L + fabsl((long double)co[0]);
        if (fabsl((long double)co[1]) > 1e-12L * scale ||
            fabsl((long double)co[0] + (long double)co[2]) >
                1e-12L * scale)
            return false;
        a = co[0];
        return true;
    };
    auto powTree = [&](Id base, int a) -> Id {
        if (a == 0) return cst(1.0L);
        if (a > 0) return ipw(base, a);
        return dv(cst(1.0L), ipw(base, -a));
    };
    std::function<Id(Id, int)> conv = [&](Id f, int d) -> Id {
        if (d > 40) return NIL;
        const Node fn = t[f];
        if (!fn.hasX) {
            long double v;
            if (!constVal(f, v)) return NIL;
            return cst(v);
        }
        {   // plain a*(1-x^2) factor, not only under a power
            TT a;
            if (quadInfo(f, a))
                return mul(cst((long double)a),
                           powTree(sqrtUnit, 2));
        }
        switch (fn.op) {
            case Op::Var: return xUnit;
            case Op::Asin: case Op::Acos:
                return fn.op == kind && t[fn.a].op == Op::Var
                           ? X : NIL;
            case Op::Add: case Op::Sub: case Op::Mul:
            case Op::Div: {
                const Id p = conv(fn.a, d + 1);
                if (p == NIL) return NIL;
                const Id q = conv(fn.b, d + 1);
                if (q == NIL) return NIL;
                return mk(fn.op, p, q);
            }
            case Op::Neg: {
                const Id p = conv(fn.a, d + 1);
                return p == NIL ? NIL : ng(p);
            }
            case Op::Sqrt: {
                TT a;
                if (!quadInfo(fn.a, a)) return NIL;
                return mul(cst((long double)std::sqrt(a)),
                           sqrtUnit);
            }
            case Op::PowI: {
                TT a;
                if (quadInfo(fn.a, a)) {
                    if (fn.n < -12 || fn.n > 12) return NIL;
                    return mul(cst((long double)
                                       std::pow(a, TT(fn.n))),
                               powTree(sqrtUnit, 2 * fn.n));
                }
                if (fn.n < -12 || fn.n > 12) return NIL;
                const Id p = conv(fn.a, d + 1);
                return p == NIL ? NIL : powTree(p, fn.n);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return NIL;
                const long double ev =
                    static_cast<long double>(t[fn.b].v);
                TT a;
                if (quadInfo(fn.a, a)) {
                    const long double m2 = 2.0L * ev;
                    const long double mr = roundl(m2);
                    if (fabsl(m2 - mr) > 1e-12L ||
                        fabsl(mr) > 15.0L) return NIL;
                    const int m = static_cast<int>(mr);
                    return mul(cst((long double)
                                       std::pow(a, TT(ev))),
                               powTree(sqrtUnit, m));
                }
                if (fabsl(ev - roundl(ev)) > 1e-12L ||
                    fabsl(ev) > 12.0L) return NIL;
                const Id p = conv(fn.a, d + 1);
                return p == NIL
                           ? NIL
                           : powTree(p,
                                     static_cast<int>(roundl(ev)));
            }
            default: return NIL;
        }
    };
    const Id cf = conv(i, 0);
    if (cf == NIL) return NIL;
    const Id h = mul(cf, isAsin ? cosX : ng(sinX));
    // Normalize the dummy form to monomials theta^k*sin^m*cos^n.
    using Mono = std::map<std::array<int, 3>, TT>;
    std::function<bool(Id, int, Mono&)> toMono =
        [&](Id f, int d, Mono& out) -> bool {
        if (d > 40) return false;
        const Node fn = t[f];
        auto put = [&](int k, int m, int n, TT v) {
            if (v != TT(0)) out[{k, m, n}] += v;
            return out.size() <= 48;
        };
        if (!fn.hasX) {
            long double v;
            if (!constVal(f, v)) return false;
            return put(0, 0, 0, static_cast<TT>(v));
        }
        switch (fn.op) {
            case Op::Var: return put(1, 0, 0, TT(1));
            case Op::Sin:
                if (t[fn.a].op != Op::Var) return false;
                return put(0, 1, 0, TT(1));
            case Op::Cos:
                if (t[fn.a].op != Op::Var) return false;
                return put(0, 0, 1, TT(1));
            case Op::Neg: {
                Mono p;
                if (!toMono(fn.a, d + 1, p)) return false;
                for (auto& [key, v] : p)
                    if (!put(key[0], key[1], key[2], -v))
                        return false;
                return true;
            }
            case Op::Add: case Op::Sub: {
                Mono p, q;
                if (!toMono(fn.a, d + 1, p) ||
                    !toMono(fn.b, d + 1, q)) return false;
                const TT sg = fn.op == Op::Add ? TT(1) : TT(-1);
                for (auto& [key, v] : p)
                    if (!put(key[0], key[1], key[2], v))
                        return false;
                for (auto& [key, v] : q)
                    if (!put(key[0], key[1], key[2], sg * v))
                        return false;
                return true;
            }
            case Op::Mul: case Op::Div: {
                Mono p, q;
                if (!toMono(fn.a, d + 1, p) ||
                    !toMono(fn.b, d + 1, q)) return false;
                if (fn.op == Op::Div) {
                    if (q.size() != 1) return false;
                    const auto [key, v] = *q.begin();
                    if (v == TT(0)) return false;
                    for (auto& [pk, pv] : p)
                        if (!put(pk[0] - key[0], pk[1] - key[1],
                                 pk[2] - key[2], pv / v))
                            return false;
                    return true;
                }
                for (auto& [pk, pv] : p)
                    for (auto& [qk, qv] : q) {
                        const int k = pk[0] + qk[0];
                        const int m = pk[1] + qk[1];
                        const int n = pk[2] + qk[2];
                        if (k < 0 || k > 4 || m < -16 || m > 16 ||
                            n < -16 || n > 16) return false;
                        if (!put(k, m, n, pv * qv)) return false;
                    }
                return true;
            }
            case Op::PowI: {
                Mono p;
                if (!toMono(fn.a, d + 1, p)) return false;
                if (fn.n < -12 || fn.n > 12) return false;
                Mono r{{{0, 0, 0}, TT(1)}};
                for (int e = 0; e < (fn.n >= 0 ? fn.n : -fn.n);
                     ++e) {
                    Mono nr;
                    for (auto& [pk, pv] : r)
                        for (auto& [qk, qv] : p) {
                            const int k = pk[0] + qk[0];
                            const int m = pk[1] + qk[1];
                            const int n = pk[2] + qk[2];
                            if (k < 0 || k > 4 || m < -16 ||
                                m > 16 || n < -16 || n > 16)
                                return false;
                            nr[{k, m, n}] += pv * qv;
                            if (nr.size() > 48) return false;
                        }
                    r = nr;
                }
                if (fn.n < 0) {
                    if (r.size() != 1) return false;
                    const auto [key, v] = *r.begin();
                    if (v == TT(0)) return false;
                    return put(-key[0], -key[1], -key[2],
                               TT(1) / v);
                }
                for (auto& [key, v] : r)
                    if (!put(key[0], key[1], key[2], v))
                        return false;
                return true;
            }
            default: return false;
        }
    };
    Mono mono;
    if (!toMono(h, 0, mono)) return NIL;
    for (auto it = mono.begin(); it != mono.end();)
        it = it->second == TT(0) ? mono.erase(it)
                                 : std::next(it);
    if (mono.empty()) return NIL;
    bool anyTheta = false;
    for (const auto& [key, v] : mono) {
        if (key[0] < 0 || key[0] > 1) return NIL;
        if (key[0] == 1) anyTheta = true;
    }
    if (!anyTheta) return NIL;
    auto monoTree = [&](const std::array<int, 3>& key, TT v) -> Id {
        Id num = cst((long double)v);
        if (key[0] != 0) num = mul(num, X);
        if (key[1] > 0) num = mul(num, ipw(sinX, key[1]));
        if (key[2] > 0) num = mul(num, ipw(cosX, key[2]));
        Id den = NIL;
        if (key[1] < 0) den = ipw(sinX, -key[1]);
        if (key[2] < 0)
            den = den == NIL ? ipw(cosX, -key[2])
                             : mul(den, ipw(cosX, -key[2]));
        return den == NIL ? num : dv(num, den);
    };
    std::function<bool(Id)> hasInt = [&](Id f) {
        std::unordered_map<Id, char> seen;
        std::vector<Id> stack{f};
        while (!stack.empty()) {
            const Id g = stack.back(); stack.pop_back();
            if (!seen.emplace(g, 1).second) continue;
            const Node gn = t[g];
            if (gn.op == Op::Int) return true;
            if (!gn.hasX || gn.op == Op::Const ||
                gn.op == Op::Var || gn.op == Op::Param) continue;
            stack.push_back(gn.a);
            switch (gn.op) {
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min:
                    stack.push_back(gn.b); break;
                case Op::Pw:
                    stack.push_back(gn.b); stack.push_back(gn.c);
                    break;
                default: break;
            }
        }
        return false;
    };
    Id g = NIL;
    for (const auto& [key, v] : mono) {
        const Id tg = antider(monoTree(key, v), depth + 1);
        if (tg == NIL || hasInt(tg)) return NIL;
        g = g == NIL ? tg : add(g, tg);
    }
    if (g == NIL) return NIL;
    std::unordered_map<Id, Id> memo;
    return substX(g, atomNode, memo);
}

// Round 475 (heavy pass item 2, part 13): inverse-trig reciprocal
// substitution. Integrands built from theta = asin(c/x) or
// acos(c/x) (c > 0 constant), x and sqrt(x^2-c^2) (half-integer
// powers of x^2-c^2 included) by +,-,*,/ and integer powers.
// With x = c/sin(theta) (asin) resp. c/cos(theta) (acos),
// dx = -c*cos(theta)/sin(theta)^2 dtheta resp.
// c*sin(theta)/cos(theta)^2 dtheta, and the integrand becomes
// theta^k * R(sin(theta), cos(theta)), closed by the existing
// rules on a dummy variable and substituted back theta = A(x).
// Domain/branch: |x| > c. sqrt(x^2-c^2) = |c*cot(theta)| (asin)
// resp. |c*tan(theta)| (acos); the signed form differs by
// s = sign(x) on the x < -c side, so conversion tracks a pair
// (E, O) with value E + s*O (s^2 = 1 in the pair algebra) and
// the odd part's antiderivative is multiplied by x/|x|, which
// is constant on each of x > c and x < -c. The result is thus
// correct on both real intervals, not only x > c. Cases whose
// theta form needs Clausen/Ti2 (e.g. theta/cos(theta) from
// acos(1/x)*sqrt(x^2-1)/x^2) stay open: the dummy rules refuse
// and so does this rule. Guards: one atom kind, one c, tree
// depth <= 40, integer powers |n| <= 12, dummy result has no
// Int node; anything else rejects (quadrature fallback).
template <typename TT> inline Id Engine::invTrigRecipAntiderT(Id i, int depth) {
    // Scan for asin(c/x)/acos(c/x) atoms; bail out fast otherwise.
    Op kind = Op::Const;
    TT cval = TT(0);
    Id atomNode = NIL;
    bool mixed = false;
    auto constVal = [&](Id f, long double& v) -> bool {
        if (t[f].hasX || hasUnboundParam(f) || hasFreeYZ(f))
            return false;
        v = evalAtL(f, 0.37L);
        return std::isfinite(static_cast<double>(v)) &&
               v == evalAtL(f, 1.91L);
    };
    std::function<bool(Id, long double&)> recipCoef =
        [&](Id f, long double& c) -> bool {
        const Node fn = t[f];
        if (fn.op == Op::Div && t[fn.b].op == Op::Var)
            return constVal(fn.a, c);
        if (fn.op == Op::PowI && fn.n == -1 &&
            t[fn.a].op == Op::Var) { c = 1.0L; return true; }
        if (fn.op == Op::Mul) {
            long double u, w;
            if (constVal(fn.a, u) && recipCoef(fn.b, w)) {
                c = u * w; return true;
            }
            if (constVal(fn.b, u) && recipCoef(fn.a, w)) {
                c = u * w; return true;
            }
        }
        return false;
    };
    {
        std::unordered_map<Id, char> seen;
        std::vector<Id> stack{i};
        std::size_t cnt = 0;
        while (!stack.empty() && !mixed) {
            const Id f = stack.back(); stack.pop_back();
            if (!seen.emplace(f, 1).second) continue;
            if (++cnt > 4000) return NIL;
            const Node fn = t[f];
            if (!fn.hasX) continue;
            if (fn.op == Op::Asin || fn.op == Op::Acos) {
                long double c;
                if (!recipCoef(fn.a, c) || c <= 0.0L) return NIL;
                if (kind == Op::Const) {
                    kind = fn.op; cval = static_cast<TT>(c);
                    atomNode = f;
                } else if (kind != fn.op ||
                           fabsl(c - (long double)cval) >
                               1e-12L * (1.0L + fabsl(c))) {
                    mixed = true;
                }
                continue;
            }
            if (fn.op == Op::Const || fn.op == Op::Var ||
                fn.op == Op::Param) continue;
            stack.push_back(fn.a);
            switch (fn.op) {
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min:
                    stack.push_back(fn.b); break;
                case Op::Pw:
                    stack.push_back(fn.b); stack.push_back(fn.c);
                    break;
                default: break;
            }
        }
    }
    if (kind == Op::Const || mixed) return NIL;
    const bool isAsin = kind == Op::Asin;
    const Id sinX = mk(Op::Sin, X), cosX = mk(Op::Cos, X);
    // Signed sqrt(x^2-c^2) unit: c*cot(theta) resp. c*tan(theta).
    const Id sqrtUnit = isAsin
        ? mul(cst((long double)cval), dv(cosX, sinX))
        : mul(cst((long double)cval), dv(sinX, cosX));
    // a*(x^2-c^2) recognition, a > 0.
    auto quadInfo = [&](Id f, TT& a) -> bool {
        std::vector<TT> co;
        if (!polyCoefT<TT>(f, co) || co.size() != 3) return false;
        if (co[2] <= TT(0) || co[0] >= TT(0)) return false;
        if (fabsl((long double)co[1]) >
            1e-12L * (1.0L + fabsl((long double)co[2])))
            return false;
        const long double c2 = -(long double)co[0] /
                               (long double)co[2];
        if (fabsl(c2 - (long double)cval * (long double)cval) >
            1e-12L * (1.0L + c2)) return false;
        a = co[2];
        return true;
    };
    struct Pair { Id e, o; bool ok; };
    const Pair bad{NIL, NIL, false};
    auto mkPair = [&](Id e, Id o) { return Pair{e, o, true}; };
    std::function<Pair(const Pair&, const Pair&)> mulPair =
        [&](const Pair& p, const Pair& q) -> Pair {
        if (!p.ok || !q.ok) return bad;
        return mkPair(add(mul(p.e, q.e), mul(p.o, q.o)),
                      add(mul(p.e, q.o), mul(p.o, q.e)));
    };
    std::function<Pair(const Pair&, const Pair&)> divPair =
        [&](const Pair& p, const Pair& q) -> Pair {
        if (!p.ok || !q.ok) return bad;
        if (isC(q.o, 0)) {
            if (isC(q.e, 0)) return bad;
            return mkPair(dv(p.e, q.e), dv(p.o, q.e));
        }
        if (isC(q.e, 0)) {
            if (isC(q.o, 0)) return bad;
            return mkPair(dv(p.o, q.o), dv(p.e, q.o));
        }
        const Id den = sub(mul(q.e, q.e), mul(q.o, q.o));
        return mkPair(dv(sub(mul(p.e, q.e), mul(p.o, q.o)), den),
                      dv(sub(mul(p.o, q.e), mul(p.e, q.o)), den));
    };
    std::function<Pair(const Pair&, int)> powPair =
        [&](const Pair& p, int n) -> Pair {
        if (!p.ok || n < -12 || n > 12) return bad;
        Pair r = mkPair(cst(1.0L), cst(0.0L));
        for (int e = 0; e < (n >= 0 ? n : -n); ++e) {
            r = mulPair(r, p);
            if (!r.ok) return bad;
        }
        if (n < 0) r = divPair(mkPair(cst(1.0L), cst(0.0L)), r);
        return r;
    };
    std::function<Pair(Id, int)> conv = [&](Id f, int d) -> Pair {
        if (d > 40) return bad;
        const Node fn = t[f];
        if (!fn.hasX) {
            long double v;
            if (!constVal(f, v)) return bad;
            return mkPair(cst(v), cst(0.0L));
        }
        switch (fn.op) {
            case Op::Var:
                return mkPair(dv(cst((long double)cval),
                                 isAsin ? sinX : cosX),
                              cst(0.0L));
            case Op::Asin: case Op::Acos: {
                long double c;
                if (fn.op != kind || !recipCoef(fn.a, c) ||
                    fabsl(c - (long double)cval) >
                        1e-12L * (1.0L + fabsl(c))) return bad;
                return mkPair(X, cst(0.0L));
            }
            case Op::Add: case Op::Sub: {
                const Pair p = conv(fn.a, d + 1);
                const Pair q = conv(fn.b, d + 1);
                if (!p.ok || !q.ok) return bad;
                return fn.op == Op::Add
                    ? mkPair(add(p.e, q.e), add(p.o, q.o))
                    : mkPair(sub(p.e, q.e), sub(p.o, q.o));
            }
            case Op::Mul:
                return mulPair(conv(fn.a, d + 1),
                               conv(fn.b, d + 1));
            case Op::Div:
                return divPair(conv(fn.a, d + 1),
                               conv(fn.b, d + 1));
            case Op::Neg: {
                const Pair p = conv(fn.a, d + 1);
                if (!p.ok) return bad;
                return mkPair(ng(p.e), ng(p.o));
            }
            case Op::Sqrt: {
                TT a;
                if (!quadInfo(fn.a, a)) return bad;
                const Id u = mul(
                    cst((long double)std::sqrt(a)), sqrtUnit);
                return mkPair(cst(0.0L), u);
            }
            case Op::PowI: {
                TT a;
                if (quadInfo(fn.a, a)) {
                    const Id base = mul(
                        cst((long double)(a * cval * cval)),
                        isAsin ? dv(ipw(cosX, 2), ipw(sinX, 2))
                               : dv(ipw(sinX, 2), ipw(cosX, 2)));
                    return mkPair(ipw(base, fn.n), cst(0.0L));
                }
                return powPair(conv(fn.a, d + 1), fn.n);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return bad;
                const long double ev =
                    static_cast<long double>(t[fn.b].v);
                TT a;
                if (quadInfo(fn.a, a)) {
                    const long double m2 = 2.0L * ev;
                    const long double mr = roundl(m2);
                    if (fabsl(m2 - mr) > 1e-12L ||
                        fabsl(mr) > 15.0L) return bad;
                    const int m = static_cast<int>(mr);
                    const Id u = mul(
                        cst((long double)std::sqrt(a)), sqrtUnit);
                    const Id um = ipw(u, m);
                    return (m % 2 == 0)
                        ? mkPair(um, cst(0.0L))
                        : mkPair(cst(0.0L), um);
                }
                if (fabsl(ev - roundl(ev)) > 1e-12L) return bad;
                return powPair(conv(fn.a, d + 1),
                               static_cast<int>(roundl(ev)));
            }
            default: return bad;
        }
    };
    const Pair cf = conv(i, 0);
    if (!cf.ok) return NIL;
    const Id dxdth = isAsin
        ? ng(mul(cst((long double)cval), dv(cosX, ipw(sinX, 2))))
        : mul(cst((long double)cval), dv(sinX, ipw(cosX, 2)));
    // Normalize a dummy tree to a sum of monomials
    // coeff*theta^k*sin^m*cos^n when possible (division only
    // by a monomial), so theta^k*sin^m/cos^n spellings reach
    // the existing rules; NIL if not of that form.
    using Mono = std::map<std::array<int, 3>, TT>;
    std::function<bool(Id, int, Mono&)> toMono =
        [&](Id f, int d, Mono& out) -> bool {
        if (d > 40) return false;
        const Node fn = t[f];
        auto put = [&](int k, int m, int n, TT v) {
            if (v != TT(0)) out[{k, m, n}] += v;
            return out.size() <= 48;
        };
        if (!fn.hasX) {
            long double v;
            if (!constVal(f, v)) return false;
            return put(0, 0, 0, static_cast<TT>(v));
        }
        switch (fn.op) {
            case Op::Var: return put(1, 0, 0, TT(1));
            case Op::Sin:
                if (t[fn.a].op != Op::Var) return false;
                return put(0, 1, 0, TT(1));
            case Op::Cos:
                if (t[fn.a].op != Op::Var) return false;
                return put(0, 0, 1, TT(1));
            case Op::Neg: {
                Mono p;
                if (!toMono(fn.a, d + 1, p)) return false;
                for (auto& [key, v] : p)
                    if (!put(key[0], key[1], key[2], -v))
                        return false;
                return true;
            }
            case Op::Add: case Op::Sub: {
                Mono p, q;
                if (!toMono(fn.a, d + 1, p) ||
                    !toMono(fn.b, d + 1, q)) return false;
                const TT sg = fn.op == Op::Add ? TT(1) : TT(-1);
                for (auto& [key, v] : p)
                    if (!put(key[0], key[1], key[2], v))
                        return false;
                for (auto& [key, v] : q)
                    if (!put(key[0], key[1], key[2], sg * v))
                        return false;
                return true;
            }
            case Op::Mul: case Op::Div: {
                Mono p, q;
                if (!toMono(fn.a, d + 1, p) ||
                    !toMono(fn.b, d + 1, q)) return false;
                if (fn.op == Op::Div) {
                    if (q.size() != 1) return false;
                    const auto [key, v] = *q.begin();
                    if (v == TT(0)) return false;
                    for (auto& [pk, pv] : p)
                        if (!put(pk[0] - key[0], pk[1] - key[1],
                                 pk[2] - key[2], pv / v))
                            return false;
                    return true;
                }
                for (auto& [pk, pv] : p)
                    for (auto& [qk, qv] : q) {
                        const int k = pk[0] + qk[0];
                        const int m = pk[1] + qk[1];
                        const int n = pk[2] + qk[2];
                        if (k < 0 || k > 8 || m < -16 || m > 16 ||
                            n < -16 || n > 16) return false;
                        if (!put(k, m, n, pv * qv)) return false;
                    }
                return true;
            }
            case Op::PowI: {
                Mono p;
                if (!toMono(fn.a, d + 1, p)) return false;
                if (fn.n < -12 || fn.n > 12) return false;
                Mono r{{{0, 0, 0}, TT(1)}};
                for (int e = 0; e < (fn.n >= 0 ? fn.n : -fn.n);
                     ++e) {
                    Mono nr;
                    for (auto& [pk, pv] : r)
                        for (auto& [qk, qv] : p) {
                            const int k = pk[0] + qk[0];
                            const int m = pk[1] + qk[1];
                            const int n = pk[2] + qk[2];
                            if (k < 0 || k > 8 || m < -16 ||
                                m > 16 || n < -16 || n > 16)
                                return false;
                            nr[{k, m, n}] += pv * qv;
                            if (nr.size() > 48) return false;
                        }
                    r = nr;
                }
                if (fn.n < 0) {
                    if (r.size() != 1) return false;
                    const auto [key, v] = *r.begin();
                    if (v == TT(0)) return false;
                    return put(-key[0], -key[1], -key[2],
                               TT(1) / v);
                }
                for (auto& [key, v] : r)
                    if (!put(key[0], key[1], key[2], v))
                        return false;
                return true;
            }
            default: return false;
        }
    };
    auto monoTree = [&](const Mono& mono) -> Id {
        Id r = NIL;
        for (const auto& [key, v] : mono) {
            if (v == TT(0)) continue;
            Id num = cst((long double)v);
            if (key[0] != 0) num = mul(num, ipw(X, key[0]));
            if (key[1] > 0) num = mul(num, ipw(sinX, key[1]));
            if (key[2] > 0) num = mul(num, ipw(cosX, key[2]));
            Id den = NIL;
            if (key[1] < 0) den = ipw(sinX, -key[1]);
            if (key[2] < 0)
                den = den == NIL ? ipw(cosX, -key[2])
                                 : mul(den, ipw(cosX, -key[2]));
            const Id term = den == NIL ? num : dv(num, den);
            r = r == NIL ? term : add(r, term);
        }
        return r == NIL ? cst(0.0L) : r;
    };
    std::function<bool(Id)> hasInt = [&](Id f) {
        std::unordered_map<Id, char> seen;
        std::vector<Id> stack{f};
        while (!stack.empty()) {
            const Id g = stack.back(); stack.pop_back();
            if (!seen.emplace(g, 1).second) continue;
            const Node gn = t[g];
            if (gn.op == Op::Int) return true;
            if (!gn.hasX || gn.op == Op::Const ||
                gn.op == Op::Var || gn.op == Op::Param) continue;
            stack.push_back(gn.a);
            switch (gn.op) {
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min:
                    stack.push_back(gn.b); break;
                case Op::Pw:
                    stack.push_back(gn.b); stack.push_back(gn.c);
                    break;
                default: break;
            }
        }
        return false;
    };
    std::function<Id(Id, int)> splitAntider =
        [&](Id f, int sd) -> Id {
        if (sd > 6) return NIL;
        const Id g = antider(f, depth + 1);
        if (g != NIL && !hasInt(g)) return g;
        const Node fn = t[f];
        if (fn.op == Op::Add || fn.op == Op::Sub) {
            const Id l = splitAntider(fn.a, sd + 1);
            if (l == NIL) return NIL;
            const Id r = splitAntider(fn.b, sd + 1);
            if (r == NIL) return NIL;
            return fn.op == Op::Add ? add(l, r) : sub(l, r);
        }
        return NIL;
    };
    // Direct Fourier integration of coeff*theta^k*sin^m*cos^n
    // with m, n >= 0: expand sin^m*cos^n in e^{ij*theta} and
    // integrate theta^k*e^{ij*theta} by the finite parts sum.
    // (The generic rules close these on a dummy but the form
    // does not always survive substitution back, e.g.
    // theta^4*sin*cos^3 from acos(1/x)^4/x^5.)
    auto fourierMono = [&](int k, int m, int n, TT coeff) -> Id {
        using Cx = std::complex<TT>;
        std::map<int, Cx> poly{{{0, Cx(TT(1), TT(0))}}};
        auto mulFactor = [&](Cx up, Cx down) {
            std::map<int, Cx> np;
            for (const auto& [j, v] : poly) {
                np[j + 1] += v * up;
                np[j - 1] += v * down;
            }
            poly = np;
        };
        for (int e = 0; e < m; ++e)
            mulFactor(Cx(TT(0), TT(-1) / TT(2)),
                      Cx(TT(0), TT(1) / TT(2)));   // sin
        for (int e = 0; e < n; ++e)
            mulFactor(Cx(TT(1) / TT(2), TT(0)),
                      Cx(TT(1) / TT(2), TT(0)));   // cos
        // S[p][j]: coefficient of theta^p * e^{ij*theta}.
        std::map<std::pair<int, int>, Cx> S;
        Id res = NIL;
        auto addTerm = [&](Id term) {
            res = res == NIL ? term : add(res, term);
        };
        for (const auto& [j, cj] : poly) {
            const Cx c = cj * coeff;
            if (j == 0) {
                if (fabsl((long double)c.imag()) >
                    1e-12L * (1.0L + fabsl((long double)c.real())))
                    return NIL;
                if (c.real() != TT(0))
                    addTerm(mul(cst((long double)(c.real() /
                                                  TT(k + 1))),
                                ipw(X, k + 1)));
                continue;
            }
            // int theta^k e^{ij theta} =
            //   e^{ij theta} sum_p (-1)^{k-p} k!/p!
            //     theta^p / (ij)^{k-p+1}
            TT factk = TT(1);
            for (int e = 2; e <= k; ++e) factk *= TT(e);
            for (int pp = 0; pp <= k; ++pp) {
                TT factp = TT(1);
                for (int e = 2; e <= pp; ++e) factp *= TT(e);
                const int r = k - pp;
                Cx denom(TT(1), TT(0));
                for (int e = 0; e < r + 1; ++e)
                    denom *= Cx(TT(0), TT(j));
                Cx v = c * (factk / factp) / denom;
                if (r % 2 != 0) v = -v;
                S[{pp, j}] += v;
            }
        }
        for (const auto& [key, v] : S) {
            const int pp = key.first, j = key.second;
            if (j < 0) continue;
            const auto it = S.find({pp, -j});
            const Cx vm = it == S.end() ? Cx(TT(0), TT(0))
                                        : it->second;
            const Cx cosC = v + vm;
            const Cx sinC = Cx(TT(0), TT(1)) * (v - vm);
            const long double scale =
                1.0L + fabsl((long double)cosC.real()) +
                fabsl((long double)sinC.real());
            if (fabsl((long double)cosC.imag()) > 1e-12L * scale ||
                fabsl((long double)sinC.imag()) > 1e-12L * scale)
                return NIL;
            const Id thp = pp == 0 ? cst(1.0L) : ipw(X, pp);
            if (cosC.real() != TT(0))
                addTerm(mul(cst((long double)cosC.real()),
                            mul(thp, mk(Op::Cos,
                                        mul(cst((long double)j),
                                            X)))));
            if (sinC.real() != TT(0))
                addTerm(mul(cst((long double)sinC.real()),
                            mul(thp, mk(Op::Sin,
                                        mul(cst((long double)j),
                                            X)))));
        }
        return res == NIL ? cst(0.0L) : res;
    };
    // Round 481 (heavy pass item 2, part 18): parts reduction
    // for coeff*theta^k*sin^m*cos^n with a negative exponent
    // (the monomials the reciprocal substitution above produces
    // for e.g. asin(1/x)^2*x^3 -> -theta^2*cos/sin^5, which the
    // generic rules do not close).  Write the monomial as the
    // derivative of S plus possibly a constant, with S rational
    // in sin/cos, then int theta^k*mono = theta^k*S -
    // k*int theta^(k-1)*S and recurse on k.  Routes:
    //  - n odd >= 1: S = A(sin theta), A' = u^m*(1-u^2)^((n-1)/2)
    //    as a Laurent polynomial; a u^-1 coefficient would give
    //    a log term in S and a Clausen/Ti2 remainder, refused.
    //  - m odd >= 1: symmetric with u = cos theta.
    //  - n even >= 0: S = c*theta + cos(theta)*B(sin theta),
    //    B Laurent, (1-u^2)*B' - u*B + c = u^m*(1-u^2)^(n/2),
    //    solved as a linear system over the exponent range;
    //    no solution (e.g. theta*sin^2/cos, theta/cos) refused.
    //  - m even >= 0: symmetric, S = c*theta + sin(theta)*B(cos).
    // Domain/branch: same theta interval as the caller
    // (|x| > c); S is rational in sin/cos with the same poles
    // as the monomial, no branch correction.
    std::map<std::array<int, 3>, Id> monoMemo;
    std::map<std::array<int, 3>, bool> monoFail;
    int monoCalls = 0;
    std::function<Id(int, int, int, TT)> monoInt;
    auto powTree481 = [&](Id base, int a) -> Id {
        if (a == 0) return cst(1.0L);
        if (a > 0) return ipw(base, a);
        return dv(cst(1.0L), ipw(base, -a));
    };
    // Laurent coefficients of u^baseExp * (1-u^2)^e, e >= 0.
    auto laurent481 = [&](int baseExp, int e) {
        std::map<int, TT> r;
        TT binom = TT(1);
        for (int j = 0; j <= e; ++j) {
            r[baseExp + 2 * j] += (j % 2 ? -binom : binom);
            binom = binom * TT(e - j) / TT(j + 1);
        }
        return r;
    };
    // Parts step given S as (cTheta, sum of coeff*sin^a*cos^b
    // monomials): returns theta^k*S - k*int theta^(k-1)*S,
    // or NIL if a remainder monomial does not close.
    auto partsStep481 = [&](int k, TT cTheta,
                            const std::map<std::array<int, 2>, TT>& sMono) -> Id {
        Id sTree = NIL;
        auto addTo = [&](Id& acc, Id term) {
            acc = acc == NIL ? term : add(acc, term);
        };
        if (cTheta != TT(0))
            addTo(sTree, mul(cst((long double)cTheta), X));
        for (const auto& [ab, cf] : sMono) {
            if (cf == TT(0)) continue;
            addTo(sTree, mul(cst((long double)cf),
                             mul(powTree481(sinX, ab[0]),
                                 powTree481(cosX, ab[1]))));
        }
        if (sTree == NIL) sTree = cst(0.0L);
        Id rem = NIL;
        if (cTheta != TT(0))
            addTo(rem, mul(cst((long double)(cTheta / TT(k + 1))),
                           ipw(X, k + 1)));
        for (const auto& [ab, cf] : sMono) {
            if (cf == TT(0)) continue;
            const Id piece = monoInt(k - 1, ab[0], ab[1], cf);
            if (piece == NIL) return NIL;
            addTo(rem, piece);
        }
        Id res = mul(ipw(X, k), sTree);
        if (rem != NIL)
            res = sub(res, mul(cst((long double)k), rem));
        return res;
    };
    std::function<Id(int, int, int)> monoUnit =
        [&](int k, int m, int n) -> Id {
        // A-routes: S = A(sin) resp. A(cos), A Laurent.
        auto aRoute = [&](const std::map<int, TT>& rCoeffs,
                          TT sign, bool sinBase) -> Id {
            TT scale = TT(1);
            for (const auto& [e, v] : rCoeffs)
                scale = std::max(scale, v < TT(0) ? -v : v);
            const auto it = rCoeffs.find(-1);
            if (it != rCoeffs.end() &&
                (it->second < TT(0) ? -it->second : it->second) >
                    TT(1e-12L) * scale)
                return NIL;  // log term: Clausen remainder
            std::map<std::array<int, 2>, TT> sMono;
            for (const auto& [e, v] : rCoeffs) {
                if (e == -1 || v == TT(0)) continue;
                const TT cf = sign * v / TT(e + 1);
                if (sinBase) sMono[{e + 1, 0}] += cf;
                else sMono[{0, e + 1}] += cf;
            }
            return partsStep481(k, TT(0), sMono);
        };
        if (n % 2 != 0 && n >= 1) {
            const Id r = aRoute(laurent481(m, (n - 1) / 2),
                                TT(1), true);
            if (r != NIL) return r;
        }
        if (m % 2 != 0 && m >= 1) {
            const Id r = aRoute(laurent481(n, (m - 1) / 2),
                                TT(-1), false);
            if (r != NIL) return r;
        }
        // B-routes: S = c*theta + other*B(base), B Laurent,
        // sign*((1-u^2)*B' - u*B) + c = T(u).
        auto bRoute = [&](const std::map<int, TT>& tCoeffs,
                          TT sign, bool sinBase) -> Id {
            int tlo = 0, thi = 0;
            bool first = true;
            TT scale = TT(1);
            for (const auto& [e, v] : tCoeffs) {
                if (v == TT(0)) continue;
                if (first) { tlo = thi = e; first = false; }
                tlo = std::min(tlo, e);
                thi = std::max(thi, e);
                scale = std::max(scale, v < TT(0) ? -v : v);
            }
            if (first) return NIL;
            // B exponents: the lowest term a*u^(a-1) must not
            // undershoot tlo (unless a = 0 kills it) and the
            // highest -(a+1)*u^(a+1) must not overshoot thi
            // (unless a = -1 kills it, e.g. B = -1/u-1/(3u^3)
            // for T = u^-4); chains step by 2 up to -1 resp.
            // down to 0.
            const int alo = std::min(tlo + 1, 0);
            const int ahi = std::max(thi - 1, -1);
            const int nUnk = (ahi - alo + 1) + 1;  // + c
            const int elo = std::min(tlo, alo - 1);
            const int ehi = std::max(thi, ahi + 1);
            const int nEq = ehi - elo + 1;
            std::vector<std::vector<TT>> mat(
                nEq, std::vector<TT>(nUnk + 1, TT(0)));
            for (int a = alo; a <= ahi; ++a) {
                const int col = a - alo;
                // L(u^a) = a*u^(a-1) - (a+1)*u^(a+1)
                mat[a - 1 - elo][col] += sign * TT(a);
                mat[a + 1 - elo][col] += sign * TT(-(a + 1));
            }
            if (0 >= elo && 0 <= ehi)
                mat[0 - elo][nUnk - 1] += TT(1);  // c*theta
            for (const auto& [e, v] : tCoeffs)
                mat[e - elo][nUnk] += v;
            // Gauss-Jordan with partial pivoting, free vars 0.
            std::vector<int> pivotRow(nUnk, -1);
            int row = 0;
            for (int col = 0; col < nUnk && row < nEq; ++col) {
                int best = -1;
                TT bestVal = TT(1e-12L) * scale;
                for (int r2 = row; r2 < nEq; ++r2) {
                    const TT av = mat[r2][col] < TT(0)
                                      ? -mat[r2][col]
                                      : mat[r2][col];
                    if (av > bestVal) { bestVal = av; best = r2; }
                }
                if (best < 0) continue;
                std::swap(mat[best], mat[row]);
                const TT piv = mat[row][col];
                for (int j = col; j <= nUnk; ++j)
                    mat[row][j] /= piv;
                for (int r2 = 0; r2 < nEq; ++r2) {
                    if (r2 == row || mat[r2][col] == TT(0))
                        continue;
                    const TT f = mat[r2][col];
                    for (int j = col; j <= nUnk; ++j)
                        mat[r2][j] -= f * mat[row][j];
                }
                pivotRow[col] = row++;
            }
            std::vector<TT> sol(nUnk, TT(0));
            for (int col = 0; col < nUnk; ++col)
                if (pivotRow[col] >= 0)
                    sol[col] = mat[pivotRow[col]][nUnk];
            // Residual check on every equation.
            for (int e = elo; e <= ehi; ++e) {
                TT lhs = TT(0);
                for (int a = alo; a <= ahi; ++a)
                    lhs += sign * sol[a - alo] *
                           ((e == a - 1) ? TT(a)
                            : (e == a + 1) ? TT(-(a + 1)) : TT(0));
                if (e == 0) lhs += sol[nUnk - 1];
                const auto it = tCoeffs.find(e);
                const TT rhs = it == tCoeffs.end() ? TT(0)
                                                   : it->second;
                const TT diff = lhs - rhs;
                if ((diff < TT(0) ? -diff : diff) >
                    TT(1e-10L) * scale)
                    return NIL;
            }
            std::map<std::array<int, 2>, TT> sMono;
            for (int a = alo; a <= ahi; ++a) {
                const TT cf = sol[a - alo];
                if (cf == TT(0)) continue;
                if (sinBase) sMono[{a, 1}] += cf;
                else sMono[{1, a}] += cf;
            }
            return partsStep481(k, sol[nUnk - 1], sMono);
        };
        if (n % 2 == 0 && n >= 0) {
            const Id r = bRoute(laurent481(m, n / 2), TT(1),
                                true);
            if (r != NIL) return r;
        }
        if (m % 2 == 0 && m >= 0) {
            const Id r = bRoute(laurent481(n, m / 2), TT(-1),
                                false);
            if (r != NIL) return r;
        }
        return NIL;
    };
    monoInt = [&](int k, int m, int n, TT coeff) -> Id {
        if (coeff == TT(0)) return cst(0.0L);
        if (k == 0) {
            Mono one{{{0, m, n}, coeff}};
            return splitAntider(monoTree(one), 0);
        }
        if (m >= 0 && n >= 0 && m + n <= 16)
            return fourierMono(k, m, n, coeff);
        const std::array<int, 3> key{k, m, n};
        if (monoFail.count(key)) return NIL;
        Id unit = NIL;
        const auto mit = monoMemo.find(key);
        if (mit != monoMemo.end()) {
            unit = mit->second;
        } else {
            if (++monoCalls > 600) return NIL;
            unit = monoUnit(k, m, n);
            if (unit == NIL) {
                monoFail[key] = true;
                return NIL;
            }
            monoMemo[key] = unit;
        }
        return coeff == TT(1)
                   ? unit
                   : mul(cst((long double)coeff), unit);
    };
    auto integratePart = [&](Id part) -> Id {
        if (isC(part, 0)) return cst(0.0L);
        const Id h = mul(part, dxdth);
        Mono mono;
        if (toMono(h, 0, mono)) {
            // Drop exact-zero monomials before integrating.
            for (auto it = mono.begin(); it != mono.end();)
                it = it->second == TT(0) ? mono.erase(it)
                                         : std::next(it);
            if (mono.empty()) return cst(0.0L);
            // Termwise: Fourier for sin/cos polynomial terms,
            // generic rules otherwise; whole-tree fallback.
            Id g = NIL;
            bool termOk = true;
            for (const auto& [key, v] : mono) {
                Id tg = NIL;
                if (key[1] >= 0 && key[2] >= 0 &&
                    key[1] + key[2] <= 16)
                    tg = fourierMono(key[0], key[1], key[2], v);
                else {
                    if (key[0] >= 1)
                        tg = monoInt(key[0], key[1], key[2], v);
                    if (tg == NIL) {
                        Mono one{{key, v}};
                        tg = splitAntider(monoTree(one), 0);
                    }
                }
                if (tg == NIL) { termOk = false; break; }
                g = g == NIL ? tg : add(g, tg);
            }
            if (termOk && g != NIL) return g;
            g = splitAntider(monoTree(mono), 0);
            if (g != NIL) return g;
        }
        return splitAntider(h, 0);
    };
    const Id ge = integratePart(cf.e);
    if (ge == NIL) return NIL;
    const Id go = integratePart(cf.o);
    if (go == NIL) return NIL;
    if (isC(ge, 0) && isC(go, 0)) return NIL;
    std::unordered_map<Id, Id> memo;
    Id res = NIL;
    if (!isC(ge, 0)) {
        res = substX(ge, atomNode, memo);
        if (res == NIL) return NIL;
    }
    if (!isC(go, 0)) {
        memo.clear();
        const Id odd = substX(go, atomNode, memo);
        if (odd == NIL) return NIL;
        const Id sgn = dv(X, mk(Op::Abs, X));
        res = res == NIL ? mul(sgn, odd)
                         : add(res, mul(sgn, odd));
    }
    return res;
}

// Round 476 (heavy pass item 2, part 14): integration by parts
// theta^k * B(x), k in 1..3, theta = asin/acos/atan/asinh/acosh/
// atanh of an arbitrary argument, B free of inverse-trig atoms
// and not a polynomial (polynomial B stays with rounds 349-351;
// atan of a polynomial argument is refused, respecting the
// skipped non-monomial P x atan(linear) parts rule). With
// V = int B (existing rules, must close with no Int node) the
// remainder int V * k*theta^(k-1) * theta' is tried raw, then
// split into a sum of products, each product normalised by
// merging rational powers of polynomial bases over their real
// linear/quadratic factors (factorPolyT): e.g.
// 1/((1-x)^(3/2)*sqrt(1-x^2)) -> 1/((x-1)^2*sqrt(x+1)), the
// sign from negative leading coefficients tracked as a phase
// exponent that must come out integral, else the normalisation
// is refused. sqrt(1-tanh(L)^2) is rewritten as 1/cosh(L)
// (sech > 0, no branch issue). Closes asin(x)/(1-x)^(5/2),
// asin(1/x)*(x-1)^(5/2), asin(tanh(x))*e^x and
// atan(1/cosh(x))*cosh(x)/sinh(x)^4. Domain/branch: wherever
// theta, B and the remainder form are real; the parts identity
// itself has no branch correction. Guards: one theta atom,
// <= 12 multiplicative factors, <= 8 remainder terms, subcalls
// at depth+2 (theta^(k-1) recursion terminates), results with
// an Int node refuse.
inline Id Engine::invTrigPartsAntider(Id i, int depth) {
    if (depth > 28) return NIL;
    auto isInvTrig = [](Op op) {
        return op == Op::Asin || op == Op::Acos || op == Op::Atan ||
               op == Op::Asinh || op == Op::Acosh || op == Op::Atanh;
    };
    auto scanBad = [&](Id f, Id) {
        // true if f contains Int/Pw/Floor. Inverse-trig atoms
        // in V or in the remainder result are fine (closed
        // form, e.g. atanh from the algebraic part); recursion
        // is bounded by the depth guard.
        std::unordered_map<Id, char> seen;
        std::vector<Id> stack{f};
        std::size_t cnt = 0;
        while (!stack.empty()) {
            const Id g = stack.back(); stack.pop_back();
            if (!seen.emplace(g, 1).second) continue;
            if (++cnt > 6000) return true;
            const Node gn = t[g];
            if (gn.op == Op::Int || gn.op == Op::Pw ||
                gn.op == Op::Floor) return true;
            if (!gn.hasX || gn.op == Op::Const || gn.op == Op::Var ||
                gn.op == Op::Param) continue;
            stack.push_back(gn.a);
            switch (gn.op) {
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min:
                    stack.push_back(gn.b); break;
                default: break;
            }
        }
        return false;
    };
    // Flatten multiplicative factors with integer exponents.
    struct Fac { Id base; int e; };
    std::vector<Fac> facs;
    std::function<bool(Id, int)> collect = [&](Id f, int e) -> bool {
        if (e == 0) return true;
        if (facs.size() > 16) return false;
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Mul:
                return collect(fn.a, e) && collect(fn.b, e);
            case Op::Div:
                return collect(fn.a, e) && collect(fn.b, -e);
            case Op::Neg:
                facs.push_back({cst(-1.0L), e});
                return collect(fn.a, e);
            case Op::PowI:
                if (fn.n == 0) return true;
                if (std::abs(fn.n) > 8) break;
                return collect(fn.a, e * fn.n);
            case Op::Pow:
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const) {
                    const long double v = t[fn.b].v;
                    if (v == floorl(v) && fabsl(v) <= 8.0L)
                        return collect(fn.a, e * (int)v);
                }
                break;
            default: break;
        }
        facs.push_back({f, e});
        return true;
    };
    if (!collect(i, 1) || facs.empty() || facs.size() > 12)
        return NIL;
    Id theta = NIL;
    int k = 0;
    for (const Fac& fc : facs) {
        if (!isInvTrig(t[fc.base].op)) continue;
        if (theta != NIL) return NIL;  // one atom only
        theta = fc.base;
        k = fc.e;
    }
    if (theta == NIL || k < 1 || k > 3) return NIL;
    if (t[theta].op == Op::Atan) {
        std::vector<double> co;
        if (polyCoef(t[theta].a, co)) return NIL;  // skipped rule
    }
    Id B = NIL;
    for (const Fac& fc : facs) {
        if (fc.base == theta) continue;
        const Id term = ipw(fc.base, fc.e);
        B = B == NIL ? term : mul(B, term);
    }
    if (B == NIL) return NIL;  // theta^k alone: older rules
    {
        std::vector<double> co;
        if (polyCoef(B, co)) return NIL;  // rounds 349-351
    }
    if (scanBad(B, NIL)) return NIL;
    const Id V = antider(B, depth + 2);
    if (V == NIL || scanBad(V, theta)) return NIL;
    Id dth = diff(theta);
    if (dth == NIL) return NIL;
    Id rem = mul(V, dth);
    if (k > 1) rem = mul(mul(cst((long double)k), ipw(theta, k - 1)), rem);
    // Round 515 (velocity item 2): self-referential parts. When
    // V itself contains an inverse-trig atom (the same theta,
    // or a sibling such as atan(sqrt(x/2)) for the denominator
    // sqrt(x)*(2+x)), the remainder can
    // be a constant multiple of the original integrand -- e.g.
    // atan(sqrt(x))/(sqrt(x)*(1+x)): V = 2*theta and rem is the
    // integrand itself -- and recursing on it branches
    // exponentially (the Apostol hang: depth guard bounds the
    // depth, not the branching). If rem = c*i (sampled ratio,
    // then verified by differentiating the candidate), solve
    // I = theta^k*V - c*I, i.e. I = theta^k*V/(1+c), c != -1.
    // Otherwise refuse this rule outright: a V containing an
    // inverse-trig atom whose remainder is not proportional
    // is exactly the shape
    // that explodes, and other rules / quadrature remain.
    // Domain/branch: wherever theta, B and V are real; the
    // parts identity has no branch correction, and the
    // derivative check samples the integrand's own domain.
    {
        bool vHasInvTrig = false;
        {
            std::unordered_map<Id, char> seen;
            std::vector<Id> stack{V};
            while (!stack.empty() && !vHasInvTrig) {
                const Id g = stack.back(); stack.pop_back();
                if (isInvTrig(t[g].op)) { vHasInvTrig = true; break; }
                if (!seen.emplace(g, 1).second) continue;
                const Node gn = t[g];
                if (!gn.hasX || gn.op == Op::Const ||
                    gn.op == Op::Var || gn.op == Op::Param)
                    continue;
                stack.push_back(gn.a);
                switch (gn.op) {
                    case Op::Add: case Op::Sub: case Op::Mul:
                    case Op::Div: case Op::Pow: case Op::Hypot:
                    case Op::Atan2: case Op::Max: case Op::Min:
                        stack.push_back(gn.b); break;
                    default: break;
                }
            }
        }
        if (vHasInvTrig) {
            const long double pts[] = {0.37L, 1.91L, -0.53L,
                                       2.73L, 0.11L, -1.37L,
                                       0.83L, -0.19L};
            long double c = 0.0L;
            int sampled = 0;
            bool proportional = true;
            for (const long double xt : pts) {
                const long double iv = evalAtL(i, xt);
                const long double rv = evalAtL(rem, xt);
                if (!std::isfinite(static_cast<double>(iv)) ||
                    !std::isfinite(static_cast<double>(rv)) ||
                    fabsl(iv) < 1e-12L)
                    continue;
                const long double ratio = rv / iv;
                if (sampled == 0) c = ratio;
                else if (fabsl(ratio - c) >
                         1e-9L * std::max(1.0L, fabsl(c)))
                    proportional = false;
                ++sampled;
            }
            if (!proportional || sampled < 3 ||
                fabsl(1.0L + c) < 1e-9L)
                return NIL;
            const Id cand = dv(mul(ipw(theta, k), V),
                               cst(1.0L + c));
            const Id dcand = diff(cand);
            if (dcand == NIL) return NIL;
            int checked = 0;
            for (const long double xt : pts) {
                const long double iv = evalAtL(i, xt);
                const long double dvv = evalAtL(dcand, xt);
                if (!std::isfinite(static_cast<double>(iv)) ||
                    !std::isfinite(static_cast<double>(dvv)))
                    continue;
                ++checked;
                if (fabsl(dvv - iv) >
                    1e-9L * std::max(1.0L, fabsl(iv)))
                    return NIL;
            }
            if (checked < 3) return NIL;
            return cand;
        }
    }
    // Rewrite sqrt(1-tanh(L)^2) -> 1/cosh(L) (exact) and
    // sqrt(1-(c/x)^2) -> sqrt(x^2-c^2)/x in the remainder; the
    // latter is the x > 0 form, the true one differs by
    // sign(x) per occurrence, tracked and applied to remInt.
    int recipSqrtCount = 0;
    {
        std::unordered_map<Id, Id> memo;
        std::function<Id(Id)> rw = [&](Id f) -> Id {
            if (auto it = memo.find(f); it != memo.end())
                return it->second;
            const Node fn = t[f];
            Id r = f;
            if (fn.op == Op::Sqrt && t[fn.a].op == Op::Sub &&
                isC(t[fn.a].a, 1) && t[t[fn.a].b].op == Op::PowI &&
                t[t[fn.a].b].n == 2 &&
                t[t[t[fn.a].b].a].op == Op::Tanh) {
                r = dv(cst(1.0L),
                       mk(Op::Cosh, t[t[t[fn.a].b].a].a));
            } else if (fn.op == Op::Sqrt &&
                       t[fn.a].op == Op::Sub &&
                       isC(t[fn.a].a, 1) &&
                       t[t[fn.a].b].op == Op::PowI &&
                       t[t[fn.a].b].n == 2 &&
                       t[t[t[fn.a].b].a].op == Op::Div &&
                       !t[t[t[t[fn.a].b].a].a].hasX &&
                       t[t[t[t[fn.a].b].a].b].op == Op::Var) {
                const Id cNode = t[t[t[fn.a].b].a].a;
                ++recipSqrtCount;
                r = dv(mk(Op::Sqrt,
                          sub(ipw(X, 2), ipw(cNode, 2))), X);
            } else if (fn.hasX && fn.op != Op::Const &&
                       fn.op != Op::Var && fn.op != Op::Param) {
                const Id a = rw(fn.a);
                switch (fn.op) {
                    case Op::Add: case Op::Sub: case Op::Mul:
                    case Op::Div: case Op::Pow: case Op::Hypot:
                    case Op::Atan2: case Op::Max: case Op::Min: {
                        const Id b = rw(fn.b);
                        if (a != fn.a || b != fn.b)
                            r = mk(fn.op, a, b);
                        break;
                    }
                    case Op::PowI:
                        if (a != fn.a) r = mk(Op::PowI, a, 0, 0, fn.n);
                        break;
                    default:
                        if (a != fn.a) r = mk(fn.op, a);
                        break;
                }
            }
            memo.emplace(f, r);
            return r;
        };
        rem = rw(rem);
    }
    if (scanBad(rem, theta)) return NIL;
    // Normalise a product of rational powers of polynomial bases.
    auto normalize = [&](Id f) -> Id {
        struct RF { Id base; long double e; };
        std::vector<RF> rf;
        long double coeff = 1.0L;
        std::function<bool(Id, long double)> col =
            [&](Id g, long double e) -> bool {
            if (e == 0.0L) return true;
            if (rf.size() > 24) return false;
            const Node gn = t[g];
            switch (gn.op) {
                case Op::Mul:
                    return col(gn.a, e) && col(gn.b, e);
                case Op::Div:
                    return col(gn.a, e) && col(gn.b, -e);
                case Op::Neg:
                    if (e != floorl(e)) return false;
                    if ((long long)e % 2 != 0) coeff = -coeff;
                    return col(gn.a, e);
                case Op::PowI:
                    return col(gn.a, e * gn.n);
                case Op::Sqrt:
                    return col(gn.a, e * 0.5L);
                case Op::Cbrt:
                    return col(gn.a, e / 3.0L);
                case Op::Pow:
                    if (!t[gn.b].hasX &&
                        t[gn.b].op == Op::Const) {
                        const long double v = t[gn.b].v;
                        for (int q = 1; q <= 12; ++q) {
                            const long double p = roundl(v * q);
                            if (fabsl(v - p / q) < 1e-12L)
                                return col(gn.a, e * p / q);
                        }
                    }
                    break;
                case Op::Const: {
                    const long double v = gn.v;
                    if (v > 0.0L) { coeff *= powl(v, e); return true; }
                    if (v < 0.0L && e == floorl(e)) {
                        coeff *= powl(v, e); return true;
                    }
                    return false;
                }
                default: break;
            }
            rf.push_back({g, e});
            return true;
        };
        if (!col(f, 1.0L)) return NIL;
        // Merge exponents per monic polynomial factor / atom.
        struct Merged { std::vector<double> poly; Id atom; long double e; };
        std::vector<Merged> mg;
        // Per original base: exponent, lc sign, merged indices.
        struct BaseInfo { long double e; int lcSign; std::vector<int> idx; };
        std::vector<BaseInfo> bases;
        auto addMerged = [&](const std::vector<double>& poly,
                             Id atom, long double e) -> int {
            for (std::size_t j = 0; j < mg.size(); ++j) {
                Merged& m = mg[j];
                if (atom != NIL) {
                    if (m.atom == atom) { m.e += e; return (int)j; }
                    continue;
                }
                if (m.atom != NIL || m.poly.size() != poly.size())
                    continue;
                bool same = true;
                for (std::size_t q = 0; q < poly.size(); ++q)
                    if (std::abs(m.poly[q] - poly[q]) >
                        1e-9 * (1.0 + std::abs(poly[q])))
                        same = false;
                if (same) { m.e += e; return (int)j; }
            }
            mg.push_back({poly, atom, e});
            return (int)mg.size() - 1;
        };
        for (const RF& r : rf) {
            std::vector<double> co;
            if (polyCoef(r.base, co) && co.size() >= 2) {
                double lc;
                std::vector<std::vector<double>> fac;
                if (!factorPolyT<double>(co, lc, fac)) return NIL;
                coeff *= powl(fabsl((long double)lc), r.e);
                BaseInfo bi{r.e, lc < 0.0 ? -1 : 1, {}};
                for (const auto& fp : fac)
                    bi.idx.push_back(addMerged(fp, NIL, r.e));
                bases.push_back(bi);
            } else {
                addMerged({}, r.base, r.e);
            }
        }
        // Orientation per merged factor: written s*(monic poly).
        // Heuristic s = -1 for a linear factor with root > 0
        // ((1-x) rather than (x-1)), +1 otherwise; if the total
        // phase exponent is not integral, search orientations
        // closest to the heuristic that make it integral.
        const int nm = (int)mg.size();
        if (nm > 16) return NIL;
        std::vector<int> orient(nm, 1);
        for (int j = 0; j < nm; ++j)
            if (mg[j].atom == NIL && mg[j].poly.size() == 2 &&
                mg[j].poly[0] < 0.0)
                orient[j] = -1;  // root -poly[0] > 0
        auto phaseOf = [&](const std::vector<int>& sgn) {
            long double ph = 0.0L;
            for (const BaseInfo& bi : bases) {
                int sigma = bi.lcSign;
                for (int ix : bi.idx) sigma *= sgn[ix];
                if (sigma < 0) ph += bi.e;
            }
            return ph;
        };
        long double phase = phaseOf(orient);
        if (fabsl(phase - roundl(phase)) > 1e-9L) {
            bool found = false;
            int bestFlips = nm + 1;
            std::vector<int> best = orient;
            for (long mask = 0; mask < (1L << nm); ++mask) {
                std::vector<int> cand = orient;
                int flips = 0;
                for (int j = 0; j < nm; ++j)
                    if (mask & (1L << j)) { cand[j] = -cand[j]; ++flips; }
                if (flips >= bestFlips) continue;
                const long double ph = phaseOf(cand);
                if (fabsl(ph - roundl(ph)) <= 1e-9L) {
                    found = true; bestFlips = flips;
                    best = cand; phase = ph;
                }
            }
            if (!found) return NIL;
            orient = best;
        }
        if ((long long)roundl(phase) % 2 != 0) coeff = -coeff;
        // Canonical numerator/denominator form: negative
        // exponents go to the denominator with positive power,
        // the shape the algebraic rules recognise.
        Id num = cst(coeff), den = NIL;
        for (int j = 0; j < nm; ++j) {
            const Merged& m = mg[j];
            if (fabsl(m.e) < 1e-12L) continue;
            std::vector<double> pc = m.poly;
            if (orient[j] < 0)
                for (double& v : pc) v = -v;
            const Id base = m.atom != NIL ? m.atom
                                          : fromCoef(pc, 0);
            const long double ae = fabsl(m.e);
            const Id term = (ae == floorl(ae) && ae <= 12.0L)
                ? ipw(base, (int)ae) : pw(base, cst(ae));
            if (m.e > 0) num = mul(num, term);
            else den = den == NIL ? term : mul(den, term);
        }
        return den == NIL ? num : dv(num, den);
    };
    // Split remainder into sum of products and integrate each.
    std::vector<Id> terms;
    std::function<bool(Id, int)> split = [&](Id f, int sgn) -> bool {
        if (terms.size() > 8) return false;
        const Node fn = t[f];
        if (fn.op == Op::Add)
            return split(fn.a, sgn) && split(fn.b, sgn);
        if (fn.op == Op::Sub)
            return split(fn.a, sgn) && split(fn.b, -sgn);
        if (fn.op == Op::Neg) return split(fn.a, -sgn);
        if (fn.op == Op::Mul) {
            // distribute over an Add/Sub factor, one level deep
            if (t[fn.a].op == Op::Add || t[fn.a].op == Op::Sub)
                return split(mul(t[fn.a].a, fn.b), sgn) &&
                       split(mul(t[fn.a].b, fn.b),
                             t[fn.a].op == Op::Add ? sgn : -sgn);
            if (t[fn.b].op == Op::Add || t[fn.b].op == Op::Sub)
                return split(mul(fn.a, t[fn.b].a), sgn) &&
                       split(mul(fn.a, t[fn.b].b),
                             t[fn.b].op == Op::Add ? sgn : -sgn);
        }
        if (fn.op == Op::Div &&
            (t[fn.a].op == Op::Add || t[fn.a].op == Op::Sub))
            return split(dv(t[fn.a].a, fn.b), sgn) &&
                   split(dv(t[fn.a].b, fn.b),
                         t[fn.a].op == Op::Add ? sgn : -sgn);
        terms.push_back(sgn > 0 ? f : ng(f));
        return true;
    };
    Id remInt = NIL;
    {
        const Id raw = antider(rem, depth + 2);
        if (raw != NIL && !scanBad(raw, theta)) remInt = raw;
    }
    if (remInt == NIL) {
        if (!split(rem, 1) || terms.empty() || terms.size() > 8)
            return NIL;
        Id sum = NIL;
        for (const Id term : terms) {
            Id ti = antider(term, depth + 2);
            if (ti == NIL || scanBad(ti, theta)) {
                const Id norm = normalize(term);
                if (norm == NIL) return NIL;
                ti = antider(norm, depth + 2);
                if (ti == NIL || scanBad(ti, theta)) return NIL;
            }
            sum = sum == NIL ? ti : add(sum, ti);
        }
        remInt = sum;
    }
    if (remInt == NIL) return NIL;
    if (recipSqrtCount % 2 != 0)
        remInt = mul(dv(X, mk(Op::Abs, X)), remInt);
    return sub(mul(ipw(theta, k), V), remInt);
}

// Round 472 (heavy pass item 2, part 10): fractional powers of
// rational functions of tan(L), L = a*x+b. With u = tan(L),
// dx = du/(a*(1+u^2)); sin/cos of even multiples of L and even
// powers of sin/cos(k*L) are rational in u (as in round 380),
// so the whole integrand becomes an algebraic function F(u)
// built from u by +,-,*,/ and rational powers, and the integral
// is (1/a)*int F(u)/(1+u^2) du, closed by the algebraic rules
// on a dummy variable and substituted back u = tan(L). When
// F(u)/(1+u^2) is u times a function of w = u^2 (u-parity
// tracked through the tree; fractional powers need even parity,
// so sqrt(u^2*h) never becomes u*sqrt(h)), w = tan(L)^2 is
// tried first: (1/(2a))*int G(w) dw. Closes e.g.
// 1/(4+3*tan(2x))^(3/2), tan(x)/(sqrt(tan(x))-1)^2,
// sqrt(cot(2x)/cot(x)) and the (1-8*tan(x)^2)^(1/3) pair.
// A tan atom and a fractional power are required (pure
// rational stays with round 380). Domain/branch: valid where
// cos(L) != 0 and F(tan(L)) is real; the atan(tan(L)) jump is
// cancelled by the floor correction of round 430 on the u
// route; on the w route w -> +inf from both sides of
// L = pi/2, so no jump arises. Guards: multiples as in round
// 380, tree depth <= 40, dummy result must have no Int node;
// anything else rejects (quadrature fallback).
template <typename TT> inline Id Engine::tanFracPowAntiderT(Id i, int depth) {
    struct Atom { Op op; TT a, b; };
    std::vector<Atom> atoms;
    bool hasFrac = false;
    std::function<bool(Id, int)> walk = [&](Id f, int d) -> bool {
        if (d > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) return !hasUnboundParam(f) && !hasFreeYZ(f);
        switch (fn.op) {
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                return walk(fn.a, d + 1) && walk(fn.b, d + 1);
            case Op::Neg: case Op::Sqrt: case Op::Cbrt:
                if (fn.op != Op::Neg) hasFrac = true;
                return walk(fn.a, d + 1);
            case Op::PowI:
                return fn.n >= -12 && fn.n <= 12 && walk(fn.a, d + 1);
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                if (fabsl(ev) > 12.0L) return false;
                if (fabsl(ev - roundl(ev)) > 1e-12L) hasFrac = true;
                return walk(fn.a, d + 1);
            }
            case Op::Tan: case Op::Sin: case Op::Cos: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                atoms.push_back({fn.op, a, b});
                return true;
            }
            default: return false;
        }
    };
    if (!walk(i, 0) || !hasFrac) return NIL;
    TT a0 = TT(0), b0 = TT(0);
    for (const Atom& at : atoms)
        if (at.op == Op::Tan &&
            (a0 == TT(0) || fabsl((long double)at.a) < fabsl((long double)a0))) {
            a0 = at.a; b0 = at.b;
        }
    if (a0 == TT(0)) {
        // Round 474: no tan atom -- take the smallest-|a| sin/cos
        // atom as L. Conversion then only succeeds when every
        // sin/cos occurs in an even power or even multiple (so
        // the integrand is rational in u=tan(L) up to fractional
        // powers), e.g. sqrt(2+3*sec(L)^2), (4-5*sec(L)^2)^(3/2).
        for (const Atom& at : atoms)
            if (a0 == TT(0) ||
                fabsl((long double)at.a) < fabsl((long double)a0)) {
                a0 = at.a; b0 = at.b;
            }
        if (a0 == TT(0)) return NIL;
    }
    auto multOf = [&](const Atom& at, int& k) -> bool {
        const long double kd = (long double)(at.a / a0);
        const long double kr = roundl(kd);
        if (fabsl(kd - kr) > 1e-9L || kr == 0.0L || fabsl(kr) > 8.0L) return false;
        if (fabsl((long double)at.b - kr * (long double)b0) >
            1e-9L * (1.0L + fabsl((long double)at.b))) return false;
        k = static_cast<int>(kr);
        return true;
    };
    for (const Atom& at : atoms) {
        int k;
        if (!multOf(at, k)) return NIL;
    }
    using Poly = std::vector<TT>;
    auto mulP = [&](const Poly& p, const Poly& q) {
        Poly r(p.size() + q.size() - 1, TT(0));
        for (std::size_t x = 0; x < p.size(); ++x)
            for (std::size_t y = 0; y < q.size(); ++y) r[x + y] += p[x] * q[y];
        return r;
    };
    // (1+i*u)^m = re + i*im; cos(mL)+i*sin(mL) = that/(1+u^2)^(m/2).
    auto reIm = [&](int m, Poly& re, Poly& im) {
        re = Poly{TT(1)}; im = Poly{TT(0)};
        for (int e = 0; e < m; ++e) {
            Poly nre(re.size() + 1, TT(0)), nim(im.size() + 1, TT(0));
            for (std::size_t x = 0; x < re.size(); ++x) nre[x] += re[x];
            for (std::size_t x = 0; x < im.size(); ++x) nre[x + 1] -= im[x];
            for (std::size_t x = 0; x < im.size(); ++x) nim[x] += im[x];
            for (std::size_t x = 0; x < re.size(); ++x) nim[x + 1] += re[x];
            re = nre; im = nim;
        }
    };
    auto pow1pu2 = [&](int m) {
        Poly d{TT(1)};
        for (int e = 0; e < m; ++e) d = mulP(d, Poly{TT(1), TT(0), TT(1)});
        return d;
    };
    // sin(kL)/cos(kL), k even nonzero, as a rational tree in u.
    auto sinCosEvenTree = [&](Op op, int k) -> Id {
        const int m = k > 0 ? k : -k;
        Poly re, im;
        reIm(m, re, im);
        Poly num = op == Op::Cos ? re : im;
        if (op == Op::Sin && k < 0) for (TT& v : num) v = -v;
        return dv(fromCoefT<TT>(num, 0), fromCoefT<TT>(pow1pu2(m / 2), 0));
    };
    // sin(kL)^2 / cos(kL)^2, any k != 0, as a rational tree in u.
    auto sinCosSqTree = [&](Op op, int k) -> Id {
        const int m = k > 0 ? k : -k;
        Poly re, im;
        reIm(m, re, im);
        const Poly& base = op == Op::Cos ? re : im;
        return dv(fromCoefT<TT>(mulP(base, base), 0),
                  fromCoefT<TT>(pow1pu2(m), 0));
    };
    // Round 474: tree for f^2 as a rational function of u=tan(L),
    // for even integer powers of reciprocals/products such as
    // (1/cos(L))^2 = 1+u^2 and (1/sin(L))^2 = (1+u^2)/u^2, which
    // the plain conversion rejects (odd multiple). NIL when f^2
    // is not rational in u by these rules.
    std::function<Id(Id, int)> sqConv = [&](Id f, int d) -> Id {
        if (d > 40) return NIL;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v1 = evalAtL(f, 0.37L), v2 = evalAtL(f, 1.91L);
            if (!std::isfinite(static_cast<double>(v1)) || v1 != v2)
                return NIL;
            return cst(v1 * v1);
        }
        switch (fn.op) {
            case Op::Sin: case Op::Cos: {
                TT a, b; int k;
                if (!linT<TT>(fn.a, a, b) ||
                    !multOf({fn.op, a, b}, k)) return NIL;
                return sinCosSqTree(fn.op, k);
            }
            case Op::Tan: {
                TT a, b; int k;
                if (!linT<TT>(fn.a, a, b) ||
                    !multOf({fn.op, a, b}, k)) return NIL;
                if (k == 1 || k == -1) return ipw(X, 2);
                const int m = k > 0 ? k : -k;
                Poly re, im;
                reIm(m, re, im);
                return dv(ipw(fromCoefT<TT>(im, 0), 2),
                          ipw(fromCoefT<TT>(re, 0), 2));
            }
            case Op::Mul: case Op::Div: {
                const Id A = sqConv(fn.a, d + 1);
                if (A == NIL) return NIL;
                const Id B = sqConv(fn.b, d + 1);
                if (B == NIL) return NIL;
                return fn.op == Op::Mul ? mul(A, B) : dv(A, B);
            }
            case Op::Neg: return sqConv(fn.a, d + 1);
            case Op::PowI: {
                const Id A = sqConv(fn.a, d + 1);
                return A == NIL ? NIL : ipw(A, fn.n);
            }
            default: return NIL;
        }
    };
    std::function<Id(Id, int)> conv = [&](Id f, int d) -> Id {
        if (d > 40) return NIL;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v1 = evalAtL(f, 0.37L), v2 = evalAtL(f, 1.91L);
            if (!std::isfinite(static_cast<double>(v1)) || v1 != v2) return NIL;
            return cst(v1);
        }
        switch (fn.op) {
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div: {
                const Id A = conv(fn.a, d + 1);
                if (A == NIL) return NIL;
                const Id B = conv(fn.b, d + 1);
                if (B == NIL) return NIL;
                return fn.op == Op::Add ? add(A, B)
                     : fn.op == Op::Sub ? sub(A, B)
                     : fn.op == Op::Mul ? mul(A, B) : dv(A, B);
            }
            case Op::Neg: {
                const Id A = conv(fn.a, d + 1);
                return A == NIL ? NIL : ng(A);
            }
            case Op::Sqrt: case Op::Cbrt: {
                const Id A = conv(fn.a, d + 1);
                return A == NIL ? NIL : mk(fn.op, A);
            }
            case Op::PowI: case Op::Pow: {
                int n;
                bool isInt;
                if (fn.op == Op::PowI) { n = fn.n; isInt = true; }
                else {
                    const long double ev = static_cast<long double>(t[fn.b].v);
                    isInt = fabsl(ev - roundl(ev)) <= 1e-12L;
                    n = static_cast<int>(roundl(ev));
                }
                if (isInt && n % 2 == 0 && n != 0) {
                    const Id sq = sqConv(fn.a, d + 1);
                    if (sq != NIL) return ipw(sq, n / 2);
                    // else fall through: even multiples may still
                    // convert directly (sin(2L)+cos(2L))^2 etc.
                }
                const Id A = conv(fn.a, d + 1);
                if (A == NIL) return NIL;
                return isInt ? ipw(A, n) : mk(Op::Pow, A, fn.b);
            }
            case Op::Tan: {
                TT a, b; int k;
                if (!linT<TT>(fn.a, a, b) || !multOf({fn.op, a, b}, k))
                    return NIL;
                if (k == 1) return X;
                const int m = k > 0 ? k : -k;
                Poly re, im;
                reIm(m, re, im);
                Id r = dv(fromCoefT<TT>(im, 0), fromCoefT<TT>(re, 0));
                return k > 0 ? r : ng(r);
            }
            case Op::Sin: case Op::Cos: {
                TT a, b; int k;
                if (!linT<TT>(fn.a, a, b) || !multOf({fn.op, a, b}, k))
                    return NIL;
                if (k % 2 != 0) return NIL;  // odd multiple: sqrt factor
                return sinCosEvenTree(fn.op, k);
            }
            default: return NIL;
        }
    };
    const Id F = conv(i, 0);
    if (F == NIL) return NIL;
    // Collapse rational-in-u subtrees to a single N/D tree, so
    // fractional-power bases reach the algebraic rules in
    // normalized form (5*u^2/(1+u^2)-1 -> (4*u^2-1)/(1+u^2)).
    struct NRes { bool isRat; Poly N, D; Id tree; };
    std::function<NRes(Id, int)> norm = [&](Id f, int d) -> NRes {
        const Node fn = t[f];
        auto stripX = [](Poly& N, Poly& Dd) {
            std::size_t sN = 0, sD = 0;
            while (sN < N.size() && N[sN] == TT(0)) ++sN;
            while (sD < Dd.size() && Dd[sD] == TT(0)) ++sD;
            const std::size_t s = std::min(sN, sD);
            if (s > 0 && s < N.size() && s < Dd.size()) {
                N.erase(N.begin(), N.begin() + static_cast<long>(s));
                Dd.erase(Dd.begin(), Dd.begin() + static_cast<long>(s));
            }
        };
        // Round 474: cancel a common polynomial factor of N and
        // Dd (e.g. (1-u^2)*u/(1-u^2) -> u), which otherwise
        // blocks the algebraic dummy rules.
        auto cancelGcd = [&](Poly& N, Poly& Dd) {
            if (pzero(N) || pzero(Dd)) return;
            const Poly g = polyGCDT<TT>(N, Dd);
            if (g.size() <= 1) return;
            Poly qN = polyDivModT<TT>(N, g).first;
            Poly qD = polyDivModT<TT>(Dd, g).first;
            if (!pzero(qN) && !pzero(qD)) { N = qN; Dd = qD; }
        };
        auto ratTree = [&](const Poly& N, const Poly& Dd) -> Id {
            Poly n = N, dd = Dd;
            while (n.size() > 1 && n.back() == TT(0)) n.pop_back();
            while (dd.size() > 1 && dd.back() == TT(0)) dd.pop_back();
            if (dd.size() == 1 && dd[0] == TT(1)) return fromCoefT<TT>(n, 0);
            return dv(fromCoefT<TT>(n, 0), fromCoefT<TT>(dd, 0));
        };
        if (d > 40 || !fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            return {true, Poly{static_cast<TT>(v)}, Poly{TT(1)}, cst(v)};
        }
        if (fn.op == Op::Var)
            return {true, Poly{TT(0), TT(1)}, Poly{TT(1)}, X};
        if (fn.op == Op::Add || fn.op == Op::Sub ||
            fn.op == Op::Mul || fn.op == Op::Div) {
            NRes A = norm(fn.a, d + 1), B = norm(fn.b, d + 1);
            if (A.isRat && B.isRat) {
                Poly N, Dd;
                if (fn.op == Op::Add || fn.op == Op::Sub) {
                    const TT s = fn.op == Op::Add ? TT(1) : TT(-1);
                    Poly p = mulP(A.N, B.D), q = mulP(B.N, A.D);
                    N.assign(std::max(p.size(), q.size()), TT(0));
                    for (std::size_t x = 0; x < p.size(); ++x) N[x] += p[x];
                    for (std::size_t x = 0; x < q.size(); ++x) N[x] += s * q[x];
                    Dd = mulP(A.D, B.D);
                } else if (fn.op == Op::Mul) {
                    N = mulP(A.N, B.N); Dd = mulP(A.D, B.D);
                } else {
                    N = mulP(A.N, B.D); Dd = mulP(A.D, B.N);
                }
                bool zeroD = true;
                for (TT v : Dd) if (v != TT(0)) zeroD = false;
                stripX(N, Dd);
                cancelGcd(N, Dd);
                if (!zeroD && N.size() <= 25 && Dd.size() <= 25)
                    return {true, N, Dd, ratTree(N, Dd)};
            }
            Id tr = fn.op == Op::Add ? add(A.tree, B.tree)
                  : fn.op == Op::Sub ? sub(A.tree, B.tree)
                  : fn.op == Op::Mul ? mul(A.tree, B.tree)
                                     : dv(A.tree, B.tree);
            return {false, {}, {}, tr};
        }
        if (fn.op == Op::Neg) {
            NRes A = norm(fn.a, d + 1);
            if (A.isRat) {
                for (TT& v : A.N) v = -v;
                A.tree = ratTree(A.N, A.D);
                return A;
            }
            return {false, {}, {}, ng(A.tree)};
        }
        if (fn.op == Op::PowI ||
            (fn.op == Op::Pow &&
             fabsl(static_cast<long double>(t[fn.b].v) -
                   roundl(static_cast<long double>(t[fn.b].v))) <= 1e-12L)) {
            const int n = fn.op == Op::PowI
                ? fn.n
                : static_cast<int>(roundl(
                      static_cast<long double>(t[fn.b].v)));
            NRes A = norm(fn.a, d + 1);
            if (A.isRat && n >= -12 && n <= 12) {
                Poly N{TT(1)}, Dd{TT(1)};
                const Poly& bN = n >= 0 ? A.N : A.D;
                const Poly& bD = n >= 0 ? A.D : A.N;
                for (int e = 0; e < (n >= 0 ? n : -n); ++e) {
                    N = mulP(N, bN); Dd = mulP(Dd, bD);
                }
                stripX(N, Dd);
                cancelGcd(N, Dd);
                if (N.size() <= 25 && Dd.size() <= 25)
                    return {true, N, Dd, ratTree(N, Dd)};
            }
            return {false, {}, {}, ipw(A.tree, n)};
        }
        if (fn.op == Op::Pow || fn.op == Op::Sqrt || fn.op == Op::Cbrt) {
            NRes A = norm(fn.a, d + 1);
            Id tr = fn.op == Op::Pow ? mk(Op::Pow, A.tree, fn.b)
                                     : mk(fn.op, A.tree);
            return {false, {}, {}, tr};
        }
        return {false, {}, {}, f};
    };
    const Id D = norm(dv(F, add(cst(1.0L), ipw(X, 2))), 0).tree;
    const Id tanNode = mk(Op::Tan, linNodeT<TT>(a0, b0));
    std::function<bool(Id)> hasInt = [&](Id f) -> bool {
        std::unordered_map<Id, char> seen;
        std::function<bool(Id, int)> rec = [&](Id g, int d) -> bool {
            if (d > 200 || !t[g].hasX) return false;
            if (!seen.emplace(g, 1).second) return false;
            const Node gn = t[g];
            if (gn.op == Op::Int) return true;
            if (gn.op == Op::Const || gn.op == Op::Var || gn.op == Op::Param)
                return false;
            if (rec(gn.a, d + 1)) return true;
            switch (gn.op) {
                case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                case Op::Pow: case Op::Hypot: case Op::Atan2:
                case Op::Max: case Op::Min:
                    return rec(gn.b, d + 1);
                case Op::Pw:
                    return rec(gn.b, d + 1) || rec(gn.c, d + 1);
                default: return false;
            }
        };
        return rec(f, 0);
    };
    // u-parity rewrite: node = u^e * G(w), w = u^2, e in {0,1},
    // G a tree in the dummy (read as w). Fractional powers and
    // roots require e == 0 in their base.
    std::function<bool(Id, int, int&, Id&)> evenRw =
        [&](Id f, int d, int& e, Id& out) -> bool {
        if (d > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) { e = 0; out = f; return true; }
        auto normE = [&](int& ee, Id& oo) {
            while (ee >= 2) { oo = mul(oo, X); ee -= 2; }
            while (ee < 0) { oo = dv(oo, X); ee += 2; }
        };
        int e1, e2;
        Id A, B;
        switch (fn.op) {
            case Op::Var: e = 1; out = cst(1.0L); return true;
            case Op::Add: case Op::Sub:
                if (!evenRw(fn.a, d + 1, e1, A) ||
                    !evenRw(fn.b, d + 1, e2, B) || e1 != e2) return false;
                e = e1;
                out = fn.op == Op::Add ? add(A, B) : sub(A, B);
                return true;
            case Op::Mul: case Op::Div:
                if (!evenRw(fn.a, d + 1, e1, A) ||
                    !evenRw(fn.b, d + 1, e2, B)) return false;
                e = fn.op == Op::Mul ? e1 + e2 : e1 - e2;
                out = fn.op == Op::Mul ? mul(A, B) : dv(A, B);
                normE(e, out);
                return true;
            case Op::Neg:
                if (!evenRw(fn.a, d + 1, e, A)) return false;
                out = ng(A);
                return true;
            case Op::PowI:
                if (!evenRw(fn.a, d + 1, e1, A)) return false;
                e = e1 * fn.n;
                out = ipw(A, fn.n);
                normE(e, out);
                return true;
            case Op::Pow: {
                const long double ev = static_cast<long double>(t[fn.b].v);
                if (fabsl(ev - roundl(ev)) <= 1e-12L) {
                    if (!evenRw(fn.a, d + 1, e1, A)) return false;
                    e = e1 * static_cast<int>(roundl(ev));
                    out = ipw(A, static_cast<int>(roundl(ev)));
                    normE(e, out);
                    return true;
                }
                if (!evenRw(fn.a, d + 1, e1, A) || e1 != 0) return false;
                e = 0;
                out = mk(Op::Pow, A, fn.b);
                return true;
            }
            case Op::Sqrt: case Op::Cbrt:
                if (!evenRw(fn.a, d + 1, e1, A) || e1 != 0) return false;
                e = 0;
                out = mk(fn.op, A);
                return true;
            default: return false;
        }
    };
    // w = tan(L)^2 route first (cheaper, no branch jump).
    int e;
    Id Gw;
    if (evenRw(D, 0, e, Gw) && e == 1) {
        const Id H = antider(Gw, depth + 1);
        if (H != NIL && !hasInt(H)) {
            std::unordered_map<Id, Id> memo;
            const Id res = substX(H, ipw(tanNode, 2), memo);
            if (res != NIL)
                return mul(cst(1.0L / (2.0L * (long double)a0)), res);
        }
    }
    const Id G = antider(D, depth + 1);
    if (G == NIL || hasInt(G)) return NIL;
    std::unordered_map<Id, Id> memo;
    Id res = substX(G, tanNode, memo);
    if (res == NIL) return NIL;
    {   // Branch correction: res jumps by J = G(-inf)-G(+inf)
        // (times sign(a0)) as L crosses pi/2 mod pi; adding
        // -J*floor((L+pi/2)/pi) cancels it. J is exact via the
        // affine-atan coefficient of round 430 when available
        // (J = -pi*S there); for non-affine atan forms such as
        // atan(u/sqrt(u^2+2)) it is estimated from G(-M)-G(M),
        // M = 1e6, 2e6 with Richardson extrapolation,
        // requiring convergence (a diverging
        // difference is a genuine pole, not a jump).
        const long double pi = std::numbers::pi_v<long double>;
        const Id fArg = dv(add(linNodeT<TT>(a0, b0), cst(pi / 2.0L)), cst(pi));
        long double S;
        if (atanJumpCoef(G, S)) {
            if (S != 0.0L)
                res = add(res, mul(cst(pi * S), mk(Op::Floor, fArg)));
        } else {
            const long double d1 = evalAtL(G, -1.0e6L) - evalAtL(G, 1.0e6L);
            const long double d2 = evalAtL(G, -2.0e6L) - evalAtL(G, 2.0e6L);
            if (std::isfinite(static_cast<double>(d1)) &&
                std::isfinite(static_cast<double>(d2)) &&
                fabsl(d2 - d1) <= 1e-6L * (1.0L + fabsl(d2)) &&
                fabsl(d2) > 1e-12L) {
                // Richardson: kills the c/M^2 term, shrinks c/M.
                const long double J = (4.0L * d2 - d1) / 3.0L;
                res = add(res, mul(cst(-J), mk(Op::Floor, fArg)));
            }
        }
    }
    return mul(cst(1.0L / (long double)a0), res);
}

// Round 482 (heavy pass item 2, part 19): algebraic reduction
// under u = tan(L), L = a*x+b, with sign factors. Every
// sin/cos/tan(k*L) atom is a term sigma*B(u), B algebraic in the
// dummy u, sigma in {1, s, g, s*g} x {1, f} where
// s = sgn(cos L), g = sgn(tan L) (so sin L = s*u/sqrt(1+u^2),
// cos L = s/sqrt(1+u^2)) and f = sqrt(-1) formal, pulled out of
// half-integer powers of negative-definite rational bases
// (e.g. (4-5*sec(L)^2)^(3/2) = -f*(1+5*u^2)^(3/2)). Terms form a
// ring (s^2 = g^2 = 1, f^2 = -1); quotients use conjugates.
// Half-integer powers of a rational base R(u) extract square
// factors u^e, (1+u^2)^w and the constant content, so
// sqrt(tan(L)*tan(2L)) = g*u*sqrt(2/(1-u^2)) and
// sqrt(4-cot(L)^2) = g*sqrt(u^2-1/4)*2/u reach the dummy rules
// in normalized form. The integral is (1/a)*sum_k sigma_k *
// int B_k(u)/(1+u^2) du, each dummy integral closed by the
// algebraic rules (w = u^2 route when B_k/(1+u^2) is odd in u),
// substituted back u = tan(L), with a floor((L+pi/2)/pi) jump
// correction from the dummy limits at +-inf and the sign
// factor limits across L = pi/2. Pure rational trig needs a
// tan atom and an even-multiple sin/cos atom (the rest stays
// with Weierstrass/tan rules); fractional powers need a tan
// atom, an even-multiple atom, or a reciprocal trig factor.
// Domain/branch: valid where cos(L) != 0 and the integrand is
// real; formal (f factor) where a half-integer-power base is
// negative-definite, as in round 473. Guards: |k| <= 8, tree
// depth <= 40, dummy results must have no Int node.
template <typename TT> inline Id Engine::tanAlgAntiderT(Id i, int depth) {
    struct Atom { Op op; TT a, b; };
    std::vector<Atom> atoms;
    bool hasFrac = false, hasTan = false, hasRecip = false;
    std::function<bool(Id, int, bool)> walk =
        [&](Id f, int d, bool recip) -> bool {
        if (d > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) return !hasUnboundParam(f) && !hasFreeYZ(f);
        switch (fn.op) {
            case Op::Add: case Op::Sub: case Op::Mul:
                return walk(fn.a, d + 1, recip) &&
                       walk(fn.b, d + 1, recip);
            case Op::Div:
                return walk(fn.a, d + 1, recip) &&
                       walk(fn.b, d + 1, true);
            case Op::Neg: case Op::Sqrt: case Op::Cbrt:
                if (fn.op != Op::Neg) hasFrac = true;
                return walk(fn.a, d + 1, recip);
            case Op::PowI:
                return fn.n >= -12 && fn.n <= 12 &&
                       walk(fn.a, d + 1, recip || fn.n < 0);
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev =
                    static_cast<long double>(t[fn.b].v);
                if (fabsl(ev) > 12.0L) return false;
                if (fabsl(ev - roundl(ev)) > 1e-12L) hasFrac = true;
                return walk(fn.a, d + 1, recip || ev < 0);
            }
            case Op::Tan: case Op::Sin: case Op::Cos: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                atoms.push_back({fn.op, a, b});
                if (fn.op == Op::Tan) hasTan = true;
                if (recip) hasRecip = true;
                return true;
            }
            default: return false;
        }
    };
    if (!walk(i, 0, false) || atoms.empty()) return NIL;
    TT a0 = TT(0), b0 = TT(0);
    for (const Atom& at : atoms)
        if (at.op == Op::Tan &&
            (a0 == TT(0) || fabsl((long double)at.a) <
                                fabsl((long double)a0))) {
            a0 = at.a; b0 = at.b;
        }
    if (a0 == TT(0))
        for (const Atom& at : atoms)
            if (a0 == TT(0) || fabsl((long double)at.a) <
                                   fabsl((long double)a0)) {
                a0 = at.a; b0 = at.b;
            }
    if (a0 == TT(0)) return NIL;
    auto multOf = [&](const Atom& at, int& k) -> bool {
        const long double kd = (long double)(at.a / a0);
        const long double kr = roundl(kd);
        if (fabsl(kd - kr) > 1e-9L || kr == 0.0L ||
            fabsl(kr) > 8.0L) return false;
        if (fabsl((long double)at.b - kr * (long double)b0) >
            1e-9L * (1.0L + fabsl((long double)at.b))) return false;
        k = static_cast<int>(kr);
        return true;
    };
    bool hasEven = false;
    for (const Atom& at : atoms) {
        int k;
        if (!multOf(at, k)) return NIL;
        if (at.op != Op::Tan && k % 2 == 0) hasEven = true;
    }
    if (!hasFrac && !(hasTan && hasEven)) return NIL;
    if (hasFrac && !(hasTan || hasEven || hasRecip)) return NIL;
    using Poly = std::vector<TT>;
    auto mulP = [&](const Poly& p, const Poly& q) {
        Poly r(p.size() + q.size() - 1, TT(0));
        for (std::size_t x = 0; x < p.size(); ++x)
            for (std::size_t y = 0; y < q.size(); ++y)
                r[x + y] += p[x] * q[y];
        return r;
    };
    auto reIm = [&](int m, Poly& re, Poly& im) {
        re = Poly{TT(1)}; im = Poly{TT(0)};
        for (int e = 0; e < m; ++e) {
            Poly nre(re.size() + 1, TT(0)), nim(im.size() + 1, TT(0));
            for (std::size_t x = 0; x < re.size(); ++x) nre[x] += re[x];
            for (std::size_t x = 0; x < im.size(); ++x)
                nre[x + 1] -= im[x];
            for (std::size_t x = 0; x < im.size(); ++x) nim[x] += im[x];
            for (std::size_t x = 0; x < re.size(); ++x)
                nim[x + 1] += re[x];
            re = nre; im = nim;
        }
    };
    auto pow1pu2 = [&](int m) {
        Poly d{TT(1)};
        for (int e = 0; e < m; ++e)
            d = mulP(d, Poly{TT(1), TT(0), TT(1)});
        return d;
    };
    // Rational normalization of dummy trees (as in round 472),
    // plus flattening of Mul/Div factor lists so nested
    // quotients reach the dummy rules as a single fraction.
    struct NRes { bool isRat; Poly N, D; Id tree; };
    std::function<bool(Id, Id, int)> treeEq =
        [&](Id f, Id g, int d) -> bool {
        if (f == g) return true;
        if (d > 40) return false;
        const Node fn = t[f], gn = t[g];
        if (fn.op != gn.op || fn.n != gn.n) return false;
        if (fn.op == Op::Const) return fn.v == gn.v;
        if (fn.op == Op::Var || fn.op == Op::Param) return true;
        if (!treeEq(fn.a, gn.a, d + 1)) return false;
        switch (fn.op) {
            case Op::Add: case Op::Sub: case Op::Mul:
            case Op::Div: case Op::Pow:
                return treeEq(fn.b, gn.b, d + 1);
            default: return true;
        }
    };
    std::function<Id(Id, int)> flatten = [&](Id f, int d) -> Id {
        std::vector<Id> num, den;
        bool neg = false;
        std::function<void(Id, bool, int)> col =
            [&](Id g, bool inv, int dd) {
            if (dd > 40) { (inv ? den : num).push_back(g); return; }
            const Node gn = t[g];
            if (gn.op == Op::Mul) {
                col(gn.a, inv, dd + 1); col(gn.b, inv, dd + 1);
            } else if (gn.op == Op::Div) {
                col(gn.a, inv, dd + 1); col(gn.b, !inv, dd + 1);
            } else if (gn.op == Op::Neg) {
                neg = !neg; col(gn.a, inv, dd + 1);
            } else if (gn.op == Op::PowI && gn.n < 0) {
                col(ipw(gn.a, -gn.n), !inv, dd + 1);
            } else {
                (inv ? den : num).push_back(g);
            }
        };
        col(f, false, d);
        for (std::size_t x = 0; x < num.size();) {
            std::size_t y = 0;
            while (y < den.size() && !treeEq(num[x], den[y], 0)) ++y;
            if (y == den.size()) { ++x; continue; }
            den.erase(den.begin() + static_cast<long>(y));
            num.erase(num.begin() + static_cast<long>(x));
        }
        Id n = cst(1.0L), dd2 = cst(1.0L);
        for (Id g : num) n = mul(n, g);
        for (Id g : den) dd2 = mul(dd2, g);
        Id r = dv(n, dd2);
        return neg ? ng(r) : r;
    };
    std::function<NRes(Id, int)> norm = [&](Id f, int d) -> NRes {
        const Node fn = t[f];
        auto stripX = [](Poly& N, Poly& Dd) {
            std::size_t sN = 0, sD = 0;
            while (sN < N.size() && N[sN] == TT(0)) ++sN;
            while (sD < Dd.size() && Dd[sD] == TT(0)) ++sD;
            const std::size_t s = std::min(sN, sD);
            if (s > 0 && s < N.size() && s < Dd.size()) {
                N.erase(N.begin(), N.begin() + static_cast<long>(s));
                Dd.erase(Dd.begin(), Dd.begin() + static_cast<long>(s));
            }
        };
        auto cancelGcd = [&](Poly& N, Poly& Dd) {
            if (pzero(N) || pzero(Dd)) return;
            const Poly g = polyGCDT<TT>(N, Dd);
            if (g.size() <= 1) return;
            Poly qN = polyDivModT<TT>(N, g).first;
            Poly qD = polyDivModT<TT>(Dd, g).first;
            if (!pzero(qN) && !pzero(qD)) { N = qN; Dd = qD; }
        };
        auto ratTree = [&](const Poly& N, const Poly& Dd) -> Id {
            Poly n = N, dd = Dd;
            while (n.size() > 1 && n.back() == TT(0)) n.pop_back();
            while (dd.size() > 1 && dd.back() == TT(0)) dd.pop_back();
            if (dd.size() == 1 && dd[0] == TT(1))
                return fromCoefT<TT>(n, 0);
            return dv(fromCoefT<TT>(n, 0), fromCoefT<TT>(dd, 0));
        };
        if (d > 40 || !fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            return {true, Poly{static_cast<TT>(v)}, Poly{TT(1)},
                    cst(v)};
        }
        if (fn.op == Op::Var)
            return {true, Poly{TT(0), TT(1)}, Poly{TT(1)}, X};
        if (fn.op == Op::Add || fn.op == Op::Sub ||
            fn.op == Op::Mul || fn.op == Op::Div) {
            NRes A = norm(fn.a, d + 1), B = norm(fn.b, d + 1);
            if (A.isRat && B.isRat) {
                Poly N, Dd;
                if (fn.op == Op::Add || fn.op == Op::Sub) {
                    const TT s = fn.op == Op::Add ? TT(1) : TT(-1);
                    Poly p = mulP(A.N, B.D), q = mulP(B.N, A.D);
                    N.assign(std::max(p.size(), q.size()), TT(0));
                    for (std::size_t x = 0; x < p.size(); ++x)
                        N[x] += p[x];
                    for (std::size_t x = 0; x < q.size(); ++x)
                        N[x] += s * q[x];
                    Dd = mulP(A.D, B.D);
                } else if (fn.op == Op::Mul) {
                    N = mulP(A.N, B.N); Dd = mulP(A.D, B.D);
                } else {
                    N = mulP(A.N, B.D); Dd = mulP(A.D, B.N);
                }
                bool zeroD = true;
                for (TT v : Dd) if (v != TT(0)) zeroD = false;
                stripX(N, Dd);
                cancelGcd(N, Dd);
                if (!zeroD && N.size() <= 25 && Dd.size() <= 25)
                    return {true, N, Dd, ratTree(N, Dd)};
            }
            Id tr = fn.op == Op::Add ? add(A.tree, B.tree)
                  : fn.op == Op::Sub ? sub(A.tree, B.tree)
                  : fn.op == Op::Mul ? mul(A.tree, B.tree)
                                     : dv(A.tree, B.tree);
            if (fn.op == Op::Mul || fn.op == Op::Div) {
                tr = flatten(tr, 0);
                // Combine pairs of identical sqrt factors into
                // their (rational) base, then re-normalize:
                // sqrt(1+u^2)^2 in a denominator is 1+u^2.
                std::vector<Id> nf, df;
                std::function<void(Id, bool, int)> col2 =
                    [&](Id g, bool inv, int dd) {
                    if (dd > 40) { (inv ? df : nf).push_back(g); return; }
                    const Node gn = t[g];
                    if (gn.op == Op::Mul) {
                        col2(gn.a, inv, dd + 1);
                        col2(gn.b, inv, dd + 1);
                    } else if (gn.op == Op::Div) {
                        col2(gn.a, inv, dd + 1);
                        col2(gn.b, !inv, dd + 1);
                    } else {
                        (inv ? df : nf).push_back(g);
                    }
                };
                col2(tr, false, 0);
                bool changed = false;
                for (std::vector<Id>* vec : {&nf, &df}) {
                    for (std::size_t x = 0; x < vec->size(); ++x) {
                        if (t[(*vec)[x]].op != Op::Sqrt) continue;
                        for (std::size_t y = x + 1; y < vec->size();
                             ++y) {
                            if (!treeEq((*vec)[y], (*vec)[x], 0))
                                continue;
                            const Id base = t[(*vec)[x]].a;
                            vec->erase(vec->begin() +
                                       static_cast<long>(y));
                            (*vec)[x] = base;
                            changed = true;
                            break;
                        }
                    }
                }
                if (changed && d < 40) {
                    Id nn = cst(1.0L), dd3 = cst(1.0L);
                    for (Id g : nf) nn = mul(nn, g);
                    for (Id g : df) dd3 = mul(dd3, g);
                    return norm(dv(nn, dd3), d + 1);
                }
            }
            return {false, {}, {}, tr};
        }
        if (fn.op == Op::Neg) {
            NRes A = norm(fn.a, d + 1);
            if (A.isRat) {
                for (TT& v : A.N) v = -v;
                A.tree = ratTree(A.N, A.D);
                return A;
            }
            return {false, {}, {}, ng(A.tree)};
        }
        if (fn.op == Op::PowI ||
            (fn.op == Op::Pow &&
             fabsl(static_cast<long double>(t[fn.b].v) -
                   roundl(static_cast<long double>(t[fn.b].v))) <=
                 1e-12L)) {
            const int n = fn.op == Op::PowI
                ? fn.n
                : static_cast<int>(roundl(
                      static_cast<long double>(t[fn.b].v)));
            NRes A = norm(fn.a, d + 1);
            if (A.isRat && n >= -12 && n <= 12) {
                Poly N{TT(1)}, Dd{TT(1)};
                const Poly& bN = n >= 0 ? A.N : A.D;
                const Poly& bD = n >= 0 ? A.D : A.N;
                for (int e = 0; e < (n >= 0 ? n : -n); ++e) {
                    N = mulP(N, bN); Dd = mulP(Dd, bD);
                }
                stripX(N, Dd);
                cancelGcd(N, Dd);
                if (N.size() <= 25 && Dd.size() <= 25)
                    return {true, N, Dd, ratTree(N, Dd)};
            }
            if (d < 40 && (t[A.tree].op == Op::Mul ||
                           t[A.tree].op == Op::Div)) {
                const Node an = t[A.tree];
                Id tr = an.op == Op::Mul
                    ? mul(ipw(an.a, n), ipw(an.b, n))
                    : dv(ipw(an.a, n), ipw(an.b, n));
                return norm(tr, d + 1);
            }
            if (d < 40 && t[A.tree].op == Op::Sqrt) {
                NRes Q = norm(t[A.tree].a, d + 1);
                if (Q.isRat) {
                    if (n % 2 == 0) {
                        Poly N{TT(1)}, Dd{TT(1)};
                        const Poly& bN = n >= 0 ? Q.N : Q.D;
                        const Poly& bD = n >= 0 ? Q.D : Q.N;
                        for (int e = 0; e < (n >= 0 ? n : -n) / 2;
                             ++e) {
                            N = mulP(N, bN); Dd = mulP(Dd, bD);
                        }
                        return {true, N, Dd, ratTree(N, Dd)};
                    }
                    Id tr = n > 0
                        ? mul(ipw(Q.tree, (n - 1) / 2),
                              mk(Op::Sqrt, Q.tree))
                        : dv(cst(1.0L),
                             mul(ipw(Q.tree, (-n - 1) / 2),
                                 mk(Op::Sqrt, Q.tree)));
                    return norm(tr, d + 1);
                }
            }
            return {false, {}, {}, ipw(A.tree, n)};
        }
        if (fn.op == Op::Pow || fn.op == Op::Sqrt ||
            fn.op == Op::Cbrt) {
            NRes A = norm(fn.a, d + 1);
            Id tr = fn.op == Op::Pow ? mk(Op::Pow, A.tree, fn.b)
                                     : mk(fn.op, A.tree);
            return {false, {}, {}, tr};
        }
        return {false, {}, {}, f};
    };
    // Terms over sign keys: bit0 s, bit1 g, bit2 f.
    struct Terms { Id v[8]; };
    auto zeroT = [] {
        Terms T;
        for (Id& x : T.v) x = NIL;
        return T;
    };
    auto oneT = [&](Id tree, int key) {
        Terms T = zeroT();
        T.v[key] = tree;
        return T;
    };
    std::function<Terms(const Terms&, const Terms&, bool)> addT =
        [&](const Terms& A, const Terms& B, bool subB) {
        Terms R = zeroT();
        for (int k = 0; k < 8; ++k) {
            if (A.v[k] == NIL && B.v[k] == NIL) continue;
            if (B.v[k] == NIL) R.v[k] = A.v[k];
            else if (A.v[k] == NIL)
                R.v[k] = subB ? ng(B.v[k]) : B.v[k];
            else
                R.v[k] = subB ? sub(A.v[k], B.v[k])
                              : add(A.v[k], B.v[k]);
        }
        return R;
    };
    std::function<Terms(const Terms&, const Terms&)> mulT =
        [&](const Terms& A, const Terms& B) {
        Terms R = zeroT();
        for (int i2 = 0; i2 < 8; ++i2) if (A.v[i2] != NIL)
            for (int j = 0; j < 8; ++j) if (B.v[j] != NIL) {
                Id tr = mul(A.v[i2], B.v[j]);
                if ((i2 & 4) && (j & 4)) tr = ng(tr);
                const int k = i2 ^ j;
                R.v[k] = R.v[k] == NIL ? tr : add(R.v[k], tr);
            }
        return R;
    };
    std::function<bool(const Terms&, const Terms&, Terms&)> divT =
        [&](const Terms& A, const Terms& B, Terms& R) {
        int dcnt = 0, dkey = -1;
        for (int k = 0; k < 8; ++k)
            if (B.v[k] != NIL) { ++dcnt; dkey = k; }
        if (dcnt == 1) {
            // 1/(sigma*D) = sigma/D for s/g; 1/(f*D) = -f/D.
            R = zeroT();
            for (int k = 0; k < 8; ++k) {
                if (A.v[k] == NIL) continue;
                Id tr = dv(A.v[k], B.v[dkey]);
                if (!(k & 4) && (dkey & 4)) tr = ng(tr);
                const int kk = k ^ dkey;
                R.v[kk] = R.v[kk] == NIL ? tr : add(R.v[kk], tr);
            }
            return true;
        }
        Terms num = A, den = B;
        for (int bit : {1, 2, 4}) {
            bool has = false;
            for (int k = 0; k < 8; ++k)
                if ((k & bit) && den.v[k] != NIL) has = true;
            if (!has) continue;
            Terms conj = den;
            for (int k = 0; k < 8; ++k)
                if ((k & bit) && conj.v[k] != NIL)
                    conj.v[k] = ng(conj.v[k]);
            num = mulT(num, conj);
            den = mulT(den, conj);
        }
        if (den.v[0] == NIL) return false;
        for (int k = 1; k < 8; ++k)
            if (den.v[k] != NIL) return false;
        R = zeroT();
        for (int k = 0; k < 8; ++k)
            if (num.v[k] != NIL) R.v[k] = dv(num.v[k], den.v[0]);
        return true;
    };
    std::function<bool(const Terms&, int, Terms&)> powIT =
        [&](const Terms& A, int n, Terms& R) {
        if (n == 0) { R = oneT(cst(1.0L), 0); return true; }
        if (n < 0) {
            Terms P;
            if (!powIT(A, -n, P)) return false;
            return divT(oneT(cst(1.0L), 0), P, R);
        }
        int cnt = 0, key = -1;
        for (int k = 0; k < 8; ++k)
            if (A.v[k] != NIL) { ++cnt; key = k; }
        if (cnt == 1) {
            int k2 = (n % 2) ? (key & 3) : 0;
            bool neg = false;
            if (key & 4) {
                if (n % 2) k2 |= 4;
                if (n % 4 == 2 || n % 4 == 3) neg = true;
            }
            Id tr = ipw(A.v[key], n);
            R = oneT(neg ? ng(tr) : tr, k2);
            return true;
        }
        if (n > 6) return false;
        R = oneT(cst(1.0L), 0);
        for (int e = 0; e < n; ++e) R = mulT(R, A);
        return true;
    };
    auto defSign = [](Poly p) -> int {
        while (p.size() > 1 && p.back() == TT(0)) p.pop_back();
        if (p.size() == 1)
            return p[0] > TT(0) ? 1 : (p[0] < TT(0) ? -1 : 0);
        bool allPos = p[0] > TT(0), allNeg = p[0] < TT(0);
        for (TT v : p) {
            if (v < TT(0)) allPos = false;
            if (v > TT(0)) allNeg = false;
        }
        if (allPos) return 1;
        if (allNeg) return -1;
        if (p.size() == 3) {
            const TT disc = p[1] * p[1] - TT(4) * p[2] * p[0];
            if (disc < TT(0))
                return p[2] > TT(0) ? 1 : -1;
        }
        return 0;
    };
    // (base)^(m/2), m odd, base a dummy tree; square-factor
    // extraction when base is rational in u.
    std::function<bool(Id, int, Terms&)> powHalf =
        [&](Id base, int m, Terms& R) -> bool {
        if (m == 0 || m % 2 == 0 || m > 7 || m < -7) return false;
        NRes nr = norm(base, 0);
        if (!nr.isRat) {
            Id tr = m == 1 ? mk(Op::Sqrt, nr.tree)
                  : m == -1 ? dv(cst(1.0L), mk(Op::Sqrt, nr.tree))
                            : mk(Op::Pow, nr.tree,
                                 cst(m / 2.0L));
            R = oneT(tr, 0);
            return true;
        }
        Poly N = nr.N, D = nr.D;
        auto valuation = [](Poly& p) {
            int v = 0;
            while (p.size() > 1 && p[0] == TT(0)) {
                p.erase(p.begin());
                ++v;
            }
            return v;
        };
        const int e = valuation(N) - valuation(D);
        auto quadMult = [&](Poly& p) {
            int w = 0;
            const Poly q{TT(1), TT(0), TT(1)};
            while (p.size() >= 3) {
                auto qr = polyDivModT<TT>(p, q);
                bool remZero = true;
                TT scale = TT(0);
                for (TT v : p)
                    scale = std::max(scale, v < TT(0) ? -v : v);
                for (TT v : qr.second)
                    if ((v < TT(0) ? -v : v) >
                        TT(1e-9L) * (TT(1) + scale))
                        remZero = false;
                if (!remZero || pzero(qr.first)) break;
                p = qr.first;
                ++w;
            }
            return w;
        };
        const int w = quadMult(N) - quadMult(D);
        const TT lcN = N.back(), lcD = D.back();
        if (lcN == TT(0) || lcD == TT(0)) return false;
        const long double c =
            fabsl((long double)(lcN / lcD));
        const TT cN = (lcD < TT(0) ? TT(-1) : TT(1)) *
                      (lcN < TT(0) ? -lcN : lcN);
        Poly hN = N, hD = D;
        for (TT& v : hN) v /= cN;
        for (TT& v : hD) v /= lcD;
        if (hD[0] < TT(0)) {
            for (TT& v : hN) v = -v;
            for (TT& v : hD) v = -v;
        }
        int key = 0;
        const int dsN = defSign(hN), dsD = defSign(hD);
        if ((dsN < 0 && dsD > 0) || (dsN > 0 && dsD < 0)) {
            key |= 4;  // formal f = sqrt(-1)
            if (dsN < 0) for (TT& v : hN) v = -v;
            else for (TT& v : hD) v = -v;
        }
        if ((m % 4 == 3 || m % 4 == -1) && (key & 4)) {
            // f^m for m = 3 mod 4 is -f: fold the sign below.
        }
        Id tree = cst(powl(c, m / 2.0L));
        // u factor: |u|^(e*m/2)
        const int em = e * m;
        if (em % 2 == 0) {
            const int E = em / 2;
            if (E % 2 != 0) key |= 2;  // |u|^E = g*u^E, E odd
            tree = mul(tree, ipw(X, E));
        } else {
            // h > 0: domain forces sign(u)^e = +1 side; else
            // |u|^(em/2) with an Abs base.
            const Id base = (defSign(hN) > 0 && defSign(hD) > 0)
                ? X : mk(Op::Abs, X);
            Id uf = em > 0
                ? mul(ipw(base, (em - 1) / 2), mk(Op::Sqrt, base))
                : dv(cst(1.0L),
                     mul(ipw(base, (-em - 1) / 2),
                         mk(Op::Sqrt, base)));
            tree = mul(tree, uf);
        }
        // (1+u^2) factor: exponent w*m/2, base positive.
        const int wm = w * m;
        const Id quad = add(cst(1.0L), ipw(X, 2));
        if (wm % 2 == 0) {
            tree = mul(tree, ipw(quad, wm / 2));
        } else if (wm > 0) {
            tree = mul(tree, mul(ipw(quad, (wm - 1) / 2),
                                 mk(Op::Sqrt, quad)));
        } else {
            tree = mul(tree, dv(cst(1.0L),
                                mul(ipw(quad, (-wm - 1) / 2),
                                    mk(Op::Sqrt, quad))));
        }
        // h factor: (hN/hD)^(m/2) as sqrt(hN)/sqrt(hD) powers.
        auto isOne = [](const Poly& p) {
            return p.size() == 1 && p[0] == TT(1);
        };
        if (!(isOne(hN) && isOne(hD))) {
            Id hTree = dv(fromCoefT<TT>(hN, 0),
                          fromCoefT<TT>(hD, 0));
            Id hf;
            if (m == 1 || m == -1) {
                Id sq = dv(isOne(hN) ? cst(1.0L)
                                     : mk(Op::Sqrt,
                                          fromCoefT<TT>(hN, 0)),
                           isOne(hD) ? cst(1.0L)
                                     : mk(Op::Sqrt,
                                          fromCoefT<TT>(hD, 0)));
                hf = m == 1 ? sq : dv(cst(1.0L), sq);
            } else if (m > 0) {
                hf = mul(ipw(hTree, (m - 1) / 2),
                         dv(isOne(hN) ? cst(1.0L)
                                      : mk(Op::Sqrt,
                                           fromCoefT<TT>(hN, 0)),
                            isOne(hD) ? cst(1.0L)
                                      : mk(Op::Sqrt,
                                           fromCoefT<TT>(hD, 0))));
            } else {
                hf = dv(cst(1.0L),
                        mul(ipw(hTree, (-m - 1) / 2),
                            dv(isOne(hN) ? cst(1.0L)
                                         : mk(Op::Sqrt,
                                              fromCoefT<TT>(hN, 0)),
                               isOne(hD) ? cst(1.0L)
                                         : mk(Op::Sqrt,
                                              fromCoefT<TT>(hD, 0)))));
            }
            tree = mul(tree, hf);
        }
        if ((key & 4) && (m % 4 == 3 || m % 4 == -1))
            tree = ng(tree);  // f^3 = -f, f^-1 = -f
        R = oneT(tree, key);
        return true;
    };
    std::function<bool(Id, int, Terms&)> conv;
    // Square of an integrand subtree as a rational dummy tree,
    // when it is a product/quotient/power of atoms (sec(L)^2 =
    // 1+u^2, sin(L)^2 = u^2/(1+u^2)); NIL otherwise. Even
    // powers go through here so no sqrt(1+u^2) factors survive.
    std::function<Id(Id, int)> convSq = [&](Id f, int d) -> Id {
        if (d > 40) return NIL;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v))) return NIL;
            return cst(v * v);
        }
        switch (fn.op) {
            case Op::Mul: case Op::Div: {
                const Id A = convSq(fn.a, d + 1);
                if (A == NIL) return NIL;
                const Id B = convSq(fn.b, d + 1);
                if (B == NIL) return NIL;
                return fn.op == Op::Mul ? mul(A, B) : dv(A, B);
            }
            case Op::Neg: return convSq(fn.a, d + 1);
            case Op::PowI: {
                const Id A = convSq(fn.a, d + 1);
                return A == NIL ? NIL : ipw(A, fn.n);
            }
            case Op::Pow: {
                const long double ev =
                    static_cast<long double>(t[fn.b].v);
                if (fabsl(ev - roundl(ev)) > 1e-12L) return NIL;
                const Id A = convSq(fn.a, d + 1);
                return A == NIL ? NIL
                                : ipw(A, static_cast<int>(roundl(ev)));
            }
            case Op::Sqrt: {
                Terms A;
                if (!conv(fn.a, d + 1, A)) return NIL;
                int cnt = 0;
                for (int k = 0; k < 8; ++k)
                    if (A.v[k] != NIL) ++cnt;
                return cnt == 1 && A.v[0] != NIL ? A.v[0] : NIL;
            }
            case Op::Tan: case Op::Sin: case Op::Cos: {
                TT aa, bb; int k;
                if (!linT<TT>(fn.a, aa, bb) ||
                    !multOf({fn.op, aa, bb}, k)) return NIL;
                const int m = k > 0 ? k : -k;
                Poly re, im;
                reIm(m, re, im);
                if (fn.op == Op::Tan) {
                    Id r = dv(fromCoefT<TT>(im, 0),
                              fromCoefT<TT>(re, 0));
                    return ipw(r, 2);
                }
                const Poly& num = fn.op == Op::Cos ? re : im;
                return dv(ipw(fromCoefT<TT>(num, 0), 2),
                          fromCoefT<TT>(pow1pu2(m), 0));
            }
            default: return NIL;
        }
    };
    conv = [&](Id f, int d, Terms& R) -> bool {
        if (d > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v1 = evalAtL(f, 0.37L);
            const long double v2 = evalAtL(f, 1.91L);
            if (!std::isfinite(static_cast<double>(v1)) ||
                v1 != v2) return false;
            R = oneT(cst(v1), 0);
            return true;
        }
        Terms A, B;
        switch (fn.op) {
            case Op::Add: case Op::Sub:
                if (!conv(fn.a, d + 1, A) ||
                    !conv(fn.b, d + 1, B)) return false;
                R = addT(A, B, fn.op == Op::Sub);
                return true;
            case Op::Mul:
                if (!conv(fn.a, d + 1, A) ||
                    !conv(fn.b, d + 1, B)) return false;
                R = mulT(A, B);
                return true;
            case Op::Div:
                if (!conv(fn.a, d + 1, A) ||
                    !conv(fn.b, d + 1, B)) return false;
                return divT(A, B, R);
            case Op::Neg:
                if (!conv(fn.a, d + 1, A)) return false;
                R = addT(zeroT(), A, true);
                return true;
            case Op::Sqrt: case Op::Cbrt: {
                if (!conv(fn.a, d + 1, A)) return false;
                int cnt = 0, key = -1;
                for (int k = 0; k < 8; ++k)
                    if (A.v[k] != NIL) { ++cnt; key = k; }
                if (cnt != 1) return false;
                if (fn.op == Op::Sqrt) {
                    if (key != 0) return false;
                    return powHalf(A.v[0], 1, R);
                }
                if (key & 4) return false;
                R = oneT(mk(Op::Cbrt, A.v[key]), key);
                return true;
            }
            case Op::PowI:
                if (fn.n != 0 && fn.n % 2 == 0) {
                    const Id sq = convSq(fn.a, d + 1);
                    if (sq != NIL) {
                        R = oneT(ipw(sq, fn.n / 2), 0);
                        return true;
                    }
                }
                if (!conv(fn.a, d + 1, A)) return false;
                return powIT(A, fn.n, R);
            case Op::Pow: {
                const long double ev =
                    static_cast<long double>(t[fn.b].v);
                if (!conv(fn.a, d + 1, A)) return false;
                if (fabsl(ev - roundl(ev)) <= 1e-12L) {
                    const int n = static_cast<int>(roundl(ev));
                    if (n != 0 && n % 2 == 0) {
                        const Id sq = convSq(fn.a, d + 1);
                        if (sq != NIL) {
                            R = oneT(ipw(sq, n / 2), 0);
                            return true;
                        }
                    }
                    return powIT(A, n, R);
                }
                int cnt = 0, key = -1;
                for (int k = 0; k < 8; ++k)
                    if (A.v[k] != NIL) { ++cnt; key = k; }
                if (cnt != 1 || key != 0) return false;
                const long double ev2 = 2.0L * ev;
                if (fabsl(ev2 - roundl(ev2)) <= 1e-12L)
                    return powHalf(A.v[0],
                                   static_cast<int>(roundl(ev2)), R);
                R = oneT(mk(Op::Pow, A.v[0], fn.b), 0);
                return true;
            }
            case Op::Tan: {
                TT a, b; int k;
                if (!linT<TT>(fn.a, a, b) ||
                    !multOf({fn.op, a, b}, k)) return false;
                if (k == 1) { R = oneT(X, 0); return true; }
                const int m = k > 0 ? k : -k;
                Poly re, im;
                reIm(m, re, im);
                Id r = dv(fromCoefT<TT>(im, 0),
                          fromCoefT<TT>(re, 0));
                R = oneT(k > 0 ? r : ng(r), 0);
                return true;
            }
            case Op::Sin: case Op::Cos: {
                TT a, b; int k;
                if (!linT<TT>(fn.a, a, b) ||
                    !multOf({fn.op, a, b}, k)) return false;
                const int m = k > 0 ? k : -k;
                Poly re, im;
                reIm(m, re, im);
                Poly num = fn.op == Op::Cos ? re : im;
                if (fn.op == Op::Sin && k < 0)
                    for (TT& v : num) v = -v;
                if (k % 2 == 0) {
                    R = oneT(dv(fromCoefT<TT>(num, 0),
                                fromCoefT<TT>(pow1pu2(m / 2), 0)),
                             0);
                    return true;
                }
                const Id quad = add(cst(1.0L), ipw(X, 2));
                Id tr = dv(fromCoefT<TT>(num, 0),
                           ipw(mk(Op::Sqrt, quad), m));
                R = oneT(tr, 1);  // s factor
                return true;
            }
            default: return false;
        }
    };
    Terms T;
    if (!conv(i, 0, T)) return NIL;
    std::function<bool(Id)> hasInt = [&](Id f) -> bool {
        std::unordered_map<Id, char> seen;
        std::function<bool(Id, int)> rec = [&](Id g, int d) -> bool {
            if (d > 200 || !t[g].hasX) return false;
            if (!seen.emplace(g, 1).second) return false;
            const Node gn = t[g];
            if (gn.op == Op::Int) return true;
            if (gn.op == Op::Const || gn.op == Op::Var ||
                gn.op == Op::Param) return false;
            if (rec(gn.a, d + 1)) return true;
            switch (gn.op) {
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min:
                    return rec(gn.b, d + 1);
                case Op::Pw:
                    return rec(gn.b, d + 1) || rec(gn.c, d + 1);
                default: return false;
            }
        };
        return rec(f, 0);
    };
    // u-parity rewrite (as in round 472): node = u^e * G(w).
    std::function<bool(Id, int, int&, Id&)> evenRw =
        [&](Id f, int d, int& e, Id& out) -> bool {
        if (d > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) { e = 0; out = f; return true; }
        auto normE = [&](int& ee, Id& oo) {
            while (ee >= 2) { oo = mul(oo, X); ee -= 2; }
            while (ee < 0) { oo = dv(oo, X); ee += 2; }
        };
        int e1, e2;
        Id A, B;
        switch (fn.op) {
            case Op::Var: e = 1; out = cst(1.0L); return true;
            case Op::Add: case Op::Sub:
                if (!evenRw(fn.a, d + 1, e1, A) ||
                    !evenRw(fn.b, d + 1, e2, B) || e1 != e2)
                    return false;
                e = e1;
                out = fn.op == Op::Add ? add(A, B) : sub(A, B);
                return true;
            case Op::Mul: case Op::Div:
                if (!evenRw(fn.a, d + 1, e1, A) ||
                    !evenRw(fn.b, d + 1, e2, B)) return false;
                e = fn.op == Op::Mul ? e1 + e2 : e1 - e2;
                out = fn.op == Op::Mul ? mul(A, B) : dv(A, B);
                normE(e, out);
                return true;
            case Op::Neg:
                if (!evenRw(fn.a, d + 1, e, A)) return false;
                out = ng(A);
                return true;
            case Op::PowI:
                if (!evenRw(fn.a, d + 1, e1, A)) return false;
                e = e1 * fn.n;
                out = ipw(A, fn.n);
                normE(e, out);
                return true;
            case Op::Pow: {
                const long double ev =
                    static_cast<long double>(t[fn.b].v);
                if (fabsl(ev - roundl(ev)) <= 1e-12L) {
                    if (!evenRw(fn.a, d + 1, e1, A)) return false;
                    e = e1 * static_cast<int>(roundl(ev));
                    out = ipw(A, static_cast<int>(roundl(ev)));
                    normE(e, out);
                    return true;
                }
                if (!evenRw(fn.a, d + 1, e1, A) || e1 != 0)
                    return false;
                e = 0;
                out = mk(Op::Pow, A, fn.b);
                return true;
            }
            case Op::Sqrt: case Op::Cbrt:
                if (!evenRw(fn.a, d + 1, e1, A) || e1 != 0)
                    return false;
                e = 0;
                out = mk(fn.op, A);
                return true;
            default: return false;
        }
    };
    const Id Lnode = linNodeT<TT>(a0, b0);
    const Id tanNode = mk(Op::Tan, Lnode);
    const Id cosNode = mk(Op::Cos, Lnode);
    const long double pi = std::numbers::pi_v<long double>;
    const Id floorNode = mk(Op::Floor,
                            dv(add(Lnode, cst(pi / 2.0L)), cst(pi)));
    auto signTree = [&](int key) {
        Id r = cst(1.0L);
        if (key & 1) r = mul(r, dv(cosNode, mk(Op::Abs, cosNode)));
        if (key & 2) r = mul(r, dv(tanNode, mk(Op::Abs, tanNode)));
        if (key & 4) r = mul(r, mk(Op::Sqrt, cst(-1.0L)));
        return r;
    };
    // Limit of G at sign*inf by Richardson (c/M tail), or NaN
    // when the values do not settle (genuine pole / log growth).
    auto limitInf = [&](Id G, int sgn) -> long double {
        const long double v1 = evalAtL(G, sgn * 1.0e6L);
        const long double v2 = evalAtL(G, sgn * 2.0e6L);
        if (!std::isfinite(static_cast<double>(v1)) ||
            !std::isfinite(static_cast<double>(v2)))
            return std::numeric_limits<long double>::quiet_NaN();
        if (fabsl(v2 - v1) > 1e-6L * (1.0L + fabsl(v2)))
            return std::numeric_limits<long double>::quiet_NaN();
        return 2.0L * v2 - v1;
    };
    // Integrate one dummy piece D(u) for sign key, substitute
    // back, apply sign factor and jump correction.
    std::function<Id(Id, int, int, bool)> integratePiece =
        [&](Id D, int key, int d, bool allowSplit) -> Id {
        if (d > 6) return NIL;
        const Node dn = t[D];
        if (allowSplit && (dn.op == Op::Add || dn.op == Op::Sub)) {
            Id l = integratePiece(dn.a, key, d + 1, true);
            if (l == NIL) return NIL;
            Id r = integratePiece(dn.b, key, d + 1, true);
            if (r == NIL) return NIL;
            return dn.op == Op::Add ? add(l, r) : sub(l, r);
        }
        if (allowSplit && dn.op == Op::Div &&
            (t[dn.a].op == Op::Add || t[dn.a].op == Op::Sub)) {
            const Node an = t[dn.a];
            Id l = integratePiece(dv(an.a, dn.b), key, d + 1, true);
            if (l == NIL) return NIL;
            Id r = integratePiece(dv(an.b, dn.b), key, d + 1, true);
            if (r == NIL) return NIL;
            return an.op == Op::Add ? add(l, r) : sub(l, r);
        }
        Id res = NIL;
        long double gL = 0, gR = 0;
        bool haveLimits = false;
        int e;
        Id Gw;
        if (evenRw(D, 0, e, Gw) && e == 1) {
            const Id H = antider(Gw, depth + 1);
            if (H != NIL && !hasInt(H)) {
                std::unordered_map<Id, Id> memo;
                Id sub2 = substX(H, ipw(tanNode, 2), memo);
                if (sub2 != NIL) {
                    res = mul(cst(0.5L), sub2);
                    const long double hInf = limitInf(H, 1);
                    if (std::isfinite(
                            static_cast<double>(hInf))) {
                        gL = gR = 0.5L * hInf;
                        haveLimits = true;
                    }
                }
            }
        }
        if (res == NIL) {
            const Id G = antider(D, depth + 1);
            if (G == NIL || hasInt(G)) return NIL;
            std::unordered_map<Id, Id> memo;
            res = substX(G, tanNode, memo);
            if (res == NIL) return NIL;
            const long double gp = limitInf(G, 1);
            const long double gm = limitInf(G, -1);
            if (std::isfinite(static_cast<double>(gp)) &&
                std::isfinite(static_cast<double>(gm))) {
                gL = a0 > TT(0) ? gp : gm;
                gR = a0 > TT(0) ? gm : gp;
                haveLimits = true;
            }
        }
        Id out = mul(signTree(key), res);
        if (haveLimits) {
            const int parity = (key & 1 ? 1 : 0) + (key & 2 ? 1 : 0);
            const long double sa = a0 > TT(0) ? 1.0L : -1.0L;
            const long double sigL = parity % 2 ? sa : 1.0L;
            const long double sigR = parity % 2 ? -sa : 1.0L;
            const long double C = -(sigR * gR - sigL * gL) / sa;
            if (fabsl(C) > 1e-12L)
                out = add(out, mul(cst(C), floorNode));
        }
        return out;
    };
    Id total = NIL;
    const Id quad = add(cst(1.0L), ipw(X, 2));
    for (int k = 0; k < 8; ++k) {
        if (T.v[k] == NIL) continue;
        const NRes nr = norm(dv(T.v[k], quad), 0);
        Id piece = integratePiece(nr.tree, k, 0, !nr.isRat);
        if (piece == NIL) return NIL;
        total = total == NIL ? piece : add(total, piece);
    }
    if (total == NIL) return NIL;
    return mul(cst(1.0L / (long double)a0), total);
}

// Round 473 (heavy pass item 2, part 11): derivative substitution
// for algebraic functions of sin/cos of a linear argument L=a*x+b.
// Every sin/cos/tan(k*L) is A(u)+P*B(u) with u=sin(L), P=cos(L)
// (mode 0) or u=cos(L), P=sin(L) (mode 1), A/B algebraic trees in
// the dummy u, using P^2=1-u^2 for products and the conjugate
// for quotients; fractional powers need a base with B=0. When the
// whole integrand has A=0 it is P*B(u), i.e. cos(L)*B(sin(L)) or
// sin(L)*B(cos(L)), and the integral is (1/a)*int B(u) du resp.
// -(1/a)*int B(u) du with u substituted back (no branch jump:
// sin/cos are continuous). A fractional power is required (pure
// rational trig stays with Weierstrass/tan rules). If the dummy
// integral fails, a sum split and one sqrt-difference
// rationalization (num/(sqrt(Q1)-sqrt(Q2))) are tried. Closes
// e.g. cos(x)*(2*(1+2*sin(x))^(1/4)-cos(x)^2)/(1+2*sin(x))^(3/2),
// cos(x)*(-cos(x)^2-5*sin(x)^2)^(3/2), cos(2x)^(3/2)/cos(x)^3,
// (3*sin(x)^3-cos(x)*sin(4x))/(csc(x)^2*cos(2x)^(7/2)) and
// cos(3x)/(sqrt(3*cos(x)^2-sin(x)^2)-sqrt(8*cos(x)^2-1)).
// Domain/branch: valid wherever the integrand is real and
// defined (formal where a fractional-power base is negative,
// as in the second example); guards: |k|<=8, tree depth<=40,
// dummy result must have no Int node.
template <typename TT> inline Id Engine::trigDerivSubstAntiderT(Id i, int depth) {
    struct Atom { Op op; TT a, b; };
    std::vector<Atom> atoms;
    bool hasFrac = false;
    std::function<bool(Id, int)> walk = [&](Id f, int d) -> bool {
        if (d > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) return !hasUnboundParam(f) && !hasFreeYZ(f);
        switch (fn.op) {
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                return walk(fn.a, d + 1) && walk(fn.b, d + 1);
            case Op::Neg: case Op::Sqrt: case Op::Cbrt:
                if (fn.op != Op::Neg) hasFrac = true;
                return walk(fn.a, d + 1);
            case Op::PowI:
                return fn.n >= -12 && fn.n <= 12 && walk(fn.a, d + 1);
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                if (fabsl(ev) > 12.0L) return false;
                if (fabsl(ev - roundl(ev)) > 1e-12L) hasFrac = true;
                return walk(fn.a, d + 1);
            }
            case Op::Sin: case Op::Cos: case Op::Tan: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                atoms.push_back({fn.op, a, b});
                return true;
            }
            default: return false;
        }
    };
    if (!walk(i, 0) || !hasFrac || atoms.empty()) return NIL;
    std::function<bool(Id)> hasInt = [&](Id f) -> bool {
        std::unordered_map<Id, char> seen;
        std::function<bool(Id, int)> rec = [&](Id g, int d) -> bool {
            if (d > 200 || !t[g].hasX) return false;
            if (!seen.emplace(g, 1).second) return false;
            const Node gn = t[g];
            if (gn.op == Op::Int) return true;
            if (gn.op == Op::Const || gn.op == Op::Var || gn.op == Op::Param)
                return false;
            if (rec(gn.a, d + 1)) return true;
            switch (gn.op) {
                case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                case Op::Pow: case Op::Hypot: case Op::Atan2:
                case Op::Max: case Op::Min:
                    return rec(gn.b, d + 1);
                case Op::Pw:
                    return rec(gn.b, d + 1) || rec(gn.c, d + 1);
                default: return false;
            }
        };
        return rec(f, 0);
    };
    auto nodeCount = [&](Id f) {
        std::unordered_map<Id, char> seen;
        std::vector<Id> stack{f};
        std::size_t cnt = 0;
        while (!stack.empty()) {
            const Id g = stack.back();
            stack.pop_back();
            if (!seen.emplace(g, 1).second) continue;
            if (++cnt > 600) return cnt;
            const Node gn = t[g];
            if (gn.op == Op::Const || gn.op == Op::Var ||
                gn.op == Op::Param) continue;
            stack.push_back(gn.a);
            switch (gn.op) {
                case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                case Op::Pow: case Op::Hypot: case Op::Atan2:
                case Op::Max: case Op::Min:
                    stack.push_back(gn.b); break;
                case Op::Pw:
                    stack.push_back(gn.b); stack.push_back(gn.c); break;
                default: break;
            }
        }
        return cnt;
    };
    // Collapse polynomial subtrees to coefficient form, so dummy
    // bases arrive normalized (-(1-u*u)-5*u*u -> -1-4*u^2; some
    // algebraic rules do not recognize the x*x spelling).
    std::function<Id(Id, int)> normTree = [&](Id f, int d) -> Id {
        if (d > 40) return f;
        const Node fn = t[f];
        // Collapse only polynomial sums (products/powers keep
        // their factored form, which the dummy rules prefer).
        if (fn.op == Op::Add || fn.op == Op::Sub || fn.op == Op::Neg) {
            std::vector<TT> coef;
            if (polyCoefT<TT>(f, coef) && coef.size() <= 25)
                return fromCoefT<TT>(coef, 0);
        }
        switch (fn.op) {
            case Op::Add: return add(normTree(fn.a, d + 1),
                                     normTree(fn.b, d + 1));
            case Op::Sub: return sub(normTree(fn.a, d + 1),
                                     normTree(fn.b, d + 1));
            case Op::Mul: {
                // Combine a Div factor: (p/q)*r -> p*r/q etc.
                if (t[fn.a].op == Op::Div)
                    return normTree(dv(mul(t[fn.a].a, fn.b), t[fn.a].b),
                                    d + 1);
                if (t[fn.b].op == Op::Div)
                    return normTree(dv(mul(fn.a, t[fn.b].a), t[fn.b].b),
                                    d + 1);
                return mul(normTree(fn.a, d + 1),
                           normTree(fn.b, d + 1));
            }
            case Op::Div: {
                // Flip nested divisions: p/(q/r) -> p*r/q,
                // (p/q)/r -> p/(q*r).
                if (t[fn.b].op == Op::Div)
                    return normTree(dv(mul(fn.a, t[fn.b].b), t[fn.b].a),
                                    d + 1);
                if (t[fn.a].op == Op::Div)
                    return normTree(dv(t[fn.a].a, mul(t[fn.a].b, fn.b)),
                                    d + 1);
                return dv(normTree(fn.a, d + 1),
                          normTree(fn.b, d + 1));
            }
            case Op::Neg: return ng(normTree(fn.a, d + 1));
            case Op::PowI: return ipw(normTree(fn.a, d + 1), fn.n);
            case Op::Pow: return mk(Op::Pow, normTree(fn.a, d + 1), fn.b);
            case Op::Sqrt: case Op::Cbrt:
                return mk(fn.op, normTree(fn.a, d + 1));
            default: return f;
        }
    };
    // Round 474: collapse rational-in-u subtrees of the dummy
    // integrand to a single N/D tree with common polynomial
    // factors cancelled by GCD (same normalization as round
    // 472). The Rep algebra leaves factors such as
    // (1-u^2)/((1-u^2)*u) in B (from cot(L)=cos/sin through
    // tan), which block the algebraic dummy rules; collapsed,
    // cot(L)/(16+81*csc(L)^2)^(1/4) reaches the Chebyshev
    // rule as 1/(u*(16+81/u^2)^(1/4)). Fractional-power bases
    // arrive normalized too. Tried before the plain normTree
    // form, which remains as fallback.
    using Poly = std::vector<TT>;
    auto mulP = [&](const Poly& a, const Poly& b) {
        Poly r(a.size() + b.size() - 1, TT(0));
        for (std::size_t x = 0; x < a.size(); ++x)
            for (std::size_t y = 0; y < b.size(); ++y)
                r[x + y] += a[x] * b[y];
        return r;
    };
    std::function<Id(Id)> ratCollapse = [&](Id root) -> Id {
        struct NRes { bool isRat; Poly N, D; Id tree; };
        std::function<NRes(Id, int)> norm =
            [&](Id f, int d) -> NRes {
            const Node fn = t[f];
            auto ratTree = [&](Poly N, Poly Dd) -> Id {
                while (N.size() > 1 && N.back() == TT(0)) N.pop_back();
                while (Dd.size() > 1 && Dd.back() == TT(0)) Dd.pop_back();
                if (Dd.size() == 1 && Dd[0] == TT(1))
                    return fromCoefT<TT>(N, 0);
                return dv(fromCoefT<TT>(N, 0), fromCoefT<TT>(Dd, 0));
            };
            auto finish = [&](Poly N, Poly Dd) -> NRes {
                // strip common u factors, then cancel GCD
                std::size_t sN = 0, sD = 0;
                while (sN < N.size() && N[sN] == TT(0)) ++sN;
                while (sD < Dd.size() && Dd[sD] == TT(0)) ++sD;
                const std::size_t st = std::min(sN, sD);
                if (st > 0 && st < N.size() && st < Dd.size()) {
                    N.erase(N.begin(),
                            N.begin() + static_cast<long>(st));
                    Dd.erase(Dd.begin(),
                             Dd.begin() + static_cast<long>(st));
                }
                if (!pzero(N) && !pzero(Dd)) {
                    const Poly g = polyGCDT<TT>(N, Dd);
                    if (g.size() > 1) {
                        Poly qN = polyDivModT<TT>(N, g).first;
                        Poly qD = polyDivModT<TT>(Dd, g).first;
                        if (!pzero(qN) && !pzero(qD)) {
                            N = qN; Dd = qD;
                        }
                    }
                }
                return {true, N, Dd, ratTree(N, Dd)};
            };
            if (d > 40 || !fn.hasX) {
                const long double v = evalAtL(f, 0.37L);
                return {true, Poly{static_cast<TT>(v)}, Poly{TT(1)},
                        cst(v)};
            }
            if (fn.op == Op::Var)
                return {true, Poly{TT(0), TT(1)}, Poly{TT(1)}, X};
            if (fn.op == Op::Add || fn.op == Op::Sub ||
                fn.op == Op::Mul || fn.op == Op::Div) {
                NRes A = norm(fn.a, d + 1), B = norm(fn.b, d + 1);
                if (A.isRat && B.isRat) {
                    Poly N, Dd;
                    if (fn.op == Op::Add || fn.op == Op::Sub) {
                        const TT sg = fn.op == Op::Add ? TT(1) : TT(-1);
                        Poly pp = mulP(A.N, B.D), qq = mulP(B.N, A.D);
                        N.assign(std::max(pp.size(), qq.size()), TT(0));
                        for (std::size_t x = 0; x < pp.size(); ++x)
                            N[x] += pp[x];
                        for (std::size_t x = 0; x < qq.size(); ++x)
                            N[x] += sg * qq[x];
                        Dd = mulP(A.D, B.D);
                    } else if (fn.op == Op::Mul) {
                        N = mulP(A.N, B.N); Dd = mulP(A.D, B.D);
                    } else {
                        N = mulP(A.N, B.D); Dd = mulP(A.D, B.N);
                    }
                    if (!pzero(Dd) && N.size() <= 25 && Dd.size() <= 25)
                        return finish(N, Dd);
                }
                Id tr = fn.op == Op::Add ? add(A.tree, B.tree)
                      : fn.op == Op::Sub ? sub(A.tree, B.tree)
                      : fn.op == Op::Mul ? mul(A.tree, B.tree)
                                         : dv(A.tree, B.tree);
                return {false, {}, {}, tr};
            }
            if (fn.op == Op::Neg) {
                NRes A = norm(fn.a, d + 1);
                if (A.isRat) {
                    for (TT& v : A.N) v = -v;
                    A.tree = ratTree(A.N, A.D);
                    return A;
                }
                return {false, {}, {}, ng(A.tree)};
            }
            if (fn.op == Op::PowI ||
                (fn.op == Op::Pow &&
                 fabsl(static_cast<long double>(t[fn.b].v) -
                       roundl(static_cast<long double>(t[fn.b].v))) <=
                     1e-12L)) {
                const int n = fn.op == Op::PowI
                    ? fn.n
                    : static_cast<int>(roundl(
                          static_cast<long double>(t[fn.b].v)));
                NRes A = norm(fn.a, d + 1);
                if (A.isRat && n >= -12 && n <= 12) {
                    Poly N{TT(1)}, Dd{TT(1)};
                    const Poly& bN = n >= 0 ? A.N : A.D;
                    const Poly& bD = n >= 0 ? A.D : A.N;
                    for (int e = 0; e < (n >= 0 ? n : -n); ++e) {
                        N = mulP(N, bN); Dd = mulP(Dd, bD);
                    }
                    if (N.size() <= 25 && Dd.size() <= 25)
                        return finish(N, Dd);
                }
                return {false, {}, {}, ipw(A.tree, n)};
            }
            if (fn.op == Op::Pow || fn.op == Op::Sqrt ||
                fn.op == Op::Cbrt) {
                NRes A = norm(fn.a, d + 1);
                Id tr = fn.op == Op::Pow ? mk(Op::Pow, A.tree, fn.b)
                                         : mk(fn.op, A.tree);
                return {false, {}, {}, tr};
            }
            return {false, {}, {}, f};
        };
        return norm(root, 0).tree;
    };
    struct Rep { Id A, B; bool Az, Bz, ok; };
    auto zeroRep = [&]() { return Rep{cst(0.0L), cst(0.0L), true, true, true}; };
    auto oneMinus = [&]() { return sub(cst(1.0L), ipw(X, 2)); };
    std::function<Rep(const Rep&, const Rep&)> mulRep =
        [&](const Rep& p, const Rep& q) -> Rep {
        if (!p.ok || !q.ok) return Rep{NIL, NIL, false, false, false};
        Rep r;
        r.A = add(mul(p.A, q.A), mul(oneMinus(), mul(p.B, q.B)));
        r.B = add(mul(p.A, q.B), mul(p.B, q.A));
        r.Az = (p.Az || q.Az) && (p.Bz || q.Bz);
        r.Bz = (p.Az || q.Bz) && (p.Bz || q.Az);
        r.ok = nodeCount(r.A) + nodeCount(r.B) <= 600;
        return r;
    };
    std::function<Rep(const Rep&, const Rep&)> divRep =
        [&](const Rep& p, const Rep& q) -> Rep {
        if (!p.ok || !q.ok || (q.Az && q.Bz))
            return Rep{NIL, NIL, false, false, false};
        Rep r;
        if (q.Bz) {
            r.A = dv(p.A, q.A); r.B = dv(p.B, q.A);
            r.Az = p.Az; r.Bz = p.Bz;
        } else if (q.Az) {
            r.A = dv(p.B, q.B);
            r.B = dv(p.A, mul(oneMinus(), q.B));
            r.Az = p.Bz; r.Bz = p.Az;
        } else {
            const Id den = sub(mul(q.A, q.A),
                               mul(oneMinus(), mul(q.B, q.B)));
            r.A = dv(sub(mul(p.A, q.A),
                         mul(oneMinus(), mul(p.B, q.B))), den);
            r.B = dv(sub(mul(p.B, q.A), mul(p.A, q.B)), den);
            r.Az = (p.Az || q.Az) && (p.Bz || q.Bz);
            r.Bz = (p.Bz || q.Az) && (p.Az || q.Bz);
        }
        r.ok = nodeCount(r.A) + nodeCount(r.B) <= 600;
        return r;
    };
    auto atomRep = [&](Op op, int k, int mode) -> Rep {
        const int m = k > 0 ? k : -k;
        Rep r = zeroRep();
        long long binom = 1;
        for (int j = 0; j <= m; ++j) {
            if (j > 0) binom = binom * (m - j + 1) / j;
            const bool sinTerm = (j % 2 != 0);
            if (op == Op::Sin && !sinTerm) continue;
            if (op == Op::Cos && sinTerm) continue;
            const int sgn = op == Op::Sin
                ? (((j - 1) / 2) % 2 != 0 ? -1 : 1)
                : ((j / 2) % 2 != 0 ? -1 : 1);
            const int sPow = j, cPow = m - j;
            const int uPow = mode == 0 ? sPow : cPow;
            const int pPow = mode == 0 ? cPow : sPow;
            Id term = mul(cst((long double)(sgn * binom)), ipw(X, uPow));
            if (pPow / 2 > 0) term = mul(term, ipw(oneMinus(), pPow / 2));
            if (pPow % 2 == 0) { r.A = add(r.A, term); r.Az = false; }
            else { r.B = add(r.B, term); r.Bz = false; }
        }
        if (op == Op::Sin && k < 0) { r.A = ng(r.A); r.B = ng(r.B); }
        return r;
    };
    // Candidate base arguments, smallest |a| first.
    std::vector<Atom> cand;
    for (const Atom& at : atoms) {
        bool dup = false;
        for (const Atom& c : cand)
            if (c.a == at.a && c.b == at.b) dup = true;
        if (!dup) cand.push_back(at);
    }
    std::sort(cand.begin(), cand.end(), [](const Atom& p, const Atom& q) {
        return fabsl((long double)p.a) < fabsl((long double)q.a);
    });
    for (const Atom& base : cand) {
        const TT a0 = base.a, b0 = base.b;
        auto multOf = [&](const Atom& at, int& k) -> bool {
            const long double kd = (long double)(at.a / a0);
            const long double kr = roundl(kd);
            if (fabsl(kd - kr) > 1e-9L || kr == 0.0L ||
                fabsl(kr) > 8.0L) return false;
            if (fabsl((long double)at.b - kr * (long double)b0) >
                1e-9L * (1.0L + fabsl((long double)at.b))) return false;
            k = static_cast<int>(kr);
            return true;
        };
        bool allMult = true;
        for (const Atom& at : atoms) { int k; if (!multOf(at, k)) allMult = false; }
        if (!allMult) continue;
        for (int mode = 0; mode < 2; ++mode) {
            std::function<Rep(Id, int)> conv = [&](Id f, int d) -> Rep {
                const Rep bad{NIL, NIL, false, false, false};
                if (d > 40) return bad;
                const Node fn = t[f];
                if (!fn.hasX) {
                    const long double v1 = evalAtL(f, 0.37L);
                    const long double v2 = evalAtL(f, 1.91L);
                    if (!std::isfinite(static_cast<double>(v1)) ||
                        v1 != v2) return bad;
                    return Rep{cst(v1), cst(0.0L), v1 == 0.0L, true, true};
                }
                switch (fn.op) {
                    case Op::Add: case Op::Sub: {
                        const Rep p = conv(fn.a, d + 1);
                        const Rep q = conv(fn.b, d + 1);
                        if (!p.ok || !q.ok) return bad;
                        Rep r;
                        r.A = fn.op == Op::Add ? add(p.A, q.A) : sub(p.A, q.A);
                        r.B = fn.op == Op::Add ? add(p.B, q.B) : sub(p.B, q.B);
                        r.Az = p.Az && q.Az; r.Bz = p.Bz && q.Bz;
                        r.ok = nodeCount(r.A) + nodeCount(r.B) <= 600;
                        return r;
                    }
                    case Op::Mul: return mulRep(conv(fn.a, d + 1),
                                                conv(fn.b, d + 1));
                    case Op::Div: return divRep(conv(fn.a, d + 1),
                                                conv(fn.b, d + 1));
                    case Op::Neg: {
                        Rep r = conv(fn.a, d + 1);
                        if (r.ok) { r.A = ng(r.A); r.B = ng(r.B); }
                        return r;
                    }
                    case Op::PowI: case Op::Pow: {
                        int n; bool isInt;
                        if (fn.op == Op::PowI) { n = fn.n; isInt = true; }
                        else {
                            const long double ev =
                                static_cast<long double>(t[fn.b].v);
                            isInt = fabsl(ev - roundl(ev)) <= 1e-12L;
                            n = static_cast<int>(roundl(ev));
                        }
                        const Rep p = conv(fn.a, d + 1);
                        if (!p.ok) return bad;
                        if (!isInt) {
                            if (!p.Bz) return bad;
                            return Rep{mk(Op::Pow, p.A, fn.b), cst(0.0L),
                                       false, true, true};
                        }
                        if (n == 0)
                            return Rep{cst(1.0L), cst(0.0L), false, true, true};
                        Rep r{cst(1.0L), cst(0.0L), false, true, true};
                        for (int e = 0; e < (n > 0 ? n : -n); ++e) {
                            r = mulRep(r, p);
                            if (!r.ok) return bad;
                        }
                        if (n < 0)
                            r = divRep(Rep{cst(1.0L), cst(0.0L),
                                           false, true, true}, r);
                        return r;
                    }
                    case Op::Sqrt: case Op::Cbrt: {
                        const Rep p = conv(fn.a, d + 1);
                        if (!p.ok || !p.Bz) return bad;
                        return Rep{mk(fn.op, p.A), cst(0.0L),
                                   false, true, true};
                    }
                    case Op::Sin: case Op::Cos: case Op::Tan: {
                        TT a, b; int k;
                        if (!linT<TT>(fn.a, a, b) ||
                            !multOf({fn.op, a, b}, k)) return bad;
                        if (fn.op != Op::Tan) return atomRep(fn.op, k, mode);
                        return divRep(atomRep(Op::Sin, k, mode),
                                      atomRep(Op::Cos, k, mode));
                    }
                    default: return bad;
                }
            };
            const Rep r = conv(i, 0);
            if (!r.ok || !r.Az || r.Bz) continue;
            std::function<Id(Id, int)> splitAntider =
                [&](Id f, int sd) -> Id {
                if (sd > 6) return NIL;
                const Node fn = t[f];
                if (fn.op == Op::Add || fn.op == Op::Sub) {
                    const Id l = splitAntider(fn.a, sd + 1);
                    if (l == NIL) return NIL;
                    const Id rr = splitAntider(fn.b, sd + 1);
                    if (rr == NIL) return NIL;
                    return fn.op == Op::Add ? add(l, rr) : sub(l, rr);
                }
                const Id g = antider(f, depth + 1);
                if (g != NIL && !hasInt(g)) return g;
                if (fn.op == Op::Div &&
                    (t[fn.b].op == Op::Add || t[fn.b].op == Op::Sub) &&
                    t[t[fn.b].a].op == Op::Sqrt &&
                    t[t[fn.b].b].op == Op::Sqrt) {
                    const Id s1 = t[fn.b].a, s2 = t[fn.b].b;
                    const Id den2 = sub(t[s1].a, t[s2].a);
                    const Id t1 = dv(mul(fn.a, s1), den2);
                    const Id t2 = dv(mul(fn.a, s2), den2);
                    return splitAntider(
                        t[fn.b].op == Op::Sub ? add(t1, t2) : sub(t1, t2),
                        sd + 1);
                }
                return NIL;
            };
            Id g = splitAntider(ratCollapse(normTree(r.B, 0)), 0);
            if (g == NIL) g = splitAntider(normTree(r.B, 0), 0);
            if (g == NIL) continue;
            std::unordered_map<Id, Id> memo;
            const Id uNode = mk(mode == 0 ? Op::Sin : Op::Cos,
                                linNodeT<TT>(a0, b0));
            const Id res = substX(g, uNode, memo);
            if (res == NIL) continue;
            const long double cf = (mode == 0 ? 1.0L : -1.0L) /
                                   (long double)a0;
            return mul(cst(cf), res);
        }
    }
    return NIL;
}

// Round 367 (rank 3, general integration, part 30): rational
// functions of sin/cos/tan of linear arguments (Weierstrass).
// Any integrand built from constants and Sin/Cos/Tan of a*x+b
// (a/h integer for a common step h, the rational gcd of the a's,
// h <= 3) by +,-,*,/ and integer powers is a rational function
// R(t), t = tan(h*x/2): with theta = h*x, e^{i*theta} =
// (1+i*t)/(1-i*t), so cos(k*theta)+i*sin(k*theta) =
// (1+i*t)^{2k}/(1+t^2)^k for k >= 1 (sign flip for k < 0), and
// offsets b enter via cos(b)/sin(b). The (1+t^2) power is tracked
// separately (Rat::e) so common factors cancel instead of
// inflating degrees (cos(5x)/cos(x)^5 stays degree 10/10).
// dx = 2*dt/(h*(1+t^2)), so the integral is
// (2/h) * ratIntegrate(R(t)/(1+t^2)) with t substituted back.
// Domain/branch: valid on any interval where the integrand is
// defined; the atan jump at h*x = pi mod 2*pi (the t = tan(h*x/2)
// pole) is cancelled by the floor correction of round 430, so
// definite integrals across pi are correct where the integrand
// is smooth (ln|.| terms have the same limit from both sides).
// Guards: |a/h| <= 8, final degrees <= 12 (higher
// degrees hit repeated-root partial-fraction conditioning:
// sin^6*cos^6 degraded 1e-17 -> 3e-12 at degree 26), |e| <= 28, integer
// powers |n| <= 12; any bare x, exp, log or non-integer power
// rejects the rule (quadrature fallback).
template <typename TT> inline Id Engine::trigWeierAntiderT(Id i) {
    std::vector<TT> slopes;
    std::function<bool(Id, int, bool)> walk = [&](Id f, int depth, bool powered) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) return true;
        switch (fn.op) {
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                return walk(fn.a, depth + 1, powered) && walk(fn.b, depth + 1, powered);
            case Op::Neg: return walk(fn.a, depth + 1, powered);
            case Op::PowI:
                return fn.n >= -12 && fn.n <= 12 && walk(fn.a, depth + 1, powered || fn.n >= 2 || fn.n <= -2);
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                if (fabsl(ev - roundl(ev)) > 1e-12L || fabsl(ev) > 12.0L) return false;
                return walk(fn.a, depth + 1, powered || fabsl(ev) >= 2.0L);
            }
            case Op::Sin: case Op::Cos: case Op::Tan: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                // Powered trig with an offset that is not a multiple
                // of pi/2 gives repeated irrational roots in t and
                // ill-conditioned partial fractions (1/(sin(pi/4+2x)^3
                // cos(pi/4+2x)) was off by 1.6e-11); quadrature is
                // more accurate there.
                if (powered) {
                    const long double q = static_cast<long double>(b) /
                                          (std::numbers::pi_v<long double> / 2.0L);
                    if (fabsl(q - roundl(q)) > 1e-9L) return false;
                }
                slopes.push_back(a);
                return true;
            }
            default: return false;
        }
    };
    if (!walk(i, 0, false) || slopes.empty()) return NIL;
    long long L = 1;
    std::vector<std::pair<long long, long long>> pq;
    for (TT a : slopes) {
        bool found = false;
        for (long long q = 1; q <= 24 && !found; ++q) {
            const long double pp = roundl(static_cast<long double>(a) * (long double)q);
            if (pp != 0.0L && fabsl(static_cast<long double>(a) - pp / (long double)q) <=
                                 1e-12L * std::max(1.0L, fabsl(static_cast<long double>(a)))) {
                pq.emplace_back(static_cast<long long>(pp), q);
                L = L / std::gcd(L, q) * q;
                if (L > 27720) return NIL;
                found = true;
            }
        }
        if (!found) return NIL;
    }
    long long g = 0;
    for (auto [pp, q] : pq) g = std::gcd(g, pp * (L / q) < 0 ? -(pp * (L / q)) : pp * (L / q));
    if (g == 0) return NIL;
    const TT h = TT(g) / TT(L);
    if (h > TT(3)) return NIL;  // keep the t pole at pi/h > 1
    auto slopeK = [&](TT a, int& k) -> bool {
        const long double kd = static_cast<long double>(a / h);
        const long double kr = roundl(kd);
        if (fabsl(kd - kr) > 1e-9L || fabsl(kr) > 8.0L || kr == 0.0L) return false;
        k = static_cast<int>(kr);
        return true;
    };
    for (TT a : slopes) { int k; if (!slopeK(a, k)) return NIL; }
    using Poly = std::vector<TT>;
    struct Rat { Poly N, D; int e = 0; };
    auto trim = [](Poly& p) { while (p.size() > 1 && p.back() == TT(0)) p.pop_back(); };
    std::function<bool(Rat&)> norm = [&](Rat& r) -> bool {
        trim(r.N); trim(r.D);
        if (r.N.empty() || r.D.empty() || r.e < -28 || r.e > 28) return false;
        if (r.D.size() == 1 && r.D[0] == TT(0)) return false;
        std::size_t sN = 0, sD = 0;
        while (sN < r.N.size() && r.N[sN] == TT(0)) ++sN;
        while (sD < r.D.size() && r.D[sD] == TT(0)) ++sD;
        if (sN == r.N.size()) return false;  // zero numerator
        const std::size_t s = std::min(sN, sD);
        if (s > 0) {
            r.N.erase(r.N.begin(), r.N.begin() + static_cast<long>(s));
            r.D.erase(r.D.begin(), r.D.begin() + static_cast<long>(s));
        }
        if (r.N.size() > 29 || r.D.size() > 29) return false;
        for (TT v : r.N) if (!std::isfinite(static_cast<double>(v))) return false;
        for (TT v : r.D) if (!std::isfinite(static_cast<double>(v))) return false;
        return true;
    };
    auto mulP = [&](const Poly& p, const Poly& q) {
        Poly r(p.size() + q.size() - 1, TT(0));
        for (std::size_t a2 = 0; a2 < p.size(); ++a2)
            for (std::size_t b2 = 0; b2 < q.size(); ++b2) r[a2 + b2] += p[a2] * q[b2];
        return r;
    };
    auto addP = [&](const Poly& p, const Poly& q, TT sgn) {
        Poly r(std::max(p.size(), q.size()), TT(0));
        for (std::size_t a2 = 0; a2 < p.size(); ++a2) r[a2] += p[a2];
        for (std::size_t a2 = 0; a2 < q.size(); ++a2) r[a2] += sgn * q[a2];
        return r;
    };
    auto pow1pt2 = [&](int m) {  // (1+t^2)^m, m >= 0
        Poly r(static_cast<std::size_t>(2 * m) + 1, TT(0));
        long long bin = 1;
        for (int j = 0; j <= m; ++j) {
            if (j > 0) bin = bin * (m - j + 1) / j;
            r[static_cast<std::size_t>(2 * j)] = TT(bin);
        }
        return r;
    };
    std::function<bool(Id, int, Rat&)> conv = [&](Id f, int depth, Rat& out) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v1 = evalAtL(f, 0.37L), v2 = evalAtL(f, 1.91L);
            if (!std::isfinite(static_cast<double>(v1)) || v1 != v2) return false;
            out = Rat{{static_cast<TT>(v1)}, {TT(1)}, 0};
            return v1 != 0.0L;
        }
        Rat A, B;
        switch (fn.op) {
            case Op::Neg:
                if (!conv(fn.a, depth + 1, out)) return false;
                for (TT& v : out.N) v = -v;
                return true;
            case Op::Add: case Op::Sub: {
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                const int e = std::min(A.e, B.e);
                out.N = addP(mulP(mulP(A.N, B.D), pow1pt2(A.e - e)),
                             mulP(mulP(B.N, A.D), pow1pt2(B.e - e)),
                             fn.op == Op::Add ? TT(1) : TT(-1));
                out.D = mulP(A.D, B.D);
                out.e = e;
                return norm(out);
            }
            case Op::Mul:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                out.N = mulP(A.N, B.N);
                out.D = mulP(A.D, B.D);
                out.e = A.e + B.e;
                return norm(out);
            case Op::Div:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                out.N = mulP(A.N, B.D);
                out.D = mulP(A.D, B.N);
                out.e = A.e - B.e;
                return norm(out);
            case Op::PowI: case Op::Pow: {
                int n;
                if (fn.op == Op::PowI) n = fn.n;
                else n = static_cast<int>(roundl(static_cast<long double>(t[fn.b].v)));
                if (!conv(fn.a, depth + 1, A)) return false;
                if (n == 0) { out = Rat{{TT(1)}, {TT(1)}, 0}; return true; }
                Rat base = n > 0 ? A : Rat{A.D, A.N, -A.e};
                out = Rat{{TT(1)}, {TT(1)}, 0};
                for (int e2 = 0; e2 < (n > 0 ? n : -n); ++e2) {
                    out.N = mulP(out.N, base.N);
                    out.D = mulP(out.D, base.D);
                    out.e += base.e;
                    if (!norm(out)) return false;
                }
                return true;
            }
            case Op::Sin: case Op::Cos: case Op::Tan: {
                TT a, b;
                int k;
                if (!linT<TT>(fn.a, a, b) || !slopeK(a, k)) return false;
                const int m = k > 0 ? k : -k;
                // C + i*S = (1+i*t)^{2m}; sin(k*theta) = sign*S/(1+t^2)^m,
                // cos(k*theta) = C/(1+t^2)^m.
                Poly C(static_cast<std::size_t>(2 * m) + 1, TT(0));
                Poly S(static_cast<std::size_t>(2 * m) + 1, TT(0));
                long long bin = 1;  // C(2m, j)
                for (int j = 0; j <= 2 * m; ++j) {
                    if (j > 0) bin = bin * (2 * m - j + 1) / j;
                    if (j % 2 == 0) C[static_cast<std::size_t>(j)] = TT(((j / 2) % 2) ? -bin : bin);
                    else S[static_cast<std::size_t>(j)] = TT((((j - 1) / 2) % 2) ? -bin : bin);
                }
                if (k < 0) for (TT& v : S) v = -v;
                const TT cb = std::cos(b), sb = std::sin(b);
                Poly sinP(C.size(), TT(0)), cosP(C.size(), TT(0));
                for (std::size_t j = 0; j < C.size(); ++j) {
                    sinP[j] = cb * S[j] + sb * C[j];
                    cosP[j] = cb * C[j] - sb * S[j];
                }
                if (fn.op == Op::Sin) out = Rat{sinP, {TT(1)}, -m};
                else if (fn.op == Op::Cos) out = Rat{cosP, {TT(1)}, -m};
                else out = Rat{sinP, cosP, 0};
                return norm(out);
            }
            default: return false;
        }
    };
    Rat R;
    if (!conv(i, 0, R)) return NIL;
    Poly N = R.N, D = R.D;
    const int e2 = R.e - 1;  // dx factor 1/(1+t^2)
    if (e2 > 0) N = mulP(N, pow1pt2(e2));
    else if (e2 < 0) D = mulP(D, pow1pt2(-e2));
    trim(N); trim(D);
    // Cancel exact common factors (1+t^2), (1-t^2), (1+t), (1-t):
    // uncancelled repeated factors wreck partial-fraction
    // conditioning ((1+tan^2 x)/(1-tan^2 x) shares (1-t^2)^2).
    for (const Poly& fac : {Poly{TT(1), TT(0), TT(1)}, Poly{TT(1), TT(0), TT(-1)},
                            Poly{TT(1), TT(1)}, Poly{TT(1), TT(-1)}}) {
        auto tryDiv = [&](const Poly& p, Poly& q) -> bool {
            if (p.size() < fac.size()) return false;
            Poly r = p;
            q.assign(p.size() - fac.size() + 1, TT(0));
            TT scale = TT(0);
            for (TT v : p) scale = std::max(scale, std::abs(v));
            for (std::size_t k = q.size(); k-- > 0;) {
                const TT c = r[k + fac.size() - 1] / fac.back();
                q[k] = c;
                for (std::size_t j = 0; j < fac.size(); ++j) r[k + j] -= c * fac[j];
            }
            for (std::size_t j = 0; j + 1 < fac.size(); ++j)
                if (std::abs(r[j]) > TT(1e-12) * scale) return false;
            trim(q);
            return true;
        };
        Poly qN, qD;
        while (tryDiv(N, qN) && tryDiv(D, qD)) { N = qN; D = qD; }
    }
    trim(N); trim(D);
    if (N.size() > 13 || D.size() > 13) return NIL;
    Id G;
    if (D.size() == 1) {
        Poly Nc = N;
        for (TT& v : Nc) v /= D[0];
        G = fromCoefT<TT>(Nc, 1);
    } else {
        G = ratIntegrateT<TT>(N, D);
    }
    if (G == NIL) return NIL;
    const Id tNode = mk(Op::Tan, linNodeT<TT>(h / TT(2), TT(0)));
    std::unordered_map<Id, Id> memo;
    Id res = substX(G, tNode, memo);
    if (res == NIL) return NIL;
    {   // branch correction (round 430): floor((h*x+pi)/(2*pi))
        const long double pi = std::numbers::pi_v<long double>;
        const Id fArg = dv(add(linNodeT<TT>(h, TT(0)), cst(pi)), cst(2.0L * pi));
        res = atanBranchCorr(res, G, fArg);
    }
    return mul(cst(static_cast<long double>(TT(2) / h)), res);
}
