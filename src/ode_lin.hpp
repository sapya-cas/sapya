// ode_lin.hpp -- inline definitions of struct Engine members declared
// in symbolic.hpp (split phase 2, round 511).
// Linear constant-coefficient ODEs and systems, closed form.
// Included by symbolic.hpp after the class definition; not a standalone header.
// ---------- 2nd-order linear ODE with constant coefficients, in closed form (item 8, part 8) ----------
// IVP y'' + a*y' + b*y = f(x), y(x0) = y0, y'(x0) = v0, returns
// (y(x1), y'(x1)). Closed form (no quadrature, no RK4 of
// ode2): homogeneous basis from the characteristic equation r^2 + a*r + b
// = 0 (D > 0: two exponentials; D = 0: (C1 + C2*u)*e^{r*u}; D < 0:
// e^{al*u}(C1*cos be*u + C2*sin be*u), u = x - x0) + particular by
// undetermined coefficients for f a polynomial (degree <= 6),
// c*e^{m*x+d}, c*sin/cos(m*x+d) and sums of those — with resonance
// (multiplies by u, or by u^2 in the double-root case) when the
// forcing term coincides with the homogeneous solution. f in another
// form (e.g. e^x*sin x, sin(x^2), 1/x) gives a clear error. Limitation:
// a near-double double root (|D| small but non-zero) loses digits
// to cancellation between C1 and C2, as in csolve; in those cases
// numeric ode2 is the safe path. The polynomial particular uses the
// real system (with the true a and b), so the resonance order
// s only changes the conditioning, not the correctness.
inline bool Engine::solveSmallLD(std::vector<std::vector<long double>> A, std::vector<long double> p,
                         std::vector<long double>& q) {
    const int n = static_cast<int>(p.size());
    q.assign(static_cast<std::size_t>(n), 0.0L);
    long double mx = 0;
    for (const auto& row : A)
        for (long double v : row) mx = std::max(mx, std::fabs(v));
    if (mx == 0) return false;
    for (int col = 0; col < n; ++col) {
        int piv = col;
        for (int i = col + 1; i < n; ++i)
            if (std::fabs(A[static_cast<std::size_t>(i)][static_cast<std::size_t>(col)]) >
                std::fabs(A[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)])) piv = i;
        if (std::fabs(A[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)]) < 1e-14L * mx) return false;
        if (piv != col) {
            std::swap(A[static_cast<std::size_t>(piv)], A[static_cast<std::size_t>(col)]);
            std::swap(p[static_cast<std::size_t>(piv)], p[static_cast<std::size_t>(col)]);
        }
        for (int i = col + 1; i < n; ++i) {
            const long double f = A[static_cast<std::size_t>(i)][static_cast<std::size_t>(col)] /
                                  A[static_cast<std::size_t>(col)][static_cast<std::size_t>(col)];
            for (int j = col; j < n; ++j)
                A[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] -=
                    f * A[static_cast<std::size_t>(col)][static_cast<std::size_t>(j)];
            p[static_cast<std::size_t>(i)] -= f * p[static_cast<std::size_t>(col)];
        }
    }
    for (int i = n - 1; i >= 0; --i) {
        long double s = p[static_cast<std::size_t>(i)];
        for (int j = i + 1; j < n; ++j)
            s -= A[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] * q[static_cast<std::size_t>(j)];
        q[static_cast<std::size_t>(i)] = s / A[static_cast<std::size_t>(i)][static_cast<std::size_t>(i)];
    }
    return true;
}
inline std::pair<long double, long double> Engine::odeLinSolve(Id f, long double a, long double b,
                                                 long double x0, long double y0, long double v0,
                                                 long double x1) {
    if (x1 == x0) return {y0, v0};
    if (!std::isfinite(a) || !std::isfinite(b) || !std::isfinite(x0) ||
        !std::isfinite(y0) || !std::isfinite(v0) || !std::isfinite(x1))
        throw std::runtime_error("odelin: a, b, x0, y0, y'0 and x1 must be finite");
    // Extended templates (rank 3, part 4): P(x)·e^(m·x+d),
    // P(x)·sin/cos(m·x+d) and P(x)·sinh/cosh(m·x+d) with deg P >= 1
    // (or pure sinh/cosh) go through the augmented system of
    // odeSysLinFSolve (y1' = y2, y2' = f − a·y2 − b·y1) — the old templates
    // (c·exp/sin/cos) stay on the analytic path below.
    {
        auto stripC = [&](Id& node, double& c) {
            while (true) {
                const Node nd = t[node];
                if (nd.op == Op::Neg) { c = -c; node = nd.a; continue; }
                if (nd.op == Op::Mul) {
                    if (!t[nd.a].hasX) { c *= eval(nd.a); node = nd.b; continue; }
                    if (!t[nd.b].hasX) { c *= eval(nd.b); node = nd.a; continue; }
                }
                if (nd.op == Op::Div && !t[nd.b].hasX) { c /= eval(nd.b); node = nd.a; continue; }
                break;
            }
        };
        std::vector<Id> terms0;
        std::vector<Id> st0{f};
        while (!st0.empty()) {
            const Id cur = st0.back();
            st0.pop_back();
            const Node n = t[cur];
            if (n.op == Op::Add) { st0.push_back(n.a); st0.push_back(n.b); }
            else if (n.op == Op::Sub) { st0.push_back(n.a); st0.push_back(n.b); }
            else if (n.op == Op::Neg) { st0.push_back(n.a); }
            else terms0.push_back(cur);
        }
        bool extended = false;
        for (const Id nd : terms0) {
            std::vector<double> c0;
            if (polyCoef(nd, c0)) continue;
            double cc0 = 1.0;
            Id core = nd;
            stripC(core, cc0);
            std::vector<Id> facs;
            std::vector<Id> stk{core};
            while (!stk.empty()) {
                const Id cur = stk.back();
                stk.pop_back();
                if (t[cur].op == Op::Mul) { stk.push_back(t[cur].a); stk.push_back(t[cur].b); }
                else facs.push_back(cur);
            }
            int transc = -1;
            bool isHyp = false, bad = false;
            std::vector<double> prod{1.0};
            for (int fi = 0; fi < static_cast<int>(facs.size()); ++fi) {
                const Op op = t[facs[static_cast<std::size_t>(fi)]].op;
                if (op == Op::Exp || op == Op::Sin || op == Op::Cos ||
                    op == Op::Sinh || op == Op::Cosh) {
                    if (transc >= 0) { bad = true; break; }
                    transc = fi;
                    isHyp = (op == Op::Sinh || op == Op::Cosh);
                } else {
                    std::vector<double> fc;
                    if (!polyCoef(facs[static_cast<std::size_t>(fi)], fc)) { bad = true; break; }
                    prod = pmul(prod, fc);
                }
            }
            if (bad || transc < 0) continue;  // old path (clean error there)
            int degP = static_cast<int>(prod.size()) - 1;
            while (degP > 0 && prod[static_cast<std::size_t>(degP)] == 0.0) --degP;
            if (isHyp || degP >= 1) extended = true;
        }
        if (extended) {
            const std::vector<double> A2 = {0.0, 1.0,
                                            -static_cast<double>(b),
                                            -static_cast<double>(a)};
            std::vector<long double> r;
            try {
                r = odeSysLinFSolve(A2, 2, {cst(0.0L), f}, x0, {y0, v0}, x1);
            } catch (const std::runtime_error& e) {
                std::string msg = e.what();
                const std::string pre = "odesyslinf: ";
                if (msg.rfind(pre, 0) == 0) msg = msg.substr(pre.size());
                throw std::runtime_error("odelin: " + msg);
            }
            if (!std::isfinite(r[0]) || !std::isfinite(r[1]))
                throw std::runtime_error("odelin: solution diverges (non-finite value) at x1");
            return {r[0], r[1]};
        }
    }
    const long double D = a * a - 4.0L * b;
    // ---- particular: one term per form of f ----
    struct PTerm {
        int kind = 0;  // 0 = polynomial Q(x); 1 = A*u^pw*e^{m*x+d}; 2 = u^pw*(A*sin(m*x)+B*cos(m*x))
        std::vector<long double> q;
        long double A = 0, B = 0, m = 0, d = 0;
        int pw = 0;
    };
    std::vector<PTerm> parts;
    std::vector<double> poly;  // sum of f's polynomial terms
    auto addPoly = [&](const std::vector<double>& c, double sgn) {
        if (poly.size() < c.size()) poly.resize(c.size(), 0.0);
        for (std::size_t i = 0; i < c.size(); ++i) poly[i] += sgn * c[i];
    };
    // Extracts a constant factor from node (Mul/Div/Neg by a constant):
    // node becomes the core (Exp/Sin/Cos) and c accumulates the factor.
    auto stripConst = [&](Id& node, double& c) {
        while (true) {
            const Node nd = t[node];
            if (nd.op == Op::Neg) { c = -c; node = nd.a; continue; }
            if (nd.op == Op::Mul) {
                if (!t[nd.a].hasX) { c *= eval(nd.a); node = nd.b; continue; }
                if (!t[nd.b].hasX) { c *= eval(nd.b); node = nd.a; continue; }
            }
            if (nd.op == Op::Div && !t[nd.b].hasX) { c /= eval(nd.b); node = nd.a; continue; }
            break;
        }
    };
    std::vector<double> pc;
    if (polyCoef(f, pc)) {
        addPoly(pc, 1.0);
    } else {
        // Decomposes f over Add/Sub/Neg into signed terms.
        std::vector<std::pair<Id, double>> terms;
        std::vector<std::pair<Id, double>> st{{f, 1.0}};
        while (!st.empty()) {
            const auto [nd, s] = st.back();
            st.pop_back();
            const Node n = t[nd];
            if (n.op == Op::Add) { st.push_back({n.a, s}); st.push_back({n.b, s}); }
            else if (n.op == Op::Sub) { st.push_back({n.a, s}); st.push_back({n.b, -s}); }
            else if (n.op == Op::Neg) { st.push_back({n.a, -s}); }
            else terms.push_back({nd, s});
        }
        for (const auto& [nd, sgn] : terms) {
            std::vector<double> c;
            if (polyCoef(nd, c)) { addPoly(c, sgn); continue; }
            double cc = sgn;
            Id core = nd;
            stripConst(core, cc);
            if (!std::isfinite(cc))
                throw std::runtime_error("odelin: non-finite coefficient in f");
            const Node n = t[core];
            if (n.op != Op::Exp && n.op != Op::Sin && n.op != Op::Cos)
                throw std::runtime_error("odelin: f not supported — use a polynomial, P(x)*e^(m*x+d), P(x)*sin/cos(m*x+d), P(x)*sinh/cosh(m*x+d), or a sum of those");
            double m, d;
            if (!lin(n.a, m, d))
                throw std::runtime_error("odelin: f not supported — the exp/sin/cos argument must be linear in x");
            const long double cl = static_cast<long double>(cc);
            const long double ml = static_cast<long double>(m);
            const long double dl = static_cast<long double>(d);
            if (m == 0.0) {  // constant: c*e^d, c*sin d, c*cos d
                const double v = n.op == Op::Exp ? std::exp(d) : n.op == Op::Sin ? std::sin(d) : std::cos(d);
                if (!std::isfinite(v))
                    throw std::runtime_error("odelin: f has a non-finite value");
                addPoly({static_cast<double>(cl) * v}, 1.0);
                continue;
            }
            if (n.op == Op::Exp) {
                // L[A*e^{m*x+d}] = A*(m^2+a*m+b)*e^{m*x+d}; if
                // m is a root (g ~ 0), L[A*u*e^{...}] = A*(2m+a)*e^{...}
                // (simple root) or L[A*u^2*e^{...}] = 2A*e^{...}
                // (double root, D = 0).
                const long double g = ml * ml + a * ml + b;
                const long double gtol = 1e-12L * std::max(1.0L, ml * ml + std::fabs(a * ml) + std::fabs(b));
                PTerm pt;
                pt.kind = 1; pt.m = ml; pt.d = dl;
                if (std::fabs(g) > gtol) { pt.pw = 0; pt.A = cl / g; }
                else if (D == 0.0L) { pt.pw = 2; pt.A = cl / 2.0L; }
                else { pt.pw = 1; pt.A = cl / (2.0L * ml + a); }
                parts.push_back(pt);
            } else {
                // c*sin(m*x+d) = p*sin(m*x) + q*cos(m*x), p = c*cos d,
                // q = c*sin d; c*cos(m*x+d): p = -c*sin d, q = c*cos d.
                // L[A*sin + B*cos] = [A*s - B*t]*sin + [A*t + B*s]*cos,
                // s = b-m^2, t = a*m; if s = t = 0 (resonance),
                // L[u*sin] = 2m*cos and L[u*cos] = -2m*sin.
                const long double p = n.op == Op::Sin ? cl * std::cos(dl) : -cl * std::sin(dl);
                const long double q = n.op == Op::Sin ? cl * std::sin(dl) : cl * std::cos(dl);
                const long double s = b - ml * ml, tt = a * ml;
                const long double det = s * s + tt * tt;
                const long double sc = 1.0L + std::fabs(b) + ml * ml;
                PTerm pt;
                pt.kind = 2; pt.m = ml;
                if (det > 1e-12L * sc * sc) {
                    pt.pw = 0;
                    pt.A = (p * s + q * tt) / det;
                    pt.B = (q * s - p * tt) / det;
                } else {
                    pt.pw = 1;
                    pt.A = q / (2.0L * ml);
                    pt.B = -p / (2.0L * ml);
                }
                parts.push_back(pt);
            }
        }
    }
    // Polynomial particular: Q(x) = x^s * R(x), deg R = deg P, with
    // s = 0 (b != 0), 1 (b = 0, a != 0) or 2 (a = b = 0). System
    // L[x^k] = k(k-1)*x^{k-2} + a*k*x^{k-1} + b*x^k, columns k = s..
    // deg+s, rows j = 0..deg.
    while (!poly.empty() && poly.back() == 0.0) poly.pop_back();
    if (!poly.empty()) {
        const int deg = static_cast<int>(poly.size()) - 1;
        if (deg > 6)
            throw std::runtime_error("odelin: polynomial of degree > 6 in f not supported");
        const long double scale = 1.0L + std::fabs(a) + std::fabs(b);
        const int s = std::fabs(b) <= 1e-12L * scale ? (std::fabs(a) <= 1e-12L * scale ? 2 : 1) : 0;
        const int n = deg + 1;
        std::vector<std::vector<long double>> A(static_cast<std::size_t>(n),
                                                std::vector<long double>(static_cast<std::size_t>(n), 0.0L));
        std::vector<long double> rhs(static_cast<std::size_t>(n), 0.0L);
        for (int j = 0; j < n; ++j) rhs[static_cast<std::size_t>(j)] = static_cast<long double>(poly[static_cast<std::size_t>(j)]);
        for (int k = s; k <= deg + s; ++k) {
            const long double kk = static_cast<long double>(k);
            for (int j = 0; j < n; ++j) {
                long double v = 0;
                if (j == k - 2) v += kk * (kk - 1.0L);
                if (j == k - 1) v += a * kk;
                if (j == k) v += b;
                A[static_cast<std::size_t>(j)][static_cast<std::size_t>(k - s)] = v;
            }
        }
        std::vector<long double> qq;
        if (!solveSmallLD(A, rhs, qq))
            throw std::runtime_error("odelin: could not solve the polynomial particular solution");
        PTerm pt;
        pt.kind = 0;
        pt.q.assign(static_cast<std::size_t>(deg + s + 1), 0.0L);
        for (int i = 0; i < n; ++i) pt.q[static_cast<std::size_t>(s + i)] = qq[static_cast<std::size_t>(i)];
        parts.push_back(pt);
    }
    // Evaluates (yp(x), yp'(x)) by summing the terms.
    auto partEval = [&](long double x) -> std::pair<long double, long double> {
        const long double u = x - x0;
        long double y = 0, dy = 0;
        for (const auto& pt : parts) {
            if (pt.kind == 0) {
                long double v = 0, dv = 0;
                for (int k = static_cast<int>(pt.q.size()) - 1; k >= 0; --k) {
                    dv = dv * x + v;
                    v = v * x + pt.q[static_cast<std::size_t>(k)];
                }
                y += v; dy += dv;
            } else if (pt.kind == 1) {
                const long double e = std::exp(pt.m * x + pt.d);
                const long double up = pt.pw == 0 ? 1.0L : pt.pw == 1 ? u : u * u;
                const long double dup = pt.pw == 0 ? 0.0L : pt.pw == 1 ? 1.0L : 2.0L * u;
                y += pt.A * up * e;
                dy += pt.A * (dup + pt.m * up) * e;
            } else {
                const long double s = std::sin(pt.m * x), c = std::cos(pt.m * x);
                const long double base = pt.A * s + pt.B * c;
                const long double dbase = pt.m * (pt.A * c - pt.B * s);
                const long double up = pt.pw == 0 ? 1.0L : u;
                const long double dup = pt.pw == 0 ? 0.0L : 1.0L;
                y += up * base;
                dy += dup * base + up * dbase;
            }
        }
        return {y, dy};
    };
    // ---- homogeneous: C1, C2 from the initial conditions (minus the particular) ----
    const auto [yp0, ypd0] = partEval(x0);
    const long double Y0 = y0 - yp0, V0 = v0 - ypd0;
    long double C1, C2, r1 = 0, r2 = 0, al = 0, be = 0;
    if (D > 0) {
        const long double sq = std::sqrt(D);
        r1 = (-a + sq) / 2; r2 = (-a - sq) / 2;
        C1 = (V0 - r2 * Y0) / (r1 - r2);
        C2 = (r1 * Y0 - V0) / (r1 - r2);
    } else if (D == 0) {
        r1 = -a / 2;
        C1 = Y0; C2 = V0 - r1 * Y0;
    } else {
        al = -a / 2; be = std::sqrt(-D) / 2;
        C1 = Y0; C2 = (V0 - al * Y0) / be;
    }
    const long double u1 = x1 - x0;
    const auto [yp1, ypd1] = partEval(x1);
    long double y, dy;
    if (D > 0) {
        const long double e1 = std::exp(r1 * u1), e2 = std::exp(r2 * u1);
        y = C1 * e1 + C2 * e2 + yp1;
        dy = C1 * r1 * e1 + C2 * r2 * e2 + ypd1;
    } else if (D == 0) {
        const long double e = std::exp(r1 * u1);
        y = (C1 + C2 * u1) * e + yp1;
        dy = (C2 + r1 * (C1 + C2 * u1)) * e + ypd1;
    } else {
        const long double e = std::exp(al * u1);
        const long double co = std::cos(be * u1), si = std::sin(be * u1);
        y = e * (C1 * co + C2 * si) + yp1;
        dy = e * ((al * C1 + be * C2) * co + (al * C2 - be * C1) * si) + ypd1;
    }
    if (!std::isfinite(y) || !std::isfinite(dy))
        throw std::runtime_error("odelin: solution diverges (non-finite value) at x1");
    return {y, dy};
}
// odeSysLinFSolve(A, n, fs, x0, y0, x1): linear IVP with forcing
// term y' = A·y + f(x), y(x0) = y0 (rank 3, parts 2–3). Each
// f_i: polynomial (degree <= 6), P(x)·e^(m*x+d), P(x)·sin/cos(m*x+d),
// P(x)·sinh/cosh(m*x+d) (P degree <= 6) or a sum of those. Method:
// augmented system — each mode of f becomes a dynamic block
// (nilpotent chain t^0..t^D for the polynomial in t = x−x0;
// Jordan block t^k·e^(m·t) for the exp with polynomial factor;
// rotations t^k·sin/cos for trig; sinh/cosh decompose into two
// exps ±m) and f_i is a linear combination of the block states; the
// homogeneous augmented system falls to the expm by
// scaling-and-squaring of odeSysLinCore — resonance (m =
// eigenvalue of A) comes for free as a Jordan block of the augmented
// system, with no per-case undetermined coefficients.
inline std::vector<long double> Engine::odeSysLinFSolve(const std::vector<double>& A, int n,
                                         const std::vector<Id>& fs,
                                         long double x0,
                                         const std::vector<long double>& y0,
                                         long double x1) {
    using CLd = long double;
    auto failF = [](const char* msg) -> std::runtime_error {
        return std::runtime_error(std::string("odesyslinf: ") + msg);
    };
    if (n < 1 || n > 64 || static_cast<int>(fs.size()) != n ||
        static_cast<int>(y0.size()) != n)
        throw failF("invalid dimension");
    if (!std::isfinite(x0) || !std::isfinite(x1))
        throw failF("x0 and x1 must be finite");
    // Extracts a constant factor (odeLinSolve template).
    auto stripConst = [&](Id& node, double& c) {
        while (true) {
            const Node nd = t[node];
            if (nd.op == Op::Neg) { c = -c; node = nd.a; continue; }
            if (nd.op == Op::Mul) {
                if (!t[nd.a].hasX) { c *= eval(nd.a); node = nd.b; continue; }
                if (!t[nd.b].hasX) { c *= eval(nd.b); node = nd.a; continue; }
            }
            if (nd.op == Op::Div && !t[nd.b].hasX) { c /= eval(nd.b); node = nd.a; continue; }
            break;
        }
    };
    // Exp mode with polynomial factor in t: states s_k = t^k·e^(m·t),
    // k=0..deg (Jordan block; deg=0 is the part 2 template).
    struct ExpMode { double m, d; int deg = 0; std::vector<std::vector<CLd>> coef; }; // coef[i][k]
    // Trig mode with polynomial factor in t: states t^k·sin/cos(mt+phi).
    struct TrigMode { double m, d; int deg = 0; std::vector<std::vector<CLd>> cs, cc; }; // cs/cc[i][k]
    std::vector<std::vector<double>> polyAcc(static_cast<std::size_t>(n));
    std::vector<ExpMode> exps;
    std::vector<TrigMode> trigs;
    auto addPoly = [&](int i, const std::vector<double>& c, double sgn) {
        auto& P = polyAcc[static_cast<std::size_t>(i)];
        if (P.size() < c.size()) P.resize(c.size(), 0.0);
        for (std::size_t k = 0; k < c.size(); ++k) P[k] += sgn * c[k];
    };
    // Polynomial in x -> coefficients in t = x−x0 (binomial).
    auto expandInT = [](const std::vector<double>& Pin, CLd x0v) {
        std::vector<double> P = Pin;
        while (P.size() > 1 && P.back() == 0.0) P.pop_back();
        std::vector<CLd> q(P.size(), 0.0L);
        for (std::size_t j = 0; j < P.size(); ++j) {
            CLd bin = 1, pw = 1;
            for (std::size_t k = 0; k <= j; ++k) {
                // term of t^k in (x0+t)^j: C(j,k)·x0^(j−k)
                CLd b = 1;
                for (std::size_t r = 1; r <= k; ++r) b = b * (static_cast<CLd>(j) - (r - 1)) / static_cast<CLd>(r);
                CLd pp = 1;
                for (std::size_t r = 0; r < j - k; ++r) pp *= x0v;
                q[k] += static_cast<CLd>(P[j]) * b * pp;
                (void)bin; (void)pw;
            }
        }
        return q;
    };
    // Term cl·P(x)·e^(m·x+d): becomes coefficients on the states t^k·e^(m·t).
    auto addExpTerm = [&](int i, double m, double d,
                          const std::vector<double>& polyX, CLd cl) {
        const auto q = expandInT(polyX, x0);
        const int deg = static_cast<int>(q.size()) - 1;
        int idx = -1;
        for (int e = 0; e < static_cast<int>(exps.size()); ++e)
            if (exps[static_cast<std::size_t>(e)].m == m && exps[static_cast<std::size_t>(e)].d == d) { idx = e; break; }
        if (idx < 0) {
            exps.push_back({m, d, deg,
                            std::vector<std::vector<CLd>>(static_cast<std::size_t>(n),
                                std::vector<CLd>(static_cast<std::size_t>(deg + 1), 0.0L))});
            idx = static_cast<int>(exps.size()) - 1;
        }
        auto& em = exps[static_cast<std::size_t>(idx)];
        if (deg > em.deg) {
            for (auto& row : em.coef) row.resize(static_cast<std::size_t>(deg + 1), 0.0L);
            em.deg = deg;
        }
        const CLd scale = cl * std::exp(static_cast<CLd>(m) * x0 + static_cast<CLd>(d));
        for (int k = 0; k <= deg; ++k)
            em.coef[static_cast<std::size_t>(i)][static_cast<std::size_t>(k)] += scale * q[static_cast<std::size_t>(k)];
    };
    // Term cl·P(x)·sin/cos(m·x+d): coefficients on the states t^k·sin/cos(mt+phi).
    auto addTrigTerm = [&](int i, double m, double d,
                           const std::vector<double>& polyX, CLd cl, bool isSin) {
        const auto q = expandInT(polyX, x0);
        const int deg = static_cast<int>(q.size()) - 1;
        int idx = -1;
        for (int e = 0; e < static_cast<int>(trigs.size()); ++e)
            if (trigs[static_cast<std::size_t>(e)].m == m && trigs[static_cast<std::size_t>(e)].d == d) { idx = e; break; }
        if (idx < 0) {
            trigs.push_back({m, d, deg,
                             std::vector<std::vector<CLd>>(static_cast<std::size_t>(n),
                                 std::vector<CLd>(static_cast<std::size_t>(deg + 1), 0.0L)),
                             std::vector<std::vector<CLd>>(static_cast<std::size_t>(n),
                                 std::vector<CLd>(static_cast<std::size_t>(deg + 1), 0.0L))});
            idx = static_cast<int>(trigs.size()) - 1;
        }
        auto& tm = trigs[static_cast<std::size_t>(idx)];
        if (deg > tm.deg) {
            for (auto& row : tm.cs) row.resize(static_cast<std::size_t>(deg + 1), 0.0L);
            for (auto& row : tm.cc) row.resize(static_cast<std::size_t>(deg + 1), 0.0L);
            tm.deg = deg;
        }
        auto& dst = isSin ? tm.cs : tm.cc;
        for (int k = 0; k <= deg; ++k)
            dst[static_cast<std::size_t>(i)][static_cast<std::size_t>(k)] += cl * q[static_cast<std::size_t>(k)];
    };
    for (int i = 0; i < n; ++i) {
        const Id f = fs[static_cast<std::size_t>(i)];
        std::vector<double> pc;
        if (polyCoef(f, pc)) { addPoly(i, pc, 1.0); continue; }
        std::vector<std::pair<Id, double>> terms;
        std::vector<std::pair<Id, double>> st{{f, 1.0}};
        while (!st.empty()) {
            const auto [nd, s] = st.back();
            st.pop_back();
            const Node nn = t[nd];
            if (nn.op == Op::Add) { st.push_back({nn.a, s}); st.push_back({nn.b, s}); }
            else if (nn.op == Op::Sub) { st.push_back({nn.a, s}); st.push_back({nn.b, -s}); }
            else if (nn.op == Op::Neg) { st.push_back({nn.a, -s}); }
            else terms.push_back({nd, s});
        }
        for (const auto& [nd, sgn] : terms) {
            std::vector<double> c;
            if (polyCoef(nd, c)) { addPoly(i, c, sgn); continue; }
            double cc = sgn;
            Id core = nd;
            stripConst(core, cc);
            if (!std::isfinite(cc))
                throw failF("non-finite coefficient in f");
            // Flattens the product: one transcendental factor (exp/sin/cos/
            // sinh/cosh of a linear argument) times a polynomial in x
            // (degree <= 6) — part 3: P(x)·e^(m·x+d), P(x)·sin/cos and
            // P(x)·sinh/cosh (sinh/cosh decompose into two exps).
            std::vector<Id> factors;
            {
                std::vector<Id> stack{core};
                while (!stack.empty()) {
                    const Id cur = stack.back();
                    stack.pop_back();
                    if (t[cur].op == Op::Mul) { stack.push_back(t[cur].a); stack.push_back(t[cur].b); }
                    else factors.push_back(cur);
                }
            }
            int transc = -1;
            for (int fi = 0; fi < static_cast<int>(factors.size()); ++fi) {
                const Op op = t[factors[static_cast<std::size_t>(fi)]].op;
                if (op == Op::Exp || op == Op::Sin || op == Op::Cos || op == Op::Sinh || op == Op::Cosh) {
                    if (transc >= 0)
                        throw failF("f not supported — use a polynomial, P(x)*e^(m*x+d), P(x)*sin/cos(m*x+d), P(x)*sinh/cosh(m*x+d), or a sum of those");
                    transc = fi;
                }
            }
            if (transc < 0)
                throw failF("f not supported — use a polynomial, P(x)*e^(m*x+d), P(x)*sin/cos(m*x+d), P(x)*sinh/cosh(m*x+d), or a sum of those");
            const Node cn = t[factors[static_cast<std::size_t>(transc)]];
            std::vector<double> polyX{1.0};
            for (int fi = 0; fi < static_cast<int>(factors.size()); ++fi) {
                if (fi == transc) continue;
                std::vector<double> pc;
                if (!polyCoef(factors[static_cast<std::size_t>(fi)], pc))
                    throw failF("f not supported — use a polynomial, P(x)*e^(m*x+d), P(x)*sin/cos(m*x+d), P(x)*sinh/cosh(m*x+d), or a sum of those");
                std::vector<double> np(polyX.size() + pc.size() - 1, 0.0);
                for (std::size_t a = 0; a < polyX.size(); ++a)
                    for (std::size_t b = 0; b < pc.size(); ++b)
                        np[a + b] += polyX[a] * pc[b];
                polyX = np;
            }
            while (polyX.size() > 1 && polyX.back() == 0.0) polyX.pop_back();
            if (static_cast<int>(polyX.size()) - 1 > 6)
                throw failF("f not supported — polynomial times exp/sin/cos/sinh/cosh of degree > 6");
            double m, d;
            if (!lin(cn.a, m, d))
                throw failF("f not supported — the exp/sin/cos/sinh/cosh argument must be linear in x");
            const CLd cl = static_cast<CLd>(cc);
            if (m == 0.0) {
                const double v = cn.op == Op::Exp ? std::exp(d)
                             : cn.op == Op::Sin ? std::sin(d)
                             : cn.op == Op::Cos ? std::cos(d)
                             : cn.op == Op::Sinh ? std::sinh(d) : std::cosh(d);
                if (!std::isfinite(v)) throw failF("f has a non-finite value");
                for (double& c0 : polyX) c0 *= cc * v;
                addPoly(i, polyX, 1.0);
                continue;
            }
            if (cn.op == Op::Exp) {
                addExpTerm(i, m, d, polyX, cl);
            } else if (cn.op == Op::Sin || cn.op == Op::Cos) {
                addTrigTerm(i, m, d, polyX, cl, cn.op == Op::Sin);
            } else { // Sinh/Cosh = (e^L ∓ e^−L)/2
                const CLd half = cl * 0.5L;
                addExpTerm(i, m, d, polyX, half);
                addExpTerm(i, -m, -d, polyX, cn.op == Op::Sinh ? -half : half);
            }
        }
    }
    // Global degree of the polynomial (in x) and conversion to the t basis.
    int Dmax = -1;
    for (int i = 0; i < n; ++i) {
        auto& P = polyAcc[static_cast<std::size_t>(i)];
        while (!P.empty() && P.back() == 0.0) P.pop_back();
        if (!P.empty()) Dmax = std::max(Dmax, static_cast<int>(P.size()) - 1);
    }
    if (Dmax > 6) throw failF("polynomial of degree > 6 in f not supported");
    int expStates = 0, trigStates = 0;
    for (const auto& e : exps) expStates += e.deg + 1;
    for (const auto& e : trigs) trigStates += 2 * (e.deg + 1);
    const int N = n + (Dmax >= 0 ? Dmax + 1 : 0) + expStates + trigStates;
    // Augmented ceiling: 40 as before for n <= 16, then n + 24
    // mode states on top of the raised mat ceiling (item 6, part 2).
    const int nAugMax = std::max(40, n + 24);
    if (N > nAugMax) throw failF("augmented system too large");
    std::vector<CLd> AA(static_cast<std::size_t>(N * N), 0.0L);
    std::vector<CLd> z0(static_cast<std::size_t>(N), 0.0L);
    for (int i = 0; i < n; ++i) {
        z0[static_cast<std::size_t>(i)] = y0[static_cast<std::size_t>(i)];
        for (int j = 0; j < n; ++j)
            AA[static_cast<std::size_t>(i * N + j)] = static_cast<CLd>(A[static_cast<std::size_t>(i * n + j)]);
    }
    int off = n;
    if (Dmax >= 0) {
        // Coefficients in t: q_j = sum_{k>=j} c_k·C(k,j)·x0^(k−j).
        for (int i = 0; i < n; ++i) {
            const auto& P = polyAcc[static_cast<std::size_t>(i)];
            for (int j = 0; j <= Dmax; ++j) {
                CLd q = 0;
                for (int k = j; k < static_cast<int>(P.size()); ++k) {
                    CLd bin = 1;
                    for (int r = 1; r <= j; ++r) bin = bin * (k - r + 1) / r;
                    CLd pw = 1;
                    for (int r = 0; r < k - j; ++r) pw *= x0;
                    q += static_cast<CLd>(P[static_cast<std::size_t>(k)]) * bin * pw;
                }
                AA[static_cast<std::size_t>(i * N + off + j)] = q;
            }
        }
        for (int j = 1; j <= Dmax; ++j)
            AA[static_cast<std::size_t>((off + j) * N + off + j - 1)] = static_cast<CLd>(j);
        z0[static_cast<std::size_t>(off)] = 1.0L;
        off += Dmax + 1;
    }
    for (const auto& e : exps) {
        // s_k = t^k·e^(m·t): s_k' = m·s_k + k·s_{k−1}
        for (int i = 0; i < n; ++i)
            for (int k = 0; k <= e.deg; ++k)
                AA[static_cast<std::size_t>(i * N + off + k)] =
                    e.coef[static_cast<std::size_t>(i)][static_cast<std::size_t>(k)];
        for (int k = 0; k <= e.deg; ++k) {
            AA[static_cast<std::size_t>((off + k) * N + off + k)] = static_cast<CLd>(e.m);
            if (k > 0)
                AA[static_cast<std::size_t>((off + k) * N + off + k - 1)] = static_cast<CLd>(k);
        }
        z0[static_cast<std::size_t>(off)] = 1.0L;
        off += e.deg + 1;
    }
    for (const auto& e : trigs) {
        // interleaved states: (sin_k, cos_k) = t^k·(sin,cos)(mt+phi)
        // sin_k' = m·cos_k + k·sin_{k−1}; cos_k' = −m·sin_k + k·cos_{k−1}
        const CLd mm = static_cast<CLd>(e.m);
        const CLd phi = mm * x0 + static_cast<CLd>(e.d);
        for (int i = 0; i < n; ++i)
            for (int k = 0; k <= e.deg; ++k) {
                AA[static_cast<std::size_t>(i * N + off + 2 * k)] =
                    e.cs[static_cast<std::size_t>(i)][static_cast<std::size_t>(k)];
                AA[static_cast<std::size_t>(i * N + off + 2 * k + 1)] =
                    e.cc[static_cast<std::size_t>(i)][static_cast<std::size_t>(k)];
            }
        for (int k = 0; k <= e.deg; ++k) {
            const int sIdx = off + 2 * k, cIdx = off + 2 * k + 1;
            AA[static_cast<std::size_t>(sIdx * N + cIdx)] = mm;
            AA[static_cast<std::size_t>(cIdx * N + sIdx)] = -mm;
            if (k > 0) {
                AA[static_cast<std::size_t>(sIdx * N + sIdx - 2)] = static_cast<CLd>(k);
                AA[static_cast<std::size_t>(cIdx * N + cIdx - 2)] = static_cast<CLd>(k);
            }
        }
        z0[static_cast<std::size_t>(off)] = std::sin(phi);
        z0[static_cast<std::size_t>(off + 1)] = std::cos(phi);
        off += 2 * (e.deg + 1);
    }
    const auto full = odeSysLinCore(AA, N, x0, z0, x1, "odesyslinf", nAugMax);
    return std::vector<CLd>(full.begin(), full.begin() + n);
}
