#pragma once
#include "common.hpp"

namespace {

long double powil(long double x, int n) {
    if (n < 0) return 1.0L / powil(x, -n);
    long double r = 1.0L;
    while (n) {
        if (n & 1) r *= x;
        x *= x;
        n >>= 1;
    }
    return r;
}

// real_pow em long double (mesma regra da versao double em common.hpp:
// base negativa com expoente fracionario de denominador impar).
inline long double real_powl(long double base, long double exp) {
    // Round 518: same fast paths as real_pow (small integer /
    // rational exponents); base == 0 keeps std::pow exactly.
    if (exp == std::floor(exp) && std::fabs(exp) <= 16.0L)
        return powi_ld(base, static_cast<int>(exp));
    if (base > 0.0L) return powl_fast_pos(base, exp);
    if (base == 0.0L || exp == std::floor(exp)) return std::pow(base, exp);
    if (!std::isfinite(static_cast<double>(exp))) return std::pow(base, exp);
    for (int q = 3; q <= 31; q += 2) {
        const long double pd = std::round(exp * q);
        if (pd == 0.0L) continue;
        const long long p = static_cast<long long>(pd);
        if (std::fabs(exp - static_cast<long double>(p) / q) > 1e-12L) continue;
        long double mag;
        if (q == 3) {
            const long double c = std::cbrt(-base);
            mag = powil(c, static_cast<int>(p));
        } else {
            mag = std::pow(-base, exp);
        }
        return (p % 2 != 0) ? -mag : mag;
    }
    return std::pow(base, exp);
}

struct EngineBase {
    std::vector<Node> t;
    double xv = 0;
    long double xvl = 0;  // valor de x para evalL (motor de limites)
    long double yv = 0;  // valor de y (solve2/ode/ode2; long double: o PVI avalia f em long double)
    long double ypv = 0;  // valor de y' (ode2: y'' = f(x,y,y'))
    long double zv = 0;  // valor de z (odesys: sistema y'=f1(x,y,z), z'=f2(x,y,z))
    std::array<long double, 16> uv{};  // valores de y1..yn (odesysn: sistema n x n, n <= 16)
    // Symbolic parameters (general symbolic resolution, part 1): unknown
    // identifiers become interned Param nodes. A parameter is independent
    // of x (diff wrt x is 0) but is NOT a numeric constant, so its node
    // carries hasY=true -- the existing "not foldable / not a plain
    // constant" flag -- which keeps mk() from constant-folding it and
    // keeps the tape (which assumes !hasX means Const) away from it.
    // Bindings (--set a=2) give it a numeric value for evaluation; an
    // unbound parameter evaluates to NaN and the CLI prints the symbolic
    // expression instead of a number.
    std::vector<std::string> paramNames;
    std::vector<long double> paramVals;  // NaN = unbound
    std::vector<Id> paramIds;
    // Hypergeometric 2F1 node parameters (round 486, wall part 2):
    // each Op::Hyp2F1 node stores (ar,ai,br,bi,cr,ci) here, indexed
    // by Node::n; Node::a/b are the Re/Im children of z(x) and
    // Node::v is 1 (real part) or 2 (imaginary part), the chyp2f1
    // convention. Entries are interned by hypNode().
    std::vector<std::array<long double, 6>> hypParams;
    // Appell F1 node parameters (round 494): each Op::AppellF1 node
    // stores (a,b1,b2,c) with c = a+1 here, indexed by Node::n;
    // Node::a/b are the u/v children. Entries interned by appellNode().
    std::vector<std::array<long double, 4>> appellParams;
    // Symbolic-parameter real 2F1 node (round 499): each Op::SHyp2F1
    // node stores its three x-free parameter trees (a,b,c) here,
    // indexed by Node::n; Node::a is the z child. Entries are
    // interned by shypNode() up to sameTree equality. The value is
    // the real principal 2F1; where that value is complex (z > 1
    // across the cut, non-terminating) evaluation is NaN, never a
    // silent real part -- chyp2f1 is the complex route.
    std::vector<std::array<Id, 3>> symHypParams;
    // Symbolic-parameter complex 2F1 node (round 508): each
    // Op::SCHyp2F1 node stores its six x-free parameter trees
    // (ar,ai,br,bi,cr,ci) here, indexed by Node::n; Node::a/b are
    // the Re/Im children of z and Node::v is 1 (Re) or 2 (Im), the
    // chyp2f1 convention. Entries are interned by schypNode() up to
    // sameTree equality. Principal branch, cut [1,+inf) (see
    // hyp2f1_cld in common.hpp).
    std::vector<std::array<Id, 6>> symCHypParams;
    // User-declared assumptions (heavy pass, item 1 part 24, scope c):
    // --assume a>0 / a>=0 / a<0 / a<=0 / a!=0. Stored as a sign mask
    // per parameter (bit0: may be > 0, bit1: may be 0, bit2: may be
    // < 0; 7 = no assumption). Repeated assumptions intersect; an
    // empty intersection is a contradiction (clear CLI error), as is
    // a --set value outside the mask. signClass reads the mask for
    // unbound parameters, so branch rules, condition pruning and
    // simplify sign identities all see the declared sign.
    std::vector<int> paramAssume;  // parallel to paramNames, default 7
    // Relational assumptions (heavy pass, item 1 part 26, scope c):
    // --assume a>b / a>=b / a<b / a<=b / a!=b and a>c / a!=c for a
    // numeric c (a>0 etc. stay sign masks above). kind: 2 = lhs > rhs,
    // 1 = >=, -1 = <=, -2 = <, 0 = !=; rhs = -1 means the constant c.
    // signClass reads them (transitively: a>b and b>c prove a>c;
    // a>b and b>=0 prove a>0; a>=b and a!=b prove a>b), so abs/ln
    // identities, condition pruning and branch rules all see the
    // declared relation. Contradictions (a>b with b>=a, a>1 with
    // a<0, a!=b with a>=b and b>=a, ...) are clear CLI errors, as is
    // a --set pair violating a declared relation.
    struct RelAssume { int lhs; int rhs; long double c; int kind; };
    std::vector<RelAssume> relAssume;
    // Composite-expression assumptions (heavy pass, item 1 part 27,
    // scope c): --assume a+b>0 / a*b!=0 / sin(a)>0 / a+b>c. Stored as
    // the difference tree lhs-rhs plus a sign mask for it (bit0 > 0,
    // bit1 = 0, bit2 < 0, as paramAssume). signClass/provenNonzero
    // read them by structural match (negation, nonzero constant
    // factor and Add/Mul commutation included), so abs/ln identities,
    // condition pruning and branch rules see the declared sign of a
    // composite expression, not only of a lone parameter. Matching
    // is conservative: a reassociated form (a-c+b for a+b>c) is not
    // recognised and simply stays unknown.
    struct ExprAssume { Id diff; int mask; std::string text; };
    std::vector<ExprAssume> exprAssume;
    Id param(const std::string& name) {
        for (std::size_t i = 0; i < paramNames.size(); ++i)
            if (paramNames[i] == name) return paramIds[i];
        const int idx = static_cast<int>(paramNames.size());
        t.push_back({Op::Param, false, true, idx, 0, 0, 0, 0.0L});
        paramNames.push_back(name);
        paramVals.push_back(std::numeric_limits<long double>::quiet_NaN());
        paramAssume.push_back(7);
        paramIds.push_back(static_cast<Id>(t.size() - 1));
        return paramIds.back();
    }
    void bindParam(const std::string& name, long double v) {
        (void)param(name);
        for (std::size_t i = 0; i < paramNames.size(); ++i)
            if (paramNames[i] == name) paramVals[i] = v;
    }
    // Intersect a declared sign mask into a parameter's assumption.
    // Returns false (leaving the old mask) on contradiction.
    bool assumeParam(const std::string& name, int mask) {
        (void)param(name);
        for (std::size_t i = 0; i < paramNames.size(); ++i)
            if (paramNames[i] == name) {
                const int m = paramAssume[i] & mask;
                if (m == 0) return false;
                paramAssume[i] = m;
                return true;
            }
        return false;
    }
    int paramIndex(const std::string& name) {
        (void)param(name);
        for (std::size_t i = 0; i < paramNames.size(); ++i)
            if (paramNames[i] == name) return static_cast<int>(i);
        return -1;
    }
    // Declare a relational assumption; false (nothing stored) when it
    // contradicts the assumptions already declared.
    bool assumeRel(const std::string& lhs, int kind,
                   const std::string& rhs, long double c) {
        RelAssume r{paramIndex(lhs), rhs.empty() ? -1 : paramIndex(rhs), c, kind};
        relAssume.push_back(r);
        if (!assumptionsConsistent()) { relAssume.pop_back(); return false; }
        return true;
    }
    // Declare a composite-expression assumption lhs <kind> rhs (kind
    // as RelAssume). False (nothing stored) when it contradicts what
    // is already provable/declared, or when bound values violate it
    // (including an undefined value, e.g. ln(a)>0 with a=-1 bound).
    bool assumeExpr(Id lhs, Id rhs, int kind, const std::string& text) {
        const Id diff = sub(lhs, rhs);
        const int mask = kind == 2 ? 1 : kind == 1 ? 3 : kind == -1 ? 6
                         : kind == -2 ? 4 : 5;  // kind 0: !=
        const int sc = signClass(diff);
        const int proven = sc == 2 ? 1 : sc == 1 ? 3 : sc == 0 ? 2
                           : sc == -1 ? 6 : sc == -2 ? 4 : 7;
        if ((proven & mask) == 0) return false;
        if (mask == 2 && provenNonzero(diff)) return false;
        if (!hasUnboundParam(diff)) {
            const long double v = evalL(diff);
            const int bit = v > 0.0L ? 1 : v < 0.0L ? 4 : v == 0.0L ? 2 : 0;
            if (!(mask & bit)) return false;
        }
        exprAssume.push_back({diff, mask, text});
        return true;
    }
    // Difference constraints x_u - x_v >= w (strict flag) over the
    // parameters plus a zero node (index n, value 0): sign masks and
    // relational assumptions in one graph. Feasible iff no positive
    // cycle (total w > 0, or w == 0 with a strict edge); a !=
    // assumption is infeasible iff equality is forced.
    struct DiffEdge { int u, v; long double w; bool strict; };
    std::vector<DiffEdge> diffEdges() const {
        const int z = static_cast<int>(paramNames.size());
        std::vector<DiffEdge> es;
        for (std::size_t i = 0; i < paramNames.size(); ++i) {
            const int m = i < paramAssume.size() ? paramAssume[i] : 7;
            const int a = static_cast<int>(i);
            if (m == 1) es.push_back({a, z, 0.0L, true});
            else if (m == 3) es.push_back({a, z, 0.0L, false});
            else if (m == 4) es.push_back({z, a, 0.0L, true});
            else if (m == 6) es.push_back({z, a, 0.0L, false});
            else if (m == 2) {
                es.push_back({a, z, 0.0L, false});
                es.push_back({z, a, 0.0L, false});
            }
        }
        for (const RelAssume& r : relAssume) {
            if (r.kind == 0) continue;  // != handled separately
            if (r.rhs >= 0) {
                if (r.kind > 0) es.push_back({r.lhs, r.rhs, 0.0L, r.kind == 2});
                else es.push_back({r.rhs, r.lhs, 0.0L, r.kind == -2});
            } else if (r.kind > 0) es.push_back({r.lhs, z, r.c, r.kind == 2});
            else es.push_back({z, r.lhs, -r.c, r.kind == -2});
        }
        return es;
    }
    bool assumptionsConsistent() const {
        const int n = static_cast<int>(paramNames.size()) + 1;
        const std::vector<DiffEdge> es = diffEdges();
        // Longest paths (lexicographic w, strict): still improving
        // after n-1 rounds means a positive cycle.
        // Strict edges count as an infinitesimal epsilon each, so a
        // zero-weight cycle through a strict edge (a>b, b>=a) keeps
        // improving forever instead of saturating a boolean flag.
        std::vector<long double> dist(static_cast<std::size_t>(n), 0.0L);
        std::vector<int> dstrict(static_cast<std::size_t>(n), 0);
        for (int round = 0; round < n; ++round) {
            bool changed = false;
            for (const DiffEdge& e : es) {
                const long double w = dist[static_cast<std::size_t>(e.v)] + e.w;
                const int st = dstrict[static_cast<std::size_t>(e.v)] +
                               (e.strict ? 1 : 0);
                long double& du = dist[static_cast<std::size_t>(e.u)];
                int& su = dstrict[static_cast<std::size_t>(e.u)];
                if (w > du || (w == du && st > su)) {
                    if (round == n - 1) return false;
                    du = w; su = st; changed = true;
                }
            }
            if (!changed) break;
        }
        // != : infeasible iff equality is forced (reachability both
        // ways in the >= graph, or equal numeric bounds).
        for (const RelAssume& r : relAssume) {
            if (r.kind != 0) continue;
            if (r.rhs >= 0) {
                if (r.lhs == r.rhs) return false;
                if (relReach(r.lhs, r.rhs) && relReach(r.rhs, r.lhs))
                    return false;
            } else {
                long double lo, hi; bool loS, hiS, hasLo, hasHi;
                paramBounds(r.lhs, lo, loS, hasLo, hi, hiS, hasHi);
                if (hasLo && hasHi && lo == r.c && hi == r.c) return false;
            }
        }
        for (std::size_t i = 0; i < paramNames.size(); ++i)
            if (i < paramAssume.size() && paramAssume[i] == 5 &&
                relReach(static_cast<int>(i), static_cast<int>(paramNames.size())) &&
                relReach(static_cast<int>(paramNames.size()), static_cast<int>(i)))
                return false;  // a != 0 but relations force a = 0
        return true;
    }
    // Path u >= v in the >= graph (parameters + zero node): 2 when a
    // path uses a strict edge, 1 when only non-strict, 0 when none.
    int relPath(int u, int v) const {
        if (u == v) return 1;
        const int n = static_cast<int>(paramNames.size()) + 1;
        std::vector<int> best(static_cast<std::size_t>(n), 0);
        best[static_cast<std::size_t>(u)] = 1;
        const std::vector<DiffEdge> es = diffEdges();
        for (int round = 0; round < n; ++round) {
            bool changed = false;
            for (const DiffEdge& e : es) {
                // edge e.u >= e.v + w: only w == 0 edges order two
                // parameters; w != 0 edges touch the zero node and
                // are read through paramBounds instead.
                if (e.w != 0.0L) continue;
                const int bu = best[static_cast<std::size_t>(e.u)];
                if (!bu) continue;
                const int cand = (bu == 2 || e.strict) ? 2 : 1;
                int& bv = best[static_cast<std::size_t>(e.v)];
                if (cand > bv) { bv = cand; changed = true; }
            }
            if (!changed) break;
        }
        return best[static_cast<std::size_t>(v)];
    }
    bool relReach(int u, int v) const { return relPath(u, v) != 0; }
    // Numeric bounds of a parameter from its sign mask (0) and its
    // constant relations (a>1, a<=-2, ...), tightest kept.
    void paramBounds(int p, long double& lo, bool& loS, bool& hasLo,
                     long double& hi, bool& hiS, bool& hasHi) const {
        lo = hi = 0.0L; loS = hiS = hasLo = hasHi = false;
        auto updLo = [&](long double v, bool st) {
            if (!hasLo || v > lo || (v == lo && st && !loS)) {
                lo = v; loS = st; hasLo = true;
            }
        };
        auto updHi = [&](long double v, bool st) {
            if (!hasHi || v < hi || (v == hi && st && !hiS)) {
                hi = v; hiS = st; hasHi = true;
            }
        };
        const int m = (p >= 0 && static_cast<std::size_t>(p) < paramAssume.size())
                          ? paramAssume[static_cast<std::size_t>(p)] : 7;
        if (m == 1) updLo(0.0L, true);
        else if (m == 3) updLo(0.0L, false);
        else if (m == 4) updHi(0.0L, true);
        else if (m == 6) updHi(0.0L, false);
        else if (m == 2) { updLo(0.0L, false); updHi(0.0L, false); }
        for (const RelAssume& r : relAssume)
            if (r.lhs == p && r.rhs < 0 && r.kind != 0) {
                if (r.kind > 0) updLo(r.c, r.kind == 2);
                else updHi(r.c, r.kind == -2);
            }
    }
    bool relNeq(int p, int q, long double c) const {
        // Declared p != q (q >= 0) or p != c (q = -1), either order.
        for (const RelAssume& r : relAssume) {
            if (r.kind != 0) continue;
            if (q >= 0 && r.rhs >= 0 &&
                ((r.lhs == p && r.rhs == q) || (r.lhs == q && r.rhs == p)))
                return true;
            if (q < 0 && r.rhs < 0 && r.lhs == p && r.c == c) return true;
        }
        if (q < 0 && c == 0.0L && p >= 0 &&
            static_cast<std::size_t>(p) < paramAssume.size() &&
            paramAssume[static_cast<std::size_t>(p)] == 5)
            return true;  // --assume p!=0 mask
        return false;
    }
    // Sign class (signClass codes) of lhs - rhs from the declared
    // assumptions alone; a side is a parameter index or, when -1, a
    // constant. Bound parameters read as their value. 3 = unknown.
    int relDiffSign(int lp, long double lc, int rp, long double rc) const {
        auto bound = [&](int& p, long double& c) {
            if (p >= 0 && static_cast<std::size_t>(p) < paramVals.size() &&
                !std::isnan(static_cast<double>(paramVals[static_cast<std::size_t>(p)]))) {
                c = paramVals[static_cast<std::size_t>(p)];
                p = -1;
            }
        };
        bound(lp, lc); bound(rp, rc);
        if (lp < 0 && rp < 0) {
            const long double d = lc - rc;
            return d > 0.0L ? 2 : d < 0.0L ? -2 : 0;
        }
        if (lp < 0) {  // const - param: flip
            const int s = relDiffSign(rp, rc, -1, lc);
            return s == 3 ? 3 : -s;
        }
        int pos = 0, neg = 0;  // strength 1 = non-strict, 2 = strict
        const int np = static_cast<int>(paramNames.size());
        if (rp >= 0) {
            if (lp == rp) return 0;
            pos = relPath(lp, rp);
            neg = relPath(rp, lp);
            if (pos && neg) return (pos == 2 || neg == 2) ? 3 : 0;
            if ((pos == 1 || neg == 1) && relNeq(lp, rp, 0.0L)) {
                if (pos == 1) pos = 2;  // a>=b and a!=b prove a>b
                if (neg == 1) neg = 2;
            }
        }
        // Bounds, also through parameters ordered against lp / rp:
        // lp >= r and lo(r) above hi(rp) (or above rc) proves lp > rp.
        for (int r = 0; r < np; ++r) {
            long double lo, hi; bool loS, hiS, hasLo, hasHi;
            paramBounds(r, lo, loS, hasLo, hi, hiS, hasHi);
            const int down = relPath(lp, r);   // lp >= r ?
            const int up = relPath(r, lp);     // r >= lp ?
            if (down && hasLo) {
                long double t; bool tS, hasT;
                if (rp >= 0) {
                    long double l2; bool l2S, h2;
                    paramBounds(rp, l2, l2S, h2, t, tS, hasT);
                } else { t = rc; tS = false; hasT = true; }
                if (hasT && lo > t) pos = 2;
                else if (hasT && lo == t)
                    pos = std::max(pos, (down == 2 || loS || tS ||
                                         relNeq(lp, rp, rc)) ? 2 : 1);
            }
            if (up && hasHi) {
                long double t; bool tS, hasT;
                if (rp >= 0) {
                    long double h2; bool h2S, hh;
                    paramBounds(rp, t, tS, hasT, h2, h2S, hh);
                } else { t = rc; tS = false; hasT = true; }
                if (hasT && hi < t) neg = 2;
                else if (hasT && hi == t)
                    neg = std::max(neg, (up == 2 || hiS || tS ||
                                         relNeq(lp, rp, rc)) ? 2 : 1);
            }
        }
        if (pos && neg) return (pos == 2 || neg == 2) ? 3 : 0;
        if (pos) return pos == 2 ? 2 : 1;
        if (neg) return neg == 2 ? -2 : -1;
        return 3;
    }
    bool relDiffNonzero(int lp, long double lc, int rp, long double rc) const {
        const int s = relDiffSign(lp, lc, rp, rc);
        if (s == 2 || s == -2) return true;
        if (lp >= 0 && rp >= 0) return relNeq(lp, rp, 0.0L);
        if (lp >= 0 && rp < 0) return relNeq(lp, -1, rc);
        if (lp < 0 && rp >= 0) return relNeq(rp, -1, lc);
        return lc != rc;
    }
    // Difference form of an expression: (param|const) - (param|const),
    // covering Sub, Add with a Neg or a constant, and Neg of those.
    // False for anything else (x, functions, products, ...).
    bool diffForm(Id e, int& lp, long double& lc,
                  int& rp, long double& rc, int depth = 0) const {
        if (depth > 4) return false;
        auto term = [&](Id i, int& p, long double& c) {
            const Node nd = t[i];
            if (nd.op == Op::Param) { p = nd.n; c = 0.0L; return true; }
            if (nd.op == Op::Const) { p = -1; c = nd.v; return true; }
            if (nd.op == Op::Neg) {
                const Node in = t[nd.a];
                if (in.op == Op::Const) { p = -1; c = -in.v; return true; }
            }
            return false;
        };
        const Node nd = t[e];
        if (nd.op == Op::Sub)
            return term(nd.a, lp, lc) && term(nd.b, rp, rc);
        if (nd.op == Op::Neg)
            return diffForm(nd.a, rp, rc, lp, lc, depth + 1);
        if (nd.op == Op::Add) {
            if (t[nd.b].op == Op::Neg && term(nd.a, lp, lc) &&
                term(t[nd.b].a, rp, rc))
                return true;
            if (t[nd.a].op == Op::Neg && term(nd.b, lp, lc) &&
                term(t[nd.a].a, rp, rc))
                return true;
            // param + const = param - (-const)
            if (term(nd.a, lp, lc) && t[nd.b].op == Op::Const) {
                rp = -1; rc = -t[nd.b].v; return true;
            }
            if (term(nd.b, lp, lc) && t[nd.a].op == Op::Const) {
                rp = -1; rc = -t[nd.a].v; return true;
            }
        }
        return false;
    }
    // A bound value outside its declared assumption, as text ("" if
    // none): --set a=-2 with --assume a>0 is a clear error, never a
    // silently wrong branch.
    std::string assumptionViolation() const {
        for (std::size_t i = 0; i < paramNames.size(); ++i) {
            const long double v = paramVals[i];
            if (std::isnan(static_cast<double>(v))) continue;
            const int bit = v > 0.0L ? 1 : v < 0.0L ? 4 : 2;
            if (!(paramAssume[i] & bit))
                return paramNames[i] + " = " +
                       std::to_string(static_cast<double>(v)) +
                       " contradicts its --assume sign";
        }
        for (const RelAssume& r : relAssume) {
            const long double lv = paramVals[static_cast<std::size_t>(r.lhs)];
            if (std::isnan(static_cast<double>(lv))) continue;
            const long double rv = r.rhs >= 0
                ? paramVals[static_cast<std::size_t>(r.rhs)] : r.c;
            if (std::isnan(static_cast<double>(rv))) continue;
            const bool ok = r.kind == 2 ? lv > rv : r.kind == 1 ? lv >= rv
                            : r.kind == -1 ? lv <= rv : r.kind == -2 ? lv < rv
                            : lv != rv;
            if (!ok) {
                const char* op = r.kind == 2 ? ">" : r.kind == 1 ? ">="
                                 : r.kind == -1 ? "<=" : r.kind == -2 ? "<" : "!=";
                return paramNames[static_cast<std::size_t>(r.lhs)] + " = " +
                       std::to_string(static_cast<double>(lv)) + ", " +
                       (r.rhs >= 0 ? paramNames[static_cast<std::size_t>(r.rhs)] +
                                         " = " +
                                         std::to_string(static_cast<double>(rv))
                                   : std::to_string(static_cast<double>(rv))) +
                       " contradicts --assume " +
                       paramNames[static_cast<std::size_t>(r.lhs)] + op +
                       (r.rhs >= 0 ? paramNames[static_cast<std::size_t>(r.rhs)]
                                   : std::to_string(static_cast<double>(r.c)));
            }
        }
        return "";
    }
    bool hasParam(Id root) const { return paramScan(root, false); }
    bool hasUnboundParam(Id root) const { return paramScan(root, true); }
    bool paramScan(Id root, bool unboundOnly) const {
        std::vector<Id> st{root};
        std::vector<char> seen(t.size(), 0);
        while (!st.empty()) {
            const Id i = st.back(); st.pop_back();
            if (i >= t.size() || seen[i]) continue;
            seen[i] = 1;
            const Node nd = t[i];
            if (nd.op == Op::Param) {
                if (!unboundOnly) return true;
                if (nd.n < 0 || static_cast<std::size_t>(nd.n) >= paramVals.size() ||
                    std::isnan(static_cast<double>(paramVals[static_cast<std::size_t>(nd.n)])))
                    return true;
                continue;
            }
            if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY ||
                nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU) continue;
            st.push_back(nd.a);
            if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul || nd.op == Op::Div ||
                nd.op == Op::Pow || nd.op == Op::Hypot || nd.op == Op::Atan2 ||
                nd.op == Op::Max || nd.op == Op::Min || nd.op == Op::Hyp2F1 || nd.op == Op::CDilog || nd.op == Op::CGammaInc || nd.op == Op::AppellF1 || nd.op == Op::SCHyp2F1) st.push_back(nd.b);
            if (nd.op == Op::SHyp2F1)
                for (Id q : symHypParams[static_cast<std::size_t>(nd.n)]) st.push_back(q);
            if (nd.op == Op::SCHyp2F1)
                for (Id q : symCHypParams[static_cast<std::size_t>(nd.n)]) st.push_back(q);
            if (nd.op == Op::Int || nd.op == Op::Pw) { st.push_back(nd.b); st.push_back(nd.c); }
        }
        return false;
    }
    // Free-variable scan (multivariable part 1): does the tree mention
    // this exact variable op free? Node::hasY cannot answer that -- it
    // is also true for parameters, yp and z. Part 3: an Int node binds
    // its integration variable in the integrand (n > 0: x, the classic
    // int; n < 0: variable -n-1 = x/y/z, a pint node), so occurrences
    // there are not free; the limits are scanned in the outer scope.
    // The memo key carries the bound mask: a subtree shared between a
    // bound and a free context must be scanned in both.
    bool hasFreeVar(Id root, Op want) const {
        const int wantVar = want == Op::Var ? 0 : want == Op::VarY ? 1 : want == Op::VarZ ? 2 : -1;
        std::vector<std::pair<Id, int>> st{{root, 0}};
        std::unordered_map<std::uint64_t, char> seen;
        while (!st.empty()) {
            const auto [i, mask] = st.back(); st.pop_back();
            if (i >= t.size()) continue;
            if (!seen.emplace((static_cast<std::uint64_t>(i) << 3) | static_cast<std::uint64_t>(mask), 1).second)
                continue;
            const Node nd = t[i];
            if (nd.op == want && wantVar >= 0 && !(mask & (1 << wantVar))) return true;
            if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY ||
                nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU ||
                nd.op == Op::Param) continue;
            if (nd.op == Op::Int) {
                const int bound = nd.n > 0 ? 0 : -nd.n - 1;
                st.emplace_back(nd.a, mask | (1 << bound));
                st.emplace_back(nd.b, mask);
                st.emplace_back(nd.c, mask);
                continue;
            }
            st.emplace_back(nd.a, mask);
            if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
                nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min || nd.op == Op::Hyp2F1 || nd.op == Op::CDilog || nd.op == Op::CGammaInc || nd.op == Op::AppellF1 || nd.op == Op::SCHyp2F1)
                st.emplace_back(nd.b, mask);
            if (nd.op == Op::SHyp2F1)
                for (Id q : symHypParams[static_cast<std::size_t>(nd.n)])
                    st.emplace_back(q, mask);
            if (nd.op == Op::SCHyp2F1)
                for (Id q : symCHypParams[static_cast<std::size_t>(nd.n)])
                    st.emplace_back(q, mask);
            if (nd.op == Op::Pw) { st.emplace_back(nd.b, mask); st.emplace_back(nd.c, mask); }
        }
        return false;
    }
    bool hasFreeYZ(Id root) const {
        return hasFreeVar(root, Op::VarY) || hasFreeVar(root, Op::VarZ);
    }
    // ---------- conditional results (symbolic part 6) ----------
    // A symbolic result is only valid under conditions (a != 0 for
    // -(b/a), D >= 0 for a quadratic root, det != 0 for Cramer, the
    // root lying in a finite solve interval, D != 0 for the dsolve2
    // distinct-root basis). Two sources, one consistent form -- the
    // CLI prints the expression, then a "condicoes: ..." line:
    //  (i) explicit conditions registered by the rule that chose the
    //      formula (solveParamPoly, cramerParam, dsolve2, the finite
    //      solve interval in the parser), kind: 0 = e != 0, 1 = e >= 0,
    //      2 = e > 0, 3 = lo <= e <= hi;
    //  (ii) domain conditions inferred from the final tree itself
    //      (denominators != 0, sqrt arg >= 0, ln arg > 0, asin/acos/
    //      acosh/atanh domains, a^x base > 0), which covers int/dsolve
    //      results whose denominators already carry the condition
    //      (exp(a*x)/a -> a != 0, x^(a+1)/(a+1) -> a+1 != 0).
    // An explicit condition that is fully bound and false is an error
    // at the CLI (violatedCond), never a silent inf/NaN: solve(a*x+b)
    // with a=0 used to print -inf. Inferred conditions are display
    // only -- plain a/b with b=0 keeps IEEE inf, as before.
    struct Cond { int kind; Id e; Id lo; Id hi; };
    std::vector<Cond> conds;  // explicit conditions only
    void addCond(int kind, Id e, Id lo = 0, Id hi = 0) { conds.push_back({kind, e, lo, hi}); }
    // Strip factors that never change a "!= 0" condition: -a, 2*a and
    // a^2 all read as a != 0.
    Id normNe(Id e) const {
        for (;;) {
            const Node nd = t[e];
            if (nd.op == Op::Neg) { e = nd.a; continue; }
            if (nd.op == Op::Mul && t[nd.a].op == Op::Const && t[nd.a].v != 0.0L) { e = nd.b; continue; }
            if (nd.op == Op::Mul && t[nd.b].op == Op::Const && t[nd.b].v != 0.0L) { e = nd.a; continue; }
            if (nd.op == Op::PowI && nd.n > 0) { e = nd.a; continue; }
            return e;
        }
    }
    std::string condString(const Cond& c) const {
        if (c.kind == 3) {
            const bool loInf = t[c.lo].op == Op::Const && std::isinf(static_cast<double>(t[c.lo].v)) && t[c.lo].v < 0;
            const bool hiInf = t[c.hi].op == Op::Const && std::isinf(static_cast<double>(t[c.hi].v)) && t[c.hi].v > 0;
            if (loInf && hiInf) return "";
            if (loInf) return toString(c.e) + " <= " + toString(c.hi);
            if (hiInf) return toString(c.lo) + " <= " + toString(c.e);
            return toString(c.lo) + " <= " + toString(c.e) + " <= " + toString(c.hi);
        }
        const Id e = c.kind == 0 ? normNe(c.e) : c.e;
        // A lone parameter prints by name even when bound, so a
        // violated-condition error reads "a != 0", not "0 != 0".
        const std::string s = t[e].op == Op::Param &&
                                      t[e].n >= 0 && static_cast<std::size_t>(t[e].n) < paramNames.size()
                                  ? paramNames[static_cast<std::size_t>(t[e].n)]
                                  : toString(e);
        return s + (c.kind == 0 ? " != 0" : c.kind == 1 ? " >= 0" : " > 0");
    }
    // First explicit condition that is fully bound, x/y-free and false
    // ("" when none). Unbound conditions are the caller's to display.
    std::string violatedCond() {
        // Param nodes carry hasY=true (not-foldable flag), so test for
        // actual y/z variables by scanning, not by the flag.
        auto hasVarYZ = [&](Id root) {
            std::vector<Id> st{root};
            std::vector<char> seen(t.size(), 0);
            while (!st.empty()) {
                const Id i = st.back(); st.pop_back();
                if (i >= t.size() || seen[i]) continue;
                seen[i] = 1;
                const Node nd = t[i];
                if (nd.op == Op::VarY || nd.op == Op::VarYp || nd.op == Op::VarZ ||
                    nd.op == Op::VarU) return true;
                if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::Param) continue;
                st.push_back(nd.a);
                if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                    nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
                    nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min || nd.op == Op::Hyp2F1 || nd.op == Op::CDilog || nd.op == Op::CGammaInc || nd.op == Op::AppellF1 || nd.op == Op::SCHyp2F1)
                    st.push_back(nd.b);
                if (nd.op == Op::SHyp2F1)
                    for (Id q : symHypParams[static_cast<std::size_t>(nd.n)])
                        st.push_back(q);
                if (nd.op == Op::Int || nd.op == Op::Pw) { st.push_back(nd.b); st.push_back(nd.c); }
            }
            return false;
        };
        for (const Cond& c : conds) {
            if (c.kind == 0) {
                // A bound zero factor violates e != 0 even when other
                // factors are still unbound (det = a*b with a=0).
                std::vector<Id> fs{c.e};
                while (!fs.empty()) {
                    const Id f = fs.back(); fs.pop_back();
                    if (t[f].op == Op::Mul) { fs.push_back(t[f].a); fs.push_back(t[f].b); continue; }
                    if (!t[f].hasX && !hasVarYZ(f) && !hasUnboundParam(f) && evalL(f) == 0.0L)
                        return condString({0, f, 0, 0}) + " [valor: 0]";
                }
            }
            if (t[c.e].hasX || hasVarYZ(c.e) || hasUnboundParam(c.e)) continue;
            const long double v = evalL(c.e);
            bool ok = true;
            if (c.kind == 0) ok = v != 0.0L;
            else if (c.kind == 1) ok = v >= 0.0L;
            else if (c.kind == 2) ok = v > 0.0L;
            else {
                if (t[c.lo].hasX || t[c.hi].hasX || hasUnboundParam(c.lo) || hasUnboundParam(c.hi)) continue;
                ok = evalL(c.lo) <= v && v <= evalL(c.hi);
            }
            if (!ok) {
                char buf[64];
                std::snprintf(buf, sizeof buf, " [valor: %.15Lg]", v);
                return condString(c) + buf;
            }
        }
        return "";
    }
    // Any explicit condition still mentioning an unbound parameter?
    // (solve(x-2,a,b): the root is the constant 2, but the interval
    // condition is symbolic, so the CLI must not print a bare number.)
    bool hasUnboundCond() const {
        for (const Cond& c : conds)
            if (hasUnboundParam(c.e) ||
                (c.kind == 3 && (hasUnboundParam(c.lo) || hasUnboundParam(c.hi))))
                return true;
        return false;
    }
    // Structural equality of two trees (nodes are not interned, so
    // the same subexpression built twice has different ids).
    bool sameTree(Id a, Id b, int depth = 0) const {
        if (a == b) return true;
        if (depth > 64) return false;
        const Node x = t[a];
        const Node y = t[b];
        if (x.op != y.op || x.v != y.v) return false;
        if (x.op == Op::SHyp2F1) {
            const auto& px = symHypParams[static_cast<std::size_t>(x.n)];
            const auto& py = symHypParams[static_cast<std::size_t>(y.n)];
            return sameTree(x.a, y.a, depth + 1) &&
                   sameTree(px[0], py[0], depth + 1) &&
                   sameTree(px[1], py[1], depth + 1) &&
                   sameTree(px[2], py[2], depth + 1);
        }
        if (x.op == Op::SCHyp2F1) {
            const auto& px = symCHypParams[static_cast<std::size_t>(x.n)];
            const auto& py = symCHypParams[static_cast<std::size_t>(y.n)];
            if (!sameTree(x.a, y.a, depth + 1) ||
                !sameTree(x.b, y.b, depth + 1)) return false;
            for (int j = 0; j < 6; ++j)
                if (!sameTree(px[static_cast<std::size_t>(j)],
                              py[static_cast<std::size_t>(j)], depth + 1))
                    return false;
            return true;
        }
        if (x.n != y.n) return false;
        if (x.op == Op::Const) return x.v == y.v;
        if (x.op == Op::Var || x.op == Op::VarY || x.op == Op::VarYp ||
            x.op == Op::VarZ || x.op == Op::VarU || x.op == Op::Param)
            return false;  // same leaf would share the id (checked above)
        if (!sameTree(x.a, y.a, depth + 1)) return false;
        if (x.op == Op::Add || x.op == Op::Sub || x.op == Op::Mul ||
            x.op == Op::Div || x.op == Op::Pow || x.op == Op::Hypot ||
            x.op == Op::Atan2 || x.op == Op::Max || x.op == Op::Min || x.op == Op::Hyp2F1 || x.op == Op::CDilog || x.op == Op::CGammaInc || x.op == Op::AppellF1 || x.op == Op::SCHyp2F1)
            return sameTree(x.b, y.b, depth + 1);
        if (x.op == Op::Int || x.op == Op::Pw)
            return sameTree(x.b, y.b, depth + 1) && sameTree(x.c, y.c, depth + 1);
        return true;
    }
    // Structural equality up to Add/Mul commutation (part 27).
    bool sameTreeComm(Id a, Id b, int depth = 0) const {
        if (sameTree(a, b)) return true;
        if (depth > 64) return false;
        const Node x = t[a];
        const Node y = t[b];
        // a+(-b) is a-b and a-(-b) is a+b (so --assume b<-a, whose
        // difference is b-(-a), meets a declared a+b>0).
        if ((x.op == Op::Add && y.op == Op::Sub) ||
            (x.op == Op::Sub && y.op == Op::Add)) {
            const Node& ad = x.op == Op::Add ? x : y;
            const Node& sb = x.op == Op::Sub ? x : y;
            return (t[ad.b].op == Op::Neg &&
                    sameTreeComm(ad.a, sb.a, depth + 1) &&
                    sameTreeComm(t[ad.b].a, sb.b, depth + 1)) ||
                   (t[ad.a].op == Op::Neg &&
                    sameTreeComm(ad.b, sb.a, depth + 1) &&
                    sameTreeComm(t[ad.a].a, sb.b, depth + 1)) ||
                   (t[sb.b].op == Op::Neg &&
                    ((sameTreeComm(sb.a, ad.a, depth + 1) &&
                      sameTreeComm(t[sb.b].a, ad.b, depth + 1)) ||
                     (sameTreeComm(sb.a, ad.b, depth + 1) &&
                      sameTreeComm(t[sb.b].a, ad.a, depth + 1))));
        }
        if (x.op != y.op) return false;
        if (x.op == Op::Add || x.op == Op::Mul)
            return (sameTreeComm(x.a, y.a, depth + 1) &&
                    sameTreeComm(x.b, y.b, depth + 1)) ||
                   (sameTreeComm(x.a, y.b, depth + 1) &&
                    sameTreeComm(x.b, y.a, depth + 1));
        if (x.op == Op::Sub || x.op == Op::Div || x.op == Op::Pow ||
            x.op == Op::Hypot || x.op == Op::Atan2 || x.op == Op::Max ||
            x.op == Op::Min || x.op == Op::Hyp2F1 || x.op == Op::CDilog || x.op == Op::CGammaInc || x.op == Op::AppellF1 || x.op == Op::SCHyp2F1)
            return x.n == y.n && x.v == y.v &&
                   sameTreeComm(x.a, y.a, depth + 1) &&
                   sameTreeComm(x.b, y.b, depth + 1);
        if (x.op == Op::Const || x.op == Op::Var || x.op == Op::VarY ||
            x.op == Op::VarYp || x.op == Op::VarZ || x.op == Op::VarU ||
            x.op == Op::Param)
            return false;  // leaves: sameTree already decided
        if (x.op == Op::Int || x.op == Op::Pw)
            return x.n == y.n && sameTreeComm(x.a, y.a, depth + 1) &&
                   sameTreeComm(x.b, y.b, depth + 1) &&
                   sameTreeComm(x.c, y.c, depth + 1);
        if (x.op == Op::SHyp2F1) {
            const auto& px = symHypParams[static_cast<std::size_t>(x.n)];
            const auto& py = symHypParams[static_cast<std::size_t>(y.n)];
            return sameTreeComm(x.a, y.a, depth + 1) &&
                   sameTreeComm(px[0], py[0], depth + 1) &&
                   sameTreeComm(px[1], py[1], depth + 1) &&
                   sameTreeComm(px[2], py[2], depth + 1);
        }
        return x.n == y.n && sameTreeComm(x.a, y.a, depth + 1);
    }
    // Sign relation of e to a declared difference d: +1 same sign,
    // -1 opposite, 0 unrelated. Strips Neg and nonzero constant
    // factors on both sides; a swapped Sub is the negation.
    int declaredRel(Id e, Id d, int depth = 0) const {
        if (depth > 16) return 0;
        int flip = 1;
        auto strip = [&](Id& v) {
            for (;;) {
                const Node nd = t[v];
                if (nd.op == Op::Neg) { flip = -flip; v = nd.a; continue; }
                if (nd.op == Op::Mul || nd.op == Op::Div) {
                    const Node A = t[nd.a];
                    const Node B = t[nd.b];
                    if (A.op == Op::Const && A.v != 0.0L) {
                        if (A.v < 0.0L) flip = -flip;
                        v = nd.b; continue;
                    }
                    if (nd.op == Op::Mul && B.op == Op::Const && B.v != 0.0L) {
                        if (B.v < 0.0L) flip = -flip;
                        v = nd.a; continue;
                    }
                    if (nd.op == Op::Div && B.op == Op::Const && B.v != 0.0L) {
                        if (B.v < 0.0L) flip = -flip;
                        v = nd.a; continue;
                    }
                }
                break;
            }
        };
        Id ee = e, dd = d;
        strip(ee);
        const int flipE = flip; flip = 1;
        strip(dd);
        flip = flipE * flip;
        if (sameTreeComm(ee, dd)) return flip;
        if (t[ee].op == Op::Sub && t[dd].op == Op::Sub &&
            sameTreeComm(t[ee].a, t[dd].b) && sameTreeComm(t[ee].b, t[dd].a))
            return -flip;
        // Part 30: distributed constant scale -- a condition
        // registered in expanded form (4*a^2-16 > 0, 4*a+4*b > 0)
        // must sign the unexpanded expression (a^2-4, a+b) and
        // vice versa. Flatten both sides into signed terms with
        // constant coefficients; related iff the term bases match
        // as a multiset under one uniform nonzero coefficient
        // ratio. Conservative: exact ratio cross-products only.
        struct Term { long double coef; Id base; };  // base 0 = constant term
        std::vector<Term> te, td;
        std::function<bool(Id, long double, std::vector<Term>&)> collect =
            [&](Id v, long double sign, std::vector<Term>& out) -> bool {
            if (out.size() > 16) return false;
            const Node nd = t[v];
            if (nd.op == Op::Add)
                return collect(nd.a, sign, out) && collect(nd.b, sign, out);
            if (nd.op == Op::Sub)
                return collect(nd.a, sign, out) && collect(nd.b, -sign, out);
            if (nd.op == Op::Neg) return collect(nd.a, -sign, out);
            long double coef = sign;
            Id base = v;
            for (;;) {
                const Node b = t[base];
                if (b.op == Op::Const) { out.push_back({coef * b.v, 0}); return true; }
                if (b.op == Op::Mul && t[b.a].op == Op::Const && t[b.a].v != 0.0L) {
                    coef *= t[b.a].v; base = b.b; continue;
                }
                if (b.op == Op::Mul && t[b.b].op == Op::Const && t[b.b].v != 0.0L) {
                    coef *= t[b.b].v; base = b.a; continue;
                }
                if (b.op == Op::Div && t[b.b].op == Op::Const && t[b.b].v != 0.0L) {
                    coef /= t[b.b].v; base = b.a; continue;
                }
                break;
            }
            out.push_back({coef, base});
            return true;
        };
        if (!collect(ee, 1.0L, te) || !collect(dd, 1.0L, td) ||
            te.size() < 2 || te.size() != td.size())
            return 0;
        std::vector<char> used(td.size(), 0);
        long double ratio = 0.0L;  // td coef / te coef, uniform
        for (const Term& a : te) {
            bool found = false;
            for (std::size_t j = 0; j < td.size(); ++j) {
                if (used[j]) continue;
                const Term& b = td[j];
                const bool sameBase = (a.base == 0 && b.base == 0) ||
                    (a.base != 0 && b.base != 0 && sameTreeComm(a.base, b.base));
                if (!sameBase || a.coef == 0.0L || b.coef == 0.0L) continue;
                if (ratio == 0.0L) ratio = b.coef / a.coef;
                else if (b.coef * 1.0L != ratio * a.coef) continue;
                used[j] = 1; found = true; break;
            }
            if (!found) return 0;
        }
        return flip * (ratio > 0.0L ? 1 : -1);
    }
    // Intersection of the sign masks of every composite assumption
    // matching e (7 = none matches). a+b>=0 with a+b!=0 gives mask
    // 1 (a+b > 0); a+b>=0 with a+b<=0 gives mask 2 (a+b = 0).
    int declaredSignMask(Id e) const {
        int mask = 7;
        for (const ExprAssume& a : exprAssume) {
            const int rel = declaredRel(e, a.diff);
            if (!rel) continue;
            int m = a.mask;
            if (rel < 0) m = ((m & 1) << 2) | (m & 2) | ((m & 4) >> 2);
            mask &= m;
        }
        return mask;
    }
    // Sign mask implied by the explicit conditions registered so
    // far (heavy pass, item 1 part 30: condition propagation between
    // composed results). A condition an earlier sub-result needed
    // (a > 0 from int(1/(a+x^2),1), a != 0 from solve(a*x+b,...))
    // is an assumption for everything composed after it: branch
    // rules, simplify sign identities and inferred-condition
    // pruning all read it through signClass/provenNonzero, exactly
    // like a declared --assume. Without this,
    // int(1/(a+x^2),1)+int(1/(x^2-a),1) picked the atan branch
    // twice and printed the contradictory pair a > 0, -(4*a) > 0.
    // Intersection over matching conds (declaredRel strips constant
    // factors, so 4*a > 0 signs a and -a); 7 = no cond matches,
    // 0 = contradictory conds (sign unknown, both still displayed).
    // Interval conds (kind 3) sign their expression when a bound is
    // a constant on one side of 0. conditionsOf must NOT prune an
    // explicit condition by its own mask -- it passes useConds=false
    // for explicit items there.
    int condSignMask(Id e) const {
        int mask = 7;
        for (const Cond& c : conds) {
            int m;
            if (c.kind == 0) m = 5;       // e != 0
            else if (c.kind == 1) m = 3;  // e >= 0
            else if (c.kind == 2) m = 1;  // e > 0
            else {
                const bool loC = t[c.lo].op == Op::Const;
                const bool hiC = t[c.hi].op == Op::Const;
                if (loC && t[c.lo].v > 0.0L) m = 1;
                else if (hiC && t[c.hi].v < 0.0L) m = 4;
                else if (loC && t[c.lo].v == 0.0L) m = 3;
                else if (hiC && t[c.hi].v == 0.0L) m = 6;
                else continue;
            }
            const int rel = declaredRel(e, c.e);
            if (!rel) continue;
            if (rel < 0) m = ((m & 1) << 2) | (m & 2) | ((m & 4) >> 2);
            mask &= m;
            if (!mask) return 0;
        }
        return mask;
    }
    // Provable sign class of an expression, wherever it is defined
    // (heavy pass, item 1 part 22: assumptions beyond the old signOf,
    // which refused x and conflated >= with >): 2 = > 0, 1 = >= 0,
    // 0 = identically 0, -1 = <= 0, -2 = < 0, 3 = unknown. Unlike
    // signOf this also reads expressions in x (x^2+1 > 0, exp(x) > 0),
    // so conditionsOf can drop domain conditions that are provably
    // true and simplify can use sign identities. Conservative: only
    // structural rules (squares, exp/cosh, abs/sqrt/hypot, odd
    // sign-preserving functions, same-sign sums, sign products,
    // max/min, ln(exp(u)) = u); anything else is unknown.
    int signClass(Id e, int depth = 0, bool useConds = true) const {
        if (depth > 64) return 3;
        // Part 27: a declared composite sign (a+b>0) decides first;
        // assumeExpr already rejected anything contradicting the
        // structural rules below, so the two never disagree.
        if (useConds && !conds.empty()) {
            const int m = condSignMask(e);
            if (m == 1) return 2;
            if (m == 3) return 1;
            if (m == 2) return 0;
            if (m == 6) return -1;
            if (m == 4) return -2;
            // mask 5 (!= 0) / 7 / 0 (contradictory): fall through
        }
        if (!exprAssume.empty()) {
            const int m = declaredSignMask(e);
            if (m == 1) return 2;
            if (m == 3) return 1;
            if (m == 2) return 0;
            if (m == 6) return -1;
            if (m == 4) return -2;
            // mask 5 (!= 0) / 7: sign still unknown, fall through
        }
        const Node nd = t[e];
        auto flip = [](int s) { return s == 3 ? 3 : -s; };
        switch (nd.op) {
            case Op::Const:
                return nd.v > 0.0L ? 2 : nd.v < 0.0L ? -2 : nd.v == 0.0L ? 0 : 3;
            case Op::Param: {
                if (nd.n < 0 || static_cast<std::size_t>(nd.n) >= paramVals.size()) return 3;
                const long double v = paramVals[static_cast<std::size_t>(nd.n)];
                if (!std::isnan(static_cast<double>(v)))
                    return v > 0.0L ? 2 : v < 0.0L ? -2 : v == 0.0L ? 0 : 3;
                // Unbound: relational assumptions (part 26: a>1,
                // a>b with b>=0) first, then the --assume mask
                // (part 24).
                const int rel = relDiffSign(nd.n, 0.0L, -1, 0.0L);
                if (rel != 3) return rel;
                const int m = paramAssume[static_cast<std::size_t>(nd.n)];
                return m == 1 ? 2 : m == 3 ? 1 : m == 2 ? 0
                       : m == 6 ? -1 : m == 4 ? -2 : 3;  // 5 (!=0) / 7: sign unknown
            }
            case Op::Var: case Op::VarY: case Op::VarYp:
            case Op::VarZ: case Op::VarU: case Op::Int:
                return 3;
            case Op::Neg: return flip(signClass(nd.a, depth + 1, useConds));
            case Op::Add: case Op::Sub: {
                if (nd.op == Op::Sub && sameTree(nd.a, nd.b)) return 0;
                // Part 26: a declared relation signs a difference of
                // parameters/constants (a-b under --assume a>b,
                // a-1 under a>1, transitively a-c under a>b, b>c).
                {
                    int lp, rp; long double lc, rc;
                    if (diffForm(e, lp, lc, rp, rc)) {
                        const int rel = relDiffSign(lp, lc, rp, rc);
                        if (rel != 3) return rel;
                    }
                }
                if (nd.op == Op::Add &&
                    ((t[nd.b].op == Op::Neg && sameTree(nd.a, t[nd.b].a)) ||
                     (t[nd.a].op == Op::Neg && sameTree(nd.b, t[nd.a].a))))
                    return 0;
                const int u = signClass(nd.a, depth + 1, useConds);
                int w = signClass(nd.b, depth + 1, useConds);
                if (nd.op == Op::Sub) w = flip(w);
                if (u == 0) return w;
                if (w == 0) return u;
                if (u == 3 || w == 3) return 3;
                if (u >= 1 && w >= 1) return (u == 2 || w == 2) ? 2 : 1;
                if (u <= -1 && w <= -1) return (u == -2 || w == -2) ? -2 : -1;
                return 3;
            }
            case Op::Mul: case Op::Div: {
                const int u = signClass(nd.a, depth + 1, useConds);
                const int w = signClass(nd.b, depth + 1, useConds);
                if (nd.op == Op::Div && w == 0) return 3;  // pole / 0/0
                if (u == 0 || w == 0) return 0;
                if (sameTree(nd.a, nd.b))
                    return nd.op == Op::Mul
                               ? ((u == 2 || u == -2) ? 2 : 1)  // u*u >= 0
                               : 1;                              // u/u = 1 where defined
                if (u == 3 || w == 3) return 3;
                const int dir = ((u > 0) == (w > 0)) ? 1 : -1;
                const int mag = (u == 2 || u == -2) && (w == 2 || w == -2) ? 2 : 1;
                return dir * mag;
            }
            case Op::PowI: {
                if (nd.n == 0) return 2;
                const int u = signClass(nd.a, depth + 1, useConds);
                if (nd.n % 2 == 0) {
                    if (u == 0) return 0;
                    return (u == 2 || u == -2) ? 2 : 1;
                }
                return u;
            }
            case Op::Pow: {
                const int u = signClass(nd.a, depth + 1, useConds);
                if (u == 2) return 2;
                if ((u == 0 || u == 1) && t[nd.b].op == Op::Const && t[nd.b].v > 0.0L)
                    return u == 0 ? 0 : 1;
                return 3;
            }
            case Op::Sqrt: return signClass(nd.a, depth + 1, useConds) == 2 ? 2 : 1;
            case Op::Abs: {
                const int u = signClass(nd.a, depth + 1, useConds);
                return (u == 2 || u == -2) ? 2 : u == 0 ? 0 : 1;
            }
            case Op::Exp: case Op::Cosh: return 2;
            case Op::Sinh: case Op::Tanh: case Op::Asinh: case Op::Atanh:
            case Op::Atan: case Op::Erf: case Op::Cbrt: case Op::Expm1:
            case Op::Log1p:
                return signClass(nd.a, depth + 1, useConds);
            case Op::Ln:
                if (t[nd.a].op == Op::Exp) return signClass(t[nd.a].a, depth + 1, useConds);
                return 3;
            case Op::Max: {
                const int u = signClass(nd.a, depth + 1, useConds);
                const int w = signClass(nd.b, depth + 1, useConds);
                if (u == 2 || w == 2) return 2;
                if (u == 0 || u == 1 || w == 0 || w == 1) return 1;
                return 3;
            }
            case Op::Min: {
                const int u = signClass(nd.a, depth + 1, useConds);
                const int w = signClass(nd.b, depth + 1, useConds);
                if (u == -2 || w == -2) return -2;
                if (u == 0 || u == -1 || w == 0 || w == -1) return -1;
                return 3;
            }
            case Op::Hypot: {
                const int u = signClass(nd.a, depth + 1, useConds);
                const int w = signClass(nd.b, depth + 1, useConds);
                return (u == 2 || u == -2 || w == 2 || w == -2) ? 2 : 1;
            }
            case Op::Pw: {  // whichever branch is taken must carry the sign
                const int u = signClass(nd.a, depth + 1, useConds);
                const int w = signClass(nd.c, depth + 1, useConds);
                if (u == 3 || w == 3) return 3;
                if (u == 0 && w == 0) return 0;
                if (u >= 0 && w >= 0) return (u == 2 && w == 2) ? 2 : 1;
                if (u <= 0 && w <= 0) return (u == -2 && w == -2) ? -2 : -1;
                return 3;
            }
            default: return 3;
        }
    }
    // Provably nonzero wherever defined (part 24): strict sign class,
    // or a != 0 assumption (mask 5, sign unknown but zero excluded)
    // propagated through Neg/Mul/Div/PowI/Abs/Exp/Cosh. Lets
    // conditionsOf drop "a != 0" when the user declared it.
    bool provenNonzero(Id e, int depth = 0, bool useConds = true) const {
        if (depth > 64) return false;
        const int sc = signClass(e, 0, useConds);
        if (sc == 2 || sc == -2) return true;
        // Part 30: an explicit e != 0 / e > 0 condition from an
        // earlier sub-result proves nonzero for what follows.
        if (useConds && !conds.empty() && !(condSignMask(e) & 2)) return true;
        // Part 27: a declared a*b!=0 makes the product provably
        // nonzero even when its sign is unknown.
        if (!exprAssume.empty() && !(declaredSignMask(e) & 2)) return true;
        // Part 26: a declared a!=b / a!=c makes the difference
        // provably nonzero even when its sign is unknown.
        {
            int lp, rp; long double lc, rc;
            if (diffForm(e, lp, lc, rp, rc) &&
                relDiffNonzero(lp, lc, rp, rc))
                return true;
        }
        const Node nd = t[e];
        switch (nd.op) {
            case Op::Param:
                return nd.n >= 0 &&
                       static_cast<std::size_t>(nd.n) < paramAssume.size() &&
                       !(paramAssume[static_cast<std::size_t>(nd.n)] & 2);
            case Op::Neg: case Op::Abs: case Op::PowI:
                return provenNonzero(nd.a, depth + 1, useConds);
            case Op::Mul: case Op::Div:
                return provenNonzero(nd.a, depth + 1, useConds) &&
                       provenNonzero(nd.b, depth + 1, useConds);
            case Op::Pw:
                return provenNonzero(nd.a, depth + 1, useConds) &&
                       provenNonzero(nd.c, depth + 1, useConds);
            default: return false;
        }
    }
    // Conditions to display with a symbolic result: explicit ones that
    // still mention an unbound parameter, then inferred domain ones,
    // deduplicated by text.
    std::vector<std::string> conditionsOf(Id root) const {
        // Collected as (kind, e) items first (kind -1 = preformatted
        // text: interval / asin / log1p domains), pruned, and only
        // then rendered -- part 22: a condition that signClass proves
        // true (a^2+b^2 >= 0, a^2+1 != 0, ln(a^2+1) needs nothing),
        // one implied by a stronger collected condition (4*a > 0
        // implies sqrt(4*a) != 0 and 4*a >= 0), or a square/abs
        // strictness that reads better as != 0 (4*a^2 > 0 -> a != 0)
        // no longer reaches the display. Display only: the explicit
        // conds list (violatedCond) is untouched.
        struct Item { int kind; Id e; std::string text; bool expl = false; };
        std::vector<Item> items;
        auto pushItem = [&](int kind, Id e, bool expl = false) {
            for (Item& q : items)
                if (q.kind == kind && sameTree(q.e, e)) { q.expl = q.expl || expl; return; }
            items.push_back({kind, e, "", expl});
        };
        auto pushRaw = [&](const std::string& txt) {
            if (txt.empty()) return;
            for (const Item& q : items) if (q.kind == -1 && q.text == txt) return;
            items.push_back({-1, 0, txt});
        };
        // Only conditions mentioning an unbound parameter, x, y or z
        // are shown (the result is symbolic, so the domain matters too:
        // a/x -> x != 0). Provably-safe forms are skipped.
        auto relevant = [&](Id e) { return hasUnboundParam(e) || t[e].hasX || hasFreeYZ(e); };
        std::function<void(Id, bool)> addNe = [&](Id e, bool expl) {
            e = normNe(e);
            const Node nd = t[e];
            if (nd.op == Op::Const) return;
            // Explicit items are checked without the cond mask: an
            // explicit a != 0 must not prune itself (part 30).
            // Inferred ones may use earlier explicit conditions
            // (1/a after int(1/(a+x^2),1) needs no a != 0 line).
            if (provenNonzero(e, 0, !expl)) return;
            if (nd.op == Op::Mul) { addNe(nd.a, expl); addNe(nd.b, expl); return; }
            if (relevant(e)) pushItem(0, e, expl);
        };
        for (const Cond& c : conds) {
            if (!hasUnboundParam(c.e) &&
                !(c.kind == 3 && (hasUnboundParam(c.lo) || hasUnboundParam(c.hi))))
                continue;
            if (c.kind == 0) addNe(c.e, true);  // det = a*(b*c) reads a != 0, b != 0, c != 0
            else if (c.kind == 3) pushRaw(condString(c));
            else pushItem(c.kind, c.e, true);
        }
        auto addCmp = [&](int kind, Id e) {  // kind 1: >= 0, 2: > 0
            if (t[e].op == Op::Const) return;
            const int sc = signClass(e);
            if (kind == 1 && (sc == 0 || sc == 1 || sc == 2)) return;
            if (kind == 2 && sc == 2) return;
            if (relevant(e)) pushItem(kind, e);
        };
        std::vector<Id> st{root};
        std::vector<char> seen(t.size(), 0);
        while (!st.empty()) {
            const Id i = st.back(); st.pop_back();
            if (i >= t.size() || seen[i]) continue;
            seen[i] = 1;
            const Node nd = t[i];
            switch (nd.op) {
                case Op::Div: addNe(nd.b, false); break;
                case Op::PowI: if (nd.n < 0) addNe(nd.a, false); break;
                case Op::Sqrt: addCmp(1, nd.a); break;
                case Op::Ln:
                    if (t[nd.a].op == Op::Abs) addNe(t[nd.a].a, false);  // ln|x| -> x != 0
                    else addCmp(2, nd.a);
                    break;
                case Op::Log1p: if (relevant(nd.a)) pushRaw(toString(nd.a) + " > -1"); break;
                case Op::Asin: case Op::Acos:
                    if (relevant(nd.a)) pushRaw("-1 <= " + toString(nd.a) + " <= 1");
                    break;
                case Op::Acosh: if (relevant(nd.a)) pushRaw(toString(nd.a) + " >= 1"); break;
                case Op::Atanh:
                    if (relevant(nd.a)) pushRaw("-1 < " + toString(nd.a) + " < 1");
                    break;
                case Op::Pow:  // a^x needs a > 0; x^a keeps its real_pow domain
                    if (!t[nd.a].hasX && t[nd.b].hasX) addCmp(2, nd.a);
                    break;
                default: break;
            }
            if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY ||
                nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU ||
                nd.op == Op::Param) continue;
            // Push children reversed so conditions read left to right.
            if (nd.op == Op::Int || nd.op == Op::Pw) { st.push_back(nd.c); st.push_back(nd.b); st.push_back(nd.a); continue; }
            if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
                nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min || nd.op == Op::Hyp2F1 || nd.op == Op::CDilog || nd.op == Op::CGammaInc || nd.op == Op::AppellF1 || nd.op == Op::SCHyp2F1)
                st.push_back(nd.b);
            if (nd.op == Op::SHyp2F1)
                for (Id q : symHypParams[static_cast<std::size_t>(nd.n)])
                    st.push_back(q);
            if (nd.op == Op::SCHyp2F1)
                for (Id q : symCHypParams[static_cast<std::size_t>(nd.n)])
                    st.push_back(q);
            st.push_back(nd.a);
        }
        // Prune provably-true and implied conditions.
        std::vector<Item> kept;
        for (std::size_t i = 0; i < items.size(); ++i) {
            const Item& it = items[i];
            if (it.kind >= 0 && it.kind <= 2) {
                // Explicit items: structural/declared proof only,
                // never their own cond mask (part 30); a stronger
                // explicit condition still implies via the loop below.
                const int sc = signClass(it.e, 0, !it.expl);
                if (it.kind == 0 && provenNonzero(it.e, 0, !it.expl)) continue;
                if (it.kind == 1 && (sc == 0 || sc == 1 || sc == 2)) continue;
                if (it.kind == 2 && sc == 2) continue;
                bool implied = false;
                for (std::size_t j = 0; j < items.size() && !implied; ++j) {
                    if (j == i || items[j].kind != 2) continue;
                    if ((it.kind == 0 || it.kind == 1) && sameTree(items[j].e, it.e))
                        implied = true;  // e > 0 implies e != 0 and e >= 0
                    if (it.kind == 0 && t[it.e].op == Op::Sqrt &&
                        sameTree(items[j].e, t[it.e].a))
                        implied = true;  // u > 0 implies sqrt(u) != 0
                }
                if (implied) continue;
            }
            kept.push_back(it);
        }
        // Render: e > 0 for a square/abs reads as base != 0, and a
        // positive constant factor is stripped (4*a > 0 -> a > 0).
        std::function<bool(Id, Id&)> squareBase = [&](Id e, Id& v) -> bool {
            const Node nd = t[e];
            if (nd.op == Op::PowI && nd.n != 0 && nd.n % 2 == 0) { v = nd.a; return true; }
            if (nd.op == Op::Abs) { v = nd.a; return true; }
            if (nd.op == Op::Mul && sameTree(nd.a, nd.b)) { v = nd.a; return true; }
            if (nd.op == Op::Mul && t[nd.a].op == Op::Const && t[nd.a].v > 0.0L)
                return squareBase(nd.b, v);
            if (nd.op == Op::Mul && t[nd.b].op == Op::Const && t[nd.b].v > 0.0L)
                return squareBase(nd.a, v);
            return false;
        };
        std::function<Id(Id)> normCmp = [&](Id e) -> Id {
            const Node nd = t[e];
            if (nd.op == Op::Mul && t[nd.a].op == Op::Const && t[nd.a].v > 0.0L)
                return normCmp(nd.b);
            if (nd.op == Op::Mul && t[nd.b].op == Op::Const && t[nd.b].v > 0.0L)
                return normCmp(nd.a);
            if (nd.op == Op::Div && t[nd.b].op == Op::Const && t[nd.b].v > 0.0L)
                return normCmp(nd.a);
            return e;
        };
        std::vector<std::string> out;
        auto push = [&](const std::string& txt) {
            if (txt.empty()) return;
            for (const std::string& q : out) if (q == txt) return;
            out.push_back(txt);
        };
        for (const Item& it : kept) {
            if (it.kind == -1) { push(it.text); continue; }
            Id v;
            if (it.kind == 2 && squareBase(it.e, v)) push(condString({0, v, 0, 0}));
            else if (it.kind == 0) push(condString({0, it.e, 0, 0}));
            else push(condString({it.kind, normCmp(it.e), 0, 0}));
        }
        return out;
    }
    // Symbolic printing (part 1): enough precedence to re-parse.
    std::string toString(Id i) const { return toStringPrec(i, 0); }
    std::string toStringPrec(Id i, int prec) const {
        const Node nd = t[i];
        auto wrap = [&](int p, const std::string& s) { return p < prec ? "(" + s + ")" : s; };
        switch (nd.op) {
            case Op::Const: {
                if (std::isinf(static_cast<double>(nd.v))) return nd.v > 0 ? "inf" : "-inf";
                char buf[64];
                std::snprintf(buf, sizeof buf, "%.15Lg", nd.v);
                return buf;
            }
            case Op::Var: return "x";
            case Op::VarY: return "y";
            case Op::VarYp: return "yp";
            case Op::VarZ: return "z";
            case Op::VarU: return "y" + std::to_string(nd.n + 1);
            case Op::Param: {
                if (nd.n < 0 || static_cast<std::size_t>(nd.n) >= paramNames.size()) return "?";
                const long double v = paramVals[static_cast<std::size_t>(nd.n)];
                if (!std::isnan(static_cast<double>(v))) {  // bound: print the value (partial binding)
                    char buf[64];
                    std::snprintf(buf, sizeof buf, "%.15Lg", v);
                    return buf;
                }
                return paramNames[static_cast<std::size_t>(nd.n)];
            }
            case Op::Neg: return wrap(3, "-" + toStringPrec(nd.a, 3));
            case Op::Add: return wrap(1, toStringPrec(nd.a, 1) + "+" + toStringPrec(nd.b, 2));
            case Op::Sub: return wrap(1, toStringPrec(nd.a, 1) + "-" + toStringPrec(nd.b, 2));
            case Op::Mul: return wrap(2, toStringPrec(nd.a, 2) + "*" + toStringPrec(nd.b, 3));
            case Op::Div: return wrap(2, toStringPrec(nd.a, 2) + "/" + toStringPrec(nd.b, 3));
            case Op::PowI: return wrap(4, toStringPrec(nd.a, 5) + "^" + std::to_string(nd.n));
            case Op::Pow: return wrap(4, toStringPrec(nd.a, 5) + "^" + toStringPrec(nd.b, 4));
            case Op::Int:
                if (nd.n < 0)  // pint node (multivariable part 3)
                    return "pint(" + toStringPrec(nd.a, 0) + "," + std::to_string(-nd.n) + "," +
                           toStringPrec(nd.b, 0) + "," + toStringPrec(nd.c, 0) + ")";
                return "int(" + toStringPrec(nd.a, 0) + "," + std::to_string(nd.n) + "," +
                       toStringPrec(nd.b, 0) + "," + toStringPrec(nd.c, 0) + ")";
            case Op::Pw:
                return "piecewise(" + toStringPrec(nd.a, 0) + "," + toStringPrec(nd.b, 0) + "," +
                       toStringPrec(nd.c, 0) + ")";
            case Op::Hyp2F1: {
                const auto& p = hypParams[static_cast<std::size_t>(nd.n)];
                std::string s = "chyp2f1(";
                for (int j = 0; j < 6; ++j) {
                    char buf[64];
                    std::snprintf(buf, sizeof buf, "%.15Lg", p[static_cast<std::size_t>(j)]);
                    s += buf;
                    s += ",";
                }
                return s + toStringPrec(nd.a, 0) + "," + toStringPrec(nd.b, 0) +
                       "," + (nd.v == 2.0L ? "2" : "1") + ")";
            }
            case Op::CDilog:
                return "cdilog(" + toStringPrec(nd.a, 0) + "," + toStringPrec(nd.b, 0) +
                       "," + (nd.v == 2.0L ? "2" : "1") + ")";
            case Op::CGammaInc:
                return "cgammainc(" + toStringPrec(nd.a, 0) + "," +
                       toStringPrec(nd.b, 0) + "," +
                       (nd.v == 2.0L ? "2" : "1") + ")";
            case Op::AppellF1: {
                const auto& p = appellParams[static_cast<std::size_t>(nd.n)];
                std::string s = "appellf1(";
                for (int j = 0; j < 4; ++j) {
                    char buf[64];
                    std::snprintf(buf, sizeof buf, "%.15Lg", p[static_cast<std::size_t>(j)]);
                    s += buf;
                    s += ",";
                }
                return s + toStringPrec(nd.a, 0) + "," + toStringPrec(nd.b, 0) + ")";
            }
            case Op::SHyp2F1: {
                const auto& p = symHypParams[static_cast<std::size_t>(nd.n)];
                return "hyp2f1(" + toStringPrec(p[0], 0) + "," +
                       toStringPrec(p[1], 0) + "," + toStringPrec(p[2], 0) +
                       "," + toStringPrec(nd.a, 0) + ")";
            }
            case Op::SCHyp2F1: {
                const auto& p = symCHypParams[static_cast<std::size_t>(nd.n)];
                std::string s = "schyp2f1(";
                for (int j = 0; j < 6; ++j) {
                    s += toStringPrec(p[static_cast<std::size_t>(j)], 0);
                    s += ",";
                }
                return s + toStringPrec(nd.a, 0) + "," +
                       toStringPrec(nd.b, 0) + "," +
                       (nd.v == 2.0L ? "2" : "1") + ")";
            }
            case Op::Hypot: return "hypot(" + toStringPrec(nd.a, 0) + "," + toStringPrec(nd.b, 0) + ")";
            case Op::Atan2: return "atan2(" + toStringPrec(nd.a, 0) + "," + toStringPrec(nd.b, 0) + ")";
            case Op::Max: return "max(" + toStringPrec(nd.a, 0) + "," + toStringPrec(nd.b, 0) + ")";
            case Op::Min: return "min(" + toStringPrec(nd.a, 0) + "," + toStringPrec(nd.b, 0) + ")";
            default: {
                const char* fn = "?";
                switch (nd.op) {
                    case Op::Sin: fn = "sin"; break; case Op::Cos: fn = "cos"; break;
                    case Op::Tan: fn = "tan"; break; case Op::Exp: fn = "exp"; break;
                    case Op::Ln: fn = "ln"; break; case Op::Sqrt: fn = "sqrt"; break;
                    case Op::Abs: fn = "abs"; break; case Op::Atan: fn = "atan"; break;
                    case Op::Sinh: fn = "sinh"; break; case Op::Cosh: fn = "cosh"; break;
                    case Op::Tanh: fn = "tanh"; break; case Op::Asin: fn = "asin"; break;
                    case Op::Acos: fn = "acos"; break; case Op::Erf: fn = "erf"; break;
                    case Op::Cbrt: fn = "cbrt"; break; case Op::Erfi: fn = "erfi"; break;
                    case Op::Ei: fn = "ei"; break; case Op::Li: fn = "li"; break;
                    case Op::Si: fn = "si"; break; case Op::Ci: fn = "ci"; break;
                    case Op::Dilog: fn = "dilog"; break; case Op::Clausen: fn = "clausen"; break;
                    case Op::FresnelC: fn = "fresnelc"; break; case Op::FresnelS: fn = "fresnels"; break;
                    case Op::Asinh: fn = "asinh"; break; case Op::Acosh: fn = "acosh"; break;
                    case Op::Atanh: fn = "atanh"; break; case Op::Log1p: fn = "log1p"; break;
                    case Op::Expm1: fn = "expm1"; break;
                    case Op::Floor: fn = "floor"; break;
                    default: break;
                }
                return std::string(fn) + "(" + toStringPrec(nd.a, 0) + ")";
            }
        }
    }

    EngineBase() {
        t.reserve(512);
        t.push_back({Op::Var, true, false, 0, 0, 0, 0, 0});    // id 0 = x
        t.push_back({Op::VarY, false, true, 0, 0, 0, 0, 0});  // id 1 = y
        t.push_back({Op::VarYp, false, true, 0, 0, 0, 0, 0});  // id 2 = y'
        t.push_back({Op::VarZ, false, true, 0, 0, 0, 0, 0});  // id 3 = z
    }
    static constexpr Id X = 0;
    static constexpr Id Y = 1;
    static constexpr Id YP = 2;
    static constexpr Id Z = 3;

    // ---------- construção com simplificação + constant folding ----------
    Id mk(Op op, Id a = 0, Id b = 0, Id c = 0, int n = 0) {
        bool hx = false, hy = false;
        switch (op) {
            case Op::Const: break;
            case Op::Var: hx = true; break;
            case Op::VarY: case Op::VarYp: case Op::VarZ: case Op::VarU: case Op::Param: hy = true; break;
            case Op::Int:
                if (n < 0) {  // pint(f, var=-n): var is bound in f (part 3)
                    const int var = -n - 1;
                    hx = (var != 0 && hasFreeVar(a, Op::Var)) || t[b].hasX || t[c].hasX;
                    hy = hasParam(a) || (var != 1 && hasFreeVar(a, Op::VarY)) ||
                         (var != 2 && hasFreeVar(a, Op::VarZ)) || t[b].hasY || t[c].hasY;
                } else {
                    hx = t[b].hasX || t[c].hasX;
                    hy = t[a].hasY || t[b].hasY || t[c].hasY;
                }
                break;
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div: case Op::Pow:
            case Op::Hypot: case Op::Atan2: case Op::Max: case Op::Min:
            case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
            case Op::CGammaInc: case Op::SCHyp2F1:
                hx = t[a].hasX || t[b].hasX; hy = t[a].hasY || t[b].hasY; break;
            case Op::Pw:  // the x < t selection itself depends on x
                hx = true; hy = t[a].hasY || t[b].hasY || t[c].hasY; break;
            default: hx = t[a].hasX; hy = t[a].hasY; break;
        }
        Id id = static_cast<Id>(t.size());
        t.push_back({op, hx, hy, n, a, b, c, 0.0L});
        if (!hx && !hy && op != Op::Const) {
            if (kPrecise) {  // modo preciso (item 9, parte 1): dobra em long double
                const long double r = evalL(id);
                t[id] = {Op::Const, false, false, 0, 0, 0, 0, r};
            } else {
                double r = eval(id);
                t[id] = {Op::Const, false, false, 0, 0, 0, 0, r};
            }
        }
        return id;
    }
    Id cst(long double v) {
        t.push_back({Op::Const, false, false, 0, 0, 0, 0, v});
        return static_cast<Id>(t.size() - 1);
    }
    // Op::Hyp2F1 node: Re (k=1) or Im (k=2) of 2F1(a,b;c;z) with
    // constant complex parameters (ar,ai,br,bi,cr,ci) and z = zr + i*zi
    // from the two children. Constant z folds through the kernel, so
    // the node only survives with x/y-dependent z. Principal branch,
    // cut [1,+inf) (see hyp2f1_cld in common.hpp).
    Id hypNode(const std::array<long double, 6>& p, Id zr, Id zi, int k) {
        int idx = -1;
        for (std::size_t j = 0; j < hypParams.size(); ++j)
            if (hypParams[j] == p) { idx = static_cast<int>(j); break; }
        if (idx < 0) {
            idx = static_cast<int>(hypParams.size());
            hypParams.push_back(p);
        }
        const bool hx = t[zr].hasX || t[zi].hasX;
        const bool hy = t[zr].hasY || t[zi].hasY;
        t.push_back({Op::Hyp2F1, hx, hy, idx, zr, zi, 0,
                     static_cast<long double>(k)});
        const Id id = static_cast<Id>(t.size() - 1);
        if (!hx && !hy) {
            const long double r = evalL(id);
            t[id] = {Op::Const, false, false, 0, 0, 0, 0, r};
        }
        return id;
    }
    // Op::CDilog node: Re (k=1) or Im (k=2) of Li2(z), z = zr + i*zi
    // from the two children; constant z folds through the kernel.
    // Principal branch, cut [1,+inf) (see cdilog_cld, round 491).
    Id cdilogNode(Id zr, Id zi, int k) {
        const bool hx = t[zr].hasX || t[zi].hasX;
        const bool hy = t[zr].hasY || t[zi].hasY;
        t.push_back({Op::CDilog, hx, hy, 0, zr, zi, 0,
                     static_cast<long double>(k)});
        const Id id = static_cast<Id>(t.size() - 1);
        if (!hx && !hy) {
            const long double r = evalL(id);
            t[id] = {Op::Const, false, false, 0, 0, 0, 0, r};
        }
        return id;
    }
    // Op::CGammaInc node: Re (k=1) or Im (k=2) of the lower
    // incomplete gamma gamma(a,z), a/z real from the two children
    // (a x-free by construction, z may depend on x); constant
    // arguments fold through the kernel. Principal branch, z < 0
    // from above (see cgammainc_cld, round 506).
    Id cgammaincNode(Id a, Id z, int k) {
        const bool hx = t[a].hasX || t[z].hasX;
        const bool hy = t[a].hasY || t[z].hasY;
        t.push_back({Op::CGammaInc, hx, hy, 0, a, z, 0,
                     static_cast<long double>(k)});
        const Id id = static_cast<Id>(t.size() - 1);
        if (!hx && !hy) {
            const long double r = evalL(id);
            t[id] = {Op::Const, false, false, 0, 0, 0, 0, r};
        }
        return id;
    }
    // Op::AppellF1 node: F1(a;b1,b2;c;u,v), c = a+1, a > 0, real
    // parameters (a,b1,b2,c) and u/v from the two children; constant
    // u/v fold through the kernel. Real domain u, v < 1 (see
    // appellf1_ld in common.hpp, round 494).
    Id appellNode(const std::array<long double, 4>& p, Id u, Id v) {
        int idx = -1;
        for (std::size_t j = 0; j < appellParams.size(); ++j)
            if (appellParams[j] == p) { idx = static_cast<int>(j); break; }
        if (idx < 0) {
            idx = static_cast<int>(appellParams.size());
            appellParams.push_back(p);
        }
        const bool hx = t[u].hasX || t[v].hasX;
        const bool hy = t[u].hasY || t[v].hasY;
        t.push_back({Op::AppellF1, hx, hy, idx, u, v, 0, 0.0L});
        const Id id = static_cast<Id>(t.size() - 1);
        if (!hx && !hy) {
            const long double r = evalL(id);
            t[id] = {Op::Const, false, false, 0, 0, 0, 0, r};
        }
        return id;
    }
    // Op::SHyp2F1 node: real 2F1(a,b;c;z) with x-free parameter
    // trees a/b/c (they may carry symbolic parameters) and z from
    // the child; fully constant arguments fold through the kernel
    // (a complex value folds to NaN: this is the real node).
    Id shypNode(Id pa, Id pb, Id pc, Id z) {
        int idx = -1;
        for (std::size_t j = 0; j < symHypParams.size(); ++j) {
            const auto& q = symHypParams[j];
            if (sameTree(q[0], pa) && sameTree(q[1], pb) &&
                sameTree(q[2], pc)) { idx = static_cast<int>(j); break; }
        }
        if (idx < 0) {
            idx = static_cast<int>(symHypParams.size());
            symHypParams.push_back({pa, pb, pc});
        }
        const bool hx = t[z].hasX;
        const bool hy = t[z].hasY || t[pa].hasY || t[pb].hasY ||
                        t[pc].hasY;
        t.push_back({Op::SHyp2F1, hx, hy, idx, z, 0, 0, 0.0L});
        const Id id = static_cast<Id>(t.size() - 1);
        if (!hx && !hy) {
            const long double r = evalL(id);
            t[id] = {Op::Const, false, false, 0, 0, 0, 0, r};
        }
        return id;
    }
    // Op::SCHyp2F1 node: Re (k=1) or Im (k=2) of 2F1(a,b;c;z) with
    // x-free complex parameter trees (ar,ai,br,bi,cr,ci) and
    // z = zr + i*zi from the two children; fully constant arguments
    // fold through the kernel.
    Id schypNode(const std::array<Id, 6>& p, Id zr, Id zi, int k) {
        int idx = -1;
        for (std::size_t j = 0; j < symCHypParams.size(); ++j) {
            const auto& q = symCHypParams[j];
            bool same = true;
            for (int m = 0; m < 6; ++m)
                if (!sameTree(q[static_cast<std::size_t>(m)],
                              p[static_cast<std::size_t>(m)])) {
                    same = false;
                    break;
                }
            if (same) { idx = static_cast<int>(j); break; }
        }
        if (idx < 0) {
            idx = static_cast<int>(symCHypParams.size());
            symCHypParams.push_back(p);
        }
        const bool hx = t[zr].hasX || t[zi].hasX;
        bool hy = t[zr].hasY || t[zi].hasY;
        for (Id q : p) hy = hy || t[q].hasY;
        t.push_back({Op::SCHyp2F1, hx, hy, idx, zr, zi, 0,
                     static_cast<long double>(k)});
        const Id id = static_cast<Id>(t.size() - 1);
        if (!hx && !hy) {
            const long double r = evalL(id);
            t[id] = {Op::Const, false, false, 0, 0, 0, 0, r};
        }
        return id;
    }
    // Variavel de sistema y_i (i 0-based) de odesysn: no embutido como
    // Y/Z, com o indice em n (o campo n do Node); hasY = true para nao
    // ser confundida com constante (mesmo papel do hasY de VarY/VarZ).
    Id varU(int i) {
        t.push_back({Op::VarU, false, true, i, 0, 0, 0, 0.0});
        return static_cast<Id>(t.size() - 1);
    }
    bool isC(Id i, double v) const { return t[i].op == Op::Const && t[i].v == v; }

    Id add(Id a, Id b) { if (isC(a, 0)) return b; if (isC(b, 0)) return a; return mk(Op::Add, a, b); }
    Id sub(Id a, Id b) { if (isC(b, 0)) return a; if (isC(a, 0)) return ng(b); return mk(Op::Sub, a, b); }
    Id mul(Id a, Id b) {
        if (isC(a, 0) || isC(b, 0)) return cst(0);
        if (isC(a, 1)) return b;
        if (isC(b, 1)) return a;
        return mk(Op::Mul, a, b);
    }
    Id dv(Id a, Id b) { if (isC(a, 0)) return cst(0); if (isC(b, 1)) return a; return mk(Op::Div, a, b); }
    Id ng(Id a) { return mk(Op::Neg, a); }
    Id ipw(Id a, int n) { if (n == 0) return cst(1); if (n == 1) return a; return mk(Op::PowI, a, 0, 0, n); }
    Id pw(Id a, Id b) {
        if (t[b].op == Op::Const) {
            double v = t[b].v;
            if (v == std::floor(v) && std::abs(v) <= 318) return ipw(a, static_cast<int>(v));  // teto acompanha a guarda expTrig (n <= 318)
        }
        return mk(Op::Pow, a, b);
    }
    Id integ(Id f, int n, Id lo, Id hi) { return mk(Op::Int, f, lo, hi, n); }
    // piecewise(f, t, g) = f for x < t, g for x >= t (heavy pass,
    // item 1 scope (e)); t must be x-free (parser enforces). Exact
    // collapses only: equal branches, infinite threshold, and a
    // nested piece at the same threshold on either side. Anything
    // else stays a Pw node; evaluation reads only the taken branch,
    // so a singularity in the other branch does not poison the value.
    Id piecewiseNode(Id f, Id th, Id g) {
        // Nodes are not interned: equal branches built twice have
        // different ids, so compare structurally (sameTree, part 27).
        if (sameTree(f, g)) return f;
        if (t[th].op == Op::Const) {
            if (t[th].v == std::numeric_limits<long double>::infinity()) return f;
            if (t[th].v == -std::numeric_limits<long double>::infinity()) return g;
        }
        if (t[f].op == Op::Pw && sameTree(t[f].b, th)) f = t[f].a;
        if (t[g].op == Op::Pw && sameTree(t[g].b, th)) g = t[g].c;
        if (sameTree(f, g)) return f;
        return mk(Op::Pw, f, th, g);
    }

    // ---------- algebra with symbolic parameters (part 2) ----------
    // expandPoly(f): expand f as a polynomial in its atoms -- x, y, z,
    // parameters, and any non-polynomial subexpression (sin(a*x), sqrt(x),
    // x^n, ...) treated as an atom -- collecting like terms. The result is
    // grouped by power of x, so coefficients read as polynomials in the
    // parameters: expand((x+a)*(x+b)) = x^2+(a+b)*x+a*b and
    // simplify(2*a+3*a) = 5*a. Division is only expanded through a constant
    // or monomial denominator (negative exponents); a general quotient
    // expands numerator and denominator separately (no symbolic GCD yet --
    // that is a later part). Guards: at most 1024 terms, |exponent| <= 256;
    // past them f is returned unchanged. Exact identities only, so the
    // value is preserved wherever f is defined (a monomial denominator
    // keeps its pole; 0*x-type terms drop as in mk()).
    using MonoKey = std::map<std::string, int>;               // atom key -> exponent
    using PolyMap = std::map<MonoKey, long double>;          // monomial -> coefficient
    std::string atomKey(Id i) const {
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Var: return "x";
            case Op::VarY: return "y";
            case Op::VarZ: return "z";
            case Op::VarU: return "y" + std::to_string(nd.n + 1);
            case Op::Param:
                return "p:" + (nd.n >= 0 && static_cast<std::size_t>(nd.n) < paramNames.size()
                                   ? paramNames[static_cast<std::size_t>(nd.n)] : std::string("?"));
            default: return "#" + toString(i);
        }
    }
    bool polyOf(Id i, PolyMap& out, std::unordered_map<std::string, Id>& atoms, int depth = 0) {
        if (depth > 64) return false;
        const Node nd = t[i];
        auto addInto = [&](PolyMap& dst, const PolyMap& src, long double s) {
            for (const auto& [m, c] : src) {
                long double& slot = dst[m];
                slot += s * c;
                if (slot == 0.0L) dst.erase(m);
            }
            return dst.size() <= 1024;
        };
        switch (nd.op) {
            case Op::Const:
                out.clear();
                if (nd.v != 0.0L) out[MonoKey{}] = nd.v;
                return true;
            case Op::Add: case Op::Sub: {
                PolyMap p, q;
                if (!polyOf(nd.a, p, atoms, depth + 1) || !polyOf(nd.b, q, atoms, depth + 1)) return false;
                out = p;
                return addInto(out, q, nd.op == Op::Add ? 1.0L : -1.0L);
            }
            case Op::Neg: {
                if (!polyOf(nd.a, out, atoms, depth + 1)) return false;
                for (auto& [m, c] : out) c = -c;
                return true;
            }
            case Op::Mul: {
                PolyMap p, q;
                if (!polyOf(nd.a, p, atoms, depth + 1) || !polyOf(nd.b, q, atoms, depth + 1)) return false;
                if (p.size() * q.size() > 4096) return false;
                out.clear();
                for (const auto& [m1, c1] : p)
                    for (const auto& [m2, c2] : q) {
                        MonoKey m = m1;
                        for (const auto& [k, e] : m2) {
                            int& slot = m[k];
                            slot += e;
                            if (slot == 0) m.erase(k);
                            else if (slot > 256 || slot < -256) return false;
                        }
                        long double& slot = out[m];
                        slot += c1 * c2;
                        if (slot == 0.0L) out.erase(m);
                        if (out.size() > 1024) return false;
                    }
                return true;
            }
            case Op::Div: {
                PolyMap p, q;
                if (!polyOf(nd.a, p, atoms, depth + 1) || !polyOf(nd.b, q, atoms, depth + 1)) return false;
                if (q.size() != 1) return false;  // only constant/monomial denominators
                const auto& [dm, dc] = *q.begin();
                if (dc == 0.0L) return false;
                out.clear();
                for (const auto& [m, c] : p) {
                    MonoKey r = m;
                    for (const auto& [k, e] : dm) {
                        int& slot = r[k];
                        slot -= e;
                        if (slot == 0) r.erase(k);
                        else if (slot > 256 || slot < -256) return false;
                    }
                    out[r] = c / dc;
                }
                return true;
            }
            case Op::PowI: case Op::Pow: {
                int n;
                if (nd.op == Op::PowI) n = nd.n;
                else {
                    if (t[nd.b].op != Op::Const || t[nd.b].v != std::floor(t[nd.b].v) ||
                        t[nd.b].v > 256.0L || t[nd.b].v < -256.0L) break;  // atom below
                    n = static_cast<int>(t[nd.b].v);
                }
                if (n == 0) { out.clear(); out[MonoKey{}] = 1.0L; return true; }
                PolyMap base;
                if (!polyOf(nd.a, base, atoms, depth + 1)) return false;
                if (n < 0 && base.size() != 1) return false;
                if (base.size() > 1 && (n > 64 || n < -64)) return false;
                out.clear();
                out[MonoKey{}] = 1.0L;
                for (int k = 0; k < (n < 0 ? -n : n); ++k) {
                    PolyMap step;
                    // multiply out by base through a synthetic node-free path
                    if (out.size() * base.size() > 4096) return false;
                    for (const auto& [m1, c1] : out)
                        for (const auto& [m2, c2] : base) {
                            MonoKey m = m1;
                            for (const auto& [key, e] : m2) {
                                int& slot = m[key];
                                slot += (n < 0 ? -e : e);
                                if (slot == 0) m.erase(key);
                                else if (slot > 256 || slot < -256) return false;
                            }
                            long double& slot = step[m];
                            slot += (n < 0 ? c1 / c2 : c1 * c2);
                            if (slot == 0.0L) step.erase(m);
                            if (step.size() > 1024) return false;
                        }
                    out = step;
                }
                return true;
            }
            default: break;
        }
        // Atom: variable, parameter, or any non-polynomial subexpression.
        const std::string key = atomKey(i);
        atoms.emplace(key, i);
        out.clear();
        out[MonoKey{{key, 1}}] = 1.0L;
        return true;
    }
    Id monoNode(const MonoKey& m, long double coeff,
                const std::unordered_map<std::string, Id>& atoms, bool& neg) {
        neg = coeff < 0.0L;
        const long double ac = neg ? -coeff : coeff;
        Id r = 0;
        bool have = false;
        if (ac != 1.0L || m.empty()) { r = cst(ac); have = true; }
        for (const auto& [key, e] : m) {
            auto it = atoms.find(key);
            if (it == atoms.end()) continue;
            const Id f = e == 1 ? it->second : ipw(it->second, e);
            r = have ? mul(r, f) : f;
            have = true;
        }
        return have ? r : cst(1.0L);
    }
    Id expandPoly(Id f) {
        PolyMap p;
        std::unordered_map<std::string, Id> atoms;
        atoms.emplace("x", X);
        if (!polyOf(f, p, atoms)) {
            if (t[f].op == Op::Div) return dv(expandPoly(t[f].a), expandPoly(t[f].b));
            return f;
        }
        if (p.empty()) return cst(0.0L);
        // Group by power of x (descending); coefficient = sum over the rest.
        std::map<int, std::vector<std::pair<MonoKey, long double>>, std::greater<int>> groups;
        for (const auto& [m, c] : p) {
            MonoKey rest = m;
            int xe = 0;
            auto it = rest.find("x");
            if (it != rest.end()) { xe = it->second; rest.erase(it); }
            groups[xe].push_back({rest, c});
        }
        Id result = 0;
        bool haveResult = false;
        for (auto& [xe, terms] : groups) {
            std::sort(terms.begin(), terms.end(), [](const auto& u, const auto& v) {
                int du = 0, dvv = 0;
                for (const auto& [k, e] : u.first) du += e > 0 ? e : -e;
                for (const auto& [k, e] : v.first) dvv += e > 0 ? e : -e;
                if (du != dvv) return du > dvv;
                return u.first < v.first;
            });
            Id coeff = 0;
            bool haveCoeff = false, coeffNeg = false;
            for (const auto& [m, c] : terms) {
                bool neg = false;
                const Id term = monoNode(m, c, atoms, neg);
                if (!haveCoeff) { coeff = (neg && terms.size() > 1) ? ng(term) : term; haveCoeff = true; coeffNeg = neg && terms.size() == 1; }
                else coeff = neg ? sub(coeff, term) : add(coeff, term);
            }
            Id term;
            bool termNeg = false;
            if (xe == 0) {
                term = coeff;
                termNeg = coeffNeg;
            } else {
                const Id xf = xe == 1 ? X : ipw(X, xe);
                term = isC(coeff, 1) ? xf : mul(coeff, xf);
                termNeg = coeffNeg;
            }
            if (!haveResult) { result = termNeg ? ng(term) : term; haveResult = true; }
            else result = termNeg ? sub(result, term) : add(result, term);
        }
        return result;
    }

    // ---------- derivada simbólica (x; parciais em y/z: multivariável parte 1) ----------
    // diffWrt(i, var): partial derivative wrt var (0 = x, 1 = y, 2 = z),
    // the other variables and every symbolic parameter held constant.
    // diff(i) is diffWrt(i, 0) and keeps the hasX fast path, so the 1D
    // engine pays nothing; y/z dependence is scanned exactly (hasY is
    // also true for parameters/yp, so it cannot decide). Mixed partials
    // compose: pd(f,2,1) differentiates wrt y first, then x. Domain
    // conditions are the integrand's own (sqrt/ln/asin/... as in 1D,
    // surfaced by conditionsOf when the result prints symbolically);
    // abs/max/min use the sign form, undefined at the kink as in 1D.
    // An Int node depending on y/z is a clear error in this lean part
    // (no Leibniz / differentiate-under-the-sign yet); wrt x it keeps
    // the existing rule. yp and y1..yn are held constant.
    // Substitute repl for the free occurrences of variable var
    // (0/1/2 = x/y/z); occurrences bound by an inner Int node of the
    // same variable are left alone, its limits are substituted.
    // Memo key carries the bound mask, as in hasFreeVar.
    Id substVar(Id root, int var, Id repl) {
        std::unordered_map<std::uint64_t, Id> memo;
        std::function<Id(Id, int)> rec = [&](Id i, int mask) -> Id {
            const Node nd = t[i];
            const Op vop = var == 0 ? Op::Var : var == 1 ? Op::VarY : Op::VarZ;
            if (nd.op == vop && !(mask & (1 << var))) return repl;
            if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY ||
                nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU ||
                nd.op == Op::Param) return i;
            const std::uint64_t key = (static_cast<std::uint64_t>(i) << 3) |
                                      static_cast<std::uint64_t>(mask);
            if (auto it = memo.find(key); it != memo.end()) return it->second;
            Id r;
            if (nd.op == Op::Int) {
                const int bound = nd.n > 0 ? 0 : -nd.n - 1;
                r = mk(Op::Int, rec(nd.a, mask | (1 << bound)), rec(nd.b, mask),
                       rec(nd.c, mask), nd.n);
            } else if (nd.op == Op::Pw) {
                // Substituting x itself moves the selection point:
                // decidable only when repl vs threshold is provable
                // or bound-evaluable; otherwise a clear error, never
                // a silently wrong branch (scope (e) lean limit).
                const Id f2 = rec(nd.a, mask), th2 = rec(nd.b, mask),
                         g2 = rec(nd.c, mask);
                if (var != 0 || (mask & 1) || repl == X) {
                    r = piecewiseNode(f2, th2, g2);
                } else {
                    const int sc = signClass(sub(repl, th2));
                    if (sc == -2) r = f2;
                    else if (sc == 0 || sc == 1 || sc == 2) r = g2;
                    else if (!t[repl].hasX && !hasFreeYZ(repl) &&
                             !hasUnboundParam(repl) && !t[th2].hasX &&
                             !hasFreeYZ(th2) && !hasUnboundParam(th2))
                        r = evalL(repl) < evalL(th2) ? f2 : g2;
                    else
                        throw std::runtime_error(
                            "piecewise: substituicao de x indecidivel (limiar simbolico)");
                }
            } else if (nd.op == Op::PowI) {
                r = mk(Op::PowI, rec(nd.a, mask), 0, 0, nd.n);
            } else if (nd.op == Op::Hyp2F1) {
                r = hypNode(hypParams[static_cast<std::size_t>(nd.n)],
                            rec(nd.a, mask), rec(nd.b, mask),
                            nd.v == 2.0L ? 2 : 1);
            } else if (nd.op == Op::CDilog || nd.op == Op::CGammaInc) {
                r = cdilogNode(rec(nd.a, mask), rec(nd.b, mask),
                               nd.v == 2.0L ? 2 : 1);
            } else if (nd.op == Op::CGammaInc) {
                r = cgammaincNode(rec(nd.a, mask), rec(nd.b, mask),
                                  nd.v == 2.0L ? 2 : 1);
            } else if (nd.op == Op::AppellF1) {
                r = appellNode(appellParams[static_cast<std::size_t>(nd.n)],
                               rec(nd.a, mask), rec(nd.b, mask));
            } else if (nd.op == Op::SHyp2F1) {
                const auto p = symHypParams[static_cast<std::size_t>(nd.n)];
                r = shypNode(rec(p[0], mask), rec(p[1], mask),
                             rec(p[2], mask), rec(nd.a, mask));
            } else if (nd.op == Op::SCHyp2F1) {
                const auto p = symCHypParams[static_cast<std::size_t>(nd.n)];
                std::array<Id, 6> q;
                for (int j = 0; j < 6; ++j)
                    q[static_cast<std::size_t>(j)] =
                        rec(p[static_cast<std::size_t>(j)], mask);
                r = schypNode(q, rec(nd.a, mask), rec(nd.b, mask),
                              nd.v == 2.0L ? 2 : 1);
            } else if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                       nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
                       nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min) {
                r = mk(nd.op, rec(nd.a, mask), rec(nd.b, mask));
            } else {
                r = mk(nd.op, rec(nd.a, mask));
            }
            memo[key] = r;
            return r;
        };
        return rec(root, 0);
    }
    // Simultaneous substitution (multivariable part 4): replace the
    // free occurrences of each variable in `active` (bit v = x/y/z)
    // by repl[v] at once, so a replacement mentioning another
    // replaced variable is not itself rewritten (change of variables
    // f(g1(x,y), g2(x,y))). An Int node binds its variable in the
    // integrand, as in substVar; its limits are substituted.
    Id substVars(Id root, const Id repl[3], int active) {
        std::unordered_map<std::uint64_t, Id> memo;
        std::function<Id(Id, int)> rec = [&](Id i, int mask) -> Id {
            const Node nd = t[i];
            const int v = nd.op == Op::Var ? 0 : nd.op == Op::VarY ? 1
                          : nd.op == Op::VarZ ? 2 : -1;
            if (v >= 0) return (active & (1 << v)) && !(mask & (1 << v)) ? repl[v] : i;
            if (nd.op == Op::Const || nd.op == Op::VarYp || nd.op == Op::VarU ||
                nd.op == Op::Param) return i;
            const std::uint64_t key = (static_cast<std::uint64_t>(i) << 3) |
                                      static_cast<std::uint64_t>(mask);
            if (auto it = memo.find(key); it != memo.end()) return it->second;
            Id r;
            if (nd.op == Op::Int) {
                const int bound = nd.n > 0 ? 0 : -nd.n - 1;
                r = mk(Op::Int, rec(nd.a, mask | (1 << bound)), rec(nd.b, mask),
                       rec(nd.c, mask), nd.n);
            } else if (nd.op == Op::Pw) {
                const Id f2 = rec(nd.a, mask), th2 = rec(nd.b, mask),
                         g2 = rec(nd.c, mask);
                if (!(active & 1) || (mask & 1) || repl[0] == X) {
                    r = piecewiseNode(f2, th2, g2);
                } else {
                    const int sc = signClass(sub(repl[0], th2));
                    if (sc == -2) r = f2;
                    else if (sc == 0 || sc == 1 || sc == 2) r = g2;
                    else if (!t[repl[0]].hasX && !hasFreeYZ(repl[0]) &&
                             !hasUnboundParam(repl[0]) && !t[th2].hasX &&
                             !hasFreeYZ(th2) && !hasUnboundParam(th2))
                        r = evalL(repl[0]) < evalL(th2) ? f2 : g2;
                    else
                        throw std::runtime_error(
                            "piecewise: substituicao de x indecidivel (limiar simbolico)");
                }
            } else if (nd.op == Op::PowI) {
                r = mk(Op::PowI, rec(nd.a, mask), 0, 0, nd.n);
            } else if (nd.op == Op::Hyp2F1) {
                r = hypNode(hypParams[static_cast<std::size_t>(nd.n)],
                            rec(nd.a, mask), rec(nd.b, mask),
                            nd.v == 2.0L ? 2 : 1);
            } else if (nd.op == Op::CDilog || nd.op == Op::CGammaInc) {
                r = cdilogNode(rec(nd.a, mask), rec(nd.b, mask),
                               nd.v == 2.0L ? 2 : 1);
            } else if (nd.op == Op::CGammaInc) {
                r = cgammaincNode(rec(nd.a, mask), rec(nd.b, mask),
                                  nd.v == 2.0L ? 2 : 1);
            } else if (nd.op == Op::AppellF1) {
                r = appellNode(appellParams[static_cast<std::size_t>(nd.n)],
                               rec(nd.a, mask), rec(nd.b, mask));
            } else if (nd.op == Op::SHyp2F1) {
                const auto p = symHypParams[static_cast<std::size_t>(nd.n)];
                r = shypNode(rec(p[0], mask), rec(p[1], mask),
                             rec(p[2], mask), rec(nd.a, mask));
            } else if (nd.op == Op::SCHyp2F1) {
                const auto p = symCHypParams[static_cast<std::size_t>(nd.n)];
                std::array<Id, 6> q;
                for (int j = 0; j < 6; ++j)
                    q[static_cast<std::size_t>(j)] =
                        rec(p[static_cast<std::size_t>(j)], mask);
                r = schypNode(q, rec(nd.a, mask), rec(nd.b, mask),
                              nd.v == 2.0L ? 2 : 1);
            } else if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                       nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
                       nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min) {
                r = mk(nd.op, rec(nd.a, mask), rec(nd.b, mask));
            } else {
                r = mk(nd.op, rec(nd.a, mask));
            }
            memo[key] = r;
            return r;
        };
        return rec(root, 0);
    }
    bool dependsVar(Id i, int var) const {
        if (var == 0) return t[i].hasX;
        return hasFreeVar(i, var == 1 ? Op::VarY : Op::VarZ);
    }
    Id diff(Id i) { return diffWrt(i, 0); }
    Id diffWrt(Id i, int var) {
        const Node nd = t[i];
        if (!dependsVar(i, var)) return cst(0);
        switch (nd.op) {
            case Op::Var: case Op::VarY: case Op::VarZ: return cst(1);
            case Op::Add: return add(diffWrt(nd.a, var), diffWrt(nd.b, var));
            case Op::Sub: return sub(diffWrt(nd.a, var), diffWrt(nd.b, var));
            case Op::Mul: return add(mul(diffWrt(nd.a, var), nd.b), mul(nd.a, diffWrt(nd.b, var)));
            case Op::Div:
                return sub(dv(diffWrt(nd.a, var), nd.b), dv(mul(nd.a, diffWrt(nd.b, var)), mul(nd.b, nd.b)));
            case Op::Neg: return ng(diffWrt(nd.a, var));
            case Op::PowI: return mul(mul(cst(nd.n), ipw(nd.a, nd.n - 1)), diffWrt(nd.a, var));
            case Op::Pow:
                if (!dependsVar(nd.b, var))
                    return mul(mul(nd.b, pw(nd.a, sub(nd.b, cst(1)))), diffWrt(nd.a, var));
                if (!dependsVar(nd.a, var))  // a^y form: a^y * ln(a) * y'
                    return mul(i, mul(diffWrt(nd.b, var), mk(Op::Ln, nd.a)));
                return mul(i, add(mul(diffWrt(nd.b, var), mk(Op::Ln, nd.a)),
                                  dv(mul(nd.b, diffWrt(nd.a, var)), nd.a)));
            case Op::Sin: return mul(mk(Op::Cos, nd.a), diffWrt(nd.a, var));
            case Op::Cos: return ng(mul(mk(Op::Sin, nd.a), diffWrt(nd.a, var)));
            case Op::Tan: return dv(diffWrt(nd.a, var), ipw(mk(Op::Cos, nd.a), 2));
            case Op::Exp: return mul(i, diffWrt(nd.a, var));
            case Op::Ln: return dv(diffWrt(nd.a, var), nd.a);
            case Op::Sqrt: return dv(diffWrt(nd.a, var), mul(cst(2), i));
            case Op::Abs: return mul(dv(nd.a, i), diffWrt(nd.a, var));
            case Op::Floor: return cst(0);  // a.e.; undefined at integer points of the argument
            case Op::Pw:  // a.e.: branchwise; the jump at x = t is a delta, not representable
                return piecewiseNode(diffWrt(nd.a, var), nd.b, diffWrt(nd.c, var));
            case Op::Atan: return dv(diffWrt(nd.a, var), add(cst(1), ipw(nd.a, 2)));
            case Op::Sinh: return mul(mk(Op::Cosh, nd.a), diffWrt(nd.a, var));
            case Op::Cosh: return mul(mk(Op::Sinh, nd.a), diffWrt(nd.a, var));
            case Op::Tanh: return dv(diffWrt(nd.a, var), ipw(mk(Op::Cosh, nd.a), 2));
            case Op::Asin: return dv(diffWrt(nd.a, var), mk(Op::Sqrt, sub(cst(1), ipw(nd.a, 2))));
            case Op::Acos: return ng(dv(diffWrt(nd.a, var), mk(Op::Sqrt, sub(cst(1), ipw(nd.a, 2)))));
            case Op::Erf:
                return mul(mul(cst(2.0 / std::sqrt(std::numbers::pi)), mk(Op::Exp, ng(ipw(nd.a, 2)))),
                           diffWrt(nd.a, var));
            case Op::Erfi:  // d/dx erfi(u) = (2/sqrt(pi)) e^{u^2} u'
                return mul(mul(cst(2.0 / std::sqrt(std::numbers::pi)), mk(Op::Exp, ipw(nd.a, 2))),
                           diffWrt(nd.a, var));
            case Op::Ei:  // d/dx Ei(u) = (e^u/u) u'
                return mul(dv(mk(Op::Exp, nd.a), nd.a), diffWrt(nd.a, var));
            case Op::Li:  // d/dx li(u) = (1/ln u) u'
                return mul(dv(cst(1), mk(Op::Ln, nd.a)), diffWrt(nd.a, var));
            case Op::Si:  // d/dx Si(u) = (sin u/u) u' (u = 0: removivel, vale 1)
                return mul(dv(mk(Op::Sin, nd.a), nd.a), diffWrt(nd.a, var));
            case Op::Ci:  // d/dx Ci(u) = (cos u/u) u'
                return mul(dv(mk(Op::Cos, nd.a), nd.a), diffWrt(nd.a, var));
            case Op::Dilog:  // d/dx Li2(u) = (-ln|1-u|/u) u' (u = 0: removivel, vale 1)
                return mul(dv(ng(mk(Op::Ln, mk(Op::Abs, sub(cst(1), nd.a)))), nd.a), diffWrt(nd.a, var));
            case Op::Clausen:  // d/dx Cl2(u) = -ln|2 sin(u/2)| u'
                return mul(ng(mk(Op::Ln, mk(Op::Abs, mul(cst(2), mk(Op::Sin, dv(nd.a, cst(2))))))), diffWrt(nd.a, var));
            case Op::FresnelC:  // d/dx C(u) = cos(pi u^2/2) u'
                return mul(mk(Op::Cos, mul(cst(std::numbers::pi / 2), ipw(nd.a, 2))), diffWrt(nd.a, var));
            case Op::FresnelS:  // d/dx S(u) = sin(pi u^2/2) u'
                return mul(mk(Op::Sin, mul(cst(std::numbers::pi / 2), ipw(nd.a, 2))), diffWrt(nd.a, var));
            case Op::Cbrt: return dv(diffWrt(nd.a, var), mul(cst(3), ipw(i, 2)));
            case Op::Asinh: return dv(diffWrt(nd.a, var), mk(Op::Sqrt, add(cst(1), ipw(nd.a, 2))));
            case Op::Acosh: return dv(diffWrt(nd.a, var), mk(Op::Sqrt, sub(ipw(nd.a, 2), cst(1))));
            case Op::Atanh: return dv(diffWrt(nd.a, var), sub(cst(1), ipw(nd.a, 2)));
            case Op::Log1p: return dv(diffWrt(nd.a, var), add(cst(1), nd.a));
            case Op::Expm1: return mul(mk(Op::Exp, nd.a), diffWrt(nd.a, var));
            case Op::Hyp2F1: {
                // d/dx 2F1(a,b;c;z) = (ab/c) 2F1(a+1,b+1;c+1;z) z',
                // z' complex: Re/Im of the product with (zr' + i zi').
                const auto p = hypParams[static_cast<std::size_t>(nd.n)];
                using CL = std::complex<long double>;
                const CL w = CL(p[0], p[1]) * CL(p[2], p[3]) / CL(p[4], p[5]);
                const std::array<long double, 6> q{p[0] + 1, p[1], p[2] + 1,
                                                   p[3], p[4] + 1, p[5]};
                const Id gr = hypNode(q, nd.a, nd.b, 1);
                const Id gi = hypNode(q, nd.a, nd.b, 2);
                const Id dr = diffWrt(nd.a, var), di = diffWrt(nd.b, var);
                // (w*(gr+i gi)) * (dr+i di), take Re or Im
                const Id ur = sub(mul(cst(w.real()), gr), mul(cst(w.imag()), gi));
                const Id ui = add(mul(cst(w.real()), gi), mul(cst(w.imag()), gr));
                return nd.v == 2.0L ? add(mul(ur, di), mul(ui, dr))
                                    : sub(mul(ur, dr), mul(ui, di));
            }
            case Op::CDilog: {
                // d/dx Li2(z) = (-Log(1-z)/z) z', z = zr + i*zi:
                // Log(1-z) = Lr + i*Li with Lr = ln|1-z|,
                // Li = atan2(-zi, 1-zr); w = -(Lr+i Li)/(zr+i zi),
                // take Re/Im of w*(zr' + i zi'). z = 0 is removable
                // (w -> 1) but the node form divides by |z|^2 there.
                const Id zr = nd.a, zi = nd.b;
                const Id omr = sub(cst(1), zr);
                const Id Lr = mul(cst(0.5), mk(Op::Ln, add(ipw(omr, 2), ipw(zi, 2))));
                const Id Li = mk(Op::Atan2, ng(zi), omr);
                const Id den = add(ipw(zr, 2), ipw(zi, 2));
                const Id wr = dv(ng(add(mul(Lr, zr), mul(Li, zi))), den);
                const Id wi = dv(sub(mul(Lr, zi), mul(Li, zr)), den);
                const Id dr = diffWrt(zr, var), di = diffWrt(zi, var);
                return nd.v == 2.0L ? add(mul(wr, di), mul(wi, dr))
                                    : sub(mul(wr, dr), mul(wi, di));
            }
            case Op::CGammaInc: {
                // d/dx gamma(a,z) = z^(a-1) e^-z z' (a x-free by
                // construction), principal z^(a-1) written through
                // exp((a-1) ln|z| - z) and the phase
                // (a-1)*atan2(0,z) (0 for z > 0, pi*(a-1) for
                // z < 0); z = 0 is singular in this form.
                const Id a = nd.a, z = nd.b;
                const Id mag = mul(mk(Op::Exp, sub(mul(sub(a, cst(1)),
                                                       mk(Op::Ln, mk(Op::Abs, z))),
                                                   z)),
                                   diffWrt(z, var));
                const Id phase = mul(sub(a, cst(1)),
                                     mk(Op::Atan2, cst(0), z));
                return mul(mag, mk(nd.v == 2.0L ? Op::Sin : Op::Cos,
                                   phase));
            }
            case Op::AppellF1: {
                // d/dx F1(a;b1,b2;c;u,v) =
                //   (a*b1/c) F1(a+1;b1+1,b2;c+1;u,v) u'
                // + (a*b2/c) F1(a+1;b1,b2+1;c+1;u,v) v'
                // (c = a+1 slice is preserved by the shifts).
                const auto p = appellParams[static_cast<std::size_t>(nd.n)];
                const std::array<long double, 4> qu{p[0] + 1, p[1] + 1, p[2], p[3] + 1};
                const std::array<long double, 4> qv{p[0] + 1, p[1], p[2] + 1, p[3] + 1};
                return add(mul(cst(p[0] * p[1] / p[3]),
                               mul(appellNode(qu, nd.a, nd.b), diffWrt(nd.a, var))),
                           mul(cst(p[0] * p[2] / p[3]),
                               mul(appellNode(qv, nd.a, nd.b), diffWrt(nd.b, var))));
            }
            case Op::SHyp2F1: {
                // d/dx 2F1(a,b;c;z) = (a*b/c) 2F1(a+1,b+1;c+1;z) z'
                // (parameters are x-free by construction).
                const auto p = symHypParams[static_cast<std::size_t>(nd.n)];
                return mul(dv(mul(p[0], p[1]), p[2]),
                           mul(shypNode(add(p[0], cst(1)), add(p[1], cst(1)),
                                        add(p[2], cst(1)), nd.a),
                               diffWrt(nd.a, var)));
            }
            case Op::SCHyp2F1: {
                // d/dx 2F1(a,b;c;z) = (a*b/c) 2F1(a+1,b+1;c+1;z) z'
                // with complex a/b/c (x-free trees) and z' complex:
                // w = a*b/c as a pair of trees, take Re/Im of
                // w*(gr+i*gi)*(zr' + i*zi').
                const auto p = symCHypParams[static_cast<std::size_t>(nd.n)];
                const std::array<Id, 6> q{add(p[0], cst(1)), p[1],
                                          add(p[2], cst(1)), p[3],
                                          add(p[4], cst(1)), p[5]};
                const Id gr = schypNode(q, nd.a, nd.b, 1);
                const Id gi = schypNode(q, nd.a, nd.b, 2);
                // a*b = (p0*p2-p1*p3) + i(p0*p3+p1*p2); divide by c.
                const Id nr = sub(mul(p[0], p[2]), mul(p[1], p[3]));
                const Id ni = add(mul(p[0], p[3]), mul(p[1], p[2]));
                const Id den = add(ipw(p[4], 2), ipw(p[5], 2));
                const Id wr = dv(add(mul(nr, p[4]), mul(ni, p[5])), den);
                const Id wi = dv(sub(mul(ni, p[4]), mul(nr, p[5])), den);
                const Id ur = sub(mul(wr, gr), mul(wi, gi));
                const Id ui = add(mul(wr, gi), mul(wi, gr));
                const Id dr = diffWrt(nd.a, var), di = diffWrt(nd.b, var);
                return nd.v == 2.0L ? add(mul(ur, di), mul(ui, dr))
                                    : sub(mul(ur, dr), mul(ui, di));
            }
            case Op::Hypot: return dv(add(mul(nd.a, diffWrt(nd.a, var)), mul(nd.b, diffWrt(nd.b, var))), i);
            case Op::Atan2:  // atan2(y=a, x=b)
                return dv(sub(mul(nd.b, diffWrt(nd.a, var)), mul(nd.a, diffWrt(nd.b, var))), add(ipw(nd.a, 2), ipw(nd.b, 2)));
            case Op::Max: case Op::Min: {  // max = (a+b+|a-b|)/2 ; min = (a+b-|a-b|)/2
                const Id d = sub(nd.a, nd.b);
                const Id sg = dv(d, mk(Op::Abs, d));
                const Id da = diffWrt(nd.a, var), db = diffWrt(nd.b, var);
                const Id s = add(da, db), dd = sub(da, db);
                return mul(cst(0.5), nd.op == Op::Max ? add(s, mul(sg, dd)) : sub(s, mul(sg, dd)));
            }
            case Op::Int: {
                if (nd.n < 0) {  // pint node: Leibniz rule (part 3)
                    const int bound = -nd.n - 1;
                    // var == bound cannot reach here: the result is free
                    // of the bound variable, so dependsVar was false.
                    Id r = cst(0);
                    const Id dhi = diffWrt(nd.c, var), dlo = diffWrt(nd.b, var);
                    if (!isC(dhi, 0)) r = add(r, mul(substVar(nd.a, bound, nd.c), dhi));
                    if (!isC(dlo, 0)) r = sub(r, mul(substVar(nd.a, bound, nd.b), dlo));
                    if (dependsVar(nd.a, var))
                        r = add(r, mk(Op::Int, diffWrt(nd.a, var), nd.b, nd.c, nd.n));
                    return r;
                }
                // d/dx ∫_a^x (x-t)^(n-1)/(n-1)! f dt = I^(n-1) f  (a constante)
                if (var != 0)
                    throw std::runtime_error("derivada parcial de integral em y/z nao suportada ainda (multivariavel parte 1)");
                if (t[nd.c].op == Op::Var && !t[nd.b].hasX)
                    return nd.n > 1 ? mk(Op::Int, nd.a, nd.b, nd.c, nd.n - 1) : nd.a;
                throw std::runtime_error("derivada de integral com limites gerais nao suportada");
            }
            default: return cst(0);
        }
    }

    // Real symbolic-parameter 2F1 value (round 499): parameters and
    // z evaluated in long double (unbound parameter -> NaN), kernel
    // hyp2f1_cld for the analytic continuation. A complex value
    // (z > 1 across the cut) is NaN here -- the real node never
    // silently drops an imaginary part. Poles (c a non-positive
    // integer, z = 1) are NaN unless the series terminates.
    long double evalSHyp(const Node& nd, bool useL) {
        const auto& p = symHypParams[static_cast<std::size_t>(nd.n)];
        auto ev = [&](Id i) {
            return useL ? evalL(i) : static_cast<long double>(eval(i));
        };
        const long double a = ev(p[0]), b = ev(p[1]),
                          c = ev(p[2]), z = ev(nd.a);
        const long double nan = std::numeric_limits<long double>::quiet_NaN();
        if (!std::isfinite(a) || !std::isfinite(b) ||
            !std::isfinite(c) || !std::isfinite(z)) return nan;
        if (fabsl(a) > 100.0L || fabsl(b) > 100.0L || fabsl(c) > 100.0L)
            return nan;
        auto nonposInt = [](long double w) {
            return w <= 0.0L && w == floorl(w);
        };
        const bool term = nonposInt(a) || nonposInt(b);
        const long double deg = term
            ? (nonposInt(a) && nonposInt(b) ? std::min(-a, -b)
                                            : (nonposInt(a) ? -a : -b))
            : 0.0L;
        if (nonposInt(c) && !(term && deg < 1.0L - c)) return nan;
        if (z == 1.0L && !term) return nan;
        using CL = std::complex<long double>;
        const CL r = hyp2f1_cld(CL(a, 0.0L), CL(b, 0.0L), CL(c, 0.0L),
                                CL(z, 0.0L));
        if (fabsl(r.imag()) > 1e-12L * std::max(1.0L, std::abs(r)))
            return nan;
        return r.real();
    }
    // Symbolic-parameter complex 2F1 value (round 508): parameter
    // trees and z evaluated in long double (unbound parameter ->
    // NaN), kernel hyp2f1_cld for the analytic continuation. Poles
    // (c a non-positive integer, z = 1) are NaN unless the series
    // terminates, as in evalSHyp.
    long double evalSCHyp(const Node& nd, bool useL) {
        const auto& p = symCHypParams[static_cast<std::size_t>(nd.n)];
        auto ev = [&](Id i) {
            return useL ? evalL(i) : static_cast<long double>(eval(i));
        };
        long double v[8];
        for (int j = 0; j < 6; ++j)
            v[j] = ev(p[static_cast<std::size_t>(j)]);
        v[6] = ev(nd.a);
        v[7] = ev(nd.b);
        const long double nan = std::numeric_limits<long double>::quiet_NaN();
        for (long double w : v)
            if (!std::isfinite(w)) return nan;
        using CL = std::complex<long double>;
        const CL pa(v[0], v[1]), pb(v[2], v[3]), pc(v[4], v[5]),
            pz(v[6], v[7]);
        if (std::abs(pa) > 100.0L || std::abs(pb) > 100.0L ||
            std::abs(pc) > 100.0L)
            return nan;
        auto nonposInt = [](CL w) {
            return w.imag() == 0.0L && w.real() <= 0.0L &&
                   w.real() == floorl(w.real());
        };
        const bool term = nonposInt(pa) || nonposInt(pb);
        const long double deg = term
            ? (nonposInt(pa) && nonposInt(pb) ? std::min(-pa.real(), -pb.real())
                                              : (nonposInt(pa) ? -pa.real() : -pb.real()))
            : 0.0L;
        if (nonposInt(pc) && !(term && deg < 1.0L - pc.real())) return nan;
        if (pz == CL(1.0L, 0.0L) && !term) return nan;
        const CL r = hyp2f1_cld(pa, pb, pc, pz);
        return nd.v == 2.0L ? r.imag() : r.real();
    }
    // ---------- avaliação recursiva (referência e constant folding) ----------
    double eval(Id i) {
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Const: return nd.v;
            case Op::Var: return xv;
            case Op::VarY: return yv;
            case Op::VarYp: return ypv;
            case Op::VarZ: return zv;
            case Op::VarU: return static_cast<double>(uv[static_cast<std::size_t>(nd.n)]);
            case Op::Param: return static_cast<double>(paramVals[static_cast<std::size_t>(nd.n)]);
            case Op::Add: return eval(nd.a) + eval(nd.b);
            case Op::Sub: return eval(nd.a) - eval(nd.b);
            case Op::Mul: return eval(nd.a) * eval(nd.b);
            case Op::Div: return eval(nd.a) / eval(nd.b);
            case Op::Neg: return -eval(nd.a);
            case Op::PowI: return powi(eval(nd.a), nd.n);
            case Op::Pow: return real_pow(eval(nd.a), eval(nd.b));
            case Op::Sin: return std::sin(eval(nd.a));
            case Op::Cos: return std::cos(eval(nd.a));
            case Op::Tan: return std::tan(eval(nd.a));
            case Op::Exp: return std::exp(eval(nd.a));
            case Op::Ln: return std::log(eval(nd.a));
            case Op::Sqrt: return std::sqrt(eval(nd.a));
            case Op::Abs: return std::abs(eval(nd.a));
            case Op::Floor: return std::floor(eval(nd.a));
            case Op::Pw: return xv < eval(nd.b) ? eval(nd.a) : eval(nd.c);
            case Op::Atan: return std::atan(eval(nd.a));
            case Op::Sinh: return std::sinh(eval(nd.a));
            case Op::Cosh: return std::cosh(eval(nd.a));
            case Op::Tanh: return std::tanh(eval(nd.a));
            case Op::Asin: return std::asin(eval(nd.a));
            case Op::Acos: return std::acos(eval(nd.a));
            case Op::Erf: return std::erf(eval(nd.a));
            case Op::Erfi: return static_cast<double>(erfi_ld(eval(nd.a)));
            case Op::Ei: return static_cast<double>(ei_ld(eval(nd.a)));
            case Op::Li: return static_cast<double>(li_ld(eval(nd.a)));
            case Op::Si: return static_cast<double>(si_ld(eval(nd.a)));
            case Op::Ci: return static_cast<double>(ci_ld(eval(nd.a)));
            case Op::Dilog: return static_cast<double>(dilog_ld(eval(nd.a)));
            case Op::Clausen: return static_cast<double>(clausen_ld(eval(nd.a)));
            case Op::FresnelC: return static_cast<double>(fresnelC_ld(eval(nd.a)));
            case Op::FresnelS: return static_cast<double>(fresnelS_ld(eval(nd.a)));
            case Op::Cbrt: return std::cbrt(eval(nd.a));
            case Op::Asinh: return std::asinh(eval(nd.a));
            case Op::Acosh: return std::acosh(eval(nd.a));
            case Op::Atanh: return std::atanh(eval(nd.a));
            case Op::Log1p: return std::log1p(eval(nd.a));
            case Op::Expm1: return std::expm1(eval(nd.a));
            case Op::Hyp2F1: {
                const auto& p = hypParams[static_cast<std::size_t>(nd.n)];
                using CL = std::complex<long double>;
                const CL r = hyp2f1_cld(CL(p[0], p[1]), CL(p[2], p[3]),
                                        CL(p[4], p[5]),
                                        CL(eval(nd.a), eval(nd.b)));
                return static_cast<double>(nd.v == 2.0L ? r.imag() : r.real());
            }
            case Op::CDilog: {
                const std::complex<long double> r =
                    cdilog_cld(std::complex<long double>(eval(nd.a), eval(nd.b)));
                return static_cast<double>(nd.v == 2.0L ? r.imag() : r.real());
            }
            case Op::CGammaInc: {
                const std::complex<long double> r =
                    cgammainc_cld(eval(nd.a), eval(nd.b));
                return static_cast<double>(nd.v == 2.0L ? r.imag() : r.real());
            }
            case Op::AppellF1: {
                const auto& p = appellParams[static_cast<std::size_t>(nd.n)];
                return static_cast<double>(appellf1_ld(p[0], p[1], p[2],
                                                       eval(nd.a), eval(nd.b)));
            }
            case Op::SHyp2F1: return static_cast<double>(evalSHyp(nd, false));
            case Op::SCHyp2F1: return static_cast<double>(evalSCHyp(nd, false));
            case Op::Hypot: return std::hypot(eval(nd.a), eval(nd.b));
            case Op::Atan2: return std::atan2(eval(nd.a), eval(nd.b));
            case Op::Max: return std::fmax(eval(nd.a), eval(nd.b));
            case Op::Min: return std::fmin(eval(nd.a), eval(nd.b));
            case Op::Int: return evalInt(nd);
        }
        return 0.0;
    }

    // ---------- avaliação em long double (para o motor de limites) ----------
    // Mesmo percurso de eval, mas em long double (eps ~1e-19): o limite
    // numerico avalia f(a+h) com h -> 0, e em double o cancelamento
    // (ex.: 1-cos(h) ~ h^2/2, ln(1+h) ~ h) destroi a precisao antes da
    // extrapolacao convergir. Op::Int cai no evalInt em double (raro
    // dentro de limite; a quadratura ja e a fonte de erro ali).
    long double evalL(Id i) {
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Const: return static_cast<long double>(nd.v);
            case Op::Var: return xvl;
            case Op::VarY: return yv;
            case Op::VarYp: return ypv;
            case Op::VarZ: return zv;
            case Op::VarU: return uv[static_cast<std::size_t>(nd.n)];
            case Op::Param: return paramVals[static_cast<std::size_t>(nd.n)];
            case Op::Add: return evalL(nd.a) + evalL(nd.b);
            case Op::Sub: {
                // Formas estaveis anti-cancelamento (item 9, parte 7):
                // exp(X)-1 -> expm1, C^X-1 -> expm1(X*ln C),
                // 1-cos(X) -> 2*sin(X/2)^2, 1-cosh(X) -> -2*sinh(X/2)^2,
                // sqrt(X)-1 -> (X-1)/(sqrt(X)+1). Matematicamente
                // identicas; so mudam o erro de arredondamento.
                const Node l = t[nd.a];
                const Node r = t[nd.b];
                if (r.op == Op::Const && r.v == 1.0L) {
                    if (l.op == Op::Exp) return std::expm1(evalL(l.a));
                    if (l.op == Op::Pow && t[l.a].op == Op::Const && t[l.a].v > 0.0L)
                        return std::expm1(evalL(l.b) * std::log(t[l.a].v));
                    if (l.op == Op::Cos) {
                        const long double s = std::sin(evalL(l.a) / 2.0L);
                        return -2.0L * s * s;
                    }
                    if (l.op == Op::PowI && l.n == 2 && t[l.a].op == Op::Cos) {
                        const long double s = std::sin(evalL(t[l.a].a));
                        return -s * s;
                    }
                    if (l.op == Op::Cosh) {
                        const long double s = std::sinh(evalL(l.a) / 2.0L);
                        return 2.0L * s * s;
                    }
                    if (l.op == Op::Sqrt) {
                        // sqrt(1+X)-1 = X/(sqrt(1+X)+1): avalia X direto,
                        // sem passar por fl(1+X)-1 (que perde X quando
                        // X << 1); senao, (u-1)/(sqrt(u)+1).
                        const Node sq = t[l.a];
                        if (sq.op == Op::Add) {
                            const Node sl = t[sq.a];
                            const Node sr = t[sq.b];
                            if (sl.op == Op::Const && sl.v == 1.0L)
                                return evalL(sq.b) / (std::sqrt(evalL(l.a)) + 1.0L);
                            if (sr.op == Op::Const && sr.v == 1.0L)
                                return evalL(sq.a) / (std::sqrt(evalL(l.a)) + 1.0L);
                        }
                        const long double u = evalL(l.a);
                        return (u - 1.0L) / (std::sqrt(u) + 1.0L);
                    }
                }
                if (l.op == Op::Const && l.v == 1.0L) {
                    if (r.op == Op::Exp) return -std::expm1(evalL(r.a));
                    if (r.op == Op::Pow && t[r.a].op == Op::Const && t[r.a].v > 0.0L)
                        return -std::expm1(evalL(r.b) * std::log(t[r.a].v));
                    if (r.op == Op::Cos) {
                        const long double s = std::sin(evalL(r.a) / 2.0L);
                        return 2.0L * s * s;
                    }
                    if (r.op == Op::PowI && r.n == 2 && t[r.a].op == Op::Cos) {
                        const long double s = std::sin(evalL(t[r.a].a));
                        return s * s;
                    }
                    if (r.op == Op::Cosh) {
                        const long double s = std::sinh(evalL(r.a) / 2.0L);
                        return -2.0L * s * s;
                    }
                    if (r.op == Op::Sqrt) {
                        const Node sq = t[r.a];
                        if (sq.op == Op::Add) {
                            const Node sl = t[sq.a];
                            const Node sr = t[sq.b];
                            if (sl.op == Op::Const && sl.v == 1.0L)
                                return -evalL(sq.b) / (std::sqrt(evalL(r.a)) + 1.0L);
                            if (sr.op == Op::Const && sr.v == 1.0L)
                                return -evalL(sq.a) / (std::sqrt(evalL(r.a)) + 1.0L);
                        }
                        const long double u = evalL(r.a);
                        return (1.0L - u) / (std::sqrt(u) + 1.0L);
                    }
                }
                return evalL(nd.a) - evalL(nd.b);
            }
            case Op::Mul: return evalL(nd.a) * evalL(nd.b);
            case Op::Div: return evalL(nd.a) / evalL(nd.b);
            case Op::Neg: return -evalL(nd.a);
            case Op::PowI: return powil(evalL(nd.a), nd.n);
            case Op::Pow: return real_powl(evalL(nd.a), evalL(nd.b));
            case Op::Sin: return std::sin(evalL(nd.a));
            case Op::Cos: return std::cos(evalL(nd.a));
            case Op::Tan: return std::tan(evalL(nd.a));
            case Op::Exp: return std::exp(evalL(nd.a));
            case Op::Ln: {
                // ln(1+X) -> log1pl(X): evita o cancelamento em 1+X
                // quando X -> 0 (item 9, parte 7).
                const Node ch = t[nd.a];
                if (ch.op == Op::Add) {
                    const Node cl = t[ch.a];
                    const Node cr = t[ch.b];
                    if (cl.op == Op::Const && cl.v == 1.0L) return std::log1p(evalL(ch.b));
                    if (cr.op == Op::Const && cr.v == 1.0L) return std::log1p(evalL(ch.a));
                }
                return std::log(evalL(nd.a));
            }
            case Op::Sqrt: return std::sqrt(evalL(nd.a));
            case Op::Abs: return std::fabs(evalL(nd.a));
            case Op::Floor: return std::floor(evalL(nd.a));
            case Op::Pw: return xvl < evalL(nd.b) ? evalL(nd.a) : evalL(nd.c);
            case Op::Atan: return std::atan(evalL(nd.a));
            case Op::Sinh: return std::sinh(evalL(nd.a));
            case Op::Cosh: return std::cosh(evalL(nd.a));
            case Op::Tanh: return std::tanh(evalL(nd.a));
            case Op::Asin: return std::asin(evalL(nd.a));
            case Op::Acos: return std::acos(evalL(nd.a));
            case Op::Erf: return std::erf(evalL(nd.a));
            case Op::Erfi: return erfi_ld(evalL(nd.a));
            case Op::Ei: return ei_ld(evalL(nd.a));
            case Op::Li: return li_ld(evalL(nd.a));
            case Op::Si: return si_ld(evalL(nd.a));
            case Op::Ci: return ci_ld(evalL(nd.a));
            case Op::Dilog: return dilog_ld(evalL(nd.a));
            case Op::Clausen: return clausen_ld(evalL(nd.a));
            case Op::FresnelC: return fresnelC_ld(evalL(nd.a));
            case Op::FresnelS: return fresnelS_ld(evalL(nd.a));
            case Op::Cbrt: return std::cbrt(evalL(nd.a));
            case Op::Asinh: return std::asinh(evalL(nd.a));
            case Op::Acosh: return std::acosh(evalL(nd.a));
            case Op::Atanh: return std::atanh(evalL(nd.a));
            case Op::Log1p: return std::log1p(evalL(nd.a));
            case Op::Expm1: return std::expm1(evalL(nd.a));
            case Op::Hyp2F1: {
                const auto& p = hypParams[static_cast<std::size_t>(nd.n)];
                using CL = std::complex<long double>;
                const CL r = hyp2f1_cld(CL(p[0], p[1]), CL(p[2], p[3]),
                                        CL(p[4], p[5]),
                                        CL(evalL(nd.a), evalL(nd.b)));
                return nd.v == 2.0L ? r.imag() : r.real();
            }
            case Op::CDilog: {
                const std::complex<long double> r =
                    cdilog_cld(std::complex<long double>(evalL(nd.a), evalL(nd.b)));
                return nd.v == 2.0L ? r.imag() : r.real();
            }
            case Op::CGammaInc: {
                const std::complex<long double> r =
                    cgammainc_cld(evalL(nd.a), evalL(nd.b));
                return nd.v == 2.0L ? r.imag() : r.real();
            }
            case Op::AppellF1: {
                const auto& p = appellParams[static_cast<std::size_t>(nd.n)];
                return appellf1_ld(p[0], p[1], p[2], evalL(nd.a), evalL(nd.b));
            }
            case Op::SHyp2F1: return evalSHyp(nd, true);
            case Op::SCHyp2F1: return evalSCHyp(nd, true);
            case Op::Hypot: return std::hypot(evalL(nd.a), evalL(nd.b));
            case Op::Atan2: return std::atan2(evalL(nd.a), evalL(nd.b));
            case Op::Max: return std::fmax(evalL(nd.a), evalL(nd.b));
            case Op::Min: return std::fmin(evalL(nd.a), evalL(nd.b));
            case Op::Int: {
                if (kPrecise) return evalIntL(nd);  // modo preciso (item 9, parte 1)
                const double s = xv;
                xv = static_cast<double>(xvl);
                const double r = evalInt(nd);
                xv = s;
                return static_cast<long double>(r);
            }
        }
        return 0.0L;
    }

    // ---------- roots of f(x) = 0 (front 5, part 4: general equations) ----------
    // Unified long-double core behind solve/solveRootK and their precise
    // mirrors (the standard mode casts the result to double, as before).
    // Isolation: uniform scan of 1024 subintervals (was 64: sin(100x) on
    // [0,10] returned the 23rd root as the 5th). Sign-change brackets are
    // refined by safeguarded Newton (symbolic derivative, bisection
    // fallback) and then VERIFIED by residual: a bracket around a pole or
    // jump discontinuity also changes sign, and the old code returned the
    // pole as a root (solve(tan(x),1,2) = pi/2). A refined point whose
    // |f| is not tiny against the bracket endpoints is rejected and the
    // scan continues to the next bracket, so solve(tan(x),1,4) = pi.
    // Even-multiplicity (touch) roots have no sign change: local minima
    // of |f| on the scan grid with same-sign neighbours are polished by
    // golden-section minimisation of |f| and accepted only when the
    // minimum residual is ~0 against the scan scale (x^2+1 is rejected).
    // Sampling limit (documented): two roots closer than ~(b-a)/1024, or
    // a root and a pole inside one subinterval, can still be missed.
    std::vector<long double> solveRootsLD(Id f, long double a, long double b) {
        if (!(a < b)) throw std::runtime_error("solve: intervalo invalido [a,b]");
        if (!t[f].hasX) throw std::runtime_error("solve: f nao depende de x");
        const double saved = xv;
        const long double savedL = xvl;
        auto restore = [&]() { xv = saved; xvl = savedL; };
        auto F = [&](long double x) { xv = static_cast<double>(x); xvl = x; return evalL(f); };
        std::vector<long double> roots;
        try {
            const long double fa = F(a), fb = F(b);
            if (!std::isfinite(fa) || !std::isfinite(fb))
                throw std::runtime_error("solve: f nao e finita num dos extremos do intervalo");
            constexpr int kScan = 1024;
            std::vector<long double> xs(kScan + 1), fs(kScan + 1);
            long double scale = 0;
            for (int i = 0; i <= kScan; ++i) {
                xs[i] = a + (b - a) * static_cast<long double>(i) / kScan;
                fs[i] = (i == 0 ? fa : i == kScan ? fb : F(xs[i]));
                if (std::isfinite(fs[i])) scale = std::max(scale, std::fabs(fs[i]));
            }
            Id df = NIL;
            try { df = diff(f); } catch (const std::exception&) { df = NIL; }
            auto refine = [&](long double lo, long double hi, long double flo) {
                long double x = 0.5L * (lo + hi);
                for (int it = 0; it < 200; ++it) {
                    const long double fx = F(x);
                    if (fx == 0.0L) break;
                    if (!std::isfinite(fx)) {  // stepped onto a pole: bisect
                        x = 0.5L * (lo + hi);
                        if (hi - lo <= 4.0L * std::numeric_limits<long double>::epsilon() *
                                           (1.0L + std::fabs(x)))
                            break;
                        continue;
                    }
                    if ((flo < 0) != (fx < 0)) hi = x; else { lo = x; flo = fx; }
                    if (hi - lo <= 4.0L * std::numeric_limits<long double>::epsilon() *
                                       (1.0L + std::fabs(x)))
                        break;
                    long double xn = 0.5L * (lo + hi);
                    if (df != NIL) {
                        xv = static_cast<double>(x); xvl = x;
                        const long double d = evalL(df);
                        if (std::isfinite(d) && d != 0.0L) {
                            const long double cand = x - fx / d;
                            if (cand > lo && cand < hi) xn = cand;
                        }
                    }
                    x = xn;
                }
                return x;
            };
            for (int i = 0; i <= kScan; ++i) {
                if (fs[i] == 0.0L) { roots.push_back(xs[i]); continue; }
                if (i == kScan) break;
                const long double u = xs[i], v = xs[i + 1], fu = fs[i], fv = fs[i + 1];
                if (std::isfinite(fu) && std::isfinite(fv) && fu != 0.0L && fv != 0.0L &&
                    ((fu < 0) != (fv < 0))) {
                    const long double x = refine(u, v, fu);
                    const long double fx = F(x);
                    // Residual verification: at a true root |f| collapses
                    // against both bracket endpoints; at a pole/jump it
                    // stays comparable to (or far above) them.
                    const long double endMin = std::min(std::fabs(fu), std::fabs(fv));
                    if (std::isfinite(fx) &&
                        std::fabs(fx) <= std::max(1e-11L * std::max(1.0L, endMin),
                                                  1e-7L * endMin))
                        roots.push_back(x);
                    continue;
                }
                // Touch-root candidate at the right grid point v (needs
                // both neighbours, same sign, |f| a local minimum).
                if (i + 2 <= kScan && std::isfinite(fu) && std::isfinite(fv) &&
                    std::isfinite(fs[i + 2]) && fv != 0.0L &&
                    ((fu < 0) == (fv < 0)) && ((fs[i + 2] < 0) == (fv < 0)) &&
                    std::fabs(fv) <= std::fabs(fu) && std::fabs(fv) <= std::fabs(fs[i + 2]) &&
                    (std::fabs(fv) <= 2e-3L * scale ||
                     std::fabs(fv) <= 0.5L * std::min(std::fabs(fu), std::fabs(fs[i + 2])))) {
                    // Golden-section minimisation of |f| on [u, xs[i+2]].
                    long double lo = u, hi = xs[i + 2];
                    const long double gr = (std::sqrt(5.0L) - 1.0L) / 2.0L;
                    long double c1 = hi - gr * (hi - lo), c2 = lo + gr * (hi - lo);
                    auto G = [&](long double x) {
                        const long double y = F(x);
                        return std::isfinite(y) ? std::fabs(y)
                                                : std::numeric_limits<long double>::infinity();
                    };
                    long double g1 = G(c1), g2 = G(c2);
                    for (int it = 0; it < 200; ++it) {
                        if (hi - lo <= 4.0L * std::numeric_limits<long double>::epsilon() *
                                           (1.0L + std::fabs(lo)))
                            break;
                        if (g1 < g2) { hi = c2; c2 = c1; g2 = g1; c1 = hi - gr * (hi - lo); g1 = G(c1); }
                        else { lo = c1; c1 = c2; g1 = g2; c2 = lo + gr * (hi - lo); g2 = G(c2); }
                    }
                    const long double x = 0.5L * (lo + hi), gx = G(x);
                    if (gx <= 1e-13L * std::max(1.0L, scale)) roots.push_back(x);
                }
            }
        } catch (...) { restore(); throw; }
        restore();
        std::sort(roots.begin(), roots.end());
        roots.erase(std::unique(roots.begin(), roots.end(),
                                [](long double p, long double q) {
                                    return std::fabs(p - q) <=
                                           8.0L * std::numeric_limits<long double>::epsilon() *
                                               (1.0L + std::fabs(p));
                                }),
                    roots.end());
        return roots;
    }
    double solveRoot(Id f, double a, double b) {
        const auto roots = solveRootsLD(f, a, b);
        if (roots.empty())
            throw std::runtime_error("solve: sem raiz isolada em [a,b] (sem troca de sinal valida; polo/descontinuidade nao conta)");
        return static_cast<double>(roots[0]);
    }
    double solveRootK(Id f, double a, double b, int k) {
        const auto roots = solveRootsLD(f, a, b);
        if (static_cast<int>(roots.size()) < k)
            throw std::runtime_error("solve: so ha " + std::to_string(roots.size()) +
                                     (roots.size() == 1 ? " raiz" : " raizes") + " em [a,b]");
        return static_cast<double>(roots[static_cast<std::size_t>(k) - 1]);
    }
    long double solveRootL(Id f, long double a, long double b) {
        const auto roots = solveRootsLD(f, a, b);
        if (roots.empty())
            throw std::runtime_error("solve: sem raiz isolada em [a,b] (sem troca de sinal valida; polo/descontinuidade nao conta)");
        return roots[0];
    }
    long double solveRootKL(Id f, long double a, long double b, int k) {
        const auto roots = solveRootsLD(f, a, b);
        if (static_cast<int>(roots.size()) < k)
            throw std::runtime_error("solve: so ha " + std::to_string(roots.size()) +
                                     (roots.size() == 1 ? " raiz" : " raizes") + " em [a,b]");
        return roots[static_cast<std::size_t>(k) - 1];
    }

    // findroot(f, x0): one real root near the guess, no bracket needed
    // (Mathematica FindRoot / Maple fsolve with a guess). Damped Newton
    // with the symbolic derivative (finite-difference fallback), line
    // search on |f| (breaks the classic x^3-2x+2 cycle from 0), and a
    // few perturbed restarts when f'(x0) = 0 or the iteration stalls
    // (x^2-2 from 0). Convergence requires BOTH a tiny step and a tiny
    // residual against the initial scale, so exp(x) (root at -inf) and
    // 1/x (pole) fail clearly instead of returning a large |x|.
    long double findRoot(Id f, long double x0) {
        if (!t[f].hasX) throw std::runtime_error("findroot: f nao depende de x");
        const double saved = xv;
        const long double savedL = xvl;
        auto restore = [&]() { xv = saved; xvl = savedL; };
        auto F = [&](long double x) { xv = static_cast<double>(x); xvl = x; return evalL(f); };
        Id df = NIL;
        try { df = diff(f); } catch (const std::exception&) { df = NIL; }
        auto deriv = [&](long double x, long double fx) -> long double {
            if (df != NIL) {
                xv = static_cast<double>(x); xvl = x;
                const long double d = evalL(df);
                if (std::isfinite(d) && d != 0.0L) return d;
            }
            const long double h = 3e-10L * (1.0L + std::fabs(x));
            const long double fp = F(x + h), fm = F(x - h);
            if (std::isfinite(fp) && std::isfinite(fm)) return (fp - fm) / (2.0L * h);
            if (std::isfinite(fp)) return (fp - fx) / h;
            if (std::isfinite(fm)) return (fx - fm) / h;
            return std::numeric_limits<long double>::quiet_NaN();
        };
        try {
            const long double f0 = F(x0);
            const long double scale = std::isfinite(f0) ? std::fabs(f0) : 1.0L;
            const long double ftol = 1e-13L * std::max(1.0L, scale);
            const long double offs[] = {0.0L, 1e-6L, -1e-6L, 1e-3L, -1e-3L,
                                        0.1L, -0.1L, 1.0L, -1.0L};
            for (long double off : offs) {
                long double x = x0 + off * (1.0L + std::fabs(x0));
                long double fx = F(x);
                if (!std::isfinite(fx)) continue;
                if (fx == 0.0L) { restore(); return x; }
                for (int it = 0; it < 100; ++it) {
                    const long double d = deriv(x, fx);
                    if (!std::isfinite(d) || d == 0.0L) break;
                    const long double step = -fx / d;
                    long double lam = 1.0L;
                    bool accepted = false;
                    long double xn = x, fn = fx;
                    for (int ls = 0; ls < 50; ++ls) {
                        xn = x + lam * step;
                        if (!std::isfinite(xn) || std::fabs(xn) > 1e12L) { lam /= 2; continue; }
                        fn = F(xn);
                        if (std::isfinite(fn) &&
                            (std::fabs(fn) <= ftol ||
                             std::fabs(fn) < (1.0L - 1e-4L * lam) * std::fabs(fx))) {
                            accepted = true; break;
                        }
                        lam /= 2;
                    }
                    if (!accepted) break;
                    const long double moved = std::fabs(xn - x);
                    x = xn; fx = fn;
                    if (fx == 0.0L) { restore(); return x; }
                    if (std::fabs(fx) <= ftol &&
                        moved <= 2e-18L * (1.0L + std::fabs(x))) {
                        restore(); return x;
                    }
                }
            }
        } catch (...) { restore(); throw; }
        restore();
        throw std::runtime_error("findroot: nao convergiu a partir do chute (sem raiz real proxima, ou f nao finita no caminho)");
    }

    // nsolve2/nsolve3: nonlinear system F(x,y[,z]) = 0 from a guess, by
    // Levenberg-Marquardt damped Newton with the symbolic Jacobian
    // (finite-difference fallback per entry). mu adapts: accepted step
    // (residual norm down) shrinks mu towards pure Newton, rejected
    // step grows it towards gradient descent -- this also handles a
    // singular Jacobian at the guess (e.g. tangent circles). Same
    // dual convergence test as findRoot (tiny step AND tiny residual
    // against the initial scale); otherwise a clear error.
    std::vector<long double> nsolveSys(const std::vector<Id>& fs,
                                       std::vector<long double> x) {
        const int n = static_cast<int>(fs.size());
        const double saved = xv;
        const long double savedL = xvl, savedY = yv, savedZ = zv;
        auto restore = [&]() { xv = saved; xvl = savedL; yv = savedY; zv = savedZ; };
        auto setVars = [&](const std::vector<long double>& v) {
            xv = static_cast<double>(v[0]); xvl = v[0];
            yv = n > 1 ? v[1] : 0.0L;
            zv = n > 2 ? v[2] : 0.0L;
        };
        auto evalF = [&](const std::vector<long double>& v) {
            std::vector<long double> r(static_cast<std::size_t>(n));
            for (int i = 0; i < n; ++i) { setVars(v); r[static_cast<std::size_t>(i)] = evalL(fs[static_cast<std::size_t>(i)]); }
            return r;
        };
        auto normInf = [](const std::vector<long double>& v) {
            long double m = 0;
            for (long double e : v) m = std::max(m, std::fabs(e));
            return m;
        };
        // Symbolic Jacobian entries (NIL -> finite differences).
        std::vector<std::vector<Id>> jac(static_cast<std::size_t>(n),
                                         std::vector<Id>(static_cast<std::size_t>(n), NIL));
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                try { jac[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] = diffWrt(fs[static_cast<std::size_t>(i)], j); }
                catch (const std::exception&) { jac[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] = NIL; }
        try {
            std::vector<long double> Fv = evalF(x);
            if (!std::isfinite(normInf(Fv)))
                throw std::runtime_error("nsolve: sistema nao finito no chute");
            const long double ftol = 1e-13L * std::max(1.0L, normInf(Fv));
            if (normInf(Fv) == 0.0L) { restore(); return x; }
            long double mu = 1e-9L;
            for (int it = 0; it < 2000; ++it) {
                // Jacobian at x.
                std::vector<std::vector<long double>> J(static_cast<std::size_t>(n),
                                                        std::vector<long double>(static_cast<std::size_t>(n), 0.0L));
                for (int i = 0; i < n; ++i) {
                    for (int j = 0; j < n; ++j) {
                        long double d = std::numeric_limits<long double>::quiet_NaN();
                        const Id jd = jac[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)];
                        if (jd != NIL) { setVars(x); d = evalL(jd); }
                        if (!std::isfinite(d)) {
                            const long double h = 3e-10L * (1.0L + std::fabs(x[static_cast<std::size_t>(j)]));
                            std::vector<long double> xp = x, xm = x;
                            xp[static_cast<std::size_t>(j)] += h; xm[static_cast<std::size_t>(j)] -= h;
                            const long double fp = evalF(xp)[static_cast<std::size_t>(i)];
                            const long double fm = evalF(xm)[static_cast<std::size_t>(i)];
                            if (std::isfinite(fp) && std::isfinite(fm)) d = (fp - fm) / (2.0L * h);
                            else if (std::isfinite(fp)) d = (fp - Fv[static_cast<std::size_t>(i)]) / h;
                            else if (std::isfinite(fm)) d = (Fv[static_cast<std::size_t>(i)] - fm) / h;
                        }
                        J[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] = d;
                    }
                }
                bool stepped = false;
                for (int trial = 0; trial < 60; ++trial) {
                    // Normal equations (J^T J + mu*diag) delta = -J^T F.
                    std::vector<std::vector<long double>> A(static_cast<std::size_t>(n),
                                                            std::vector<long double>(static_cast<std::size_t>(n) + 1, 0.0L));
                    for (int i = 0; i < n; ++i) {
                        for (int j = 0; j < n; ++j) {
                            long double s = 0;
                            for (int r = 0; r < n; ++r)
                                s += J[static_cast<std::size_t>(r)][static_cast<std::size_t>(i)] *
                                     J[static_cast<std::size_t>(r)][static_cast<std::size_t>(j)];
                            A[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] = s;
                        }
                        long double g = 0;
                        for (int r = 0; r < n; ++r)
                            g += J[static_cast<std::size_t>(r)][static_cast<std::size_t>(i)] * Fv[static_cast<std::size_t>(r)];
                        A[static_cast<std::size_t>(i)][static_cast<std::size_t>(n)] = -g;
                        A[static_cast<std::size_t>(i)][static_cast<std::size_t>(i)] +=
                            mu * (A[static_cast<std::size_t>(i)][static_cast<std::size_t>(i)] + 1e-30L);
                    }
                    // Gaussian elimination with partial pivoting.
                    bool singular = false;
                    for (int col = 0; col < n && !singular; ++col) {
                        int piv = col;
                        for (int r = col + 1; r < n; ++r)
                            if (std::fabs(A[static_cast<std::size_t>(r)][static_cast<std::size_t>(col)]) >
                                std::fabs(A[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)]))
                                piv = r;
                        if (A[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)] == 0.0L ||
                            !std::isfinite(A[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)])) {
                            singular = true; break;
                        }
                        std::swap(A[static_cast<std::size_t>(piv)], A[static_cast<std::size_t>(col)]);
                        for (int r = col + 1; r < n; ++r) {
                            const long double fac = A[static_cast<std::size_t>(r)][static_cast<std::size_t>(col)] /
                                                    A[static_cast<std::size_t>(col)][static_cast<std::size_t>(col)];
                            for (int c = col; c <= n; ++c)
                                A[static_cast<std::size_t>(r)][static_cast<std::size_t>(c)] -=
                                    fac * A[static_cast<std::size_t>(col)][static_cast<std::size_t>(c)];
                        }
                    }
                    if (singular) { mu *= 4.0L; continue; }
                    std::vector<long double> delta(static_cast<std::size_t>(n), 0.0L);
                    for (int i = n - 1; i >= 0; --i) {
                        long double s = A[static_cast<std::size_t>(i)][static_cast<std::size_t>(n)];
                        for (int j = i + 1; j < n; ++j)
                            s -= A[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] * delta[static_cast<std::size_t>(j)];
                        delta[static_cast<std::size_t>(i)] = s / A[static_cast<std::size_t>(i)][static_cast<std::size_t>(i)];
                    }
                    std::vector<long double> xn = x;
                    long double moved = 0;
                    for (int i = 0; i < n; ++i) {
                        xn[static_cast<std::size_t>(i)] += delta[static_cast<std::size_t>(i)];
                        moved = std::max(moved, std::fabs(delta[static_cast<std::size_t>(i)]));
                    }
                    if (!std::isfinite(normInf(xn)) || normInf(xn) > 1e12L) { mu *= 4.0L; continue; }
                    std::vector<long double> Fn = evalF(xn);
                    const long double resN = normInf(Fn);
                    // LM acceptance on the L2 residual (the objective
                    // the normal equations minimise); normInf alone
                    // stalls in narrow valleys (Rosenbrock gradient).
                    long double res2 = 0, res2N = 0;
                    for (int i = 0; i < n; ++i) {
                        res2 += Fv[static_cast<std::size_t>(i)] * Fv[static_cast<std::size_t>(i)];
                        res2N += Fn[static_cast<std::size_t>(i)] * Fn[static_cast<std::size_t>(i)];
                    }
                    if (std::isfinite(resN) && (resN <= ftol || res2N < res2)) {
                        x = xn; Fv = Fn; stepped = true;
                        mu = std::max(mu / 10.0L, 1e-18L);
                        if (resN == 0.0L) { restore(); return x; }
                        if (resN <= ftol && moved <= 5e-17L * (1.0L + normInf(x))) {
                            restore(); return x;
                        }
                        break;
                    }
                    mu *= 4.0L;
                    if (mu > 1e14L) break;
                }
                if (!stepped) break;
            }
        } catch (...) { restore(); throw; }
        restore();
        throw std::runtime_error("nsolve: nao convergiu a partir do chute (sem solucao real proxima, ou sistema nao finito no caminho)");
    }

    // ---------- series (front 5, part 5) ----------
    // seriesum(f,a[,b]): sum of f(x) for integer x = a..b (b omitted or
    // inf: infinite sum). seriesconv(f,a): 1 if the infinite series
    // converges, 0 if it diverges, clear error when the numeric tests
    // below are inconclusive. x is the index; numeric coefficients only
    // (parameter requires --set). Finite sums are direct Neumaier in
    // long double. Infinite sums, in order:
    //   * closed forms for the classic families c*x^k*r^x (|r|<1,
    //     k<=12, r from r^x or exp(c*x), affine exponent allowed),
    //     c/x^p (p>1, zeta by Euler-Maclaurin), c*(-1)^x/x^p (p>0,
    //     eta = (1-2^(1-p))*zeta(p) with zeta continued by the same
    //     Euler-Maclaurin formula), c/((x+a0)*(x+b0)) telescoping
    //     (b0-a0 a positive integer);
    //   * alternating series by the Euler transform
    //     sum (-1)^k b_k = sum (-1)^k D^k b_0 / 2^(k+1), accepted
    //     only when the K=40/60/80 truncations agree;
    //   * otherwise Euler-Maclaurin tail: direct sum to N, plus
    //     integral_N^inf f (long-double quadrature) + f(N)/2
    //     - f'(N)/12 + f'''(N)/720 - f^(5)(N)/30240
    //     + f^(7)(N)/1209600 (symbolic derivatives), N doubling
    //     until two estimates agree. No agreement = clear error,
    //     never a plausible wrong sum.
    // Convergence classification is numeric (term test, ratio,
    // p-exponent alpha = -d log|f|/d log n extrapolated in 1/log n,
    // then the iterated-log test on g(t)=e^t f(e^t) when alpha~1,
    // alternating/constant-sign pattern): honest lean scope -- a
    // series engineered to fool sampling at n<=10^6 (sparse spikes,
    // alpha exactly at the boundary beyond two log levels) reports
    // inconclusive instead of guessing.
    long double seriesF(Id f, long double x) {
        xv = static_cast<double>(x); xvl = x;
        return evalL(f);
    }
    // max |f| over a window of 8 consecutive integers (envelope, so a
    // sampled zero of an oscillating term does not fake decay)
    long double seriesEnv(Id f, long long n) {
        long double m = 0;
        for (int j = 0; j < 8; ++j) {
            const long double v = std::fabs(seriesF(f, static_cast<long double>(n + j)));
            if (!std::isfinite(v)) return v;
            m = std::max(m, v);
        }
        return m;
    }
    // 1 = absolutely convergent, 2 = conditionally, 0 = divergent,
    // -1 = inconclusive. Sets alt when the sign strictly alternates
    // at large n (the Euler transform then applies).
    int seriesClass(Id f, long long a, bool& alt) {
        alt = false;
        if (!t[f].hasX) {
            const long double c = seriesF(f, 0);
            return c == 0.0L ? 1 : 0;
        }
        auto signPat = [&](long long n0, int len, bool& allSame, bool& strictAlt,
                           bool& decreasing) {
            allSame = true; strictAlt = true; decreasing = true;
            int prevSign = 0; long double prevAbs = -1;
            for (int j = 0; j < len; ++j) {
                const long double v = seriesF(f, static_cast<long double>(n0 + j));
                if (!std::isfinite(v)) { allSame = strictAlt = decreasing = false; return; }
                const int s = (v > 0) - (v < 0);
                if (s != 0 && prevSign != 0) {
                    if (s != prevSign) allSame = false;
                    if (s != -prevSign) strictAlt = false;
                }
                if (s == 0) strictAlt = false;
                if (prevAbs >= 0 && std::fabs(v) > prevAbs * (1.0L + 1e-9L) + 1e-290L)
                    decreasing = false;
                if (s != 0) prevSign = s;
                prevAbs = std::fabs(v);
            }
        };
        bool same1, alt1, dec1, same2, alt2, dec2;
        signPat(1009, 64, same1, alt1, dec1);
        signPat(100003, 64, same2, alt2, dec2);
        const bool constSign = same1 && same2;
        alt = alt1 && alt2;
        const bool decreasing = dec1 && dec2;
        const long double env3 = seriesEnv(f, 1009);
        const long double env6 = seriesEnv(f, 1000003);
        if (env3 == 0.0L && env6 == 0.0L) return 1;  // zero / finite support
        if (!std::isfinite(env6)) {
            // overflow at large n with growth already visible: term
            // does not go to zero. A lone pole at a sampled point is
            // inconclusive instead.
            const long double e100 = seriesEnv(f, 101);
            const long double e500 = seriesEnv(f, 503);
            if (std::isfinite(e100) && std::isfinite(e500) && e500 > e100 && e100 > 0)
                return 0;
            return -1;
        }
        // p-exponent alpha(n) = -log(env(2n)/env(n))/log 2, extrapolated
        // as alpha = A + c/log n from the two largest scales.
        auto alphaAt = [&](long long n) -> long double {
            const long double e1 = seriesEnv(f, n), e2 = seriesEnv(f, 2 * n);
            if (e1 == 0.0L || e2 == 0.0L) return 1e30L;
            if (!std::isfinite(e1) || !std::isfinite(e2)) return -1e30L;
            return -std::log(e2 / e1) / std::log(2.0L);
        };
        const long double al5 = alphaAt(100003), al6 = alphaAt(1000003);
        long double A;
        if (al5 > 1e29L || al6 > 1e29L) A = 1e30L;
        else {
            const long double L5 = std::log(100003.0L), L6 = std::log(1000003.0L);
            A = (al6 * L6 - al5 * L5) / (L6 - L5);
        }
        // term test: envelope not decaying even at n = 10^12
        const long double env12 = seriesEnv(f, 1000000000003LL);
        const bool termToZero = env6 == 0.0L || env12 < 0.9L * env6 || A > 0.1L;
        if (!termToZero && A < 0.1L) return 0;
        if (alt && decreasing && termToZero && env6 < env3) return 2;
        if (A > 1.03L) return 1;
        if (A < 0.97L) {
            if (constSign) return 0;
            if (alt) return -1;  // alternating but not monotone: Dirichlet may apply
            return -1;
        }
        // alpha ~ 1: iterated-log test. g(t) = e^t |f(e^t)|; the
        // series converges absolutely iff integral g converges, i.e.
        // iff g decays like t^-beta with beta > 1 (beta extrapolated
        // in 1/log t as above).
        auto gAt = [&](long double tt) -> long double {
            // envelope over relative offsets (exp(64) overflows a
            // long long index; evaluate f at x = e^t directly)
            long double m = 0;
            for (int j = 0; j < 8; ++j) {
                const long double v =
                    std::fabs(seriesF(f, std::exp(tt + 0.01L * j)));
                if (!std::isfinite(v)) return v;
                m = std::max(m, v);
            }
            return std::exp(tt) * m;
        };
        auto betaAt = [&](long double tt) -> long double {
            const long double g1 = gAt(tt), g2 = gAt(2 * tt);
            if (g1 == 0.0L || g2 == 0.0L) return 1e30L;
            if (!std::isfinite(g1) || !std::isfinite(g2)) return -1e30L;
            return -std::log(g2 / g1) / std::log(2.0L);
        };
        const long double be32 = betaAt(32.0L), be64 = betaAt(64.0L);
        long double B;
        if (be32 > 1e29L || be64 > 1e29L) B = 1e30L;
        else {
            const long double L32 = std::log(32.0L), L64 = std::log(64.0L);
            B = (be64 * L64 - be32 * L32) / (L64 - L32);
        }
        if (B > 1.03L) return 1;
        if (B < 0.97L) {
            // Crossover guard: g(t) decaying exponentially in t at a
            // slow rate (f = 1/(x^1.01+x)) has beta(t) growing with
            // t, unlike the log forms beta(t) decreasing to 1.
            if (be64 > 0.5L && be64 > be32 + 0.15L) return 1;
            return constSign ? 0 : -1;
        }
        // beta ~ 1: one more log level, h(u) = e^(e^u+u) |f(e^(e^u))|
        // ~ u^-gamma.
        auto hAt = [&](long double u) -> long double {
            long double m = 0;
            for (int j = 0; j < 8; ++j) {
                const long double v = std::fabs(
                    seriesF(f, std::exp(std::exp(u + 0.01L * j))));
                if (!std::isfinite(v)) return v;
                m = std::max(m, v);
            }
            return std::exp(std::exp(u) + u) * m;
        };
        auto gammaAt = [&](long double u) -> long double {
            const long double h1 = hAt(u), h2 = hAt(u + 0.5L);
            if (h1 == 0.0L || h2 == 0.0L) return 1e30L;
            if (!std::isfinite(h1) || !std::isfinite(h2)) return -1e30L;
            return -(u + 0.25L) * std::log(h2 / h1) / 0.5L;
        };
        const long double ga = gammaAt(2.0L), gb = gammaAt(2.5L);
        const long double G = std::min(ga, gb);
        if (G > 1.2L) return 1;
        if (std::max(ga, gb) < 0.8L) {
            // beta stable slightly above 1 (f ~ 1/(x (log x)^1.01)
            // in g form) converges; beta decreasing to 1 is the
            // log form above. Distinguish by the beta trend.
            if (be64 > 1.005L && be64 >= be32 - 0.01L) return 1;
            if (be64 > 0.5L && be64 > be32 + 0.15L) return 1;
            return constSign ? 0 : -1;
        }
        (void)a;
        return -1;
    }
    // zeta(p) by Euler-Maclaurin (p != 1); for p < 1 this is the
    // analytic continuation, which is what eta(p) needs.
    static long double seriesZeta(long double p) {
        const long long N = 200;
        long double sum = 0, comp = 0;
        for (long long n = 1; n < N; ++n) {
            const long double v = std::pow(static_cast<long double>(n), -p);
            const long double tt = sum + v;
            comp += std::fabs(sum) >= std::fabs(v) ? (sum - tt) + v : (v - tt) + sum;
            sum = tt;
        }
        sum += comp;
        const long double Nd = static_cast<long double>(N);
        // integral + f(N)/2 - f'/12 + f'''/720 - f5/30240 + f7/1209600
        // with f(x)=x^-p, f^(m) = (-1)^m (p)_m x^(-p-m)
        long double tail = std::pow(Nd, 1.0L - p) / (p - 1.0L) +
                           0.5L * std::pow(Nd, -p);
        const long double coef[4] = {1.0L / 12.0L, -1.0L / 720.0L,
                                     1.0L / 30240.0L, -1.0L / 1209600.0L};
        long double rising = 1.0L;
        for (int k = 0; k < 4; ++k) {
            const int m = 2 * k + 1;
            rising = 1.0L;
            for (int j = 0; j < m; ++j) rising *= (p + j);
            // -B_{2k+2}/(2k+2)! * f^(m)(N), f^(m) = -(p)_m N^(-p-m)
            tail += coef[k] * rising * std::pow(Nd, -p - m);
        }
        return sum + tail;
    }
    // Closed-form attempt. Returns true and sets out when a classic
    // family matches; throws on a matched divergent family.
    bool seriesClosed(Id f, long long a, long double& out) {
        // Flatten Mul/Div/Neg into coefficient * prod factor^exp.
        long double coef = 1.0L;
        struct Fac { Id id; int e; };
        std::vector<Fac> facs;
        std::function<bool(Id, int)> flat = [&](Id i, int e) -> bool {
            const Node nd = t[i];
            if (nd.op == Op::Const) {
                if (e > 0) coef *= nd.v; else { if (nd.v == 0) return false; coef /= nd.v; }
                return true;
            }
            if (nd.op == Op::Neg) { coef = -coef; return flat(nd.a, e); }
            if (nd.op == Op::Mul) return flat(nd.a, e) && flat(nd.b, e);
            if (nd.op == Op::Div) return flat(nd.a, e) && flat(nd.b, -e);
            facs.push_back({i, e});
            return true;
        };
        if (!flat(f, 1)) return false;
        if (coef == 0.0L) { out = 0.0L; return true; }
        // Classify factors.
        long double r = 1.0L; bool haveR = false;   // r^x factor
        int kPow = 0; bool haveK = false;           // x^k, k >= 0
        long double pPow = 0; bool haveP = false;   // x^-p
        bool altFac = false;                        // (-1)^x
        std::vector<long double> shifts;            // (x+s)^-1 factors
        auto constVal = [&](Id i, long double& v) -> bool {
            if (t[i].hasX || hasUnboundParam(i)) return false;
            v = evalL(i);
            return std::isfinite(v);
        };
        // affine exponent c1*x + c0 (c1 != 0); Var alone is 1*x+0
        std::function<bool(Id, long double&, long double&)> affine =
            [&](Id i, long double& c1, long double& c0) -> bool {
            const Node nd = t[i];
            if (nd.op == Op::Var) { c1 = 1; c0 = 0; return true; }
            long double v;
            if (constVal(i, v)) { c1 = 0; c0 = v; return true; }
            if (nd.op == Op::Neg) {
                if (!affine(nd.a, c1, c0)) return false;
                c1 = -c1; c0 = -c0; return true;
            }
            if (nd.op == Op::Add || nd.op == Op::Sub) {
                long double a1, a0, b1, b0;
                if (!affine(nd.a, a1, a0) || !affine(nd.b, b1, b0)) return false;
                const long double s = nd.op == Op::Add ? 1.0L : -1.0L;
                c1 = a1 + s * b1; c0 = a0 + s * b0; return true;
            }
            if (nd.op == Op::Mul) {
                long double a1, a0, b1, b0;
                if (!affine(nd.a, a1, a0) || !affine(nd.b, b1, b0)) return false;
                if (a1 == 0) { c1 = a0 * b1; c0 = a0 * b0; return true; }
                if (b1 == 0) { c1 = b0 * a1; c0 = b0 * a0; return true; }
                return false;
            }
            return false;
        };
        for (const Fac& fc : facs) {
            const Node nd = t[fc.id];
            long double v;
            if (nd.op == Op::Var) {
                if (fc.e > 0) { kPow += fc.e; haveK = true; }
                else { pPow += -fc.e; haveP = true; }
                continue;
            }
            if (nd.op == Op::PowI && t[nd.a].op == Op::Var) {
                const int pw = nd.n * fc.e;
                if (pw >= 0) { kPow += pw; haveK = true; }
                else { pPow += -pw; haveP = true; }
                continue;
            }
            if (nd.op == Op::Pow && t[nd.a].op == Op::Var && constVal(nd.b, v)) {
                const long double pw = v * fc.e;
                if (pw >= 0 && pw == std::floor(pw) && pw <= 12) {
                    kPow += static_cast<int>(pw); haveK = true;
                } else if (pw < 0) { pPow += -pw; haveP = true; }
                else return false;
                continue;
            }
            // r^(c1 x + c0) or exp(c1 x + c0), possibly in denominator
            long double base = 0; bool isExp = false; Id expo = NIL;
            if (nd.op == Op::Pow && constVal(nd.a, base)) expo = nd.b;
            else if (nd.op == Op::Exp) { isExp = true; expo = nd.a; }
            if (expo != NIL) {
                long double c1, c0;
                if (!affine(expo, c1, c0) || c1 == 0) return false;
                if (!isExp && base == -1.0L && c1 == 1.0L && c0 == 0.0L && fc.e == 1) {
                    if (altFac) return false;
                    altFac = true; continue;
                }
                long double rr;
                if (isExp) rr = std::exp(c1 * fc.e);
                else {
                    if (base <= 0) return false;
                    rr = std::pow(base, c1 * fc.e);
                }
                coef *= isExp ? std::exp(c0 * fc.e) : std::pow(base, c0 * fc.e);
                r = haveR ? r * rr : rr;
                haveR = true;
                continue;
            }
            // (x+s)^-1 telescoping factor
            if (fc.e == -1) {
                long double c1, c0;
                if (affine(fc.id, c1, c0) && c1 == 1.0L) {
                    shifts.push_back(c0); continue;
                }
            }
            return false;
        }
        if (haveK && kPow > 12) return false;
        // c * x^k * r^x (also plain geometric / constant term)
        if (!haveP && shifts.empty() && !altFac) {
            if (!haveR) {  // polynomial term: diverges unless zero (handled)
                if (coef != 0.0L)
                    throw std::runtime_error("seriesum: serie divergente (termo nao tende a zero)");
                out = 0; return true;
            }
            if (std::fabs(r) >= 1.0L)
                throw std::runtime_error("seriesum: serie divergente (geometrica com |r| >= 1)");
            // T_k = sum_{n>=a} n^k r^n by (1-r) T_k = a^k r^a +
            // r * sum_{j<k} C(k,j) T_j
            const long double ra = std::pow(r, static_cast<long double>(a));
            std::vector<long double> T(static_cast<std::size_t>(kPow) + 1, 0.0L);
            for (int kk = 0; kk <= kPow; ++kk) {
                long double s = std::pow(static_cast<long double>(a), kk) * ra;
                long double comb = 1.0L;
                for (int j = 0; j < kk; ++j) {
                    // C(kk,j) built iteratively
                    comb = 1.0L;
                    for (int q = 0; q < j; ++q) comb = comb * (kk - q) / (q + 1);
                    s += r * comb * T[static_cast<std::size_t>(j)];
                }
                T[static_cast<std::size_t>(kk)] = s / (1.0L - r);
            }
            out = coef * T[static_cast<std::size_t>(kPow)];
            return true;
        }
        // c / x^p and c*(-1)^x / x^p
        if (haveP && !haveK && !haveR && shifts.empty() && a >= 1) {
            if (!altFac) {
                if (pPow <= 1.0L)
                    throw std::runtime_error("seriesum: serie divergente (p-serie com p <= 1)");
                long double head = 0;
                for (long long n = 1; n < a; ++n)
                    head += std::pow(static_cast<long double>(n), -pPow);
                out = coef * (seriesZeta(pPow) - head);
                return true;
            }
            if (pPow <= 0.0L) return false;
            const long double eta = pPow == 1.0L ? std::log(2.0L)
                : (1.0L - std::pow(2.0L, 1.0L - pPow)) * seriesZeta(pPow);
            long double total = -eta;  // sum_{n>=1} (-1)^n n^-p
            for (long long n = 1; n < a; ++n)
                total -= ((n % 2) ? -1.0L : 1.0L) * std::pow(static_cast<long double>(n), -pPow);
            out = coef * total;
            return true;
        }
        // telescoping c/((x+s1)(x+s2)), s2-s1 = m positive integer
        if (shifts.size() == 2 && !haveK && !haveP && !haveR && !altFac) {
            const long double s1 = std::min(shifts[0], shifts[1]);
            const long double m = std::fabs(shifts[1] - shifts[0]);
            if (m >= 1.0L && m == std::floor(m) && m <= 100000.0L &&
                static_cast<long double>(a) + s1 > 0) {
                long double s = 0;
                for (long long j = 0; j < static_cast<long long>(m); ++j)
                    s += 1.0L / (static_cast<long double>(a) + s1 + static_cast<long double>(j));
                out = coef / m * s;
                return true;
            }
            return false;
        }
        return false;
    }
    // Gauss-Kronrod 15 / Gauss 7 panel (constants in common.hpp).
    template <typename Fn>
    std::pair<long double, long double> seriesGK(Fn& fn, long double a, long double b) {
        const long double m = 0.5L * (a + b), h = 0.5L * (b - a);
        const long double fc = fn(m);
        long double resk = fc * WGK[7], resg = fc * WG[3];
        for (int j = 0; j < 7; ++j) {
            const long double d = h * XGK[j];
            const long double s = fn(m - d) + fn(m + d);
            resk += WGK[j] * s;
            if (j == 1) resg += WG[0] * s;
            else if (j == 3) resg += WG[1] * s;
            else if (j == 5) resg += WG[2] * s;
        }
        return {resk * h, std::fabs(resk - resg) * std::fabs(h)};
    }
    template <typename Fn>
    std::pair<long double, long double> seriesGKAdapt(Fn& fn, long double a, long double b,
                                                      long double tol, int depth,
                                                      int& budget) {
        auto [k, err] = seriesGK(fn, a, b);
        budget -= 15;
        if (!std::isfinite(k) || !std::isfinite(err))
            return {k, std::numeric_limits<long double>::infinity()};
        if (err <= tol || depth <= 0 || budget <= 0) return {k, err};
        const long double m = 0.5L * (a + b);
        auto [kl, el] = seriesGKAdapt(fn, a, m, tol / 2, depth - 1, budget);
        auto [kr, er] = seriesGKAdapt(fn, m, b, tol / 2, depth - 1, budget);
        return {kl + kr, el + er};
    }
    // Tail integral int_N^inf f(x) dx via t = log(x/N):
    // int_0^inf g(t) dt with g(t) = x f(x), x = N e^t. Panels in t
    // doubling to T=8192 (g is smooth in t for algebraic/log decay,
    // where plain quadrature in x fails badly: int_128^inf
    // dx/(x log^2 x) came out 11% low). The remaining tail uses the
    // asymptotic model log|g| = c - beta log s - gamma log log s
    // + d/s + e/s^2 in s = t + log N = log x, fitted at
    // t = T/16..T; its integral is done in w = log s. The error
    // estimate compares the implied total at T and T/2 plus panel
    // GK-Gauss differences; a large estimate rejects the
    // Euler-Maclaurin round instead of returning a wrong sum.
    // Oscillatory tail integral for f = sin/cos(c*x+phi) * a(x) by
    // repeated integration by parts (asymptotic series in a^(m)(N),
    // symbolic derivatives): the t = log(x/N) panels below turn
    // sin(x)/x into sin(N e^t), which no panel quadrature resolves.
    // Returns false when no single trig factor with affine argument
    // is present. errEst is the last two term magnitudes; terms not
    // decaying give errEst = inf and the EM round is rejected.
    bool seriesTrigTail(Id f, long double N, long double& out, long double& errEst) {
        struct Fac { Id id; int e; };
        std::vector<Fac> facs;
        std::function<bool(Id, int)> flat = [&](Id i, int e) -> bool {
            const Node nd = t[i];
            if (nd.op == Op::Const) return true;
            if (nd.op == Op::Neg) return flat(nd.a, e);
            if (nd.op == Op::Mul) return flat(nd.a, e) && flat(nd.b, e);
            if (nd.op == Op::Div) return flat(nd.a, e) && flat(nd.b, -e);
            facs.push_back({i, e});
            return true;
        };
        if (!flat(f, 1)) return false;
        Id trig = NIL; bool isSin = false;
        for (const Fac& fc : facs) {
            if (fc.e == 1 && (t[fc.id].op == Op::Sin || t[fc.id].op == Op::Cos)) {
                if (trig != NIL) return false;
                trig = fc.id; isSin = t[fc.id].op == Op::Sin;
            }
        }
        if (trig == NIL) return false;
        // affine argument c*x + phi
        std::function<bool(Id, long double&, long double&)> affine =
            [&](Id i, long double& c1, long double& c0) -> bool {
            const Node nd = t[i];
            if (nd.op == Op::Var) { c1 = 1; c0 = 0; return true; }
            if (!nd.hasX && !hasUnboundParam(i)) {
                c1 = 0; c0 = evalL(i); return std::isfinite(c0);
            }
            if (nd.op == Op::Neg) {
                if (!affine(nd.a, c1, c0)) return false;
                c1 = -c1; c0 = -c0; return true;
            }
            if (nd.op == Op::Add || nd.op == Op::Sub) {
                long double a1, a0, b1, b0;
                if (!affine(nd.a, a1, a0) || !affine(nd.b, b1, b0)) return false;
                const long double sg = nd.op == Op::Add ? 1.0L : -1.0L;
                c1 = a1 + sg * b1; c0 = a0 + sg * b0; return true;
            }
            if (nd.op == Op::Mul) {
                long double a1, a0, b1, b0;
                if (!affine(nd.a, a1, a0) || !affine(nd.b, b1, b0)) return false;
                if (a1 == 0) { c1 = a0 * b1; c0 = a0 * b0; return true; }
                if (b1 == 0) { c1 = b0 * a1; c0 = b0 * a0; return true; }
                return false;
            }
            return false;
        };
        long double c = 0, phi = 0;
        if (!affine(t[trig].a, c, phi) || c == 0.0L) return false;
        // a(x) = f with the trig factor replaced by 1 (tree rebuild)
        int budget = 10000;
        std::function<Id(Id)> rebuild = [&](Id i) -> Id {
            if (i == trig) return cst(1.0L);
            const Node nd = t[i];
            if (--budget < 0) return NIL;
            switch (nd.op) {
                case Op::Const: case Op::Var: case Op::VarY: case Op::VarYp:
                case Op::VarZ: case Op::VarU: case Op::Param: case Op::Int:
                    return i;
                case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                case Op::Pow: case Op::Hypot: case Op::Atan2:
                case Op::Max: case Op::Min: {
                    const Id ra = rebuild(nd.a);
                    if (ra == NIL) return NIL;
                    const Id rb = rebuild(nd.b);
                    if (rb == NIL) return NIL;
                    return mk(nd.op, ra, rb, 0, nd.n);
                }
                default: {
                    const Id ra = rebuild(nd.a);
                    if (ra == NIL) return NIL;
                    return mk(nd.op, ra, 0, 0, nd.n);
                }
            }
        };
        const Id aId = rebuild(f);
        if (aId == NIL) return false;
        const long double theta = c * N + phi;
        const long double sn = std::sin(theta), cs = std::cos(theta);
        long double sum = 0, prevTerm = 0, lastTerm = 0;
        Id d = aId;
        for (int m = 0; m < 10; ++m) {
            if (m > 0) {
                try { d = diff(d); } catch (const std::exception&) { return false; }
            }
            const long double am = seriesF(d, N);
            if (!std::isfinite(am)) return false;
            long double trigFac;
            if (isSin)
                trigFac = (m % 2 == 0)
                              ? ((m / 2) % 2 ? -cs : cs)
                              : (((m + 1) / 2) % 2 ? -sn : sn);
            else
                trigFac = (m % 2 == 0)
                              ? ((m / 2) % 2 ? sn : -sn)
                              : (((m + 1) / 2) % 2 ? -cs : cs);
            const long double term = trigFac * am / std::pow(c, m + 1);
            sum += term;
            prevTerm = lastTerm;
            lastTerm = std::fabs(term);
        }
        out = sum;
        errEst = (lastTerm <= prevTerm)
                     ? lastTerm + prevTerm
                     : std::numeric_limits<long double>::infinity();
        return true;
    }
    long double seriesTailIntegral(Id f, long double N, long double& errEst) {
        long double trigOut;
        if (seriesTrigTail(f, N, trigOut, errEst)) return trigOut;
        const long double L = std::log(N);
        auto g = [&](long double tt) -> long double {
            const long double x = N * std::exp(tt);
            if (!std::isfinite(x)) return std::numeric_limits<long double>::quiet_NaN();
            return x * seriesF(f, x);
        };
        long double integral = 0, panelErr = 0, prevPanel = 0;
        long double integral4096 = 0;
        int budget = 40000;
        bool stopped = false;
        long double a = 0, b = 1;
        for (int k = 0; k < 14; ++k) {  // panels to T = 8192
            auto [panel, err] = seriesGKAdapt(g, a, b, 1e-19L * (1.0L + std::fabs(integral)),
                                              10, budget);
            integral += panel;
            panelErr += err;
            if (b == 4096.0L) integral4096 = integral;
            const long double scale = std::max(1.0L, std::fabs(integral));
            if (k >= 4 && std::fabs(panel) <= 1e-20L * scale &&
                prevPanel != 0.0L && std::fabs(panel) <= 0.8L * std::fabs(prevPanel) &&
                std::fabs(g(b)) * (b - a) <= 1e-18L * scale) {
                const long double ratio = std::fabs(panel / prevPanel);
                const long double tailEst = panel * ratio / (1.0L - ratio);
                integral += tailEst;
                errEst = panelErr + std::fabs(tailEst);
                stopped = true;
                break;
            }
            prevPanel = panel;
            a = b; b *= 2;
        }
        if (stopped) return integral;
        // Asymptotic model tail at a given T (fit + w integral).
        auto modelTail = [&](long double T, bool& ok) -> long double {
            ok = false;
            const long double ts[5] = {T / 16, T / 8, T / 4, T / 2, T};
            const long double S0 = T + L, w0 = std::log(S0);
            long double A[5][6];
            int sign = 0;
            for (int i = 0; i < 5; ++i) {
                const long double gv = g(ts[i]);
                if (!std::isfinite(gv) || gv == 0.0L) return 0;
                const int sgn = gv > 0 ? 1 : -1;
                if (sign == 0) sign = sgn; else if (sgn != sign) return 0;
                const long double s = ts[i] + L;
                // Scaled basis (u = log(s/S0)): the raw basis is too
                // ill-conditioned in long double (columns 9, 2.2,
                // 1e-3, 1e-6) and the extrapolated tail lost ~12
                // digits. log|g| = c - beta*u - gamma*log(log s/w0)
                // + d*(S0/s) + e*(S0/s)^2.
                A[i][0] = 1.0L; A[i][1] = -std::log(s / S0);
                A[i][2] = -std::log(std::log(s) / w0); A[i][3] = S0 / s;
                A[i][4] = (S0 / s) * (S0 / s); A[i][5] = std::log(std::fabs(gv));
            }
            for (int col = 0; col < 5; ++col) {  // Gaussian elimination
                int piv = col;
                for (int r = col + 1; r < 5; ++r)
                    if (std::fabs(A[r][col]) > std::fabs(A[piv][col])) piv = r;
                if (std::fabs(A[piv][col]) < 1e-290L) return 0;
                if (piv != col)
                    for (int j = col; j < 6; ++j) std::swap(A[piv][j], A[col][j]);
                for (int r = col + 1; r < 5; ++r) {
                    const long double fac = A[r][col] / A[col][col];
                    for (int j = col; j < 6; ++j) A[r][j] -= fac * A[col][j];
                }
            }
            long double coef[5];
            for (int i = 4; i >= 0; --i) {
                long double s = A[i][5];
                for (int j = i + 1; j < 5; ++j) s -= A[i][j] * coef[j];
                coef[i] = s / A[i][i];
            }
            const long double c = coef[0], beta = coef[1], gamma = coef[2],
                              d = coef[3], e = coef[4];
            if (beta < 0.999L || (beta < 1.001L && gamma <= 1.0L)) return 0;
            auto integrand = [&](long double w) -> long double {
                const long double lg = c + beta * w0 + (1.0L - beta) * w -
                                       gamma * std::log(w / w0) +
                                       d * std::exp(w0 - w) +
                                       e * std::exp(2.0L * (w0 - w));
                if (lg < -11300.0L) return 0.0L;
                if (lg > 11300.0L) return std::numeric_limits<long double>::infinity();
                return sign * std::exp(lg);
            };
            long double total = 0, wa = w0;
            for (int k = 0; k < 80; ++k) {
                const long double wb = 2.0L * wa;
                auto [panel, err] = seriesGK(integrand, wa, wb);
                (void)err;
                if (!std::isfinite(panel)) return 0;
                total += panel;
                if (std::fabs(panel) <= 1e-22L * (1.0L + std::fabs(total))) break;
                wa = wb;
                if (k == 79) return 0;  // tail not decaying: divergent model
            }
            ok = true;
            return total;
        };
        bool okT = false, okHalf = false;
        const long double tailT = modelTail(8192.0L, okT);
        const long double tailHalf = modelTail(4096.0L, okHalf);
        if (!okT || !okHalf) {
            errEst = std::numeric_limits<long double>::infinity();
            return integral + tailT;
        }
        errEst = panelErr + std::fabs((integral + tailT) - (integral4096 + tailHalf));
        return integral + tailT;
    }
    // Wynn epsilon acceleration of partial sums (oscillatory series
    // where Euler-Maclaurin's integral is the hard part). Accepted
    // only on agreement of the K=60/80/100 truncations; slow
    // monotone series disagree there and are rejected.
    bool seriesEpsilon(Id f, long long a, long double tol, long double& out) {
        const int K = 100;
        std::vector<std::vector<long double>> eps(
            static_cast<std::size_t>(K) + 1,
            std::vector<long double>(static_cast<std::size_t>(K) + 1, 0.0L));
        long double s = 0;
        for (int i = 0; i <= K; ++i) {
            const long double v = seriesF(f, static_cast<long double>(a + i));
            if (!std::isfinite(v)) return false;
            s += v;
            eps[static_cast<std::size_t>(i)][0] = s;
        }
        long double est[3] = {0, 0, 0};
        int got = 0;
        for (int k = 1; k <= K; ++k) {
            for (int i = 0; i + k <= K; ++i) {
                const long double denom =
                    eps[static_cast<std::size_t>(i + 1)][static_cast<std::size_t>(k - 1)] -
                    eps[static_cast<std::size_t>(i)][static_cast<std::size_t>(k - 1)];
                if (denom == 0.0L || !std::isfinite(denom)) return false;
                eps[static_cast<std::size_t>(i)][static_cast<std::size_t>(k)] =
                    (k >= 2 ? eps[static_cast<std::size_t>(i + 1)][static_cast<std::size_t>(k - 2)]
                            : 0.0L) + 1.0L / denom;
            }
            if (k == 60 || k == 80 || k == 100) est[got++] = eps[0][static_cast<std::size_t>(k)];
        }
        if (std::getenv("CALC_DEBUG_SERIES"))
            std::fprintf(stderr, "EPS %.17Lg %.17Lg %.17Lg\n", est[0], est[1], est[2]);
        const long double scale = 1.0L + std::fabs(est[2]);
        if (std::fabs(est[2] - est[1]) <= tol * scale &&
            std::fabs(est[1] - est[0]) <= 1000.0L * tol * scale) {
            out = est[2];
            return true;
        }
        return false;
    }
    long double seriesSumFinite(Id f, long long a, long long b) {
        const double savedX = xv; const long double savedXL = xvl;
        long double sum = 0, comp = 0;
        try {
            for (long long n = a; n <= b; ++n) {
                const long double v = seriesF(f, static_cast<long double>(n));
                if (!std::isfinite(v))
                    throw std::runtime_error("seriesum: termo nao finito em x=" +
                                             std::to_string(n));
                const long double tt = sum + v;
                comp += std::fabs(sum) >= std::fabs(v) ? (sum - tt) + v
                                                       : (v - tt) + sum;
                sum = tt;
            }
        } catch (...) { xv = savedX; xvl = savedXL; throw; }
        xv = savedX; xvl = savedXL;
        return sum + comp;
    }
    long double seriesSumInf(Id f, long long a) {
        const double savedX = xv; const long double savedXL = xvl;
        auto restore = [&]() { xv = savedX; xvl = savedXL; };
        try {
            long double closed;
            if (seriesClosed(f, a, closed)) { restore(); return closed; }
            bool alt = false;
            const int cls = seriesClass(f, a, alt);
            if (cls == 0)
                throw std::runtime_error("seriesum: serie divergente");
            const long double tol = kPrecise ? 5e-18L : 5e-16L;
            // Alternating: Euler transform, K agreement required.
            if (alt) {
                auto euler = [&](int K) -> long double {
                    std::vector<long double> d(static_cast<std::size_t>(K) + 1);
                    for (int j = 0; j <= K; ++j) {
                        const long double v = seriesF(f, static_cast<long double>(a + j));
                        if (!std::isfinite(v))
                            throw std::runtime_error("seriesum: termo nao finito em x=" +
                                                     std::to_string(a + j));
                        d[static_cast<std::size_t>(j)] = (j % 2 ? -v : v);  // b_j = (-1)^j f(a+j)
                    }
                    long double s = 0, comp = 0, pow2 = 2.0L;
                    for (int k = 0; k <= K; ++k) {
                        const long double term =
                            ((k % 2) ? -d[0] : d[0]) / pow2;
                        const long double tt = s + term;
                        comp += std::fabs(s) >= std::fabs(term) ? (s - tt) + term
                                                                : (term - tt) + s;
                        s = tt;
                        pow2 *= 2.0L;
                        for (int j = 0; j + k < K; ++j)
                            d[static_cast<std::size_t>(j)] =
                                d[static_cast<std::size_t>(j) + 1] - d[static_cast<std::size_t>(j)];
                    }
                    return s + comp;
                };
                const long double e40 = euler(40), e60 = euler(60), e80 = euler(80);
                const long double scale = 1.0L + std::fabs(e80);
                if (std::fabs(e80 - e60) <= tol * scale &&
                    std::fabs(e60 - e40) <= 100 * tol * scale) {
                    restore(); return e80;
                }
                if (cls == 2 || cls == 1)
                    throw std::runtime_error("seriesum: transformada de Euler nao convergiu com a precisao pedida");
                // inconclusive class: fall through to Euler-Maclaurin
            }
            // Euler-Maclaurin tail with N doubling.
            std::vector<Id> ders;
            try {
                Id d = f;
                for (int k = 0; k < 7; ++k) { d = diff(d); ders.push_back(d); }
            } catch (const std::exception&) { ders.clear(); }
            long long N = std::max<long long>(a + 64, 64);
            long double direct = 0, comp = 0;
            long long cur = a;
            long double prevEst = 0; bool havePrev = false;
            for (int round = 0; round < 12; ++round) {
                for (; cur < N; ++cur) {
                    const long double v = seriesF(f, static_cast<long double>(cur));
                    if (!std::isfinite(v))
                        throw std::runtime_error("seriesum: termo nao finito em x=" +
                                                 std::to_string(cur));
                    const long double tt = direct + v;
                    comp += std::fabs(direct) >= std::fabs(v) ? (direct - tt) + v
                                                              : (v - tt) + direct;
                    direct = tt;
                }
                const long double Nd = static_cast<long double>(N);
                long double tailErr = 0;
                const long double integral = seriesTailIntegral(f, Nd, tailErr);
                long double est = direct + comp + integral +
                                  0.5L * seriesF(f, Nd);
                if (ders.size() == 7) {
                    const long double c1 = -1.0L / 12.0L, c3 = 1.0L / 720.0L,
                                      c5 = -1.0L / 30240.0L, c7 = 1.0L / 1209600.0L;
                    const long double d1 = seriesF(ders[0], Nd), d3 = seriesF(ders[2], Nd),
                                      d5 = seriesF(ders[4], Nd), d7 = seriesF(ders[6], Nd);
                    if (std::isfinite(d1)) est += c1 * d1;
                    if (std::isfinite(d3)) est += c3 * d3;
                    if (std::isfinite(d5)) est += c5 * d5;
                    if (std::isfinite(d7)) est += c7 * d7;
                }
                if (std::getenv("CALC_DEBUG_SERIES"))
                    std::fprintf(stderr, "EM N=%lld direct=%.17Lg integral=%.17Lg tailErr=%.3Lg est=%.17Lg\n",
                                 N, direct + comp, integral, tailErr, est);
                if (!std::isfinite(est))
                    throw std::runtime_error("seriesum: nao foi possivel somar (integral da cauda nao finita; serie divergente ou fora do escopo enxuto)");
                if (havePrev &&
                    std::fabs(est - prevEst) <= tol * (1.0L + std::fabs(est)) &&
                    tailErr <= tol * (1.0L + std::fabs(est))) {
                    restore(); return est;
                }
                prevEst = est; havePrev = true;
                N *= 2;
                if (N - a > 4000000LL) break;
            }
            long double epsOut;
            if (seriesEpsilon(f, a, tol, epsOut)) { restore(); return epsOut; }
            throw std::runtime_error(cls == -1
                ? "seriesum: convergencia inconclusiva nos testes numericos enxutos"
                : "seriesum: soma nao convergiu com a precisao pedida (Euler-Maclaurin/Euler/epsilon)");
        } catch (...) { restore(); throw; }
    }
    int seriesConv(Id f, long long a) {
        const double savedX = xv; const long double savedXL = xvl;
        int cls;
        try {
            // matched divergent closed families classify as divergent
            long double closed;
            bool matched = false;
            try { matched = seriesClosed(f, a, closed); }
            catch (const std::runtime_error&) { xv = savedX; xvl = savedXL; return 0; }
            if (matched) { xv = savedX; xvl = savedXL; return 1; }
            bool alt = false;
            cls = seriesClass(f, a, alt);
        } catch (...) { xv = savedX; xvl = savedXL; throw; }
        xv = savedX; xvl = savedXL;
        if (cls == -1)
            throw std::runtime_error("seriesconv: inconclusivo nos testes numericos enxutos (termo/razao/exponente p/log iterado)");
        return cls == 0 ? 0 : 1;
    }

    // ---------- tolerancia local do RK4 adaptativo (item 9, parte 4) ----------
    // No modo preciso, 1e-18 + 1e-17*max(|a|,|b|) e piso de passo 1e-18
    // (o long double tem eps ~1e-19, entao ha folga para a extrapolacao
    // de Richardson); no padrao, 1e-15 + 1e-14*max e piso 1e-15, como
    // antes — o modo padrao fica bit-identico.
    static long double odeTol(long double a, long double b) {
        return (kPrecise ? 1e-18L : 1e-15L) +
               (kPrecise ? 1e-17L : 1e-14L) * std::max(std::fabs(a), std::fabs(b));
    }
    static long double odeHMin(long double x) {
        return (kPrecise ? 1e-18L : 1e-15L) * std::max(1.0L, std::fabs(x));
    }

    // ---------- PVI y' = f(x,y), y(x0) = y0 (backlog item 8, parte 4) ----------
    // RK4 classico com duplicacao de passo (estimativa de erro) e passo
    // adaptativo, tudo em long double; f avaliado por evalL com xvl/yv
    // (y em long double — por isso yv deixou de ser double). Um passo
    // inteiro h contra dois meios-passos: err = |y2 - y1|/15 (ordem 5);
    // aceita quando err <= odeTol (1e-15 + 1e-14*max no padrao; 1e-18 + 1e-17*max no preciso). Devolve y(x1).
    // x1 == x0 devolve y0; x1 < x0 integra para tras. Erros claros:
    // f nao-finita, solucao que diverge, passo que colapsa, passos
    // demais (rigida/divergente). xvl/yv sao restaurados na saida.
    long double odeSolve(Id f, long double x0, long double y0, long double x1) {
        if (x1 == x0) return y0;
        if (!std::isfinite(x0) || !std::isfinite(y0) || !std::isfinite(x1))
            throw std::runtime_error("ode: x0, y0 e x1 devem ser finitos");
        const long double savedX = xvl, savedY = yv;
        auto F = [&](long double x, long double y) -> long double {
            xvl = x; yv = y; return evalL(f);
        };
        auto rk4 = [&](long double x, long double y, long double h) -> long double {
            const long double k1 = F(x, y);
            const long double k2 = F(x + h / 2, y + h / 2 * k1);
            const long double k3 = F(x + h / 2, y + h / 2 * k2);
            const long double k4 = F(x + h, y + h * k3);
            return y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4);
        };
        const long double dir = (x1 > x0) ? 1.0L : -1.0L;
        const long double total = std::fabs(x1 - x0);
        long double h = dir * total / 64;
        long double x = x0, y = y0;
        long double remain = total;
        int steps = 0;
        while (remain > 0) {
            if (++steps > 200000) {
                xvl = savedX; yv = savedY;
                throw std::runtime_error("ode: passos demais — solucao pode ser rigida ou divergente no intervalo");
            }
            if (std::fabs(h) > remain) h = dir * remain;
            const long double y1 = rk4(x, y, h);
            const long double ym = rk4(x, y, h / 2);
            const long double y2 = rk4(x + h / 2, ym, h / 2);
            if (!std::isfinite(y1) || !std::isfinite(y2)) {
                xvl = savedX; yv = savedY;
                throw std::runtime_error("ode: solucao diverge no intervalo (valor nao-finito)");
            }
            const long double err = std::fabs(y2 - y1) / 15;
            const long double tol = odeTol(y, y2);
            long double fac = 5.0L;
            if (err > 0) {
                fac = 0.9L * std::pow(tol / err, 0.2L);
                if (fac > 5.0L) fac = 5.0L;
                if (fac < 0.2L) fac = 0.2L;
            }
            // aceita quando err <= odeTol (item 9, parte 4). O valor
            // aceito usa extrapolacao de Richardson (y2 + (y2-y1)/15),
            // que cancela o termo O(h^5) do RK4: sem ela, o erro local
            // por passo acumulava ~1e-10 no global; com ela e a tol
            // 1e-14, o global fica ~1e-13 no padrao (ex.: ode(y,0,1,1) erra
            // ~1e-13, ode(x*y,0,1,1) ~4e-13).
            if (err <= tol) {
                x += h; y = y2 + (y2 - y1) / 15; remain -= std::fabs(h);
            }
            h *= fac;
            if (std::fabs(h) < odeHMin(x)) {
                xvl = savedX; yv = savedY;
                throw std::runtime_error("ode: passo muito pequeno — solucao pode ter singularidade no intervalo");
            }
        }
        xvl = savedX; yv = savedY;
        return y;
    }

    // ---------- PVI y'' = f(x,y,y'), y(x0) = y0, y'(x0) = v0 (item 8, parte 5) ----------
    // Reducao a sistema de 1a ordem: u = y, v = y'; u' = v, v' = f(x,u,v).
    // Mesmo RK4 com duplicacao de passo e passo adaptativo do odeSolve,
    // agora nos dois componentes: um passo inteiro h contra dois meios-
    // passos, err por componente (|y2-y1|/15 e |v2-v1|/15, ordem 5),
    // aceita quando ambos <= odeTol (item 9, parte 4), valor
    // aceito com extrapolacao de Richardson nos dois componentes (como
    // no odeSolve, ela cancela o termo O(h^5) do RK4). Devolve o par
    // (y(x1), y'(x1)). x1 == x0 devolve (y0, v0); x1 < x0 integra para
    // tras. Erros claros: f nao-finita, solucao que diverge, passo que
    // colapsa, passos demais. xvl/yv/ypv sao restaurados na saida.
    std::pair<long double, long double> ode2Solve(Id f, long double x0, long double y0, long double v0, long double x1) {
        if (x1 == x0) return {y0, v0};
        if (!std::isfinite(x0) || !std::isfinite(y0) || !std::isfinite(v0) || !std::isfinite(x1))
            throw std::runtime_error("ode2: x0, y0, y'0 e x1 devem ser finitos");
        const long double savedX = xvl, savedY = yv, savedYp = ypv;
        auto restore = [&]() { xvl = savedX; yv = savedY; ypv = savedYp; };
        auto F = [&](long double x, long double y, long double v) -> long double {
            xvl = x; yv = y; ypv = v; return evalL(f);
        };
        struct St { long double y, v; };
        auto rk4 = [&](long double x, St s, long double h) -> St {
            const long double k1y = s.v;
            const long double k1v = F(x, s.y, s.v);
            const long double k2y = s.v + h / 2 * k1v;
            const long double k2v = F(x + h / 2, s.y + h / 2 * k1y, s.v + h / 2 * k1v);
            const long double k3y = s.v + h / 2 * k2v;
            const long double k3v = F(x + h / 2, s.y + h / 2 * k2y, s.v + h / 2 * k2v);
            const long double k4y = s.v + h * k3v;
            const long double k4v = F(x + h, s.y + h * k3y, s.v + h * k3v);
            return {s.y + h / 6 * (k1y + 2 * k2y + 2 * k3y + k4y),
                    s.v + h / 6 * (k1v + 2 * k2v + 2 * k3v + k4v)};
        };
        const long double dir = (x1 > x0) ? 1.0L : -1.0L;
        const long double total = std::fabs(x1 - x0);
        long double h = dir * total / 64;
        long double x = x0;
        St s{y0, v0};
        long double remain = total;
        int steps = 0;
        while (remain > 0) {
            if (++steps > 200000) {
                restore();
                throw std::runtime_error("ode2: passos demais — solucao pode ser rigida ou divergente no intervalo");
            }
            if (std::fabs(h) > remain) h = dir * remain;
            const St s1 = rk4(x, s, h);
            const St sm = rk4(x, s, h / 2);
            const St s2 = rk4(x + h / 2, sm, h / 2);
            if (!std::isfinite(s1.y) || !std::isfinite(s1.v) || !std::isfinite(s2.y) || !std::isfinite(s2.v)) {
                restore();
                throw std::runtime_error("ode2: solucao diverge no intervalo (valor nao-finito)");
            }
            const long double errY = std::fabs(s2.y - s1.y) / 15;
            const long double errV = std::fabs(s2.v - s1.v) / 15;
            const long double tolY = odeTol(s.y, s2.y);
            const long double tolV = odeTol(s.v, s2.v);
            const long double ratio = std::max(errY / tolY, errV / tolV);
            long double fac = 5.0L;
            if (ratio > 0) {
                fac = 0.9L * std::pow(1.0L / ratio, 0.2L);
                if (fac > 5.0L) fac = 5.0L;
                if (fac < 0.2L) fac = 0.2L;
            }
            if (errY <= tolY && errV <= tolV) {
                x += h;
                s.y = s2.y + (s2.y - s1.y) / 15;
                s.v = s2.v + (s2.v - s1.v) / 15;
                remain -= std::fabs(h);
            }
            h *= fac;
            if (std::fabs(h) < odeHMin(x)) {
                restore();
                throw std::runtime_error("ode2: passo muito pequeno — solucao pode ter singularidade no intervalo");
            }
        }
        restore();
        return {s.y, s.v};
    }

    // ---------- sistema y' = f1(x,y,z), z' = f2(x,y,z), y(x0) = y0, z(x0) = z0 (item 8, parte 6) ----------
    // PVI de um sistema 2x2 de 1a ordem. Mesmo RK4 com duplicacao de
    // passo e passo adaptativo em long double do ode2Solve, agora com
    // duas funcoes do usuario (f1 e f2) em vez da reducao u'=v, v'=f:
    // um passo inteiro h contra dois meios-passos, erro por componente
    // (|y2-y1|/15 e |z2-z1|/15, ordem 5), aceita quando ambos <=
    // odeTol (item 9, parte 4), valor aceito com extrapolacao
    // de Richardson nos dois componentes. Devolve o par (y(x1), z(x1)).
    // x1 == x0 devolve (y0, z0); x1 < x0 integra para tras. Erros
    // claros: f nao-finita, solucao que diverge, passo que colapsa,
    // passos demais. xvl/yv/zv sao restaurados na saida.
    std::pair<long double, long double> odeSysSolve(Id f1, Id f2, long double x0, long double y0, long double z0, long double x1) {
        if (x1 == x0) return {y0, z0};
        if (!std::isfinite(x0) || !std::isfinite(y0) || !std::isfinite(z0) || !std::isfinite(x1))
            throw std::runtime_error("odesys: x0, y0, z0 e x1 devem ser finitos");
        const long double savedX = xvl, savedY = yv, savedZ = zv;
        auto restore = [&]() { xvl = savedX; yv = savedY; zv = savedZ; };
        auto F1 = [&](long double x, long double y, long double z) -> long double {
            xvl = x; yv = y; zv = z; return evalL(f1);
        };
        auto F2 = [&](long double x, long double y, long double z) -> long double {
            xvl = x; yv = y; zv = z; return evalL(f2);
        };
        struct St { long double y, z; };
        auto rk4 = [&](long double x, St s, long double h) -> St {
            const long double k1y = F1(x, s.y, s.z);
            const long double k1z = F2(x, s.y, s.z);
            const long double k2y = F1(x + h / 2, s.y + h / 2 * k1y, s.z + h / 2 * k1z);
            const long double k2z = F2(x + h / 2, s.y + h / 2 * k1y, s.z + h / 2 * k1z);
            const long double k3y = F1(x + h / 2, s.y + h / 2 * k2y, s.z + h / 2 * k2z);
            const long double k3z = F2(x + h / 2, s.y + h / 2 * k2y, s.z + h / 2 * k2z);
            const long double k4y = F1(x + h, s.y + h * k3y, s.z + h * k3z);
            const long double k4z = F2(x + h, s.y + h * k3y, s.z + h * k3z);
            return {s.y + h / 6 * (k1y + 2 * k2y + 2 * k3y + k4y),
                    s.z + h / 6 * (k1z + 2 * k2z + 2 * k3z + k4z)};
        };
        const long double dir = (x1 > x0) ? 1.0L : -1.0L;
        const long double total = std::fabs(x1 - x0);
        long double h = dir * total / 64;
        long double x = x0;
        St s{y0, z0};
        long double remain = total;
        int steps = 0;
        while (remain > 0) {
            if (++steps > 200000) {
                restore();
                throw std::runtime_error("odesys: passos demais — solucao pode ser rigida ou divergente no intervalo");
            }
            if (std::fabs(h) > remain) h = dir * remain;
            const St s1 = rk4(x, s, h);
            const St sm = rk4(x, s, h / 2);
            const St s2 = rk4(x + h / 2, sm, h / 2);
            if (!std::isfinite(s1.y) || !std::isfinite(s1.z) || !std::isfinite(s2.y) || !std::isfinite(s2.z)) {
                restore();
                throw std::runtime_error("odesys: solucao diverge no intervalo (valor nao-finito)");
            }
            const long double errY = std::fabs(s2.y - s1.y) / 15;
            const long double errZ = std::fabs(s2.z - s1.z) / 15;
            const long double tolY = odeTol(s.y, s2.y);
            const long double tolZ = odeTol(s.z, s2.z);
            const long double ratio = std::max(errY / tolY, errZ / tolZ);
            long double fac = 5.0L;
            if (ratio > 0) {
                fac = 0.9L * std::pow(1.0L / ratio, 0.2L);
                if (fac > 5.0L) fac = 5.0L;
                if (fac < 0.2L) fac = 0.2L;
            }
            if (errY <= tolY && errZ <= tolZ) {
                x += h;
                s.y = s2.y + (s2.y - s1.y) / 15;
                s.z = s2.z + (s2.z - s1.z) / 15;
                remain -= std::fabs(h);
            }
            h *= fac;
            if (std::fabs(h) < odeHMin(x)) {
                restore();
                throw std::runtime_error("odesys: passo muito pequeno — solucao pode ter singularidade no intervalo");
            }
        }
        restore();
        return {s.y, s.z};
    }

    // ---------- PVI de sistema n x n de 1a ordem (backlog item 8, parte 7) ----------
    // odesysn: y_i' = f_i(x, y1..yn), y_i(x0) = y0_i, i = 1..n, 2 <= n <= 16.
    // Generaliza o odeSysSolve (2x2): o mesmo RK4 com duplicacao de passo
    // e passo adaptativo em long double, agora com n funcoes do usuario e
    // estado em vector<long double> — um passo inteiro h contra dois
    // meios-passos, erro por componente (|s2_i - s1_i|/15, ordem 5),
    // aceita quando TODAS as componentes estao dentro de
    // odeTol (item 9, parte 4), valor aceito com extrapolacao
    // de Richardson em todas as componentes. Devolve (y1(x1),..,yn(x1)).
    // x1 == x0 devolve y0; x1 < x0 integra para tras. Erros claros: f
    // nao-finita, solucao que diverge, passo que colapsa, passos demais.
    // xvl/uv sao restaurados na saida.
    std::vector<long double> odeSysNSolve(const std::vector<Id>& fs, long double x0,
                                          const std::vector<long double>& y0, long double x1) {
        const std::size_t n = fs.size();
        if (x1 == x0) return y0;
        if (!std::isfinite(x0) || !std::isfinite(x1))
            throw std::runtime_error("odesysn: x0 e x1 devem ser finitos");
        for (std::size_t i = 0; i < n; ++i)
            if (!std::isfinite(y0[i]))
                throw std::runtime_error("odesysn: condicoes iniciais devem ser finitas");
        const long double savedX = xvl;
        const std::array<long double, 16> savedUv = uv;
        auto restore = [&]() { xvl = savedX; uv = savedUv; };
        auto F = [&](std::size_t j, long double x, const std::vector<long double>& s) -> long double {
            xvl = x;
            for (std::size_t i = 0; i < n; ++i) uv[i] = s[i];
            return evalL(fs[j]);
        };
        auto rk4 = [&](long double x, const std::vector<long double>& s, long double h) {
            std::vector<long double> k1(n), k2(n), k3(n), k4(n), tmp(n), out(n);
            for (std::size_t j = 0; j < n; ++j) k1[j] = F(j, x, s);
            for (std::size_t i = 0; i < n; ++i) tmp[i] = s[i] + h / 2 * k1[i];
            for (std::size_t j = 0; j < n; ++j) k2[j] = F(j, x + h / 2, tmp);
            for (std::size_t i = 0; i < n; ++i) tmp[i] = s[i] + h / 2 * k2[i];
            for (std::size_t j = 0; j < n; ++j) k3[j] = F(j, x + h / 2, tmp);
            for (std::size_t i = 0; i < n; ++i) tmp[i] = s[i] + h * k3[i];
            for (std::size_t j = 0; j < n; ++j) k4[j] = F(j, x + h, tmp);
            for (std::size_t i = 0; i < n; ++i)
                out[i] = s[i] + h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]);
            return out;
        };
        const long double dir = (x1 > x0) ? 1.0L : -1.0L;
        const long double total = std::fabs(x1 - x0);
        long double h = dir * total / 64;
        long double x = x0;
        std::vector<long double> s = y0;
        long double remain = total;
        int steps = 0;
        while (remain > 0) {
            if (++steps > 200000) {
                restore();
                throw std::runtime_error("odesysn: passos demais — solucao pode ser rigida ou divergente no intervalo");
            }
            if (std::fabs(h) > remain) h = dir * remain;
            const std::vector<long double> s1 = rk4(x, s, h);
            const std::vector<long double> sm = rk4(x, s, h / 2);
            const std::vector<long double> s2 = rk4(x + h / 2, sm, h / 2);
            long double ratio = 0;
            bool ok = true;
            for (std::size_t i = 0; i < n; ++i) {
                if (!std::isfinite(s1[i]) || !std::isfinite(s2[i])) {
                    restore();
                    throw std::runtime_error("odesysn: solucao diverge no intervalo (valor nao-finito)");
                }
                const long double err = std::fabs(s2[i] - s1[i]) / 15;
                const long double tol = odeTol(s[i], s2[i]);
                if (err > tol) ok = false;
                if (tol > 0) ratio = std::max(ratio, err / tol);
            }
            long double fac = 5.0L;
            if (ratio > 0) {
                fac = 0.9L * std::pow(1.0L / ratio, 0.2L);
                if (fac > 5.0L) fac = 5.0L;
                if (fac < 0.2L) fac = 0.2L;
            }
            if (ok) {
                x += h;
                for (std::size_t i = 0; i < n; ++i) s[i] = s2[i] + (s2[i] - s1[i]) / 15;
                remain -= std::fabs(h);
            }
            h *= fac;
            if (std::fabs(h) < odeHMin(x)) {
                restore();
                throw std::runtime_error("odesysn: passo muito pequeno — solucao pode ter singularidade no intervalo");
            }
        }
        restore();
        return s;
    }

    // odeSysLinSolve(A, n, x0, y0, x1): PVI linear homogêneo de
    // coeficientes constantes y' = A·y, y(x0) = y0 (A real n x n,
    // 1 <= n <= 16) — forma fechada y(x1) = expm(A·(x1−x0))·y0.
    // Frente integração geral + EDOs simbólicas (rank 3), parte 1
    // (11/12/2026, fase do dia): a exponencial de matriz por
    // escala-e-quadratura em complex<long double> — escala B = A·dt
    // pela norma-infinito até ||B||∞/2^s ≤ 0,5, soma de Taylor até o
    // termo ficar abaixo de 1e-21·escala (teto de 80 termos) e s
    // quadrados sucessivos. Cobre autovalores complexos e matrizes
    // defeituosas/bloco de Jordan (onde a diagonalização por
    // autovetores falha) sem decomposição espectral. Entrada real ⇒
    // resultado real: parte imaginária residual acima de
    // 1e-9·(1+|re|) é erro claro; valor não-finito (dt grande com
    // autovalor positivo) também. x1 == x0 devolve y0; x1 < x0 usa
    // dt negativo na mesma forma fechada.
    std::vector<long double> odeSysLinCore(const std::vector<long double>& A, int n,
                                           long double x0,
                                           const std::vector<long double>& y0,
                                           long double x1, const std::string& tag,
                                           int nmax) {
        using CL = std::complex<long double>;
        if (n < 1 || n > nmax || static_cast<int>(A.size()) != n * n ||
            static_cast<int>(y0.size()) != n)
            throw std::runtime_error(tag + ": dimensao fora do limite suportado");
        if (!std::isfinite(x0) || !std::isfinite(x1))
            throw std::runtime_error((tag + ": x0 e x1 devem ser finitos"));
        for (long double v : A)
            if (!std::isfinite(v))
                throw std::runtime_error((tag + ": elementos de A devem ser finitos"));
        for (long double v : y0)
            if (!std::isfinite(v))
                throw std::runtime_error((tag + ": condicoes iniciais devem ser finitas"));
        const long double dt = x1 - x0;
        if (dt == 0) return y0;
        const std::size_t N = static_cast<std::size_t>(n);
        // B = A·dt (complexo, parte imaginaria 0 na entrada).
        std::vector<CL> B(N * N);
        long double norm = 0;
        for (std::size_t i = 0; i < N; ++i) {
            long double row = 0;
            for (std::size_t j = 0; j < N; ++j) {
                const long double v = A[i * N + j] * dt;
                if (!std::isfinite(v))
                    throw std::runtime_error((tag + ": solucao diverge no intervalo (valor nao-finito)"));
                B[i * N + j] = CL(v, 0);
                row += std::fabs(v);
            }
            if (row > norm) norm = row;
        }
        // Escala: s quadrados bastam para ||B||/2^s <= 0,5.
        int s = 0;
        if (norm > 0.5L) {
            const long double lg = std::log2(norm / 0.5L);
            if (!(lg < 200.0L))
                throw std::runtime_error((tag + ": solucao diverge no intervalo (valor nao-finito)"));
            s = static_cast<int>(std::ceil(lg));
        }
        const long double scale = std::ldexp(1.0L, -s);
        std::vector<CL> Bs(N * N);
        for (std::size_t i = 0; i < N * N; ++i) Bs[i] = B[i] * scale;
        auto mul = [&](const std::vector<CL>& X, const std::vector<CL>& Y) {
            std::vector<CL> R(N * N, CL(0, 0));
            for (std::size_t i = 0; i < N; ++i)
                for (std::size_t k = 0; k < N; ++k) {
                    const CL xik = X[i * N + k];
                    if (xik == CL(0, 0)) continue;
                    for (std::size_t j = 0; j < N; ++j)
                        R[i * N + j] += xik * Y[k * N + j];
                }
            return R;
        };
        // Taylor: E = I + Bs + Bs^2/2! + ... ate o termo sumir.
        std::vector<CL> E(N * N, CL(0, 0)), T(N * N, CL(0, 0));
        for (std::size_t i = 0; i < N; ++i) { E[i * N + i] = CL(1, 0); T[i * N + i] = CL(1, 0); }
        for (int j = 1; j <= 80; ++j) {
            T = mul(T, Bs);
            const long double inv = 1.0L / j;
            long double tmax = 0;
            for (std::size_t i = 0; i < N * N; ++i) {
                T[i] *= inv;
                const long double m = std::abs(T[i]);
                if (m > tmax) tmax = m;
            }
            long double emax = 0;
            for (std::size_t i = 0; i < N * N; ++i) {
                E[i] += T[i];
                const long double m = std::abs(E[i]);
                if (m > emax) emax = m;
            }
            if (!std::isfinite(emax))
                throw std::runtime_error((tag + ": solucao diverge no intervalo (valor nao-finito)"));
            if (tmax <= 1e-21L * (1.0L + emax)) break;
        }
        for (int i = 0; i < s; ++i) E = mul(E, E);
        // y(x1) = E·y0; parte real e o resultado (entrada real).
        std::vector<long double> out(N);
        for (std::size_t i = 0; i < N; ++i) {
            CL acc(0, 0);
            for (std::size_t j = 0; j < N; ++j)
                acc += E[i * N + j] * CL(y0[j], 0);
            if (!std::isfinite(acc.real()) || !std::isfinite(acc.imag()) ||
                std::fabs(acc.imag()) > 1e-9L * (1.0L + std::fabs(acc.real())))
                throw std::runtime_error((tag + ": solucao diverge no intervalo (valor nao-finito)"));
            out[i] = acc.real();
        }
        return out;
    }

    // odeSysLinSolve(A, n, x0, y0, x1): fachada publica do nucleo
    // (A em double, como vem do literal mat(...); n <= 16).
    std::vector<long double> odeSysLinSolve(const std::vector<double>& A, int n,
                                            long double x0,
                                            const std::vector<long double>& y0,
                                            long double x1) {
        std::vector<long double> AL(A.size());
        for (std::size_t i = 0; i < A.size(); ++i) AL[i] = static_cast<long double>(A[i]);
        return odeSysLinCore(AL, n, x0, y0, x1, "odesyslin", 16);
    }

    // ---------- limite de f(x) quando x -> a (backlog item 7, parte 1) ----------
    // limitSeq(F, a, s): limite unilateral de F(x) quando x -> a pelo lado
    // s (+1 direita, -1 esquerda), a finito. F avalia em long double
    // (evalL). Sequencia geometrica h_k = h0 * 2^-k (h0 = 0.1*max(1,|a|))
    // com dois aceleradores: extrapolacao de Richardson (tabela de
    // Neville completa em h, em long double) e Aitken (delta^2) na
    // sequencia crua — o Aitken cobre convergencia geometrica nao
    // analitica em h (ex.: sqrt(x) em 0+, v_k ~ 2^-k/2) e o Richardson
    // cobre o caso analitico (sin(x)/x) — mais um ajuste logaritmico
    // v_k = L + c/(k+a) para convergencia ~1/ln(1/h) (ex.: ln(2x)/ln(x)
    // em inf), que nenhum dos dois acelera. A diagonal de Neville tem um
    // piso de ruido (o cancelamento em f(a+h) cresce quando h cai), por
    // isso o motor guarda a MELHOR diagonal (menor |diag_k-diag_{k-1}|)
    // e para quando o erro volta a crescer 20x: devolver a cauda ruidosa
    // seria pior que a melhor diagonal (ex.: (1-cos x)/x^2 virava 0
    // quando cos(h) arredondava para 1). Aceita quando duas estimativas
    // sucessivas do mesmo metodo concordam a 1e-13 relativo, ou quando
    // a sequencia crua estabiliza (os 3 ultimos valores concordam — nao
    // basta 2, a cauda corrompida estabiliza em 0), ou quando |v_k|
    // decai como O(h) ate ~1e-12 (caso x*sin(1/x) -> 0). Lanca erro
    // claro quando os valores crescem como 1/h (limite infinito),
    // quando nao ha valores finitos do lado (f nao definida la) ou
    // quando nada converge em 40 pontos (ex.: sin(1/x) em 0). limitAt
    // junta os dois lados (s = 0) e exige acordo a 1e-10 relativo;
    // limitInf usa t = 1/x -> 0+ (x -> +inf) ou t = -1/x -> 0+
    // (x -> -inf), mesmo motor unilateral.
    // limitSeqT<X>: o mesmo motor, templado no tipo de x (double no padrao,
    // long double no preciso — item 9, parte 6): no preciso, x = a + s*h
    // e calculado em long double (sem o piso de ulp(a) do double), a
    // tolerancia de aceite e tolRel (1e-17 no preciso, 1e-13 no padrao),
    // o piso de deteccao de limite 0 e zeroTol e vao ate kMax pontos
    // (60 no preciso, h ate ~1e-19; 46 no padrao). Os pisos de fallback
    // da melhor diagonal (1e-11 em h, 1e-9 em w) ficam iguais nos dois
    // modos: sao o piso de ruido do cancelamento em f(a+h), que nao some
    // no preciso (ex.: (1-cos x)/x^2). O acordo bilateral de limitAt
    // tambem aperta no preciso (1e-13 em vez de 1e-10) — nao mais que
    // isso, porque os dois lados carregam o mesmo piso de ruido.
    template <typename X>
    long double limitSeqT(const std::function<long double(X)>& F, X a, int s, const char* ctx,
                          long double tolRel, long double zeroTol, int kMax) {
        const long double h0 = 0.1L * std::max(1.0L, std::fabs(static_cast<long double>(a)));
        std::vector<long double> hs, vs, ws;
        std::vector<int> ks;  // indice k de cada valor aceito (p/ o ajuste log)
        hs.reserve(kMax + 1); vs.reserve(kMax + 1); ks.reserve(kMax + 1);
        // Segunda tabela de Neville em w = 1/ln(1/h) (so quando h0 < 1,
        // para w ficar em (0,1) e tender a 0): cobre convergencia
        // logaritmica em que v e analitica em 1/ln(1/h), ex.:
        // (ln x)^2/(ln 2x)^2 em inf = 1/(1+ln2*w)^2.
        const bool useW = h0 < 1.0L;
        if (useW) ws.reserve(kMax + 1);
        long double prevDiag = 0, prevDiagErr = 1e300L;  // Richardson em h
        long double bestDiag = 0, bestDiagErr = 1e300L;
        long double prevAit = 0, prevAitErr = 1e300L;    // Aitken
        long double prevLog = 0, prevLogErr = 1e300L;    // ajuste logaritmico
        long double prevDiagW = 0, prevDiagWErr = 1e300L;  // Richardson em w
        long double bestDiagW = 0, bestDiagWErr = 1e300L;
        bool wDone = false;  // tabela em w explodiu: nao tentar mais
        bool haveDiag = false, haveAit = false, haveLog = false, haveDiagW = false;
        auto tol = [&](long double L) { return tolRel * (1.0L + std::fabs(L)); };
        // Diagonal de Neville (extrapolacao a 0) nos nos xs, valores vs.
        auto nevDiag = [&](const std::vector<long double>& xs) {
            std::vector<long double> col = vs;
            const std::size_t n = vs.size();
            for (std::size_t c = 1; c < n; ++c)
                for (std::size_t i = n - 1; i >= c; --i)
                    col[i] = (xs[i - c] * col[i] - xs[i] * col[i - 1]) / (xs[i - c] - xs[i]);
            return col[n - 1];
        };
        for (int k = 0; k <= kMax; ++k) {
            const long double h = h0 * std::pow(0.5L, k);
            const X x = a + static_cast<X>(s) * h;
            if (x == a) break;  // h ja nao desloca a em X
            const long double fv = F(x);
            if (!std::isfinite(fv)) continue;  // ponto fora do dominio: pula
            hs.push_back(h); vs.push_back(fv); ks.push_back(k);
            if (useW) ws.push_back(1.0L / std::log(1.0L / h));
            const std::size_t n = vs.size();
            // Crescimento ~1/h (ou mais rapido) por 3 passos: limite infinito.
            if (n >= 3) {
                const long double m0 = std::fabs(vs[n - 3]), m1 = std::fabs(vs[n - 2]), m2 = std::fabs(vs[n - 1]);
                if (m2 > 1e6L && m1 > 0 && m2 >= 1.3L * m1 && m1 >= 1.3L * m0)
                    throw std::runtime_error(std::string(ctx) + ": limite infinito");
            }
            // Sequencia calma (valores nao crescendo): numa sequencia
            // convergente |v_k|/|v_{k-1}| -> 1 (ou menos, se L = 0); uma
            // divergente como 1/sqrt(x) cresce 1.41x por passo. As
            // aceitacoes por extrapolacao exigem calma, senao uma
            // diagonal pode concordar por acidente com o limite errado.
            const bool calm = n < 2 || std::fabs(vs[n - 1]) < 1.2L * std::fabs(vs[n - 2]);
            // --- Richardson: tabela de Neville completa sobre os n pontos.
            const long double diag = nevDiag(hs);
            if (haveDiag) {
                const long double err = std::fabs(diag - prevDiag);
                if (err < bestDiagErr) { bestDiagErr = err; bestDiag = diag; }
                // Aceita so com a sequencia calma (ver acima).
                if (calm && err <= tol(diag) && prevDiagErr <= tol(prevDiag)) return diag;
                // O erro voltou a crescer 20x apos o piso: a cauda so piora.
                if (calm && n >= 8 && err > 20.0L * bestDiagErr) {
                    if (bestDiagErr <= 1e-11L * (1.0L + std::fabs(bestDiag))) return bestDiag;
                    break;
                }
                prevDiagErr = err;
            }
            prevDiag = diag; haveDiag = true;
            // --- Aitken (delta^2) na sequencia crua. So vale quando as
            // diferencas estao encolhendo: numa sequencia geometrica
            // DIVERGENTE (ex.: 1/x em 0+, v_k ~ 2^k) a formula devolveria
            // formalmente 0 — o mesmo valor que daria se convergisse.
            if (n >= 3) {
                const long double d1 = vs[n - 1] - vs[n - 2], d0 = vs[n - 2] - vs[n - 3];
                const long double den = d1 - d0;
                if (std::fabs(d1) <= 0.99L * std::fabs(d0) && den != 0.0L &&
                    std::fabs(den) > 1e-30L * (1.0L + std::fabs(vs[n - 1]))) {
                    const long double ait = vs[n - 1] - d1 * d1 / den;
                    if (std::fabs(ait) < 1e300L) {
                        if (haveAit) {
                            const long double err = std::fabs(ait - prevAit);
                            if (err <= tol(ait) && prevAitErr <= tol(prevAit)) return ait;
                            prevAitErr = err;
                        }
                        prevAit = ait; haveAit = true;
                    }
                }
            }
            // --- Ajuste logaritmico: v_k = L + c/(k+a) (convergencia
            // ~1/ln(1/h), ex.: ln(2x)/ln(x) em inf, onde o espacamento
            // em ln(1/h) e linear em k e nem Richardson nem Aitken
            // aceleram). De 3 valores consecutivos (k em sequencia, sem
            // ponto pulado) sai L exato para esse modelo: com
            // S = d1/d0 = (u-2)/u, u = k+a, L = v_k + d1*(u-1). Aceita
            // quando duas estimativas sucessivas concordam (mesma regra
            // dos outros metodos); fora do modelo, L_k tende a L na
            // velocidade da sequencia crua, sem falso positivo.
            if (n >= 3 && ks[n - 1] == ks[n - 2] + 1 && ks[n - 2] == ks[n - 3] + 1) {
                const long double d1 = vs[n - 1] - vs[n - 2], d0 = vs[n - 2] - vs[n - 3];
                if (d0 != 0.0L) {
                    const long double S = d1 / d0;
                    if (S > 0.5L && S < 0.999L) {
                        const long double u = 2.0L / (1.0L - S);
                        const long double lg = vs[n - 1] + d1 * (u - 1.0L);
                        if (std::fabs(lg) < 1e300L) {
                            if (haveLog) {
                                const long double err = std::fabs(lg - prevLog);
                                if (err <= tol(lg) && prevLogErr <= tol(prevLog)) return lg;
                                prevLogErr = err;
                            }
                            prevLog = lg; haveLog = true;
                        }
                    }
                }
            }
            // --- Richardson em w = 1/ln(1/h). So a partir de k >= 10:
            // os casos analiticos ja convergiram pelo Richardson em h ou
            // pelo Aitken ate la; o que resta e convergencia logaritmica,
            // onde v e analitica em w (ex.: (ln x)^2/(ln 2x)^2 em inf).
            // Mesma regra de aceite (duas concordancias + sequencia calma).
            if (useW && !wDone && k >= 10) {
                const long double diagW = nevDiag(ws);
                if (haveDiagW) {
                    const long double err = std::fabs(diagW - prevDiagW);
                    if (err < bestDiagWErr) { bestDiagWErr = err; bestDiagW = diagW; }
                    if (calm && err <= tol(diagW) && prevDiagWErr <= tol(prevDiagW))
                        return diagW;
                    // Nos de w se aglomeram perto de 0: apos o piso, o
                    // erro explode (pesos de Lagrange); devolve a melhor
                    // diagonal em vez da cauda (mesma ideia da tabela em h).
                    // Se a melhor nao basta, abandona so a tabela em w —
                    // os outros metodos continuam.
                    if (calm && err > 20.0L * bestDiagWErr) {
                        if (bestDiagWErr <= 1e-9L * (1.0L + std::fabs(bestDiagW)))
                            return bestDiagW;
                        wDone = true;
                    }
                    prevDiagWErr = err;
                }
                prevDiagW = diagW; haveDiagW = true;
            }
            // --- Sequencia crua estabilizou (os 3 ultimos concordam).
            if (n >= 3) {
                const long double e1 = std::fabs(vs[n - 1] - vs[n - 2]);
                const long double e0 = std::fabs(vs[n - 2] - vs[n - 3]);
                const long double e2 = std::fabs(vs[n - 1] - vs[n - 3]);
                if (e1 <= tol(vs[n - 1]) && e0 <= tol(vs[n - 2]) && e2 <= tol(vs[n - 1]))
                    return vs[n - 1];
                // Decai como O(h) ate ~zeroTol: limite 0 (ex.: x*sin(1/x)).
                if (std::fabs(vs[n - 1]) <= zeroTol && std::fabs(vs[n - 2]) <= 2.5L * zeroTol &&
                    std::fabs(vs[n - 3]) <= 6.0L * zeroTol)
                    return vs[n - 1];
            }
        }
        if (vs.empty())
            throw std::runtime_error(std::string(ctx) + ": funcao nao definida deste lado de a");
        const std::size_t n = vs.size();
        const bool calmEnd = n < 2 || std::fabs(vs[n - 1]) < 1.2L * std::fabs(vs[n - 2]);
        if (calmEnd && bestDiagErr <= 1e-11L * (1.0L + std::fabs(bestDiag))) return bestDiag;
        throw std::runtime_error(std::string(ctx) + ": limite nao existe ou nao converge");
    }
    // Caminho padrao (double): mesmos parametros de sempre (tol 1e-13,
    // piso de zero 1e-13, 46 pontos) — bit-identico ao pre-rodada.
    double limitSeq(const std::function<long double(double)>& F, double a, int s, const char* ctx) {
        return static_cast<double>(limitSeqT<double>(F, a, s, ctx, 1e-13L, 1e-13L, 46));
    }
    // Caminho preciso (long double, item 9 parte 6): x em long double,
    // tol 1e-17, piso de zero 1e-17, 60 pontos.
    long double limitSeqL(const std::function<long double(long double)>& F, long double a, int s, const char* ctx) {
        return limitSeqT<long double>(F, a, s, ctx, 1e-17L, 1e-17L, 60);
    }
    double limitOneSided(Id f, double a, int s) {
        const double saved = xv;
        const long double savedL = xvl;
        auto F = [&](double x) { xv = x; xvl = static_cast<long double>(x); return evalL(f); };
        try {
            const double r = limitSeq(F, a, s, "limit");
            xv = saved; xvl = savedL;
            return r;
        } catch (...) { xv = saved; xvl = savedL; throw; }
    }
    long double limitOneSidedL(Id f, long double a, int s) {
        const double saved = xv;
        const long double savedL = xvl;
        auto F = [&](long double x) { xv = static_cast<double>(x); xvl = x; return evalL(f); };
        try {
            const long double r = limitSeqL(F, a, s, "limit");
            xv = saved; xvl = savedL;
            return r;
        } catch (...) { xv = saved; xvl = savedL; throw; }
    }
    double limitAt(Id f, double a, int side) {
        if (!t[f].hasX) return eval(f);  // constante: o limite e ela mesma
        if (side != 0) return limitOneSided(f, a, side);
        const double lp = limitOneSided(f, a, +1);
        const double lm = limitOneSided(f, a, -1);
        const long double d = std::fabs(static_cast<long double>(lp) - lm);
        if (d > 1e-10L * (1.0L + std::max(std::fabs(static_cast<long double>(lp)),
                                           std::fabs(static_cast<long double>(lm)))))
            throw std::runtime_error("limit: limites laterais diferem");
        return 0.5 * (lp + lm);
    }
    // Variante precisa de limitAt (item 9, parte 6): laterais em long
    // double, acordo bilateral a 1e-13 relativo (1000x mais apertado
    // que o padrao; nao 1e-16, porque os dois lados carregam o piso de
    // ruido do cancelamento em f(a+h) — ex.: (1-cos x)/x^2).
    long double limitAtL(Id f, long double a, int side) {
        if (!t[f].hasX) return evalL(f);
        if (side != 0) return limitOneSidedL(f, a, side);
        const long double lp = limitOneSidedL(f, a, +1);
        const long double lm = limitOneSidedL(f, a, -1);
        const long double d = std::fabs(lp - lm);
        if (d > 1e-13L * (1.0L + std::max(std::fabs(lp), std::fabs(lm))))
            throw std::runtime_error("limit: limites laterais diferem");
        return 0.5L * (lp + lm);
    }
    double limitInf(Id f, int sgn) {
        if (!t[f].hasX) return eval(f);
        const double saved = xv;
        const long double savedL = xvl;
        auto G = [&](double t) {
            const long double v = static_cast<long double>(sgn) / static_cast<long double>(t);
            xv = static_cast<double>(v); xvl = v;
            return evalL(f);
        };
        try {
            const double r = limitSeq(G, 0.0, +1, "limit");
            xv = saved; xvl = savedL;
            return r;
        } catch (...) { xv = saved; xvl = savedL; throw; }
    }
    // Variante precisa de limitInf (item 9, parte 6): t = 1/x em long
    // double (x = sgn/t tambem), mesmo motor unilateral preciso.
    long double limitInfL(Id f, int sgn) {
        if (!t[f].hasX) return evalL(f);
        const double saved = xv;
        const long double savedL = xvl;
        auto G = [&](long double t) {
            const long double v = static_cast<long double>(sgn) / t;
            xv = static_cast<double>(v); xvl = v;
            return evalL(f);
        };
        try {
            const long double r = limitSeqL(G, 0.0L, +1, "limit");
            xv = saved; xvl = savedL;
            return r;
        } catch (...) { xv = saved; xvl = savedL; throw; }
    }

    // Extrapolacao curta para o limite da derivada em a (segunda chance
    // do taylorCoef, quando o motor de limites nao converge): avalia r
    // em a + s*h_j (h_j = 0.1*2^-j, j = 0..9) em long double e extrapola
    // a 0 com a tabela de Neville em h, guardando a melhor diagonal.
    // Tolerancia 1e-6, nao 1e-13: a derivada simbolica de ordem alta tem
    // cancelamento forte (termos ~1/h^(k+2)), entao o piso de ruido fica
    // perto de 1e-7 — exigir 1e-13 aqui seria pedir o impossivel. So
    // vale quando a melhor diagonal e estavel; polo e laterais que
    // diferem continuam dando erro claro (a concordancia bilateral e
    // checada no chamador).
    long double taylorLimSide(Id r, double a, int s) {
        // h0 maior que o do motor de limites (0.5 em vez de 0.1): a
        // derivada de ordem alta cancela muito mais (~1/h^(k+2)), entao
        // comecar mais longe reduz o ruido e a tabela de Neville cuida
        // do truncamento.
        const long double h0 = 0.5L * std::max(1.0L, std::fabs(static_cast<long double>(a)));
        std::vector<long double> hs, vs;
        const double saved = xv;
        const long double savedL = xvl;
        long double best = 0, bestErr = 1e300L, prev = 0;
        bool have = false;
        try {
            for (int j = 0; j <= 9; ++j) {
                const long double h = h0 * std::pow(0.5L, j);
                const double x = a + static_cast<double>(s) * static_cast<double>(h);
                if (x == a) break;
                xv = x; xvl = static_cast<long double>(x);
                const long double v = evalL(r);
                if (!std::isfinite(static_cast<double>(v))) continue;
                hs.push_back(h); vs.push_back(v);
                const std::size_t n = vs.size();
                if (n < 2) continue;
                std::vector<long double> col = vs;
                for (std::size_t c = 1; c < n; ++c)
                    for (std::size_t i = n - 1; i >= c; --i)
                        col[i] = (hs[i - c] * col[i] - hs[i] * col[i - 1]) / (hs[i - c] - hs[i]);
                const long double diag = col[n - 1];
                if (have) {
                    const long double err = std::fabs(diag - prev);
                    if (err < bestErr) { bestErr = err; best = diag; }
                }
                prev = diag; have = true;
            }
            xv = saved; xvl = savedL;
        } catch (...) { xv = saved; xvl = savedL; throw; }
        if (bestErr > 1e-6L * (1.0L + std::fabs(best)))
            throw std::runtime_error("taylor: derivada nao converge com precisao suficiente em a");
        return best;
    }

    // ---------- coeficiente de Taylor (backlog item 7, parte 2) ----------
    // taylorCoef(f, a, k) = f^(k)(a) / k!: o k-esimo coeficiente da serie
    // de Taylor de f em torno de a, i.e. f(x) = sum_k c_k (x-a)^k. A
    // derivada k-esima e simbolica (diff, o mesmo de d(f,k)) e avaliada
    // em long double (evalL); se a expressao derivada nao tem valor
    // finito em a (singularidade removivel, ex.: ((1-cos x)/x^2)' em 0),
    // cai no motor de limites (limitAt, parte 1) e, se ele tambem nao
    // convergir na tolerancia fina, na extrapolacao curta acima (piso
    // ~1e-6). Erro claro quando nem o limite existe (polo, laterais que
    // diferem, nao-convergencia).
    double taylorCoef(Id f, double a, int k) {
        Id r = f;
        for (int i = 0; i < k; ++i) r = diff(r);
        const double saved = xv;
        const long double savedL = xvl;
        long double v;
        try {
            xv = a; xvl = static_cast<long double>(a);
            v = evalL(r);
            xv = saved; xvl = savedL;
        } catch (...) { xv = saved; xvl = savedL; throw; }
        if (!std::isfinite(static_cast<double>(v))) {
            try {
                v = static_cast<long double>(limitAt(r, a, 0));
            } catch (...) {
                const long double lp = taylorLimSide(r, a, +1);
                const long double lm = taylorLimSide(r, a, -1);
                const long double d = std::fabs(lp - lm);
                if (d > 1e-6L * (1.0L + std::max(std::fabs(lp), std::fabs(lm))))
                    throw std::runtime_error("taylor: limites laterais da derivada diferem em a");
                v = 0.5L * (lp + lm);
            }
        }
        long double fact = 1.0L;
        for (int i = 2; i <= k; ++i) fact *= static_cast<long double>(i);
        return static_cast<double>(v / fact);
    }

    // Variante precisa de taylorCoef (item 9, parte 10b): o coeficiente
    // sai em long double (sem o cast final para double) e a singularidade
    // removivel na derivada cai no motor de limites preciso (limitAtL,
    // parte 6) em vez do limitAt em double. A avaliacao direta da
    // derivada ja era em long double (evalL) nos dois modos.
    long double taylorCoefL(Id f, long double a, int k) {
        Id r = f;
        for (int i = 0; i < k; ++i) r = diff(r);
        const double saved = xv;
        const long double savedL = xvl;
        long double v;
        try {
            xv = static_cast<double>(a); xvl = a;
            v = evalL(r);
            xv = saved; xvl = savedL;
        } catch (...) { xv = saved; xvl = savedL; throw; }
        if (!std::isfinite(v)) {
            try {
                v = limitAtL(r, a, 0);
            } catch (...) {
                const long double lp = taylorLimSide(r, static_cast<double>(a), +1);
                const long double lm = taylorLimSide(r, static_cast<double>(a), -1);
                const long double d = std::fabs(lp - lm);
                if (d > 1e-6L * (1.0L + std::max(std::fabs(lp), std::fabs(lm))))
                    throw std::runtime_error("taylor: limites laterais da derivada diferem em a");
                v = 0.5L * (lp + lm);
            }
        }
        long double fact = 1.0L;
        for (int i = 2; i <= k; ++i) fact *= static_cast<long double>(i);
        return v / fact;
    }

    // ---------- sistema linear 2x2 (backlog item 4, parte 1) ----------
    // Resolve a1*x + b1*y = c1, a2*x + b2*y = c2 por eliminacao de Gauss
    // com pivoteamento completo (a maior entrada da matriz 2x2 vira o
    // primeiro pivo; a permutacao de colunas e desfeita no fim). A
    // eliminacao roda em long double e o resultado volta como double.
    // k = 1 devolve x, k = 2 devolve y. Erro claro quando o sistema nao
    // tem solucao unica, distinguindo equacoes incompativeis (sem
    // solucao) de dependentes (infinitas solucoes). O limiar de
    // singularidade e relativo (1e-14 da escala dos coeficientes):
    // um sistema quase-singular nao tem solucao confiavel em double.
    double solveLin2(double a1, double b1, double c1, double a2, double b2, double c2, int k) {
        long double A[2][3] = {{a1, b1, c1}, {a2, b2, c2}};
        int perm[2] = {0, 1};  // perm[j] = incognita original da coluna j
        long double scale = 0;
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 3; ++j) scale = std::max(scale, std::abs(A[i][j]));
        if (scale == 0) throw std::runtime_error("lsolve2: sistema sem solucao unica (todos os coeficientes sao zero)");
        const long double tol = 1e-14L * scale;
        // Primeiro pivo: maior |A[i][j]|, i,j em {0,1}.
        int pr = 0, pc = 0;
        long double best = 0;
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j)
                if (std::abs(A[i][j]) > best) { best = std::abs(A[i][j]); pr = i; pc = j; }
        if (best <= tol) {  // matriz de coeficientes nula: 0 = c?
            if (std::abs(A[0][2]) <= tol && std::abs(A[1][2]) <= tol)
                throw std::runtime_error("lsolve2: sistema com infinitas solucoes (equacoes dependentes)");
            throw std::runtime_error("lsolve2: sistema sem solucao (equacoes incompativeis)");
        }
        if (pr == 1) std::swap(A[0], A[1]);
        if (pc == 1) {
            std::swap(A[0][0], A[0][1]);
            std::swap(A[1][0], A[1][1]);
            std::swap(perm[0], perm[1]);
        }
        // Elimina a 2a linha e testa o 2o pivo.
        const long double f = A[1][0] / A[0][0];
        for (int j = 0; j < 3; ++j) A[1][j] -= f * A[0][j];
        if (std::abs(A[1][1]) <= tol) {
            if (std::abs(A[1][2]) <= tol)
                throw std::runtime_error("lsolve2: sistema com infinitas solucoes (equacoes dependentes)");
            throw std::runtime_error("lsolve2: sistema sem solucao (equacoes incompativeis)");
        }
        long double u[2];
        u[1] = A[1][2] / A[1][1];
        u[0] = (A[0][2] - A[0][1] * u[1]) / A[0][0];
        double r[2];
        r[perm[0]] = static_cast<double>(u[0]);
        r[perm[1]] = static_cast<double>(u[1]);
        return r[k - 1];
    }

    // ---------- sistema linear n x n (backlog item 4, parte 2) ----------
    // Eliminação de Gauss com pivoteamento completo em long double
    // (a cada passo o maior |A[i][j]| do subbloco restante vira o pivô,
    // com permutação de linhas e de colunas; a permutação de colunas é
    // desfeita no fim). A é linha a linha (n*n), b tem n entradas; k
    // (1..n) escolhe a incógnita devolvida. n <= 16: acima disso a
    // interface de coeficientes planos fica impraticável. Erro claro
    // quando o sistema não tem solução única, distinguindo equações
    // incompatíveis (sem solução) de dependentes (infinitas soluções);
    // o limiar de singularidade é relativo (1e-14 da escala), como no
    // solveLin2. `who` é o nome da função no CLI, para as mensagens.
    double solveLinN(const std::vector<double>& Ain, const std::vector<double>& bin, int n, int k, const char* who) {
        const int N = n;
        std::vector<long double> A(static_cast<std::size_t>(N) * (N + 1));
        for (int i = 0; i < N; ++i) {
            for (int j = 0; j < N; ++j) A[static_cast<std::size_t>(i) * (N + 1) + j] = Ain[static_cast<std::size_t>(i) * N + j];
            A[static_cast<std::size_t>(i) * (N + 1) + N] = bin[static_cast<std::size_t>(i)];
        }
        std::vector<int> perm(static_cast<std::size_t>(N));
        for (int i = 0; i < N; ++i) perm[static_cast<std::size_t>(i)] = i;
        long double scale = 0;
        for (long double v : A) scale = std::max(scale, std::abs(v));
        const std::string w = who;
        if (scale == 0) throw std::runtime_error(w + ": sistema sem solucao unica (todos os coeficientes sao zero)");
        const long double tol = 1e-14L * scale;
        auto at = [&](int i, int j) -> long double& { return A[static_cast<std::size_t>(i) * (N + 1) + j]; };
        for (int s = 0; s < N; ++s) {
            int pr = s, pc = s;
            long double best = 0;
            for (int i = s; i < N; ++i)
                for (int j = s; j < N; ++j)
                    if (std::abs(at(i, j)) > best) { best = std::abs(at(i, j)); pr = i; pc = j; }
            if (best <= tol) {  // subbloco restante nulo: 0 = rhs?
                for (int i = s; i < N; ++i)
                    if (std::abs(at(i, N)) > tol)
                        throw std::runtime_error(w + ": sistema sem solucao (equacoes incompativeis)");
                throw std::runtime_error(w + ": sistema com infinitas solucoes (equacoes dependentes)");
            }
            if (pr != s) for (int j = s; j <= N; ++j) std::swap(at(pr, j), at(s, j));
            if (pc != s) {
                for (int i = 0; i < N; ++i) std::swap(at(i, pc), at(i, s));
                std::swap(perm[static_cast<std::size_t>(pc)], perm[static_cast<std::size_t>(s)]);
            }
            for (int i = s + 1; i < N; ++i) {
                const long double f = at(i, s) / at(s, s);
                if (f == 0) continue;
                for (int j = s; j <= N; ++j) at(i, j) -= f * at(s, j);
            }
        }
        std::vector<long double> u(static_cast<std::size_t>(N));
        for (int i = N - 1; i >= 0; --i) {
            long double s = at(i, N);
            for (int j = i + 1; j < N; ++j) s -= at(i, j) * u[static_cast<std::size_t>(j)];
            u[static_cast<std::size_t>(i)] = s / at(i, i);
        }
        std::vector<double> r(static_cast<std::size_t>(N));
        for (int j = 0; j < N; ++j) r[static_cast<std::size_t>(perm[static_cast<std::size_t>(j)])] = static_cast<double>(u[static_cast<std::size_t>(j)]);
        return r[static_cast<std::size_t>(k - 1)];
    }

    // ---------- coeficientes de a*x + b*y + c (backlog item 4, parte 5) ----------
    // Extrai (a, b, c) de uma expressao linear em x e y, ou lanca erro
    // quando a expressao nao e linear (x*y, x^2, sin(x), x/y, ...). Nos
    // sem x e sem y ja sao Const (a dobra constante do mk), entao o ramo
    // constante so avalia o valor. Usado por solve2(eq1, eq2[, k]):
    // a equacao LHS=RHS chega como LHS-RHS = 0, e o sistema vira
    // a1*x + b1*y = -c1, a2*x + b2*y = -c2 (solveLinN).
    std::array<double, 3> linCoef2(Id i) {
        const Node nd = t[i];
        if (!nd.hasX && !nd.hasY) return {0.0, 0.0, eval(i)};
        switch (nd.op) {
            case Op::Var: return {1.0, 0.0, 0.0};
            case Op::VarY: return {0.0, 1.0, 0.0};
            case Op::Add: {
                const auto L = linCoef2(nd.a), R = linCoef2(nd.b);
                return {L[0] + R[0], L[1] + R[1], L[2] + R[2]};
            }
            case Op::Sub: {
                const auto L = linCoef2(nd.a), R = linCoef2(nd.b);
                return {L[0] - R[0], L[1] - R[1], L[2] - R[2]};
            }
            case Op::Neg: {
                const auto L = linCoef2(nd.a);
                return {-L[0], -L[1], -L[2]};
            }
            case Op::Mul: {
                if (!t[nd.a].hasX && !t[nd.a].hasY) {
                    const double v = eval(nd.a);
                    const auto R = linCoef2(nd.b);
                    return {v * R[0], v * R[1], v * R[2]};
                }
                if (!t[nd.b].hasX && !t[nd.b].hasY) {
                    const double v = eval(nd.b);
                    const auto L = linCoef2(nd.a);
                    return {v * L[0], v * L[1], v * L[2]};
                }
                throw std::runtime_error("solve2: equacoes devem ser lineares em x e y (produto de variaveis)");
            }
            case Op::Div: {
                if (!t[nd.b].hasX && !t[nd.b].hasY) {
                    const double v = eval(nd.b);
                    if (v == 0.0) throw std::runtime_error("solve2: divisao por zero");
                    const auto L = linCoef2(nd.a);
                    return {L[0] / v, L[1] / v, L[2] / v};
                }
                throw std::runtime_error("solve2: equacoes devem ser lineares em x e y (divisao por variavel)");
            }
            case Op::PowI:
                if (nd.n == 1) return linCoef2(nd.a);
                throw std::runtime_error("solve2: equacoes devem ser lineares em x e y (potencia de variavel)");
            default:
                throw std::runtime_error("solve2: equacoes devem ser lineares em x e y");
        }
    }

    // ---------- determinante n x n (backlog item 5, parte 1) ----------
    // det(A) por eliminacao de Gauss com pivoteamento parcial em long
    // double (trocas de linha contam o sinal; o determinante e o
    // produto dos pivos). Pivo <= 1e-14 * escala -> det = 0 (matriz
    // singular, como deve ser: det de singular e 0, nao erro).
    // n <= 16, como no solveLinN. A chega linha a linha (n*n).
    double detMat(const std::vector<double>& Ain, int n) {
        const int N = n;
        std::vector<long double> A(Ain.begin(), Ain.end());
        long double scale = 0;
        for (long double v : A) scale = std::max(scale, std::abs(v));
        if (scale == 0) return 0.0;
        const long double tol = 1e-14L * scale;
        auto at = [&](int i, int j) -> long double& { return A[static_cast<std::size_t>(i) * N + j]; };
        long double det = 1.0L;
        for (int s = 0; s < N; ++s) {
            int pr = s;
            long double best = std::abs(at(s, s));
            for (int i = s + 1; i < N; ++i)
                if (std::abs(at(i, s)) > best) { best = std::abs(at(i, s)); pr = i; }
            if (best <= tol) return 0.0;
            if (pr != s) {
                for (int j = 0; j < N; ++j) std::swap(at(pr, j), at(s, j));
                det = -det;
            }
            det *= at(s, s);
            for (int i = s + 1; i < N; ++i) {
                const long double f = at(i, s) / at(s, s);
                if (f == 0) continue;
                for (int j = s; j < N; ++j) at(i, j) -= f * at(s, j);
            }
        }
        return static_cast<double>(det);
    }

    // ---------- inversa n x n (backlog item 5, parte 2) ----------
    // invMat(A, n, inv): inversa por Gauss-Jordan com pivoteamento
    // parcial em long double (matriz aumentada [A | I]; a linha do
    // pivo e normalizada e as demais zeradas na coluna, entao o lado
    // direito vira A^-1). Pivo <= 1e-14 * escala -> false (matriz
    // singular, sem inversa — mesmo limiar do detMat). n <= 16, como
    // no detMat. A chega linha a linha (n*n); inv sai linha a linha.
    bool invMat(const std::vector<double>& Ain, int n, std::vector<double>& inv) {
        const int N = n;
        std::vector<long double> A(Ain.begin(), Ain.end());
        std::vector<long double> B(static_cast<std::size_t>(N) * N, 0.0L);
        for (int i = 0; i < N; ++i) B[static_cast<std::size_t>(i) * N + i] = 1.0L;
        long double scale = 0;
        for (long double v : A) scale = std::max(scale, std::abs(v));
        if (scale == 0) return false;
        const long double tol = 1e-14L * scale;
        auto at = [&](int i, int j) -> long double& { return A[static_cast<std::size_t>(i) * N + j]; };
        auto iv = [&](int i, int j) -> long double& { return B[static_cast<std::size_t>(i) * N + j]; };
        for (int s = 0; s < N; ++s) {
            int pr = s;
            long double best = std::abs(at(s, s));
            for (int i = s + 1; i < N; ++i)
                if (std::abs(at(i, s)) > best) { best = std::abs(at(i, s)); pr = i; }
            if (best <= tol) return false;
            if (pr != s) {
                for (int j = 0; j < N; ++j) { std::swap(at(pr, j), at(s, j)); std::swap(iv(pr, j), iv(s, j)); }
            }
            const long double piv = at(s, s);
            for (int j = 0; j < N; ++j) { at(s, j) /= piv; iv(s, j) /= piv; }
            for (int i = 0; i < N; ++i) {
                if (i == s) continue;
                const long double f = at(i, s);
                if (f == 0) continue;
                for (int j = 0; j < N; ++j) { at(i, j) -= f * at(s, j); iv(i, j) -= f * iv(s, j); }
            }
        }
        inv.assign(B.begin(), B.end());
        return true;
    }


    // eigQR(Ain, n, valsC): autovalores complexos de matriz quadrada
    // n>=3 NAO simetrica (frente autovalores, parte 4). Reducao a
    // Hessenberg por Householder (real) + iteracao QR explicita com
    // shift simples complexo (Wilkinson do bloco 2x2 final; shift
    // excepcional a cada 10 iteracoes sem deflacao), tudo em
    // complex<long double>. Deflacao: subdiagonal <= 1e-18*escala
    // relativa aos diagonais vizinhos zera; bloco 2x2 isolado sai
    // pela formula quadratica. Saida ORDENADA: parte real
    // decrescente, desempate imaginaria decrescente (mesma ordem do
    // eigMatC das partes 1-3). Retorno 0 ok | -1 nao convergiu.
    int eigQR(const std::vector<double>& Ain, int n,
              std::vector<std::complex<long double>>& valsC) {
        if (n < 3 || n > 16) return -1;
        const int N = n;
        using CL = std::complex<long double>;
        long double scale = 0;
        for (double v : Ain) scale = std::max(scale, std::abs(static_cast<long double>(v)));
        valsC.clear();
        if (scale == 0) { valsC.assign(static_cast<std::size_t>(N), CL(0, 0)); return 0; }
        std::vector<CL> H(static_cast<std::size_t>(N) * N);
        auto hh = [&](int i, int j) -> CL& { return H[static_cast<std::size_t>(i) * N + j]; };
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j)
                hh(i, j) = CL(static_cast<long double>(Ain[static_cast<std::size_t>(i) * N + j]), 0.0L);
        // Hessenberg (Householder real; a parte imaginaria fica 0)
        for (int k = 0; k < N - 2; ++k) {
            const int m = N - k - 1;
            long double normx = 0;
            for (int i = 0; i < m; ++i) normx += std::norm(hh(k + 1 + i, k));
            normx = std::sqrt(normx);
            if (normx == 0) continue;
            const long double x0 = hh(k + 1, k).real();
            const long double alpha = x0 >= 0 ? -normx : normx;
            std::vector<long double> v(static_cast<std::size_t>(m));
            for (int i = 0; i < m; ++i) v[static_cast<std::size_t>(i)] = hh(k + 1 + i, k).real();
            v[0] -= alpha;
            long double nv = 0;
            for (long double t : v) nv += t * t;
            nv = std::sqrt(nv);
            if (nv == 0) continue;
            for (long double& t : v) t /= nv;
            for (int j = k; j < N; ++j) {
                CL sum = 0;
                for (int i = 0; i < m; ++i) sum += v[static_cast<std::size_t>(i)] * hh(k + 1 + i, j);
                sum *= 2.0L;
                for (int i = 0; i < m; ++i) hh(k + 1 + i, j) -= v[static_cast<std::size_t>(i)] * sum;
            }
            for (int i = 0; i < N; ++i) {
                CL sum = 0;
                for (int j = 0; j < m; ++j) sum += hh(i, k + 1 + j) * v[static_cast<std::size_t>(j)];
                sum *= 2.0L;
                for (int j = 0; j < m; ++j) hh(i, k + 1 + j) -= sum * v[static_cast<std::size_t>(j)];
            }
            hh(k + 1, k) = CL(alpha, 0.0L);
            for (int i = k + 2; i < N; ++i) hh(i, k) = CL(0, 0);
        }
        auto eig2 = [](CL a, CL b, CL c, CL d, CL& r1, CL& r2) {
            const CL mid = (a + d) * 0.5L;
            const CL half = (a - d) * 0.5L;
            const CL disc = std::sqrt(half * half + b * c);
            r1 = mid + disc;
            r2 = mid - disc;
        };
        std::vector<CL> eigs;
        int m = N;
        int since = 0;
        long long total = 0;
        while (m > 0) {
            for (int i = 1; i < m; ++i) {
                const long double tol = 1e-18L * (std::abs(hh(i - 1, i - 1)) + std::abs(hh(i, i))) + 1e-30L;
                if (std::abs(hh(i, i - 1)) <= tol) hh(i, i - 1) = CL(0, 0);
            }
            int l = m - 1;
            while (l > 0 && hh(l, l - 1) != CL(0, 0)) --l;
            if (l == m - 1) {
                eigs.push_back(hh(m - 1, m - 1));
                --m; since = 0; continue;
            }
            if (l == m - 2) {
                CL r1, r2;
                eig2(hh(l, l), hh(l, l + 1), hh(l + 1, l), hh(l + 1, l + 1), r1, r2);
                eigs.push_back(r1); eigs.push_back(r2);
                m -= 2; since = 0; continue;
            }
            if (++total > 20000) return -1;
            ++since;
            CL shift;
            if (since % 10 == 0) {
                // shift excepcional (deterministico): quebra simetria
                shift = hh(m - 1, m - 1) + std::abs(hh(m - 1, m - 2)) + std::abs(hh(m - 2, m - 3));
            } else {
                CL r1, r2;
                eig2(hh(m - 2, m - 2), hh(m - 2, m - 1), hh(m - 1, m - 2), hh(m - 1, m - 1), r1, r2);
                shift = std::abs(r1 - hh(m - 1, m - 1)) <= std::abs(r2 - hh(m - 1, m - 1)) ? r1 : r2;
            }
            const int sz = m - l;
            std::vector<CL> B(static_cast<std::size_t>(sz) * sz);
            auto bb = [&](int i, int j) -> CL& { return B[static_cast<std::size_t>(i) * sz + j]; };
            for (int i = 0; i < sz; ++i)
                for (int j = 0; j < sz; ++j)
                    bb(i, j) = hh(l + i, l + j) - (i == j ? shift : CL(0, 0));
            struct Rot { CL g00, g01, g10, g11; };
            std::vector<Rot> rots;
            for (int k = 0; k < sz - 1; ++k) {
                const CL a = bb(k, k), b = bb(k + 1, k);
                const long double r = std::sqrt(std::norm(a) + std::norm(b));
                Rot rot;
                if (r == 0) { rot = {CL(1,0), CL(0,0), CL(0,0), CL(1,0)}; }
                else {
                    rot.g00 = std::conj(a) / r; rot.g01 = std::conj(b) / r;
                    rot.g10 = -b / r;            rot.g11 = a / r;
                }
                rots.push_back(rot);
                for (int j = k; j < sz; ++j) {
                    const CL bk = bb(k, j), bk1 = bb(k + 1, j);
                    bb(k, j) = rot.g00 * bk + rot.g01 * bk1;
                    bb(k + 1, j) = rot.g10 * bk + rot.g11 * bk1;
                }
            }
            // Hnew = R * Q + shift*I, Q = G0^H G1^H ... (aplicado a direita)
            for (int k = 0; k < sz - 1; ++k) {
                const Rot& rot = rots[static_cast<std::size_t>(k)];
                for (int i = 0; i < sz; ++i) {
                    const CL bk = bb(i, k), bk1 = bb(i, k + 1);
                    bb(i, k) = bk * std::conj(rot.g00) + bk1 * std::conj(rot.g01);
                    bb(i, k + 1) = bk * std::conj(rot.g10) + bk1 * std::conj(rot.g11);
                }
            }
            for (int i = 0; i < sz; ++i)
                for (int j = 0; j < sz; ++j) {
                    CL val = bb(i, j) + (i == j ? shift : CL(0, 0));
                    if (i > j + 1) val = CL(0, 0);
                    hh(l + i, l + j) = val;
                }
        }
        valsC = eigs;
        std::stable_sort(valsC.begin(), valsC.end(), [](const CL& x, const CL& y) {
            return x.real() > y.real();
        });
        // desempate pela imaginaria dentro de grupos de parte real
        // empatada (tol 1e-12*escala): sem o agrupamento, o ruido de
        // 1e-17 entre conjugados inverteria a ordem do par
        {
            long double mxr = 1.0L;
            for (const CL& v : valsC) mxr = std::max(mxr, std::abs(v.real()));
            const long double tolR = 1e-12L * mxr;
            const int nn2 = static_cast<int>(valsC.size());
            int gi = 0;
            while (gi < nn2) {
                int gj = gi + 1;
                while (gj < nn2 && std::abs(valsC[static_cast<std::size_t>(gj)].real() -
                                            valsC[static_cast<std::size_t>(gi)].real()) <= tolR) ++gj;
                std::stable_sort(valsC.begin() + gi, valsC.begin() + gj,
                                 [](const CL& x, const CL& y) { return x.imag() > y.imag(); });
                gi = gj;
            }
        }
        return 0;
    }

    // eigVecQR(Ain, n, lam, vecC): autovetor complexo unitario de
    // (A - lam*I) por eliminacao gaussiana com pivoteamento parcial
    // (coluna livre = 1, demais livres = 0, retro-substituicao).
    // Fase: componente dominante real positiva (molde da parte 3).
    // Retorno 0 ok | -1 erro.
    int eigVecQR(const std::vector<double>& Ain, int n,
                 std::complex<long double> lam,
                 std::vector<std::complex<long double>>& vecC) {
        if (n < 2 || n > 16) return -1;
        const int N = n;
        using CL = std::complex<long double>;
        long double scale = std::abs(lam);
        for (double v : Ain) scale = std::max(scale, std::abs(static_cast<long double>(v)));
        if (scale == 0) scale = 1;
        const long double tol = 1e-12L * scale;
        std::vector<CL> M(static_cast<std::size_t>(N) * N);
        auto mm = [&](int i, int j) -> CL& { return M[static_cast<std::size_t>(i) * N + j]; };
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j)
                mm(i, j) = CL(static_cast<long double>(Ain[static_cast<std::size_t>(i) * N + j]), 0.0L) - (i == j ? lam : CL(0, 0));
        std::vector<int> pivCol(static_cast<std::size_t>(N), -1);
        int r = 0;
        for (int c = 0; c < N && r < N; ++c) {
            int piv = -1;
            long double best = 0;
            for (int i = r; i < N; ++i) {
                const long double av = std::abs(mm(i, c));
                if (av > best) { best = av; piv = i; }
            }
            if (piv < 0 || best <= tol) continue;
            if (piv != r)
                for (int j = 0; j < N; ++j) std::swap(mm(r, j), mm(piv, j));
            const CL pv = mm(r, c);
            for (int i = r + 1; i < N; ++i) {
                const CL f = mm(i, c) / pv;
                if (f == CL(0, 0)) continue;
                for (int j = c; j < N; ++j) mm(i, j) -= f * mm(r, j);
            }
            pivCol[static_cast<std::size_t>(r)] = c;
            ++r;
        }
        std::vector<int> isPiv(static_cast<std::size_t>(N), 0);
        for (int pc : pivCol) if (pc >= 0) isPiv[static_cast<std::size_t>(pc)] = 1;
        int freeCol = -1;
        for (int c = 0; c < N; ++c) if (!isPiv[static_cast<std::size_t>(c)]) { freeCol = c; break; }
        if (freeCol < 0) {
            // posto cheio numericamente: descarta a linha de menor pivo
            int worst = -1;
            long double best = 0;
            for (int i = 0; i < r; ++i) {
                const long double av = std::abs(mm(i, pivCol[static_cast<std::size_t>(i)]));
                if (worst < 0 || av < best) { best = av; worst = i; }
            }
            if (worst < 0) return -1;
            freeCol = pivCol[static_cast<std::size_t>(worst)];
            pivCol[static_cast<std::size_t>(worst)] = -2;
        }
        std::vector<CL> x(static_cast<std::size_t>(N), CL(0, 0));
        x[static_cast<std::size_t>(freeCol)] = CL(1, 0);
        for (int i = r - 1; i >= 0; --i) {
            const int pc = pivCol[static_cast<std::size_t>(i)];
            if (pc < 0) continue;
            CL sum = 0;
            for (int j = pc + 1; j < N; ++j) sum += mm(i, j) * x[static_cast<std::size_t>(j)];
            x[static_cast<std::size_t>(pc)] = -sum / mm(i, pc);
        }
        long double nn = 0;
        for (const CL& v : x) nn += std::norm(v);
        nn = std::sqrt(nn);
        if (nn == 0) return -1;
        for (CL& v : x) v /= nn;
        long double mx = 0;
        for (const CL& v : x) mx = std::max(mx, std::abs(v));
        int dom = 0;
        for (int i = 0; i < N; ++i)
            if (std::abs(x[static_cast<std::size_t>(i)]) >= mx * (1.0L - 1e-12L)) { dom = i; break; }
        const CL dv = x[static_cast<std::size_t>(dom)];
        const CL rot = std::conj(dv) / std::abs(dv);
        for (CL& v : x) v *= rot;
        vecC = x;
        return 0;
    }

    // eigMat(A, n, vals): autovalores reais de matriz quadrada n x n
    // (frente autovalores, parte 1), em ordem DECRESCENTE.
    // n == 2 (geral): raizes de l^2 - tr*l + det = 0 em long double,
    // forma estavel (q = (tr + sign(tr)*sqrt(D))/2; raizes q e det/q);
    // D < 0 -> autovalores complexos nao-conjugados reais: codigo 1.
    // n >= 3: SOMENTE simetrica (assimetria > 1e-12*escala -> codigo
    // 2), via rotacoes de Jacobi ciclicas em long double (escala =
    // max |a_ij|; varreduras ate fora-diagonal <= 1e-18*escala,
    // teto 100). Retorno: 0 ok | 1 complexo (2x2, D<0) | 2 nao
    // simetrica (n>=3) | -1 outro erro (n fora de 2..16). n <= 16
    // como detMat/invMat. Autovetores: parte seguinte da frente.
    int eigMat(const std::vector<double>& Ain, int n, std::vector<double>& vals) {
        if (n < 2 || n > 16) return -1;
        const int N = n;
        auto A = [&](int i, int j) -> long double { return static_cast<long double>(Ain[static_cast<std::size_t>(i) * N + j]); };
        long double scale = 0;
        for (double v : Ain) scale = std::max(scale, std::abs(static_cast<long double>(v)));
        if (scale == 0) { vals.assign(static_cast<std::size_t>(N), 0.0); return 0; }
        if (N == 2) {
            const long double tr = A(0, 0) + A(1, 1);
            const long double det = A(0, 0) * A(1, 1) - A(0, 1) * A(1, 0);
            const long double D = tr * tr - 4.0L * det;
            if (D < 0) return 1;
            const long double sq = std::sqrt(D);
            const long double q = 0.5L * (tr + (tr >= 0 ? sq : -sq));
            long double r1, r2;
            if (q == 0) { r1 = r2 = 0; }
            else { r1 = q; r2 = det / q; }
            if (r2 > r1) std::swap(r1, r2);
            vals = {static_cast<double>(r1), static_cast<double>(r2)};
            return 0;
        }
        bool sym = true;
        for (int i = 0; i < N && sym; ++i)
            for (int j = i + 1; j < N; ++j)
                if (std::abs(A(i, j) - A(j, i)) > 1e-12L * scale) { sym = false; break; }
        if (!sym) {
            // parte 4: n>=3 nao-simetrica via QR (eigQR)
            std::vector<std::complex<long double>> vc;
            const int qcode = eigQR(Ain, N, vc);
            if (qcode != 0) return qcode;
            long double mx = scale;
            for (const auto& v : vc) mx = std::max(mx, std::abs(v));
            for (const auto& v : vc)
                if (std::abs(v.imag()) > 1e-12L * mx) return 1;
            vals.clear();
            for (const auto& v : vc) vals.push_back(static_cast<double>(v.real()));
            std::sort(vals.begin(), vals.end(), [](double a, double b) { return a > b; });
            return 0;
        }
        std::vector<long double> M(Ain.begin(), Ain.end());
        auto m = [&](int i, int j) -> long double& { return M[static_cast<std::size_t>(i) * N + j]; };
        const long double tol = 1e-18L * scale;
        for (int sweep = 0; sweep < 100; ++sweep) {
            long double off = 0;
            for (int i = 0; i < N; ++i)
                for (int j = i + 1; j < N; ++j) off = std::max(off, std::abs(m(i, j)));
            if (off <= tol) break;
            for (int p = 0; p < N; ++p) {
                for (int q = p + 1; q < N; ++q) {
                    const long double apq = m(p, q);
                    if (std::abs(apq) <= tol) continue;
                    const long double app = m(p, p), aqq = m(q, q);
                    const long double tau = (aqq - app) / (2.0L * apq);
                    const long double t = (tau >= 0 ? 1.0L : -1.0L) / (std::abs(tau) + std::sqrt(1.0L + tau * tau));
                    const long double c = 1.0L / std::sqrt(1.0L + t * t);
                    const long double s = t * c;
                    for (int k = 0; k < N; ++k) {
                        const long double mkp = m(k, p), mkq = m(k, q);
                        m(k, p) = c * mkp - s * mkq;
                        m(k, q) = s * mkp + c * mkq;
                    }
                    for (int k = 0; k < N; ++k) {
                        const long double mpk = m(p, k), mqk = m(q, k);
                        m(p, k) = c * mpk - s * mqk;
                        m(q, k) = s * mpk + c * mqk;
                    }
                }
            }
        }
        vals.resize(static_cast<std::size_t>(N));
        for (int i = 0; i < N; ++i) vals[static_cast<std::size_t>(i)] = static_cast<double>(m(i, i));
        std::sort(vals.begin(), vals.end(), [](double a, double b) { return a > b; });
        return 0;
    }

    // eigVecMat(A, n, k, vec): k-esimo autovetor (1..n, na MESMA ordem
    // decrescente dos autovalores do eigMat), normalizado em norma
    // euclidiana 1; convencao de sinal: a componente de maior modulo
    // e positiva (deterministico). Frente autovalores, parte 2.
    // n == 2 (geral): autovalor pela forma estavel do eigMat; vetor de
    // (A - l*I) por linhas: candidatos (a01, l-a00) e (l-a11, a10),
    // fica o de maior norma; ambos nulos (matriz escalar l*I,
    // autovalor duplo) -> e1 = (1, 0). D < 0 -> codigo 1 (complexos).
    // n >= 3: SOMENTE simetrica (mesmo portao do eigMat, codigo 2);
    // rotacoes de Jacobi ciclicas em long double acumulando V
    // (colunas = autovetores), ordenacao decrescente estavel.
    // Retorno: 0 ok | 1 complexo (2x2, D<0) | 2 nao simetrica (n>=3)
    // | -1 outro erro (n fora de 2..16 ou k fora de 1..n).
    int eigVecMat(const std::vector<double>& Ain, int n, int k, std::vector<double>& vec) {
        if (n < 2 || n > 16 || k < 1 || k > n) return -1;
        const int N = n;
        auto A = [&](int i, int j) -> long double { return static_cast<long double>(Ain[static_cast<std::size_t>(i) * N + j]); };
        long double scale = 0;
        for (double v : Ain) scale = std::max(scale, std::abs(static_cast<long double>(v)));
        vec.assign(static_cast<std::size_t>(N), 0.0);
        if (scale == 0) { vec[0] = 1.0; return 0; }  // matriz nula: e1 (λ=0, qualquer vetor serve)
        if (N == 2) {
            std::vector<double> vals;
            const int code = eigMat(Ain, N, vals);
            if (code != 0) return code;
            const long double lam = static_cast<long double>(vals[static_cast<std::size_t>(k - 1)]);
            // candidatos: linhas ortogonais de (A - l*I)
            long double c1x = A(0, 1), c1y = lam - A(0, 0);
            long double c2x = lam - A(1, 1), c2y = A(1, 0);
            const long double n1 = c1x * c1x + c1y * c1y;
            const long double n2 = c2x * c2x + c2y * c2y;
            long double vx, vy;
            if (n1 == 0 && n2 == 0) { vx = 1; vy = 0; }  // λI: autovalor duplo, e1
            else if (n1 >= n2) { vx = c1x; vy = c1y; }
            else { vx = c2x; vy = c2y; }
            const long double nn = std::sqrt(vx * vx + vy * vy);
            vx /= nn; vy /= nn;
            const long double dom = std::abs(vx) >= std::abs(vy) ? vx : vy;
            if (dom < 0) { vx = -vx; vy = -vy; }
            vec = {static_cast<double>(vx), static_cast<double>(vy)};
            return 0;
        }
        bool sym = true;
        for (int i = 0; i < N && sym; ++i)
            for (int j = i + 1; j < N; ++j)
                if (std::abs(A(i, j) - A(j, i)) > 1e-12L * scale) { sym = false; break; }
        if (!sym) {
            // parte 4: via QR + eliminacao em (A - lam*I)
            std::vector<std::complex<long double>> vc;
            const int qcode = eigQR(Ain, N, vc);
            if (qcode != 0) return qcode;
            const std::complex<long double> lam = vc[static_cast<std::size_t>(k - 1)];
            long double mx = scale;
            for (const auto& v : vc) mx = std::max(mx, std::abs(v));
            if (std::abs(lam.imag()) > 1e-12L * mx) return 1;
            std::vector<std::complex<long double>> vcc;
            if (eigVecQR(Ain, N, lam, vcc) != 0) return -1;
            long double immax = 0;
            for (const auto& v : vcc) immax = std::max(immax, std::abs(v.imag()));
            if (immax > 1e-8L) return 1;
            long double nn = 0;
            for (const auto& v : vcc) nn += v.real() * v.real();
            nn = std::sqrt(nn);
            if (nn == 0) return -1;
            long double mm2 = 0;
            for (const auto& v : vcc) mm2 = std::max(mm2, std::abs(v.real()));
            int dom = 0;
            for (int i = 0; i < N; ++i)
                if (std::abs(vcc[static_cast<std::size_t>(i)].real()) >= mm2 * (1.0L - 1e-12L)) { dom = i; break; }
            const long double sgn = vcc[static_cast<std::size_t>(dom)].real() < 0 ? -1.0L : 1.0L;
            for (int i = 0; i < N; ++i)
                vec[static_cast<std::size_t>(i)] = static_cast<double>(sgn * vcc[static_cast<std::size_t>(i)].real() / nn);
            return 0;
        }
        std::vector<long double> M(Ain.begin(), Ain.end());
        std::vector<long double> V(static_cast<std::size_t>(N) * N, 0.0L);
        for (int i = 0; i < N; ++i) V[static_cast<std::size_t>(i) * N + i] = 1.0L;
        auto m = [&](int i, int j) -> long double& { return M[static_cast<std::size_t>(i) * N + j]; };
        auto vv = [&](int i, int j) -> long double& { return V[static_cast<std::size_t>(i) * N + j]; };
        const long double tol = 1e-18L * scale;
        for (int sweep = 0; sweep < 100; ++sweep) {
            long double off = 0;
            for (int i = 0; i < N; ++i)
                for (int j = i + 1; j < N; ++j) off = std::max(off, std::abs(m(i, j)));
            if (off <= tol) break;
            for (int p = 0; p < N; ++p) {
                for (int q = p + 1; q < N; ++q) {
                    const long double apq = m(p, q);
                    if (std::abs(apq) <= tol) continue;
                    const long double app = m(p, p), aqq = m(q, q);
                    const long double tau = (aqq - app) / (2.0L * apq);
                    const long double t = (tau >= 0 ? 1.0L : -1.0L) / (std::abs(tau) + std::sqrt(1.0L + tau * tau));
                    const long double c = 1.0L / std::sqrt(1.0L + t * t);
                    const long double s = t * c;
                    for (int kk2 = 0; kk2 < N; ++kk2) {
                        const long double mkp = m(kk2, p), mkq = m(kk2, q);
                        m(kk2, p) = c * mkp - s * mkq;
                        m(kk2, q) = s * mkp + c * mkq;
                    }
                    for (int kk2 = 0; kk2 < N; ++kk2) {
                        const long double mpk = m(p, kk2), mqk = m(q, kk2);
                        m(p, kk2) = c * mpk - s * mqk;
                        m(q, kk2) = s * mpk + c * mqk;
                    }
                    for (int kk2 = 0; kk2 < N; ++kk2) {
                        const long double vkp = vv(kk2, p), vkq = vv(kk2, q);
                        vv(kk2, p) = c * vkp - s * vkq;
                        vv(kk2, q) = s * vkp + c * vkq;
                    }
                }
            }
        }
        std::vector<int> idx(static_cast<std::size_t>(N));
        for (int i = 0; i < N; ++i) idx[static_cast<std::size_t>(i)] = i;
        std::stable_sort(idx.begin(), idx.end(), [&](int a, int b) { return m(a, a) > m(b, b); });
        const int col = idx[static_cast<std::size_t>(k - 1)];
        long double nn = 0;
        for (int i = 0; i < N; ++i) nn += vv(i, col) * vv(i, col);
        nn = std::sqrt(nn);
        long double maxmag = 0;
        for (int i = 0; i < N; ++i) maxmag = std::max(maxmag, std::abs(vv(i, col)));
        int dom = 0;
        for (int i = 0; i < N; ++i)
            if (std::abs(vv(i, col)) >= maxmag * (1.0L - 1e-12L)) { dom = i; break; }
        const long double sgn = vv(dom, col) < 0 ? -1.0L : 1.0L;
        for (int i = 0; i < N; ++i)
            vec[static_cast<std::size_t>(i)] = static_cast<double>(sgn * vv(i, col) / nn);
        return 0;
    }


    // eigMatC(A, n, valsC): autovalores complexos (frente autovalores,
    // parte 3). Ordem: decrescente por parte real, desempate por
    // parte imaginaria decrescente. n==2 com D<0: par conjugado
    // tr/2 +- i*sqrt(-D)/2 (k=1 Im>0, k=2 Im<0); demais casos reusam
    // o eigMat real (Im=0). n>=3 nao-simetrica segue codigo 2 (QR:
    // parte seguinte). Retorno: 0 ok | 2 nao simetrica | -1 erro.
    int eigMatC(const std::vector<double>& Ain, int n,
                std::vector<std::complex<long double>>& valsC) {
        if (n < 2 || n > 16) return -1;
        if (n == 2) {
            const long double a00 = Ain[0], a01 = Ain[1], a10 = Ain[2], a11 = Ain[3];
            const long double tr = a00 + a11;
            const long double det = a00 * a11 - a01 * a10;
            const long double D = tr * tr - 4.0L * det;
            if (D < 0) {
                const long double re = tr / 2.0L;
                const long double im = std::sqrt(-D) / 2.0L;
                valsC = {std::complex<long double>(re, im),
                         std::complex<long double>(re, -im)};
                return 0;
            }
        }
        if (n >= 3) {
            long double scale = 0;
            for (double v : Ain) scale = std::max(scale, std::abs(static_cast<long double>(v)));
            bool sym = true;
            for (int i = 0; i < n && sym; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (std::abs(static_cast<long double>(Ain[static_cast<std::size_t>(i) * n + j]) -
                                 static_cast<long double>(Ain[static_cast<std::size_t>(j) * n + i])) > 1e-12L * scale) { sym = false; break; }
            if (!sym) return eigQR(Ain, n, valsC);  // parte 4
        }
        std::vector<double> vals;
        const int code = eigMat(Ain, n, vals);
        if (code != 0) return code;
        valsC.clear();
        for (double v : vals) valsC.emplace_back(static_cast<long double>(v), 0.0L);
        return 0;
    }

    // eigVecMatC(A, n, k, vecC): autovetor complexo do k-esimo
    // autovalor (mesma ordem do eigMatC), norma euclidiana 1 (modulos
    // complexos). Fase deterministica: a componente dominante
    // (maior modulo; primeira dentro de 1e-12 relativo do maximo)
    // fica real positiva, girando o vetor pela fase conjugada dela.
    // n==2 D<0: candidatos complexos das linhas de (A-lI), fica o de
    // maior norma; demais casos reusam o eigVecMat real (Im=0).
    // Retorno: 0 ok | 2 nao simetrica | -1 erro.
    int eigVecMatC(const std::vector<double>& Ain, int n, int k,
                   std::vector<std::complex<long double>>& vecC) {
        if (n < 2 || n > 16 || k < 1 || k > n) return -1;
        if (n == 2) {
            const long double a00 = Ain[0], a01 = Ain[1], a10 = Ain[2], a11 = Ain[3];
            const long double tr = a00 + a11;
            const long double det = a00 * a11 - a01 * a10;
            const long double D = tr * tr - 4.0L * det;
            if (D < 0) {
                const long double re = tr / 2.0L;
                const long double im = std::sqrt(-D) / 2.0L;
                const std::complex<long double> lam(re, k == 1 ? im : -im);
                const std::complex<long double> c1x(a01, 0), c1y = lam - a00;
                const std::complex<long double> c2x = lam - a11, c2y(a10, 0);
                const long double n1 = std::norm(c1x) + std::norm(c1y);
                const long double n2 = std::norm(c2x) + std::norm(c2y);
                std::complex<long double> vx, vy;
                if (n1 >= n2) { vx = c1x; vy = c1y; } else { vx = c2x; vy = c2y; }
                const long double nn = std::sqrt(std::norm(vx) + std::norm(vy));
                if (nn == 0) return -1;
                vx /= nn; vy /= nn;
                const long double m0 = std::abs(vx), m1 = std::abs(vy);
                const long double mx = std::max(m0, m1);
                const int dom = (m0 >= mx * (1.0L - 1e-12L)) ? 0 : 1;
                const std::complex<long double> dv = dom == 0 ? vx : vy;
                const std::complex<long double> rot = std::conj(dv) / std::abs(dv);
                vx *= rot; vy *= rot;
                vecC = {vx, vy};
                return 0;
            }
        }
        if (n >= 3) {
            long double scale = 0;
            for (double v : Ain) scale = std::max(scale, std::abs(static_cast<long double>(v)));
            bool sym = true;
            for (int i = 0; i < n && sym; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (std::abs(static_cast<long double>(Ain[static_cast<std::size_t>(i) * n + j]) -
                                 static_cast<long double>(Ain[static_cast<std::size_t>(j) * n + i])) > 1e-12L * scale) { sym = false; break; }
            if (!sym) {
                // parte 4: QR + eliminacao em (A - lam*I)
                std::vector<std::complex<long double>> vc;
                const int qcode = eigQR(Ain, n, vc);
                if (qcode != 0) return qcode;
                return eigVecQR(Ain, n, vc[static_cast<std::size_t>(k - 1)], vecC);
            }
        }
        std::vector<double> vec;
        const int code = eigVecMat(Ain, n, k, vec);
        if (code != 0) return code;
        vecC.clear();
        for (double v : vec) vecC.emplace_back(static_cast<long double>(v), 0.0L);
        return 0;
    }

    // map: 0 nenhum | 1 [base,inf): x=base+s/(1-s) | 2 (-inf,base]: x=base-s/(1-s) | 3 (-inf,inf): x=s/(1-s^2)
    struct Ctx { Id f; int n; double hi, inv, tol; int budget; int map = 0; double base = 0; bool capped = false; int var = 0; double tolScale = 1.0; };  // var: integration variable 0/1/2 = x/y/z (pint, part 3)
    int quadDepth = 0;  // nested quadrature depth (pint inside pint)
    bool containsInt(Id root) const {
        std::vector<Id> st{root};
        std::vector<char> seen(t.size(), 0);
        while (!st.empty()) {
            const Id i = st.back(); st.pop_back();
            if (i >= t.size() || seen[i]) continue;
            seen[i] = 1;
            const Node nd = t[i];
            if (nd.op == Op::Int) return true;
            if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY ||
                nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU ||
                nd.op == Op::Param) continue;
            st.push_back(nd.a);
            if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
                nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min || nd.op == Op::Hyp2F1 || nd.op == Op::CDilog || nd.op == Op::CGammaInc || nd.op == Op::AppellF1 || nd.op == Op::SCHyp2F1)
                st.push_back(nd.b);
            if (nd.op == Op::SHyp2F1)
                for (Id q : symHypParams[static_cast<std::size_t>(nd.n)])
                    st.push_back(q);
            if (nd.op == Op::SCHyp2F1)
                for (Id q : symCHypParams[static_cast<std::size_t>(nd.n)])
                    st.push_back(q);
        }
        return false;
    }

    double g(const Ctx& c, double s) {
        double x = s, w = 1.0;
        if (c.map == 1) { const double u = 1.0 - s; x = c.base + s / u; w = 1.0 / (u * u); }
        else if (c.map == 2) { const double u = 1.0 - s; x = c.base - s / u; w = 1.0 / (u * u); }
        else if (c.map == 3) { const double u = 1.0 - s * s; x = s / u; w = (1.0 + s * s) / (u * u); }
        if (c.var == 0) xv = x; else if (c.var == 1) yv = x; else zv = x;
        const double k = c.n > 1 ? powi(c.hi - s, c.n - 1) * c.inv : 1.0;
        return k * w * eval(c.f);
    }
    std::pair<double, double> gk15(const Ctx& c, double A, double B) {
        const double m = 0.5 * (A + B), h = 0.5 * (B - A);
        const double fc = g(c, m);
        double resg = fc * WG[3], resk = fc * WGK[7];
        for (int j = 0; j < 3; ++j) {
            const int q = 2 * j + 1;
            const double d = h * XGK[q];
            const double s = g(c, m - d) + g(c, m + d);
            resg += WG[j] * s;
            resk += WGK[q] * s;
        }
        for (int j = 0; j < 4; ++j) {
            const int q = 2 * j;
            const double d = h * XGK[q];
            resk += WGK[q] * (g(c, m - d) + g(c, m + d));
        }
        return {resk * h, std::abs(resk - resg) * std::abs(h)};
    }
    double panel(Ctx& c, double A, double B, double k, double err, int depth) {
        if (err <= c.tol) return k;
        if (depth >= 30 || c.budget <= 0) { c.capped = true; return k; }
        --c.budget;
        const double m = 0.5 * (A + B);
        auto [kl, el] = gk15(c, A, m);
        auto [kr, er] = gk15(c, m, B);
        return panel(c, A, m, kl, el, depth + 1) + panel(c, m, B, kr, er, depth + 1);
    }
    // tanh-sinh em [A,B]: aguenta singularidades integráveis nos extremos (1/sqrt(x), ln(x))
    double tanhSinh(const Ctx& c, double A, double B) {
        constexpr double TMAX = 6.5;
        const double L = B - A;
        auto pt = [&](double t) -> double {
            const double e = std::exp(std::numbers::pi * std::abs(std::sinh(t)));
            const double y = L / (1.0 + e);
            const double x = t >= 0 ? B - y : A + y;
            if (x == A || x == B) return 0.0;
            const double v = g(c, x);
            if (!std::isfinite(v)) return 0.0;
            return v * L * std::numbers::pi * std::cosh(t) / (e + 2.0 + 1.0 / e);
        };
        double sum = 0, h = 1.0;
        for (int k = -6; k <= 6; ++k) sum += pt(k * h);
        double I = h * sum, prev = 0;
        for (int level = 1; level <= 7; ++level) {
            h *= 0.5;
            for (double t = h; t <= TMAX; t += 2 * h) sum += pt(t) + pt(-t);
            prev = I;
            I = h * sum;
            if (level >= 3 && std::abs(I - prev) <= std::pow(kTol, 0.75) * std::abs(I) + 1e-300) break;
        }
        return I;
    }
    double runQuad(Ctx& c, double A, double B) {
        auto [k0, e0] = gk15(c, A, B);
        c.tol = c.tolScale * kTol * (1.0 + std::abs(k0));
        double r = panel(c, A, B, k0, e0, 0);
        bool ts = !std::isfinite(r);
        if (!ts && c.capped) {  // singularidade num extremo finito?
            if (c.map == 0) ts = !std::isfinite(g(c, A)) || !std::isfinite(g(c, B));
            else if (c.map != 3) ts = !std::isfinite(g(c, A));  // A=0 corresponde a x = base
        }
        if (ts) {
            const double t = tanhSinh(c, A, B);
            if (std::isfinite(t)) r = t;
        }
        return r;
    }
    double evalInt(Node nd) {
        ++quadDepth;
        struct Guard { EngineBase& e; ~Guard() { --e.quadDepth; } } guard{*this};
        double lo = eval(nd.b), hi = eval(nd.c);
        if (lo == hi) return 0.0;
        const int order = nd.n > 0 ? nd.n : 1;  // n < 0: pint, order 1
        double inv = 1.0;
        for (int k = 2; k < order; ++k) inv /= k;  // 1/(n-1)!
        const double saved = xv;
        const long double savedY = yv, savedZ = zv;
        double r;
        if (std::isinf(lo) || std::isinf(hi)) {  // limites infinitos: so ordem 1
            if (order != 1) r = std::numeric_limits<double>::quiet_NaN();
            else {
                double sign = 1.0;
                if (lo > hi) { std::swap(lo, hi); sign = -1.0; }
                Ctx c{nd.a, 1, 0.0, 1.0, 0.0, quadDepth > 1 ? 1000 : 4000};
                c.var = nd.n < 0 ? -nd.n - 1 : 0;
                // Nested quadrature (part 3): inner-integral noise would
                // stall the outer error estimate, so relax tol per level
                // (outer 10x, deeper 3x in double; precise below).
                if (containsInt(nd.a)) c.tolScale = quadDepth <= 1 ? 10.0 : 3.0;
                double A = 0.0, B = 1.0;
                if (std::isinf(lo) && std::isinf(hi)) { c.map = 3; A = -1.0; }
                else if (std::isinf(hi)) { c.map = 1; c.base = lo; }
                else { c.map = 2; c.base = hi; }
                r = sign * runQuad(c, A, B);
            }
        } else {
            Ctx c{nd.a, order, hi, inv, 0.0, quadDepth > 1 ? 1000 : 4000};
            c.var = nd.n < 0 ? -nd.n - 1 : 0;
            if (containsInt(nd.a)) c.tolScale = quadDepth <= 1 ? 10.0 : 3.0;
            r = runQuad(c, lo, hi);
        }
        xv = saved; yv = savedY; zv = savedZ;
        return r;
    }

    // ---------- quadratura em long double (modo preciso, item 9, parte 1) ----------
    // Espelho da quadratura em double acima, mas com o integrando avaliado
    // por evalL (eps ~1e-19) e tolerancia 1e-17 relativa: Simpson adaptativo
    // (sem tabelas — Gauss-Kronrod em double limitaria a ~1e-16) com
    // orcamento de 200000 avaliacoes, e tanh-sinh em long double para
    // limites infinitos e para singularidade integrável num extremo.
    // Limites infinitos vao direto ao tanh-sinh: o Simpson avalia nos
    // extremos, onde o mapa x = base + s/(1-s) explode.
    struct CtxL { Id f; int n; long double hi, inv, tol; int budget; int map = 0; long double base = 0; bool capped = false; int var = 0; long double tolScale = 1.0L; bool nested = false; };

    long double gL(const CtxL& c, long double s) {
        long double x = s, w = 1.0L;
        if (c.map == 1) { const long double u = 1.0L - s; x = c.base + s / u; w = 1.0L / (u * u); }
        else if (c.map == 2) { const long double u = 1.0L - s; x = c.base - s / u; w = 1.0L / (u * u); }
        else if (c.map == 3) { const long double u = 1.0L - s * s; x = s / u; w = (1.0L + s * s) / (u * u); }
        if (c.var == 0) xvl = x; else if (c.var == 1) yv = x; else zv = x;
        const long double k = c.n > 1 ? powil(c.hi - s, c.n - 1) * c.inv : 1.0L;
        return k * w * evalL(c.f);
    }
    long double simpL(CtxL& c, long double a, long double b, long double fa, long double fb, long double fm,
                      long double whole, long double tol, int depth) {
        if (c.budget <= 0) { c.capped = true; return whole; }
        c.budget -= 2;
        const long double m = 0.5L * (a + b);
        const long double lm = 0.5L * (a + m), rm = 0.5L * (m + b);
        const long double flm = gL(c, lm), frm = gL(c, rm);
        const long double left = (m - a) / 6.0L * (fa + 4.0L * flm + fm);
        const long double right = (b - m) / 6.0L * (fm + 4.0L * frm + fb);
        const long double delta = left + right - whole;
        if (depth <= 0 || std::fabs(delta) <= 15.0L * tol) return left + right + delta / 15.0L;
        return simpL(c, a, m, fa, fm, flm, left, 0.5L * tol, depth - 1) +
               simpL(c, m, b, fm, fb, frm, right, 0.5L * tol, depth - 1);
    }
    long double tanhSinhL(const CtxL& c, long double A, long double B) {
        constexpr long double TMAX = 6.5L;
        const long double L = B - A;
        auto pt = [&](long double t) -> long double {
            const long double e = std::exp(std::numbers::pi_v<long double> * std::fabs(std::sinh(t)));
            const long double y = L / (1.0L + e);
            const long double x = t >= 0 ? B - y : A + y;
            if (x == A || x == B) return 0.0L;
            const long double v = gL(c, x);
            if (!std::isfinite(v)) return 0.0L;
            return v * L * std::numbers::pi_v<long double> * std::cosh(t) / (e + 2.0L + 1.0L / e);
        };
        long double sum = 0, h = 1.0L;
        for (int k = -6; k <= 6; ++k) sum += pt(k * h);
        long double I = h * sum, prev = 0;
        for (int level = 1; level <= 12; ++level) {
            h *= 0.5L;
            for (long double t = h; t <= TMAX; t += 2.0L * h) sum += pt(t) + pt(-t);
            prev = I;
            I = h * sum;
            // so para a partir do nivel 6: a diferenca entre niveis
            // subestima o erro nos primeiros niveis (parava em ~4e-17
            // nos limites infinitos, ex.: int(1/(1+x^2),1,0,inf))
            if (level >= 6 && std::fabs(I - prev) <= 1e-18L * std::fabs(I) + 1e-300L) break;
        }
        return I;
    }
    // Gauss-Kronrod 7/15 in long double, only for nested quadrature
    // (pint inside pint, part 3): adaptive Simpson multiplies its
    // ~100+ evaluations per nesting level (int3 precise took minutes),
    // GK needs ~15-45. Nodes/weights are the double QUADPACK constants
    // widened, so nested precise accuracy is ~1e-15 relative -- still
    // well past the double mode. The 1D precise path is unchanged.
    std::pair<long double, long double> gk15L(const CtxL& c, long double A, long double B) {
        const long double m = 0.5L * (A + B), h = 0.5L * (B - A);
        const long double fc = gL(c, m);
        long double resg = fc * WG[3], resk = fc * WGK[7];
        for (int j = 0; j < 3; ++j) {
            const int q = 2 * j + 1;
            const long double d = h * XGK[q];
            const long double s = gL(c, m - d) + gL(c, m + d);
            resg += WG[j] * s;
            resk += WGK[q] * s;
        }
        for (int j = 0; j < 4; ++j) {
            const int q = 2 * j;
            const long double d = h * XGK[q];
            resk += WGK[q] * (gL(c, m - d) + gL(c, m + d));
        }
        return {resk * h, std::fabs(resk - resg) * std::fabs(h)};
    }
    long double panelL(CtxL& c, long double A, long double B, long double k,
                       long double err, int depth) {
        if (err <= c.tol) return k;
        if (depth >= 30 || c.budget <= 0) { c.capped = true; return k; }
        --c.budget;
        const long double m = 0.5L * (A + B);
        auto [kl, el] = gk15L(c, A, m);
        auto [kr, er] = gk15L(c, m, B);
        return panelL(c, A, m, kl, el, depth + 1) + panelL(c, m, B, kr, er, depth + 1);
    }
    long double runQuadL(CtxL& c, long double A, long double B) {
        if (c.map != 0) return tanhSinhL(c, A, B);  // limites infinitos: so tanh-sinh
        if (c.nested) {
            auto [k0, e0] = gk15L(c, A, B);
            c.tol = c.tolScale * 1e-17L * (1.0L + std::fabs(k0));
            long double r = panelL(c, A, B, k0, e0, 0);
            bool ts = !std::isfinite(r);
            if (!ts && c.capped) ts = !std::isfinite(gL(c, A)) || !std::isfinite(gL(c, B));
            if (ts) {
                const long double t = tanhSinhL(c, A, B);
                if (std::isfinite(t)) r = t;
            }
            return r;
        }
        const long double fa = gL(c, A), fb = gL(c, B), fm = gL(c, 0.5L * (A + B));
        const long double whole = (B - A) / 6.0L * (fa + 4.0L * fm + fb);
        c.tol = c.tolScale * 1e-17L * (1.0L + std::fabs(whole));
        long double r = simpL(c, A, B, fa, fb, fm, whole, c.tol, 30);
        bool ts = !std::isfinite(r);
        if (!ts && c.capped) ts = !std::isfinite(gL(c, A)) || !std::isfinite(gL(c, B));
        if (ts) {
            const long double t = tanhSinhL(c, A, B);
            if (std::isfinite(t)) r = t;
        }
        return r;
    }
    long double evalIntL(Node nd) {
        ++quadDepth;
        struct Guard { EngineBase& e; ~Guard() { --e.quadDepth; } } guard{*this};
        long double lo = evalL(nd.b), hi = evalL(nd.c);
        if (lo == hi) return 0.0L;
        const int order = nd.n > 0 ? nd.n : 1;
        long double inv = 1.0L;
        for (int k = 2; k < order; ++k) inv /= k;  // 1/(n-1)!
        const long double saved = xvl, savedY = yv, savedZ = zv;
        long double r;
        if (!std::isfinite(lo) || !std::isfinite(hi)) {  // limites infinitos: so ordem 1
            if (order != 1) r = std::numeric_limits<long double>::quiet_NaN();
            else {
                long double sign = 1.0L;
                if (lo > hi) { std::swap(lo, hi); sign = -1.0L; }
                CtxL c{nd.a, 1, 0.0L, 1.0L, 0.0L, quadDepth > 1 ? 20000 : 200000};
                c.var = nd.n < 0 ? -nd.n - 1 : 0;
                // Tol ratio per nesting level: inner noise must stay
                // well under the outer error threshold.
                c.nested = containsInt(nd.a) || quadDepth > 1;
                if (containsInt(nd.a)) c.tolScale = quadDepth <= 1 ? 1000.0L : 100.0L;
                else if (quadDepth > 1) c.tolScale = 10.0L;
                long double A = 0.0L, B = 1.0L;
                if (!std::isfinite(lo) && !std::isfinite(hi)) { c.map = 3; A = -1.0L; }
                else if (!std::isfinite(hi)) { c.map = 1; c.base = lo; }
                else { c.map = 2; c.base = hi; }
                r = sign * runQuadL(c, A, B);
            }
        } else {
            CtxL c{nd.a, order, hi, inv, 0.0L, quadDepth > 1 ? 20000 : 200000};
            c.var = nd.n < 0 ? -nd.n - 1 : 0;
            c.nested = containsInt(nd.a) || quadDepth > 1;
            if (containsInt(nd.a)) c.tolScale = quadDepth <= 1 ? 1000.0L : 100.0L;
            else if (quadDepth > 1) c.tolScale = 10.0L;
            r = runQuadL(c, lo, hi);
        }
        xvl = saved; yv = savedY; zv = savedZ;
        return r;
    }
};

}  // namespace
