#pragma once
#include "common.hpp"
#include <deque>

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

// real_pow in long double (same rule as the double version in common.hpp:
// negative base with a fractional exponent of odd denominator).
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
    // Round 638: deterministic arena-growth budget for the
    // first-order dsolve dispatch. dsolve1 arms dsolveArenaCap
    // (0 = disarmed) on entry; mk() sets dsolveBudgetHit once
    // the arena passes it, and the expensive generic primitives
    // (simplifyTree/leanTree/antider) then refuse cheaply, so a
    // pathological refusal path is bounded instead of burning
    // tens of seconds across the thirteen routes. Acceptance
    // stays residual-verified, so a budget cut can only turn a
    // would-be timeout into a refusal, never print a wrong form.
    std::size_t dsolveArenaCap = 0;
    bool dsolveBudgetHit = false;
    bool noFoldConst = false;  // round 694: simplify() parses its argument unfolded
    // Round 638, second budget: simplifyTree/leanTree node
    // visits left in this dispatch (-1 = disarmed). Some
    // refusal paths burn seconds in hash-heavy simplification
    // of large trees while growing the arena slowly, so arena
    // growth alone does not bound them.
    long long dsolveWorkLeft = -1;
    double xv = 0;
    long double xvl = 0;  // x value for evalL (limit engine)
    // Round 1212: derivative registry, moved here from Engine so the
    // evaluators below can see it.  r -> (g,k): r is the symbolic tree
    // of g^(k) built by d(g,k); evaluating r directly cancels
    // catastrophically when g has a removable form at small x
    // (d((sin x - x)/x^3) at 1e-6 gave -83.25 std / -0.0288 precise
    // for 1.67e-8, probe r1193), so eval/evalL route registered
    // nodes through derivValue (direct double-vs-long-double
    // agreement check, Taylor jet when they disagree).
    std::unordered_map<Id, std::pair<Id, int>> dmap;  // r -> (g,k): r = g^(k)
    std::map<std::pair<Id, int>, Id> dnode;           // (g,k) -> node of g^(k)
    std::unordered_set<Id> derivActive;  // derivValue reentrancy guard
    std::unordered_set<Id> derivBases;   // g nodes of registered derivatives (round 1212: int(d(g)) evaluates g at the endpoints, where the same removable cancellation bites)
    std::unordered_map<Id, char> derivNonAnalytic;  // g has abs/floor/pw/max/min
    // Round 943: opt-in per-point memo for evalL.  diff(F) shares
    // subtrees by Id (the arena is a DAG), but evalL walked it as a
    // tree, re-evaluating every shared subtree -- special-function
    // kernels included -- at each of the 4096 acceptance-scan
    // points (int(e^(2x)/cos(x)^3) took 14 s, almost all scan).
    // evalLMemoBegin/End arm a generation-stamped cache keyed by
    // node Id for one fixed evaluation point (xvl/yv/zv/params
    // unchanged inside the bracket); cached values are the exact
    // values evalL computed, so results are bit-identical.  Off by
    // default: every other evalL caller is untouched.
    std::vector<long double> evalLMemoVal;
    std::vector<int> evalLMemoStamp;
    int evalLMemoGen = 0;
    bool evalLMemoOn = false;
    void evalLMemoBegin() {
        if (evalLMemoStamp.size() < t.size()) {
            evalLMemoVal.resize(t.size());
            evalLMemoStamp.resize(t.size(), 0);
        }
        if (++evalLMemoGen == 2147483647) {
            std::fill(evalLMemoStamp.begin(), evalLMemoStamp.end(), 0);
            evalLMemoGen = 1;
        }
        evalLMemoOn = true;
    }
    void evalLMemoEnd() { evalLMemoOn = false; }
    long double yv = 0;  // y value (solve2/ode/ode2; long double: the IVP evaluates f in long double)
    long double ypv = 0;  // y' value (ode2: y'' = f(x,y,y'))
    long double zv = 0;  // z value (odesys: system y'=f1(x,y,z), z'=f2(x,y,z))
    std::array<long double, 16> uv{};  // y1..yn values (odesysn: n x n system, n <= 16)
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
    int boundInfParams = 0;  // parameters bound to +-inf (round 1003)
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
    // Symbolic-order Bessel node (round 594): each Op::SBessel node
    // stores its x-free order tree nu here, indexed by Node::n;
    // Node::a is the z child and Node::v the kind (0 J, 1 Y, 2 I,
    // 3 K). Entries are interned by sbesselNode() up to sameTree
    // equality. Real principal values only (see bessel_ld).
    std::vector<Id> symBesselParams;
    // Symbolic-parameter confluent hypergeometric node (round
    // 596): each Op::SHyp1F1 node stores its two x-free parameter
    // trees (a,b) here, indexed by Node::n; Node::a is the z
    // child. Entries are interned by shyp1Node() up to sameTree
    // equality. Real values only; a pole in b is NaN (hyp1f1_ld).
    std::vector<std::array<Id, 2>> symHyp1Params;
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
        boundInfParams = 0;
        for (long double u : paramVals)
            if (std::isinf(static_cast<double>(u))) ++boundInfParams;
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
    bool hasParam(Id root) const { return paramScan(root, 0); }
    bool hasUnboundParam(Id root) const { return paramScan(root, 1); }
    // Round 1003: does the tree mention a parameter bound to +-inf?
    // The count guard keeps the common path (no infinite binding) at
    // one integer compare -- mul()/dv() call this on every zero
    // annihilation candidate.
    bool hasBoundInfParam(Id root) const {
        return boundInfParams > 0 && paramScan(root, 2);
    }
    // mode: 0 = any parameter, 1 = unbound only, 2 = bound to +-inf
    bool paramScan(Id root, int mode) const {
        std::vector<Id> st{root};
        std::vector<char> seen(t.size(), 0);
        while (!st.empty()) {
            const Id i = st.back(); st.pop_back();
            if (i >= t.size() || seen[i]) continue;
            seen[i] = 1;
            const Node nd = t[i];
            if (nd.op == Op::Param) {
                if (mode == 0) return true;
                if (nd.n < 0 || static_cast<std::size_t>(nd.n) >= paramVals.size())
                    return mode == 1;
                const long double v = paramVals[static_cast<std::size_t>(nd.n)];
                if (mode == 1 && std::isnan(static_cast<double>(v))) return true;
                if (mode == 2 && std::isinf(static_cast<double>(v))) return true;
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
            if (nd.op == Op::SBessel)
                st.push_back(symBesselParams[static_cast<std::size_t>(nd.n)]);
            if (nd.op == Op::SHyp1F1)
                for (Id q : symHyp1Params[static_cast<std::size_t>(nd.n)]) st.push_back(q);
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
            if (nd.op == Op::SBessel)
                st.emplace_back(symBesselParams[static_cast<std::size_t>(nd.n)], mask);
            if (nd.op == Op::SHyp1F1)
                for (Id q : symHyp1Params[static_cast<std::size_t>(nd.n)])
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
    // CLI prints the expression, then a "conditions: ..." line:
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
    int ratClearSuppress = 0;  // round 603: depression inner call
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
                if (nd.op == Op::SBessel)
                    st.push_back(symBesselParams[static_cast<std::size_t>(nd.n)]);
                if (nd.op == Op::SHyp1F1)
                    for (Id q : symHyp1Params[static_cast<std::size_t>(nd.n)]) st.push_back(q);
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
                        return condString({0, f, 0, 0}) + " [value: 0]";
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
                std::snprintf(buf, sizeof buf, " [value: %.15Lg]", v);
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
        if (x.op == Op::SHyp1F1) {
            const auto& px = symHyp1Params[static_cast<std::size_t>(x.n)];
            const auto& py = symHyp1Params[static_cast<std::size_t>(y.n)];
            return sameTree(x.a, y.a, depth + 1) &&
                   sameTree(px[0], py[0], depth + 1) &&
                   sameTree(px[1], py[1], depth + 1);
        }
        if (x.op == Op::SBessel) {
            return sameTree(x.a, y.a, depth + 1) &&
                   sameTree(symBesselParams[static_cast<std::size_t>(x.n)],
                            symBesselParams[static_cast<std::size_t>(y.n)],
                            depth + 1);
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
        if (x.op == Op::SHyp1F1) {
            const auto& px = symHyp1Params[static_cast<std::size_t>(x.n)];
            const auto& py = symHyp1Params[static_cast<std::size_t>(y.n)];
            return sameTreeComm(x.a, y.a, depth + 1) &&
                   sameTreeComm(px[0], py[0], depth + 1) &&
                   sameTreeComm(px[1], py[1], depth + 1);
        }
        if (x.op == Op::SBessel) {
            return x.v == y.v && sameTreeComm(x.a, y.a, depth + 1) &&
                   sameTreeComm(symBesselParams[static_cast<std::size_t>(x.n)],
                                symBesselParams[static_cast<std::size_t>(y.n)],
                                depth + 1);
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
            // Round 614: explicit conditions in x alone (a root
            // change t = sqrt(x) registers x > 0) also display;
            // before, they only fed signClass, which then
            // suppressed the inferred sqrt/fractional-power
            // domain, so the printed form carried no domain.
            if (!hasUnboundParam(c.e) && !t[c.e].hasX &&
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
                    // Round 614: a fractional power of an x-form is
                    // real only on base >= 0 (> 0 if exponent < 0).
                    if (t[nd.a].hasX && t[nd.b].op == Op::Const &&
                        t[nd.b].v != std::floor(t[nd.b].v))
                        addCmp(t[nd.b].v < 0 ? 2 : 1, nd.a);
                    break;
                case Op::SBessel:  // J/I need z >= 0, Y/K need z > 0
                    addCmp(nd.v == 1.0L || nd.v == 3.0L ? 2 : 1, nd.a);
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
            if (nd.op == Op::SBessel)
                st.push_back(symBesselParams[static_cast<std::size_t>(nd.n)]);
            if (nd.op == Op::SHyp1F1)
                for (Id q : symHyp1Params[static_cast<std::size_t>(nd.n)]) st.push_back(q);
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
    // Round 661 (heavy algebraic core, part 4): append-based printing.
    // The old printer built each subtree as its own string and
    // concatenated, so a left-deep sum -- exactly the shape
    // expandPoly builds -- copied the accumulated text at every
    // term: printing was quadratic in the output size (the 155600
    // bytes of expand((a+b+c+d)^30) meant ~400 MB of string
    // copying, the measured bulk of its 65 ms CLI time, while
    // SymEngine expands the same power in ~10 ms in-process).
    // appendString walks the same tree with the same precedence
    // rules and appends into one growing string, so printing is
    // linear and the output is byte-identical.
    // Number printing (round 662): %.15Lg of an integer with
    // |v| < 1e15 is exactly its plain decimal digits (the decimal
    // exponent stays below the precision, so %g never switches to
    // exponent form and no trailing-zero trimming applies). Those
    // -- the bulk of an expanded form's coefficients -- are
    // formatted directly; everything else keeps snprintf, so the
    // output is byte-identical.
    void appendNum(long double v, std::string& out) const {
        if (v == std::floor(v) && std::fabs(v) < 1.0e15L) {
            if (std::signbit(v)) out.push_back('-');
            unsigned long long u =
                static_cast<unsigned long long>(std::fabs(v));
            char buf[24];
            int n = 0;
            do { buf[n++] = static_cast<char>('0' + u % 10); u /= 10; } while (u);
            while (n) out.push_back(buf[--n]);
            return;
        }
        char buf[64];
        std::snprintf(buf, sizeof buf, "%.15Lg", v);
        out += buf;
    }
    // Round 683 (heavy algebraic core, part 26): print a constant
    // that is an exact rational with a non-terminating decimal
    // expansion as a fraction -- 1/9*a^2, not 0.111111111111111*a^2
    // (the lean, readable form; SymEngine prints fractions too).
    // Recognition is ratFromConst's, the same criterion the exact
    // expand path (round 682) already trusts for a leaf constant:
    // p/q with q <= 1e6 within ~1 ulp of the stored value, so a
    // typed 0.333333333333333 and pi/sqrt(2) folds stay decimal.
    // The printer additionally requires the error to be ~1 ulp
    // relative (ratFromConst's tolerance is absolute below 1):
    // a coefficient computed from a typed decimal, like
    // 0.333333333333333^2 landing near 1/9, stays decimal.
    // A terminating decimal (q of the form 2^i*5^j: 0.1, 2.5)
    // is already exact, so round 683 kept it decimal; round 684
    // prints it as a fraction when the fraction is strictly
    // shorter than the decimal rendering (parentheses counted):
    // 1/8, 1/4, 3/8, 1/64, 1/524288 instead of 0.125, 0.25,
    // 0.375, 0.015625, 1.90734863281e-06, while 0.1, 0.5, 2.5
    // and 0.123 stay decimal (shorter or tied). The value is exact
    // either way, so a typed 0.125 printing as 1/8 loses
    // nothing. No new node or Op: the
    // tree is untouched, only Const printing changes (a bound
    // parameter still prints its decimal value via appendNum).
    // Parentheses at prec >= 3 (right of * or /, exponent, power
    // base, under a negation) keep the printed form re-parseable
    // to the same value: a/(1/3), a^(1/3), (1/3)^a -- the last
    // also fixes the old -0.333333333333333^a for a negative
    // fractional base, which re-parsed with the wrong sign.
    // Round 697 (heavy algebraic core, part 40): the fraction
    // printer reaches past q = 1e6. Exact-expand coefficients
    // with larger denominators -- (a/7+b/11)^8, (a/3+b/7)^10 --
    // printed as lossy scientific decimals even though the
    // stored long double is the correctly rounded p/q. Simply
    // raising ratFromConst's cap at the same tolerance would
    // fraction-print almost anything (Dirichlet: some q <= 1e8
    // approximates any double within 2.5e-16 relative), so the
    // large-q branch demands far more: relative error at most
    // ~2 long-double ulps (a correctly rounded p/q is within
    // half an ulp; a double-folded or typed constant is
    // typically ~1e-16 off and stays decimal) and at most
    // 0.0025/(|v| q^2), i.e. ~400x closer than a generic
    // continued-fraction convergent of an irrational
    // (~1/(a |v| q^2) relative, a the next partial quotient),
    // so pi/sqrt(2) folds stay decimal in precise mode too.
    // The exact-expand leaf recognition keeps its q <= 1e6
    // cap; only printing widens, to q <= 4e12 (unit fractions
    // like 1/7^14 and 1/2^40 included). A coefficient that
    // misses the strict test prints decimal exactly as before.
    void appendConst(long double v, int prec, std::string& out) const {
        if (std::isfinite(v) && v != std::floor(v)) {
            Rat r;
            const bool ok =
                ratFromConst(v, r, 4000000000000LL) && r.q > 1 &&
                [&] {
                    // True |v - p/q|, not the long-double
                    // subtraction: fl(p/q) can equal v while
                    // p/q is ~1e-20 away (the final convergent
                    // of a double-folded sqrt(2) at q ~ 2e12),
                    // which would fake err = 0. The fma residual
                    // p - fl(p/q)*q is correctly rounded, so
                    // (v - fl(p/q)) - residual/q recovers the
                    // real error far below one ulp.
                    const long double pq =
                        static_cast<long double>(r.p) /
                        static_cast<long double>(r.q);
                    const long double resid = std::fma(
                        -pq, static_cast<long double>(r.q),
                        static_cast<long double>(r.p));
                    const long double err = std::fabs(
                        (v - pq) -
                        resid / static_cast<long double>(r.q));
                    const long double av = std::fabs(v);
                    if (r.q <= 1000000) return err <= 2.5e-16L * av;
                    const long double q =
                        static_cast<long double>(r.q);
                    return err <= 2.2e-19L * av &&
                           err * q * q <= 0.0025L;
                }();
            if (ok) {
                long long q = r.q;
                while (q % 2 == 0) q /= 2;
                while (q % 5 == 0) q /= 5;
                // Non-terminating (q > 1): the decimal form is
                // lossy, always print the fraction. Terminating:
                // print it only when strictly shorter than the
                // decimal rendering, parentheses included.
                bool frac = q > 1;
                if (!frac) {
                    std::string dec;
                    appendNum(v, dec);
                    const std::size_t flen =
                        std::to_string(r.p).size() + 1 +
                        std::to_string(r.q).size() +
                        (prec >= 3 ? 2 : 0);
                    frac = flen < dec.size();
                }
                if (frac) {
                    if (prec >= 3) out.push_back('(');
                    out += std::to_string(r.p);
                    out.push_back('/');
                    out += std::to_string(r.q);
                    if (prec >= 3) out.push_back(')');
                    return;
                }
            }
        }
        appendNum(v, out);
    }
    std::string toString(Id i) const { return toStringPrec(i, 0); }
    std::string toStringPrec(Id i, int prec) const {
        std::string s;
        s.reserve(128);
        appendString(i, prec, s);
        return s;
    }
    void appendString(Id i, int prec, std::string& out) const {
        const Node nd = t[i];
        int p = -1;
        switch (nd.op) {
            case Op::Add: case Op::Sub: p = 1; break;
            case Op::Mul: case Op::Div: p = 2; break;
            case Op::Neg: p = 3; break;
            case Op::PowI: case Op::Pow: p = 4; break;
            default: break;
        }
        const bool wrap = p >= 0 && p < prec;
        if (wrap) out.push_back('(');
        // Round 681: print an Add/Sub or Mul/Div left spine
        // iteratively. Expanded polynomials build left-deep sum
        // trees, and at the raised 65536-term cap the recursive
        // walk overflowed the stack (~40000 terms segfaulted);
        // the spine walk prints byte-identically (same child
        // precedences: left 1/2, right 2/3) at any depth.
        if (nd.op == Op::Add || nd.op == Op::Sub ||
            nd.op == Op::Mul || nd.op == Op::Div) {
            const bool additive = nd.op == Op::Add || nd.op == Op::Sub;
            // Stack buffer for the common short spine (a term's
            // factor chain); heap only for a genuinely deep sum.
            std::pair<Id, Op> buf[64];
            std::vector<std::pair<Id, Op>> heap;
            std::size_t depth = 0;
            Id cur = i;
            while (t[cur].op == Op::Add || t[cur].op == Op::Sub ||
                   t[cur].op == Op::Mul || t[cur].op == Op::Div) {
                const Node cn = t[cur];
                if (additive != (cn.op == Op::Add || cn.op == Op::Sub))
                    break;
                if (depth < 64) buf[depth] = {cn.b, cn.op};
                else {
                    if (heap.empty()) heap.assign(buf, buf + 64);
                    heap.emplace_back(cn.b, cn.op);
                }
                ++depth;
                cur = cn.a;
            }
            appendString(cur, additive ? 1 : 2, out);
            for (std::size_t k = depth; k-- > 0;) {
                const std::pair<Id, Op>& e = heap.empty() ? buf[k] : heap[k];
                out.push_back(e.second == Op::Add ? '+'
                              : e.second == Op::Sub ? '-'
                              : e.second == Op::Mul ? '*' : '/');
                appendString(e.first, additive ? 2 : 3, out);
            }
            if (wrap) out.push_back(')');
            return;
        }
        switch (nd.op) {
            case Op::Const: {
                if (std::isinf(static_cast<double>(nd.v))) {
                    out += nd.v > 0 ? "inf" : "-inf";
                    break;
                }
                appendConst(nd.v, prec, out);
                break;
            }
            case Op::Var: out += "x"; break;
            case Op::VarY: out += "y"; break;
            case Op::VarYp: out += "yp"; break;
            case Op::VarZ: out += "z"; break;
            case Op::VarU:
                out += "y";
                out += std::to_string(nd.n + 1);
                break;
            case Op::Param: {
                if (nd.n < 0 || static_cast<std::size_t>(nd.n) >= paramNames.size()) {
                    out += "?";
                    break;
                }
                const long double v = paramVals[static_cast<std::size_t>(nd.n)];
                if (!std::isnan(static_cast<double>(v))) {  // bound: print the value (partial binding)
                    appendNum(v, out);
                    break;
                }
                out += paramNames[static_cast<std::size_t>(nd.n)];
                break;
            }
            case Op::Neg:
                out.push_back('-');
                appendString(nd.a, 3, out);
                break;
            case Op::Add:
                appendString(nd.a, 1, out);
                out.push_back('+');
                appendString(nd.b, 2, out);
                break;
            case Op::Sub:
                appendString(nd.a, 1, out);
                out.push_back('-');
                appendString(nd.b, 2, out);
                break;
            case Op::Mul:
                appendString(nd.a, 2, out);
                out.push_back('*');
                appendString(nd.b, 3, out);
                break;
            case Op::Div:
                appendString(nd.a, 2, out);
                out.push_back('/');
                appendString(nd.b, 3, out);
                break;
            case Op::PowI:
                appendString(nd.a, 5, out);
                out.push_back('^');
                out += std::to_string(nd.n);
                break;
            case Op::Pow:
                appendString(nd.a, 5, out);
                out.push_back('^');
                appendString(nd.b, 4, out);
                break;
            case Op::Int:
                if (nd.n < 0) {  // pint node (multivariable part 3)
                    out += "pint(";
                    appendString(nd.a, 0, out);
                    out.push_back(',');
                    out += std::to_string(-nd.n);
                } else {
                    out += "int(";
                    appendString(nd.a, 0, out);
                    out.push_back(',');
                    out += std::to_string(nd.n);
                }
                out.push_back(',');
                appendString(nd.b, 0, out);
                out.push_back(',');
                appendString(nd.c, 0, out);
                out.push_back(')');
                break;
            case Op::Pw:
                out += "piecewise(";
                appendString(nd.a, 0, out);
                out.push_back(',');
                appendString(nd.b, 0, out);
                out.push_back(',');
                appendString(nd.c, 0, out);
                out.push_back(')');
                break;
            case Op::Dirac: {
                const Op ao = t[nd.a].op;
                out += "DiracDelta(x-";
                if (ao == Op::Add || ao == Op::Sub || ao == Op::Neg) {
                    out.push_back('(');
                    appendString(nd.a, 0, out);
                    out.push_back(')');
                } else {
                    appendString(nd.a, 2, out);
                }
                out.push_back(')');
                break;
            }
            case Op::Hyp2F1: {
                const auto& hp = hypParams[static_cast<std::size_t>(nd.n)];
                out += "chyp2f1(";
                for (int j = 0; j < 6; ++j) {
                    char buf[64];
                    std::snprintf(buf, sizeof buf, "%.15Lg", hp[static_cast<std::size_t>(j)]);
                    out += buf;
                    out.push_back(',');
                }
                appendString(nd.a, 0, out);
                out.push_back(',');
                appendString(nd.b, 0, out);
                out.push_back(',');
                out += nd.v == 2.0L ? "2" : "1";
                out.push_back(')');
                break;
            }
            case Op::CDilog:
                out += "cdilog(";
                appendString(nd.a, 0, out);
                out.push_back(',');
                appendString(nd.b, 0, out);
                out.push_back(',');
                out += nd.v == 2.0L ? "2" : "1";
                out.push_back(')');
                break;
            case Op::CGammaInc:
                out += "cgammainc(";
                appendString(nd.a, 0, out);
                out.push_back(',');
                appendString(nd.b, 0, out);
                out.push_back(',');
                out += std::to_string(static_cast<int>(nd.v));
                out.push_back(')');
                break;
            case Op::AppellF1: {
                const auto& ap = appellParams[static_cast<std::size_t>(nd.n)];
                out += "appellf1(";
                for (int j = 0; j < 4; ++j) {
                    char buf[64];
                    std::snprintf(buf, sizeof buf, "%.15Lg", ap[static_cast<std::size_t>(j)]);
                    out += buf;
                    out.push_back(',');
                }
                appendString(nd.a, 0, out);
                out.push_back(',');
                appendString(nd.b, 0, out);
                out.push_back(')');
                break;
            }
            case Op::SHyp2F1: {
                const auto& sp = symHypParams[static_cast<std::size_t>(nd.n)];
                out += "hyp2f1(";
                appendString(sp[0], 0, out);
                out.push_back(',');
                appendString(sp[1], 0, out);
                out.push_back(',');
                appendString(sp[2], 0, out);
                out.push_back(',');
                appendString(nd.a, 0, out);
                out.push_back(')');
                break;
            }
            case Op::SHyp1F1: {
                const auto& sp = symHyp1Params[static_cast<std::size_t>(nd.n)];
                out += "hyp1f1(";
                appendString(sp[0], 0, out);
                out.push_back(',');
                appendString(sp[1], 0, out);
                out.push_back(',');
                appendString(nd.a, 0, out);
                out.push_back(')');
                break;
            }
            case Op::SBessel: {
                const char* fn = nd.v == 1.0L ? "bessely"
                                 : nd.v == 2.0L ? "besseli"
                                 : nd.v == 3.0L ? "besselk" : "besselj";
                out += fn;
                out.push_back('(');
                appendString(symBesselParams[static_cast<std::size_t>(nd.n)], 0, out);
                out.push_back(',');
                appendString(nd.a, 0, out);
                out.push_back(')');
                break;
            }
            case Op::SCHyp2F1: {
                const auto& sp = symCHypParams[static_cast<std::size_t>(nd.n)];
                out += "schyp2f1(";
                for (int j = 0; j < 6; ++j) {
                    appendString(sp[static_cast<std::size_t>(j)], 0, out);
                    out.push_back(',');
                }
                appendString(nd.a, 0, out);
                out.push_back(',');
                appendString(nd.b, 0, out);
                out.push_back(',');
                out += nd.v == 2.0L ? "2" : "1";
                out.push_back(')');
                break;
            }
            case Op::Hypot:
            case Op::Atan2:
            case Op::Max:
            case Op::Min:
                out += nd.op == Op::Hypot ? "hypot("
                       : nd.op == Op::Atan2 ? "atan2("
                       : nd.op == Op::Max ? "max(" : "min(";
                appendString(nd.a, 0, out);
                out.push_back(',');
                appendString(nd.b, 0, out);
                out.push_back(')');
                break;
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
                    case Op::Ei: fn = "ei"; break; case Op::LambertW: fn = "lambertw"; break; case Op::LambertWm1: fn = "lambertwm1"; break; case Op::Li: fn = "li"; break;
                    case Op::Si: fn = "si"; break; case Op::Ci: fn = "ci"; break;
                    case Op::Dilog: fn = "dilog"; break; case Op::Clausen: fn = "clausen"; break;
                    case Op::FresnelC: fn = "fresnelc"; break; case Op::FresnelS: fn = "fresnels"; break;
                    case Op::Asinh: fn = "asinh"; break; case Op::Acosh: fn = "acosh"; break;
                    case Op::Atanh: fn = "atanh"; break; case Op::Log1p: fn = "log1p"; break;
                    case Op::Expm1: fn = "expm1"; break;
                    case Op::Floor: fn = "floor"; break;
                    default: break;
                }
                out += fn;
                out.push_back('(');
                appendString(nd.a, 0, out);
                out.push_back(')');
                break;
            }
        }
        if (wrap) out.push_back(')');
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

    // ---------- construction with simplification + constant folding ----------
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
            case Op::Dirac:  // delta at x = a: depends on x, threshold x-free
                hx = true; hy = t[a].hasY; break;
            default: hx = t[a].hasX; hy = t[a].hasY; break;
        }
        Id id = static_cast<Id>(t.size());
        t.push_back({op, hx, hy, n, a, b, c, 0.0L});
        if (dsolveArenaCap && t.size() > dsolveArenaCap)
            dsolveBudgetHit = true;
        if (!hx && !hy && op != Op::Const && !noFoldConst) {
            if (kPrecise) {  // precise mode (item 9, part 1): folds in long double
                const long double r = evalL(id);
                // Round 1130: propagate the literal residual through
                // Add/Sub/Neg folds (1 - 1e-12 must keep q = 1e-12
                // exact for the upper-tail quantiles).  TwoSum error
                // plus the child residuals; other folds drop it.
                long double res = 0;
                if ((op == Op::Add || op == Op::Sub) &&
                    t[a].op == Op::Const && t[b].op == Op::Const) {
                    const long double bb = op == Op::Sub ? -t[b].v : t[b].v;
                    const long double s = t[a].v + bb;
                    const long double bv = s - t[a].v;
                    res = (t[a].v - (s - bv)) + (bb - bv) + t[a].v2 +
                          (op == Op::Sub ? -t[b].v2 : t[b].v2);
                } else if (op == Op::Neg && t[a].op == Op::Const) {
                    res = -t[a].v2;
                }
                t[id] = {Op::Const, false, false, 0, 0, 0, 0, r, res};
            } else if (op == Op::Neg && t[a].op == Op::Const) {
                // Round 1136: keep the exact long double negation
                // (value + residual) even in std mode; the double
                // fold made -1e-8 a double while +1e-8 stayed long
                // double, an asymmetry the complex pair functions
                // exposed (cpow(1e-8,-1e-8,2,0,1) read -4.19e-33
                // in std for the exact 0). std evaluation still
                // casts to double, so scalar results are unchanged.
                t[id] = {Op::Const, false, false, 0, 0, 0, 0,
                         -t[a].v, -t[a].v2};
            } else {
                double r = eval(id);
                t[id] = {Op::Const, false, false, 0, 0, 0, 0, r};
            }
        }
        return id;
    }
    Id cst(long double v, long double v2 = 0) {
        t.push_back({Op::Const, false, false, 0, 0, 0, 0, v, v2});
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
    // incomplete gamma gamma(a,z), or Re (k=3) / Im (k=4) of
    // gamma(a,i*z) (round 538); a/z real from the two children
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
    // Op::SBessel node: Bessel J/Y/I/K (kind 0/1/2/3) of x-free
    // order tree nu at z from the child; fully constant arguments
    // fold through bessel_ld (out of domain folds to NaN).
    Id sbesselNode(int kind, Id nu, Id z) {
        int idx = -1;
        for (std::size_t j = 0; j < symBesselParams.size(); ++j)
            if (sameTree(symBesselParams[j], nu)) {
                idx = static_cast<int>(j);
                break;
            }
        if (idx < 0) {
            idx = static_cast<int>(symBesselParams.size());
            symBesselParams.push_back(nu);
        }
        const bool hx = t[z].hasX;
        const bool hy = t[z].hasY || t[nu].hasY;
        t.push_back({Op::SBessel, hx, hy, idx, z, 0, 0,
                     static_cast<long double>(kind)});
        const Id id = static_cast<Id>(t.size() - 1);
        if (!hx && !hy) {
            const long double r = evalL(id);
            t[id] = {Op::Const, false, false, 0, 0, 0, 0, r};
        }
        return id;
    }
    // Op::SHyp1F1 node: real 1F1(a;b;z) with x-free parameter
    // trees a/b (they may carry symbolic parameters) and z from
    // the child; fully constant arguments fold through hyp1f1_ld
    // (a pole in b folds to NaN).
    Id shyp1Node(Id pa, Id pb, Id z) {
        int idx = -1;
        for (std::size_t j = 0; j < symHyp1Params.size(); ++j) {
            const auto& q = symHyp1Params[j];
            if (sameTree(q[0], pa) && sameTree(q[1], pb)) {
                idx = static_cast<int>(j); break;
            }
        }
        if (idx < 0) {
            idx = static_cast<int>(symHyp1Params.size());
            symHyp1Params.push_back({pa, pb});
        }
        const bool hx = t[z].hasX;
        const bool hy = t[z].hasY || t[pa].hasY || t[pb].hasY;
        t.push_back({Op::SHyp1F1, hx, hy, idx, z, 0, 0, 0.0L});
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
    // System variable y_i (i 0-based) of odesysn: node embedded like
    // Y/Z, with the index in n (Node's n field); hasY = true so it is not
    // mistaken for a constant (same role as VarY/VarZ's hasY).
    Id varU(int i) {
        t.push_back({Op::VarU, false, true, i, 0, 0, 0, 0.0});
        return static_cast<Id>(t.size() - 1);
    }
    bool isC(Id i, double v) const { return t[i].op == Op::Const && t[i].v == v; }

    Id add(Id a, Id b) { if (isC(a, 0)) return b; if (isC(b, 0)) return a; return mk(Op::Add, a, b); }
    Id sub(Id a, Id b) { if (isC(b, 0)) return a; if (isC(a, 0)) return ng(b); return mk(Op::Sub, a, b); }
    // Zero annihilation must not swallow an already-folded non-finite
    // constant: 0*inf and 0/0 are nan, not 0 (round 1002). The other
    // side being a Const inf/nan falls through to mk(), which folds
    // the product/quotient to nan. Symbolic factors keep the usual
    // CAS convention (0*a = 0, 0/a = 0, 0/inf = 0). Round 1003: a
    // parameter bound to +-inf is not symbolic -- bindings are
    // applied before parsing, so 0*a with a=inf is the concrete
    // 0*inf. Annihilation is blocked when the other side mentions
    // such a parameter and the Mul/Div node evaluates honestly
    // (0/a with a=inf still evaluates to 0, 0/(1/a) to nan).
    bool isNonFiniteC(Id i) const {
        return t[i].op == Op::Const && !std::isfinite(t[i].v);
    }
    bool zeroSwallowsNonFinite(Id i) const {
        return isNonFiniteC(i) || hasBoundInfParam(i);
    }
    Id mul(Id a, Id b) {
        if (isC(a, 0) && !zeroSwallowsNonFinite(b)) return cst(0);
        if (isC(b, 0) && !zeroSwallowsNonFinite(a)) return cst(0);
        if (isC(a, 1)) return b;
        if (isC(b, 1)) return a;
        return mk(Op::Mul, a, b);
    }
    Id dv(Id a, Id b) {
        if (isC(a, 0) && !isC(b, 0) && !(t[b].op == Op::Const && std::isnan(t[b].v)) &&
            !hasBoundInfParam(b))
            return cst(0);
        if (isC(b, 1)) return a;
        return mk(Op::Div, a, b);
    }
    Id ng(Id a) { return mk(Op::Neg, a); }
    Id ipw(Id a, int n) { if (n == 0) return cst(1); if (n == 1) return a; return mk(Op::PowI, a, 0, 0, n); }
    Id pw(Id a, Id b) {
        if (t[b].op == Op::Const) {
            double v = t[b].v;
            if (v == std::floor(v) && std::abs(v) <= 318) return ipw(a, static_cast<int>(v));  // cap follows the expTrig guard (n <= 318)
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
    // that is a later part). Guards (raised in round 660, once hash
    // collection made them cheap: the old caps refused (a+b+c+d)^20,
    // (a+b)^100 and (a+b+c+d+f)^12, which SymEngine expands in ~3 ms):
    // at most 65536 terms, |exponent| <= 256 per atom, |exponent| <= 256
    // on a multi-term base, at most 8388608 pairs per product step on
    // the hash path (<= 16 atoms; the wide tree path keeps 4096).
    // Round 681 raised the term cap 8192 -> 65536 and the pair cap
    // 1048576 -> 8388608: the hash/packed collectors of rounds
    // 658-668 made the old caps the binding constraint, not speed --
    // expand((a+b+c+d+e+f)^15) (15504 terms), (a+b+c+d)^40 (12341)
    // and (a+b+c+d+e+f+g+h)^10 (19448) refused cleanly while
    // SymEngine 0.16.0 expands them in 30-50 ms in-process; the new
    // caps also admit (a+b+c+d+e+f)^20 (53130 terms) and products of
    // two ~2000-term expansions. Past the caps f is returned
    // unchanged (internal
    // callers rely on that fallback). Round 641 (Cat's short slice,
    // 17/12/2026): a guard hit also records expandCapHit so the CLI
    // expand() entry can refuse with a clean error declaring the limit
    // instead of silently returning the input intact; structural
    // refusals (non-monomial denominator, negative power of a multi-term
    // base) do not set it. Exact identities only, so the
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
    // 0 = no guard hit; 1 = multi-term base exponent > 256,
    // 2 = more than 65536 terms, 3 = product pairs past the cap,
    // 4 = atom exponent beyond 256, 5 = nesting depth beyond 64.
    // Only the CLI expand() entry reads it (after resetting); every
    // internal expandPoly caller keeps the silent fallback.
    int expandCapHit = 0;
    // Round 658 (heavy algebraic core, part 1): term collection in a
    // polynomial product. The old path inserted every pair product into
    // a std::map<MonoKey, ...>, paying a tree search whose comparisons
    // walk maps of atom strings, plus a MonoKey copy (one allocation
    // per atom) per pair -- the measured reason expand((a+b+c+d)^15)
    // ran ~9x behind SymEngine 0.16.0, which interns symbols and
    // collects in a hash table. mulPoly keeps the representation and
    // every guard of its day exactly (pairs, terms, |atom exponent|
    // <= 256 checked on the atoms the right factor touches, as
    // before) and only changes how a large product collects: with at
    // most 16 distinct atoms, monomials are encoded once as fixed
    // exponent vectors over the sorted atom universe and pair sums
    // accumulate in a hash table keyed by that vector (no allocation
    // per pair). Pairs are visited in the same order as the tree
    // path, so each coefficient sums in the same order and results
    // are bit-identical; the collected map is converted back to
    // PolyMap, whose ordering is unchanged. Small products (< 256
    // pairs) and wide ones (> 16 atoms) keep the tree path, so the
    // small polynomials internal callers expand pay nothing.
    struct MonoVec {
        std::array<int, 16> e{};
        std::uint8_t n = 0;
        bool operator==(const MonoVec&) const = default;
    };
    struct MonoVecHash {
        std::size_t operator()(const MonoVec& v) const noexcept {
            std::size_t h = 1469598103934665603ULL;
            for (int i = 0; i < v.n; ++i) {
                h ^= static_cast<std::size_t>(
                    static_cast<std::uint32_t>(v.e[static_cast<std::size_t>(i)]) +
                    0x9e3779b9u);
                h *= 1099511628211ULL;
            }
            return h;
        }
    };
    // Round 664 (heavy algebraic core, part 7): flat hash
    // accumulator for encoded monomials. The unordered_map the
    // collectors used allocated one node per distinct term on
    // every product/power step (tens of thousands of allocations
    // for expand((a+b+c+d)^30), whose steps collect ~40000
    // distinct terms in total). MonoAcc is open addressing over
    // a 64-bit index (32-bit hash fingerprint + entry index,
    // tombstone = all-ones) into a dense entry vector: probing
    // touches only the index, equality only on a fingerprint
    // hit, and nothing allocates per term. (A first version
    // with the 88-byte entry inline in the table measured
    // slower than the unordered_map -- probing dragged whole
    // cache lines; the fingerprint index is the fix.) Pair
    // visit order and the per-key summation order are the
    // callers', unchanged, so coefficients are bit-identical;
    // the 8192 live-term guard fires exactly where the
    // unordered_map size check did (inserted and live > 8192,
    // after the coefficient-cancels-to-zero erase, which here
    // leaves a tombstone and a zero entry the collectors
    // filter out).
    struct MonoAcc {
        std::vector<std::pair<MonoVec, long double>> entries;
        std::vector<std::uint64_t> idx;  // 0 empty, ~0 tomb, else fp<<32 | entry+1
        std::size_t mask = 0, live = 0, tomb = 0;
        static std::uint64_t mix(const MonoVec& v) {
            // FNV low bits correlate for small exponents; the
            // unordered_map hid that behind a prime bucket count.
            // A splitmix-style finalizer spreads them for the mask.
            std::uint64_t h = MonoVecHash{}(v);
            h ^= h >> 33;
            h *= 0xff51afd7ed558ccdULL;
            h ^= h >> 33;
            return h;
        }
        void init(std::size_t pairs) {
            std::size_t want = pairs < 65536 ? pairs : 65536;
            std::size_t n = 64;
            while (n < want * 2) n <<= 1;
            idx.assign(n, 0);
            mask = n - 1;
            live = tomb = 0;
            entries.clear();
            entries.reserve(want);
        }
        void rehash(std::size_t n) {
            idx.assign(n, 0);
            mask = n - 1;
            tomb = 0;
            for (std::size_t i = 0; i < entries.size(); ++i) {
                if (entries[i].second == 0.0L) continue;
                const std::uint64_t h = mix(entries[i].first);
                std::size_t at = static_cast<std::size_t>(h) & mask;
                while (idx[at]) at = (at + 1) & mask;
                idx[at] = (h & 0xffffffff00000000ULL) |
                          static_cast<std::uint64_t>(i + 1);
            }
        }
        // Returns false when the live-term guard trips.
        bool add(const MonoVec& v, long double delta) {
            const std::uint64_t h = mix(v);
            const std::uint64_t fp = h & 0xffffffff00000000ULL;
            std::size_t at = static_cast<std::size_t>(h) & mask;
            std::size_t firstTomb = idx.size();
            for (;;) {
                const std::uint64_t slot = idx[at];
                if (slot == ~0ULL) {
                    if (firstTomb == idx.size()) firstTomb = at;
                } else if (slot == 0) {
                    break;
                } else if ((slot & 0xffffffff00000000ULL) == fp &&
                           entries[static_cast<std::size_t>(
                                       static_cast<std::uint32_t>(slot)) - 1]
                                   .first == v) {
                    long double& c =
                        entries[static_cast<std::size_t>(
                                    static_cast<std::uint32_t>(slot)) - 1]
                            .second;
                    c += delta;
                    if (c == 0.0L) { idx[at] = ~0ULL; --live; ++tomb; }
                    return true;
                }
                at = (at + 1) & mask;
            }
            if (delta == 0.0L) return true;  // inserted zero: erased
            if ((live + tomb + 1) * 10 > idx.size() * 7) {
                rehash(live * 4 > idx.size() ? idx.size() * 2 : idx.size());
                return add(v, delta);
            }
            const std::size_t put = firstTomb != idx.size() ? firstTomb : at;
            if (idx[put] == ~0ULL) --tomb;
            idx[put] = fp | static_cast<std::uint64_t>(entries.size() + 1);
            entries.emplace_back(v, delta);
            ++live;
            return live <= 65536;
        }
    };
    // Round 671 (heavy algebraic core, part 14): packed-key hash
    // accumulator. Round 670 packed each monomial into a tight
    // uint64 (field widths from the real exponent ranges, pair
    // key = one integer add, no carry between fields) but
    // collected by radix sort, which materialized every pair and
    // lost to the hash. The packing was right, the collector
    // wrong: PackedAcc keeps MonoAcc's fingerprint-index design
    // with a 32-byte entry (uint64 key + coefficient) instead of
    // 80, so a pair costs one add, an 8-byte hash/equality, and
    // probes over a much smaller entry vector -- no 16-int
    // MonoVec construction, FNV chain, or wide equality per
    // pair. Same live-term guard and cancellation semantics as
    // MonoAcc; callers keep pair visit order, so coefficients
    // sum in the same order and results are bit-identical.
    struct PackedAcc {
        std::vector<std::pair<std::uint64_t, long double>> entries;
        std::vector<std::uint64_t> idx;  // 0 empty, ~0 tomb, else fp<<32 | entry+1
        std::size_t mask = 0, live = 0, tomb = 0;
        static std::uint64_t mix(std::uint64_t k) {
            std::uint64_t h = k + 0x9e3779b97f4a7c15ULL;
            h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9ULL;
            h = (h ^ (h >> 27)) * 0x94d049bb133111ebULL;
            return h ^ (h >> 31);
        }
        void init(std::size_t pairs) {
            std::size_t want = pairs < 65536 ? pairs : 65536;
            std::size_t n = 64;
            while (n < want * 2) n <<= 1;
            idx.assign(n, 0);
            mask = n - 1;
            live = tomb = 0;
            entries.clear();
            entries.reserve(want);
        }
        void rehash(std::size_t n) {
            idx.assign(n, 0);
            mask = n - 1;
            tomb = 0;
            for (std::size_t i = 0; i < entries.size(); ++i) {
                if (entries[i].second == 0.0L) continue;
                const std::uint64_t h = mix(entries[i].first);
                std::size_t at = static_cast<std::size_t>(h) & mask;
                while (idx[at]) at = (at + 1) & mask;
                idx[at] = (h & 0xffffffff00000000ULL) |
                          static_cast<std::uint64_t>(i + 1);
            }
        }
        // Returns false when the live-term guard trips.
        bool add(std::uint64_t key, long double delta) {
            const std::uint64_t h = mix(key);
            const std::uint64_t fp = h & 0xffffffff00000000ULL;
            std::size_t at = static_cast<std::size_t>(h) & mask;
            std::size_t firstTomb = idx.size();
            for (;;) {
                const std::uint64_t slot = idx[at];
                if (slot == ~0ULL) {
                    if (firstTomb == idx.size()) firstTomb = at;
                } else if (slot == 0) {
                    break;
                } else if ((slot & 0xffffffff00000000ULL) == fp &&
                           entries[static_cast<std::size_t>(
                                       static_cast<std::uint32_t>(slot)) - 1]
                                   .first == key) {
                    long double& c =
                        entries[static_cast<std::size_t>(
                                    static_cast<std::uint32_t>(slot)) - 1]
                            .second;
                    c += delta;
                    if (c == 0.0L) { idx[at] = ~0ULL; --live; ++tomb; }
                    return true;
                }
                at = (at + 1) & mask;
            }
            if (delta == 0.0L) return true;  // inserted zero: erased
            if ((live + tomb + 1) * 10 > idx.size() * 7) {
                rehash(live * 4 > idx.size() ? idx.size() * 2 : idx.size());
                return add(key, delta);
            }
            const std::size_t put = firstTomb != idx.size() ? firstTomb : at;
            if (idx[put] == ~0ULL) --tomb;
            idx[put] = fp | static_cast<std::uint64_t>(entries.size() + 1);
            entries.emplace_back(key, delta);
            ++live;
            return live <= 65536;
        }
    };
    // PolyMap order on encoded monomials: compare the sequences of
    // (atom index, exponent) with exponent != 0 lexicographically.
    // The sorted atom universe makes index order match atom-string
    // order, so this is exactly std::map<MonoKey, ...> order.
    static bool monoVecLess(const MonoVec& a, const MonoVec& b) {
        int i = 0, j = 0;
        for (;;) {
            while (i < a.n && a.e[static_cast<std::size_t>(i)] == 0) ++i;
            while (j < b.n && b.e[static_cast<std::size_t>(j)] == 0) ++j;
            if (i >= a.n || j >= b.n) return i >= a.n && j < b.n;
            if (i != j) return i < j;
            const int ea = a.e[static_cast<std::size_t>(i)];
            const int eb = b.e[static_cast<std::size_t>(j)];
            if (ea != eb) return ea < eb;
            ++i; ++j;
        }
    }
    // Round 671: collect a product of encoded terms through
    // PackedAcc when the monomials pack into 64 bits. Field i
    // holds (exponent sum - lo_i) in just enough bits for the
    // real sum range [lo_i, hi_i] over both operands, so a pair
    // key is pk + qk with no carry between fields. Eligibility
    // is exact: total width <= 64, and on every atom the right
    // factor touches, all possible sums lie in [-256, 256], so
    // the atom-exponent guard provably never fires (otherwise
    // the caller falls back and reproduces it). Returns 1 when
    // collected (out sorted in PolyMap order, as the MonoAcc
    // collectors leave it), 0 when ineligible, -1 on the
    // 8192 live-term guard (expandCapHit set). Pair visit order
    // is p outer, q inner, as everywhere.
    template <typename P, typename Q, typename GetVp, typename GetCp,
              typename GetVq, typename GetCq, typename Touches>
    int collectPackedMul(const P& p, const Q& q, std::uint8_t na,
                         GetVp getVp, GetCp getCp, GetVq getVq, GetCq getCq,
                         Touches touches,
                         std::vector<std::pair<MonoVec, long double>>& out) {
        int mnP[16], mxP[16], mnQ[16], mxQ[16];
        bool qTouch[16] = {};
        for (int i = 0; i < na; ++i) {
            const std::size_t u = static_cast<std::size_t>(i);
            mnP[u] = mxP[u] = getVp(p[0]).e[u];
            mnQ[u] = mxQ[u] = getVq(q[0]).e[u];
        }
        for (const auto& a : p)
            for (int i = 0; i < na; ++i) {
                const std::size_t u = static_cast<std::size_t>(i);
                const int e = getVp(a).e[u];
                if (e < mnP[u]) mnP[u] = e;
                if (e > mxP[u]) mxP[u] = e;
            }
        for (const auto& b : q)
            for (int i = 0; i < na; ++i) {
                const std::size_t u = static_cast<std::size_t>(i);
                const int e = getVq(b).e[u];
                if (e < mnQ[u]) mnQ[u] = e;
                if (e > mxQ[u]) mxQ[u] = e;
                if (touches(b, i)) qTouch[u] = true;
            }
        int lo[16], shift[16], width[16];
        int total = 0;
        for (int i = 0; i < na; ++i) {
            const std::size_t u = static_cast<std::size_t>(i);
            lo[u] = mnP[u] + mnQ[u];
            const int hi = mxP[u] + mxQ[u];
            if (qTouch[u] && (lo[u] < -256 || hi > 256)) return 0;
            const int range = hi - lo[u];
            width[u] = range == 0
                           ? 0
                           : 32 - std::countl_zero(
                                      static_cast<std::uint32_t>(range));
            shift[u] = total;
            total += width[u];
            if (total > 64) return 0;
        }
        std::vector<std::uint64_t> pk(p.size()), qk(q.size());
        for (std::size_t t = 0; t < p.size(); ++t) {
            std::uint64_t k = 0;
            for (int i = 0; i < na; ++i) {
                const std::size_t u = static_cast<std::size_t>(i);
                if (width[u])
                    k |= static_cast<std::uint64_t>(
                             static_cast<std::uint32_t>(getVp(p[t]).e[u] -
                                                        mnP[u]))
                         << shift[u];
            }
            pk[t] = k;
        }
        for (std::size_t t = 0; t < q.size(); ++t) {
            std::uint64_t k = 0;
            for (int i = 0; i < na; ++i) {
                const std::size_t u = static_cast<std::size_t>(i);
                if (width[u])
                    k |= static_cast<std::uint64_t>(
                             static_cast<std::uint32_t>(getVq(q[t]).e[u] -
                                                        mnQ[u]))
                         << shift[u];
            }
            qk[t] = k;
        }
        PackedAcc acc;
        acc.init(p.size() * q.size());
        for (std::size_t a = 0; a < p.size(); ++a) {
            const long double ac = getCp(p[a]);
            const std::uint64_t pa = pk[a];
            for (std::size_t b = 0; b < q.size(); ++b)
                if (!acc.add(pa + qk[b], ac * getCq(q[b]))) {
                    expandCapHit = 2;
                    return -1;
                }
        }
        out.clear();
        out.reserve(acc.live);
        for (const auto& [key, c] : acc.entries) {
            if (c == 0.0L) continue;
            MonoVec v{{}, na};
            for (int i = 0; i < na; ++i) {
                const std::size_t u = static_cast<std::size_t>(i);
                const std::uint64_t field =
                    width[u] == 0
                        ? 0
                        : (key >> shift[u]) &
                              (width[u] == 64
                                   ? ~0ULL
                                   : ((1ULL << width[u]) - 1ULL));
                v.e[u] = lo[u] + static_cast<int>(field);
            }
            out.emplace_back(v, c);
        }
        std::sort(out.begin(), out.end(),
                  [](const auto& x, const auto& y) {
                      return monoVecLess(x.first, y.first);
                  });
        return 1;
    }
    bool mulPoly(const PolyMap& p, const PolyMap& q, PolyMap& out) {
        // Round 660: pair cap 4096 -> 1048576 on the hash path; the
        // wide (> 16 atoms) tree path keeps 4096, since each pair
        // there copies a MonoKey of strings.
        if (p.size() * q.size() > 8388608) { expandCapHit = 3; return false; }
        out.clear();
        if (p.empty() || q.empty()) return true;
        if (p.size() * q.size() >= 256) {
            // Sorted atom universe of both factors.
            std::vector<std::string> uni;
            for (const PolyMap* src : {&p, &q})
                for (const auto& [m, c] : *src) {
                    (void)c;
                    for (const auto& [k, e] : m) {
                        (void)e;
                        if (std::find(uni.begin(), uni.end(), k) == uni.end())
                            uni.push_back(k);
                    }
                }
            if (uni.size() > 16 && p.size() * q.size() > 4096) {
                expandCapHit = 3;
                return false;
            }
            if (uni.size() <= 16) {
                std::sort(uni.begin(), uni.end());
                const std::uint8_t na = static_cast<std::uint8_t>(uni.size());
                struct Enc { MonoVec v; std::uint32_t mask; long double c; };
                auto encode = [&](const PolyMap& src) {
                    std::vector<Enc> r;
                    r.reserve(src.size());
                    for (const auto& [m, c] : src) {
                        Enc en{MonoVec{{}, na}, 0u, c};
                        for (const auto& [k, e] : m) {
                            const std::size_t idx = static_cast<std::size_t>(
                                std::lower_bound(uni.begin(), uni.end(), k) -
                                uni.begin());
                            en.v.e[idx] = e;
                            en.mask |= 1u << idx;
                        }
                        r.push_back(en);
                    }
                    return r;
                };
                const std::vector<Enc> ep = encode(p);
                const std::vector<Enc> eq = encode(q);
                if (p.size() * q.size() >= 1024) {
                    std::vector<std::pair<MonoVec, long double>> sorted;
                    const int pr = collectPackedMul(
                        ep, eq, na,
                        [](const auto& t) -> const MonoVec& { return t.v; },
                        [](const auto& t) { return t.c; },
                        [](const auto& t) -> const MonoVec& { return t.v; },
                        [](const auto& t) { return t.c; },
                        [](const auto& t, int i) {
                            return (t.mask & (1u << i)) != 0;
                        },
                        sorted);
                    if (pr < 0) return false;
                    if (pr > 0) {
                        for (const auto& [v, c] : sorted) {
                            MonoKey m;
                            for (int i = 0; i < na; ++i) {
                                const std::size_t u =
                                    static_cast<std::size_t>(i);
                                if (v.e[u] != 0)
                                    m.emplace_hint(m.end(), uni[u], v.e[u]);
                            }
                            out.emplace_hint(out.end(), std::move(m), c);
                        }
                        return true;
                    }
                }
                MonoAcc acc;
                acc.init(p.size() * q.size());
                for (const Enc& a : ep)
                    for (const Enc& b : eq) {
                        MonoVec s{{}, na};
                        for (int i = 0; i < na; ++i) {
                            const std::size_t u = static_cast<std::size_t>(i);
                            const int slot = a.v.e[u] + b.v.e[u];
                            if ((b.mask & (1u << u)) && slot != 0 &&
                                (slot > 256 || slot < -256)) {
                                expandCapHit = 4;
                                return false;
                            }
                            s.e[u] = slot;
                        }
                        if (!acc.add(s, a.c * b.c)) {
                            expandCapHit = 2;
                            return false;
                        }
                    }
                // Round 663: convert back in PolyMap order with
                // end-hint insertion instead of one tree search
                // (comparisons walking maps of atom strings) per
                // term; the map content is unchanged.
                std::vector<std::pair<MonoVec, long double>> sorted;
                sorted.reserve(acc.live);
                for (const auto& en : acc.entries)
                    if (en.second != 0.0L) sorted.push_back(en);
                std::sort(sorted.begin(), sorted.end(),
                          [](const auto& x, const auto& y) {
                              return monoVecLess(x.first, y.first);
                          });
                for (const auto& [v, c] : sorted) {
                    MonoKey m;
                    for (int i = 0; i < na; ++i) {
                        const std::size_t u = static_cast<std::size_t>(i);
                        if (v.e[u] != 0)
                            m.emplace_hint(m.end(), uni[u], v.e[u]);
                    }
                    out.emplace_hint(out.end(), std::move(m), c);
                }
                return true;
            }
        }
        for (const auto& [m1, c1] : p)
            for (const auto& [m2, c2] : q) {
                MonoKey m = m1;
                for (const auto& [k, e] : m2) {
                    int& slot = m[k];
                    slot += e;
                    if (slot == 0) m.erase(k);
                    else if (slot > 256 || slot < -256) {
                        expandCapHit = 4;
                        return false;
                    }
                }
                auto [it, inserted] = out.try_emplace(std::move(m), 0.0L);
                (void)inserted;
                it->second += c1 * c2;
                if (it->second == 0.0L) out.erase(it);
                if (out.size() > 65536) { expandCapHit = 2; return false; }
            }
        return true;
    }
    // Round 659 (heavy algebraic core, part 2): a multi-term power
    // stays in the encoded space across steps. Round 658 made each
    // product collect in a hash table, but the power loop still
    // converted back to PolyMap and re-encoded (atom universe,
    // string lookups, tree insertions with a MonoKey allocation per
    // term) on every one of the n steps. Here the base is encoded
    // once and the accumulator is a vector of encoded monomials;
    // each step multiplies accumulator x base into a hash table and
    // sorts the result back into PolyMap order (lexicographic over
    // the (atom, exponent) pairs present, which the sorted atom
    // universe turns into an index walk), so pairs are visited in
    // exactly the old order and every coefficient sums in the same
    // order -- results are bit-identical. Guards are the old loop's,
    // step for step (caps raised in round 660): at most 1048576
    // pairs per step, at most 8192 terms, |atom exponent| <= 256
    // checked on the atoms the base term touches. Exponentiation
    // by squaring is deliberately not used: squaring
    // (a+b+c+d)^8 x (a+b+c+d)^4 would need 5775 pairs and tripped
    // the old 4096 guard on a power the repeated loop
    // closes, so it would trade coverage for speed. Returns 1 when
    // done, 0 to fall back to the repeated mulPoly loop (more than
    // 16 atoms), -1 on a guard hit (expandCapHit set).
    int powPolyMultiEnc(const PolyMap& base, int n,
                        std::vector<std::string>& uniOut,
                        std::vector<std::pair<MonoVec, long double>>& accOut) {
        std::vector<std::string> uni;
        for (const auto& [m, c] : base) {
            (void)c;
            for (const auto& [k, e] : m) {
                (void)e;
                if (std::find(uni.begin(), uni.end(), k) == uni.end())
                    uni.push_back(k);
            }
        }
        if (uni.size() > 16) return 0;
        std::sort(uni.begin(), uni.end());
        const std::uint8_t na = static_cast<std::uint8_t>(uni.size());
        struct BEnc { MonoVec v; std::uint32_t mask; long double c; };
        std::vector<BEnc> eb;
        eb.reserve(base.size());
        for (const auto& [m, c] : base) {
            BEnc en{MonoVec{{}, na}, 0u, c};
            for (const auto& [k, e] : m) {
                const std::size_t idx = static_cast<std::size_t>(
                    std::lower_bound(uni.begin(), uni.end(), k) - uni.begin());
                en.v.e[idx] = e;
                en.mask |= 1u << idx;
            }
            eb.push_back(en);
        }
        // Encoded monomials sort into PolyMap order with
        // monoVecLess (shared with mulPoly since round 663).
        std::vector<std::pair<MonoVec, long double>> acc;
        acc.emplace_back(MonoVec{{}, na}, 1.0L);
        for (int step = 0; step < n; ++step) {
            if (acc.size() * eb.size() > 8388608) { expandCapHit = 3; return -1; }
            if (acc.size() * eb.size() >= 1024) {
                std::vector<std::pair<MonoVec, long double>> step;
                const int pr = collectPackedMul(
                    acc, eb, na,
                    [](const auto& t) -> const MonoVec& { return t.first; },
                    [](const auto& t) { return t.second; },
                    [](const auto& t) -> const MonoVec& { return t.v; },
                    [](const auto& t) { return t.c; },
                    [](const auto& t, int i) {
                        return (t.mask & (1u << i)) != 0;
                    },
                    step);
                if (pr < 0) return -1;
                if (pr > 0) { acc = std::move(step); continue; }
            }
            MonoAcc tab;
            tab.init(acc.size() * eb.size());
            for (const auto& [av, ac] : acc)
                for (const BEnc& b : eb) {
                    MonoVec s{{}, na};
                    for (int i = 0; i < na; ++i) {
                        const std::size_t u = static_cast<std::size_t>(i);
                        const int slot = av.e[u] + b.v.e[u];
                        if ((b.mask & (1u << u)) && slot != 0 &&
                            (slot > 256 || slot < -256)) {
                            expandCapHit = 4;
                            return -1;
                        }
                        s.e[u] = slot;
                    }
                    if (!tab.add(s, ac * b.c)) {
                        expandCapHit = 2;
                        return -1;
                    }
                }
            acc.clear();
            acc.reserve(tab.live);
            for (const auto& en : tab.entries)
                if (en.second != 0.0L) acc.push_back(en);
            // Sort every step, the last included (round 663): the
            // intermediate order keeps pair visits identical to the
            // old loop, and the final order lets the conversion
            // back insert with an end hint instead of a tree
            // search per term.
            std::sort(acc.begin(), acc.end(),
                      [](const auto& x, const auto& y) {
                          return monoVecLess(x.first, y.first);
                      });
        }
        uniOut = std::move(uni);
        accOut = std::move(acc);
        return 1;
    }
    int powPolyMulti(const PolyMap& base, int n, PolyMap& out) {
        std::vector<std::string> uni;
        std::vector<std::pair<MonoVec, long double>> acc;
        const int r = powPolyMultiEnc(base, n, uni, acc);
        if (r <= 0) return r;
        const int na = static_cast<int>(uni.size());
        out.clear();
        for (const auto& [v, c] : acc) {
            MonoKey m;
            for (int i = 0; i < na; ++i) {
                const std::size_t u = static_cast<std::size_t>(i);
                // Keys arrive in sorted (universe) order, so the
                // end hint is exact: no tree search per factor
                // (round 667; same in mulPoly's conversion and
                // the monomial-power key below).
                if (v.e[u] != 0) m.emplace_hint(m.end(), uni[u], v.e[u]);
            }
            out.emplace_hint(out.end(), std::move(m), c);
        }
        return 1;
    }
    // Round 668 (heavy algebraic core, part 11): sums and products
    // of expansions at the expandPoly root stay encoded end to
    // end. Round 667 took a lone multi-term power straight from
    // the encoded accumulator to the output tree, but
    // expand((a+b+c+d)^15*(a+b+c+d)^15) still converted each
    // power to PolyMap (a std::map node per term and per factor),
    // re-encoded both operands inside mulPoly, converted the
    // product back, and walked those maps to build the output.
    // polyEncOf below is polyOf mirrored on encoded term vectors
    // over one sorted atom universe collected up front: same
    // traversal order, same pair visit order in products and
    // power steps, same coefficient summation order, same guards
    // (pairs, 8192 terms, |atom exponent| <= 256 on the atoms the
    // right factor touches, multi-term exponent cap, monomial
    // power bounds) -- so coefficients are bit-identical and
    // buildExpandedEnc prints byte-identical output. It only
    // runs when the root is Add/Sub/Mul/Neg, the whole expression
    // uses at most 16 atoms, and it contains a power n >= 3 of a
    // non-atom base; everything else (small polynomials internal
    // callers expand, wide bases, a Div root with its separate
    // numerator/denominator fallback) keeps the general path
    // untouched. Returns 1 when done, 0 on a structural refusal
    // (non-monomial denominator, negative power of a multi-term
    // base -- polyOf fails the same way and expandPoly returns f
    // for these roots), -1 on a guard hit (expandCapHit set, as
    // polyOf).
    using EncTerms = std::vector<std::pair<MonoVec, long double>>;
    // Collect the atom universe and register atoms in exactly
    // polyOf's traversal order (first occurrence wins, as its
    // emplace does); false means fall back to the general path
    // (more than 16 atoms, or nesting past polyOf's depth guard,
    // which the general path then reproduces with its cap code).
    bool scanEncAtoms(Id i, int depth, std::vector<std::string>& uni,
                      std::unordered_map<std::string, Id>& atoms,
                      bool& bigPow) {
        if (depth > 64) return false;
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Const: return true;
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                return scanEncAtoms(nd.a, depth + 1, uni, atoms, bigPow) &&
                       scanEncAtoms(nd.b, depth + 1, uni, atoms, bigPow);
            case Op::Neg:
                return scanEncAtoms(nd.a, depth + 1, uni, atoms, bigPow);
            case Op::PowI: case Op::Pow: {
                int n;
                if (nd.op == Op::PowI) n = nd.n;
                else if (t[nd.b].op == Op::Const &&
                         t[nd.b].v == std::floor(t[nd.b].v) &&
                         t[nd.b].v <= 1000000.0L &&
                         t[nd.b].v >= -1000000.0L)
                    n = static_cast<int>(t[nd.b].v);
                else break;  // atom below, as in polyOf
                if (n == 0) return true;  // polyOf skips the base
                const Op bo = t[nd.a].op;
                if (n >= 3 && (bo == Op::Add || bo == Op::Sub ||
                               bo == Op::Mul || bo == Op::Neg ||
                               bo == Op::Div || bo == Op::PowI ||
                               bo == Op::Pow))
                    bigPow = true;
                return scanEncAtoms(nd.a, depth + 1, uni, atoms, bigPow);
            }
            default: break;
        }
        const std::string key = atomKey(i);
        atoms.emplace(key, i);
        if (std::find(uni.begin(), uni.end(), key) == uni.end()) {
            uni.push_back(key);
            if (uni.size() > 16) return false;
        }
        return true;
    }
    // mulPoly on encoded terms: same pair order (p outer, q
    // inner), same guards. The universe is at most 16 atoms by
    // construction, so the hash collection always applies; its
    // summation order matches mulPoly's tree path too, so small
    // products are bit-identical as well.
    int mulEncTerms(const EncTerms& p, const EncTerms& q, EncTerms& out) {
        if (p.size() * q.size() > 8388608) { expandCapHit = 3; return -1; }
        out.clear();
        if (p.empty() || q.empty()) return 1;
        const std::uint8_t na = p[0].first.n;
        if (p.size() * q.size() >= 1024) {
            const int pr = collectPackedMul(
                p, q, na,
                [](const auto& t) -> const MonoVec& { return t.first; },
                [](const auto& t) { return t.second; },
                [](const auto& t) -> const MonoVec& { return t.first; },
                [](const auto& t) { return t.second; },
                [](const auto& t, int i) {
                    return t.first.e[static_cast<std::size_t>(i)] != 0;
                },
                out);
            if (pr != 0) return pr;
        }
        MonoAcc acc;
        acc.init(p.size() * q.size());
        for (const auto& [av, ac] : p)
            for (const auto& [bv, bc] : q) {
                MonoVec s{{}, na};
                for (int i = 0; i < na; ++i) {
                    const std::size_t u = static_cast<std::size_t>(i);
                    const int slot = av.e[u] + bv.e[u];
                    if (bv.e[u] != 0 && slot != 0 &&
                        (slot > 256 || slot < -256)) {
                        expandCapHit = 4;
                        return -1;
                    }
                    s.e[u] = slot;
                }
                if (!acc.add(s, ac * bc)) { expandCapHit = 2; return -1; }
            }
        out.reserve(acc.live);
        for (const auto& en : acc.entries)
            if (en.second != 0.0L) out.push_back(en);
        std::sort(out.begin(), out.end(),
                  [](const auto& x, const auto& y) {
                      return monoVecLess(x.first, y.first);
                  });
        return 1;
    }
    int polyEncOf(Id i, int depth, const std::vector<std::string>& uni,
                  std::unordered_map<std::string, Id>& atoms,
                  EncTerms& out) {
        if (depth > 64) { expandCapHit = 5; return -1; }
        const std::uint8_t na = static_cast<std::uint8_t>(uni.size());
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Const:
                out.clear();
                if (nd.v != 0.0L) out.emplace_back(MonoVec{{}, na}, nd.v);
                return 1;
            case Op::Add: case Op::Sub: {
                EncTerms p, q;
                int r = polyEncOf(nd.a, depth + 1, uni, atoms, p);
                if (r != 1) return r;
                r = polyEncOf(nd.b, depth + 1, uni, atoms, q);
                if (r != 1) return r;
                // Linear merge of the two sorted term vectors;
                // coefficients combine as in polyOf's map merge
                // (cp + s*cq, q-only keeps s*cq, zero dropped).
                const long double s = nd.op == Op::Add ? 1.0L : -1.0L;
                out.clear();
                out.reserve(p.size() + q.size());
                std::size_t ip = 0, iq = 0;
                while (ip < p.size() || iq < q.size()) {
                    if (iq == q.size() ||
                        (ip < p.size() &&
                         monoVecLess(p[ip].first, q[iq].first))) {
                        out.push_back(p[ip++]);
                    } else if (ip == p.size() ||
                               monoVecLess(q[iq].first, p[ip].first)) {
                        const long double c = s * q[iq].second;
                        if (c != 0.0L) out.emplace_back(q[iq].first, c);
                        ++iq;
                    } else {
                        const long double c = p[ip].second + s * q[iq].second;
                        if (c != 0.0L) out.emplace_back(p[ip].first, c);
                        ++ip; ++iq;
                    }
                    if (out.size() > 65536) { expandCapHit = 2; return -1; }
                }
                return 1;
            }
            case Op::Neg: {
                const int r = polyEncOf(nd.a, depth + 1, uni, atoms, out);
                if (r != 1) return r;
                for (auto& [v, c] : out) { (void)v; c = -c; }
                return 1;
            }
            case Op::Mul: {
                EncTerms p, q;
                int r = polyEncOf(nd.a, depth + 1, uni, atoms, p);
                if (r != 1) return r;
                r = polyEncOf(nd.b, depth + 1, uni, atoms, q);
                if (r != 1) return r;
                return mulEncTerms(p, q, out);
            }
            case Op::Div: {
                EncTerms p, q;
                int r = polyEncOf(nd.a, depth + 1, uni, atoms, p);
                if (r != 1) return r;
                r = polyEncOf(nd.b, depth + 1, uni, atoms, q);
                if (r != 1) return r;
                if (q.size() != 1) return 0;  // monomial denominators only
                const auto& [dm, dc] = q[0];
                if (dc == 0.0L) return 0;
                out.clear();
                out.reserve(p.size());
                for (const auto& [v, c] : p) {
                    MonoVec w = v;
                    for (int k = 0; k < na; ++k) {
                        const std::size_t u = static_cast<std::size_t>(k);
                        if (dm.e[u] == 0) continue;
                        const int slot = v.e[u] - dm.e[u];
                        if (slot != 0 && (slot > 256 || slot < -256)) {
                            expandCapHit = 4;
                            return -1;
                        }
                        w.e[u] = slot;
                    }
                    out.emplace_back(w, c / dc);
                }
                // The shift is injective but not order-preserving
                // under monoVecLess (exponents can cancel to
                // absent), so restore PolyMap order explicitly.
                std::sort(out.begin(), out.end(),
                          [](const auto& x, const auto& y) {
                              return monoVecLess(x.first, y.first);
                          });
                return 1;
            }
            case Op::PowI: case Op::Pow: {
                int n;
                if (nd.op == Op::PowI) n = nd.n;
                else if (t[nd.b].op == Op::Const &&
                         t[nd.b].v == std::floor(t[nd.b].v) &&
                         t[nd.b].v <= 1000000.0L &&
                         t[nd.b].v >= -1000000.0L)
                    n = static_cast<int>(t[nd.b].v);
                else break;  // atom below, as in polyOf
                if (n == 0) {
                    out.clear();
                    out.emplace_back(MonoVec{{}, na}, 1.0L);
                    return 1;
                }
                EncTerms base;
                const int r = polyEncOf(nd.a, depth + 1, uni, atoms, base);
                if (r != 1) return r;
                if (base.size() > 1 && (n > 256 || n < -256)) {
                    expandCapHit = 1;
                    return -1;
                }
                if (n < 0 && base.size() != 1) return 0;
                if (base.size() == 1) {
                    // Monomial base, built directly as in polyOf
                    // (no 256 atom-exponent guard).
                    const auto& [bm, bc] = base[0];
                    if (bc == 0.0L) { out.clear(); return 1; }
                    MonoVec m{{}, na};
                    for (int k = 0; k < na; ++k) {
                        const std::size_t u = static_cast<std::size_t>(k);
                        if (bm.e[u] == 0) continue;
                        const long long en =
                            static_cast<long long>(bm.e[u]) * n;
                        if (en > 1000000 || en < -1000000) {
                            expandCapHit = 4;
                            return -1;
                        }
                        m.e[u] = static_cast<int>(en);
                    }
                    const long double cc =
                        std::pow(bc, static_cast<long double>(n));
                    if (!std::isfinite(cc)) { expandCapHit = 4; return -1; }
                    out.clear();
                    out.emplace_back(m, cc);
                    return 1;
                }
                // Multi-term base (n > 0 here) or empty base:
                // repeated encoded multiplication, step for step
                // the powPolyMultiEnc loop for n >= 3 and the
                // mulPoly loop polyOf uses below that.
                out.clear();
                out.emplace_back(MonoVec{{}, na}, 1.0L);
                for (int k = 0; k < n; ++k) {
                    EncTerms step;
                    const int mr = mulEncTerms(out, base, step);
                    if (mr != 1) return mr;
                    out = std::move(step);
                }
                return 1;
            }
            default: break;
        }
        // Atom: variable, parameter, or any non-polynomial
        // subexpression (registered by the scan, in polyOf order).
        const std::string key = atomKey(i);
        atoms.emplace(key, i);
        const std::size_t idx = static_cast<std::size_t>(
            std::lower_bound(uni.begin(), uni.end(), key) - uni.begin());
        MonoVec m{{}, na};
        if (idx < uni.size() && uni[idx] == key) m.e[idx] = 1;
        out.clear();
        out.emplace_back(m, 1.0L);
        return 1;
    }
    bool polyOf(Id i, PolyMap& out, std::unordered_map<std::string, Id>& atoms, int depth = 0) {
        if (depth > 64) { expandCapHit = 5; return false; }
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Const:
                out.clear();
                if (nd.v != 0.0L) out[MonoKey{}] = nd.v;
                return true;
            case Op::Add: case Op::Sub: {
                PolyMap p, q;
                if (!polyOf(nd.a, p, atoms, depth + 1) || !polyOf(nd.b, q, atoms, depth + 1)) return false;
                // Round 663: linear merge of the two sorted maps,
                // moving nodes with extract + end-hint insertion.
                // The old path deep-copied p (one MonoKey allocation
                // per atom per term) and then paid a tree search
                // per q term, which made a sum of two large
                // expansions cost more than either expansion's
                // collection. Coefficients combine in the same
                // order as before (cp + s*cq; a q-only term keeps
                // s*cq, dropped when zero; a p-only term is kept
                // as-is), so results are bit-identical, and the
                // 8192-term guard fires on the same final size.
                const long double s = nd.op == Op::Add ? 1.0L : -1.0L;
                out.clear();
                auto ip = p.begin(), iq = q.begin();
                while (ip != p.end() || iq != q.end()) {
                    if (iq == q.end() ||
                        (ip != p.end() && ip->first < iq->first)) {
                        out.insert(out.end(), p.extract(ip++));
                    } else if (ip == p.end() || iq->first < ip->first) {
                        const long double c = s * iq->second;
                        if (c == 0.0L) { ++iq; continue; }
                        auto node = q.extract(iq++);
                        node.mapped() = c;
                        out.insert(out.end(), std::move(node));
                    } else {
                        const long double c = ip->second + s * iq->second;
                        ++iq;
                        if (c == 0.0L) { ++ip; continue; }
                        auto node = p.extract(ip++);
                        node.mapped() = c;
                        out.insert(out.end(), std::move(node));
                    }
                    if (out.size() > 65536) { expandCapHit = 2; return false; }
                }
                return true;
            }
            case Op::Neg: {
                if (!polyOf(nd.a, out, atoms, depth + 1)) return false;
                for (auto& [m, c] : out) c = -c;
                return true;
            }
            case Op::Mul: {
                PolyMap p, q;
                if (!polyOf(nd.a, p, atoms, depth + 1) || !polyOf(nd.b, q, atoms, depth + 1)) return false;
                return mulPoly(p, q, out);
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
                        else if (slot > 256 || slot < -256) { expandCapHit = 4; return false; }
                    }
                    // Round 663: move the shifted key in with an
                    // end hint (the shift is injective, so no key
                    // repeats; a wrong hint only costs the search
                    // the old out[r] paid anyway, without its copy).
                    out.emplace_hint(out.end(), std::move(r), c / dc);
                }
                return true;
            }
            case Op::PowI: case Op::Pow: {
                int n;
                if (nd.op == Op::PowI) n = nd.n;
                else {
                    if (t[nd.b].op != Op::Const || t[nd.b].v != std::floor(t[nd.b].v) ||
                        t[nd.b].v > 1000000.0L || t[nd.b].v < -1000000.0L) break;  // atom below
                    n = static_cast<int>(t[nd.b].v);
                }
                if (n == 0) { out.clear(); out[MonoKey{}] = 1.0L; return true; }
                PolyMap base;
                if (!polyOf(nd.a, base, atoms, depth + 1)) return false;
                if (base.size() > 1 && (n > 256 || n < -256)) {
                    expandCapHit = 1; return false;
                }
                if (n < 0 && base.size() != 1) return false;
                if (base.size() == 1) {
                    // Monomial base: the power is one term, built
                    // directly (no repeated multiplication, no
                    // 256 atom-exponent guard -- a^300 is already
                    // in expanded form and must not refuse).
                    const auto& [bm, bc] = *base.begin();
                    if (bc == 0.0L) { out.clear(); return true; }
                    MonoKey m;
                    for (const auto& [key, e] : bm) {
                        const long long en =
                            static_cast<long long>(e) * n;
                        if (en > 1000000 || en < -1000000) {
                            expandCapHit = 4; return false;
                        }
                        if (en != 0)
                            m.emplace_hint(m.end(), key,
                                           static_cast<int>(en));
                    }
                    const long double cc =
                        std::pow(bc, static_cast<long double>(n));
                    if (!std::isfinite(cc)) {
                        expandCapHit = 4; return false;
                    }
                    out.clear();
                    out[m] = cc;
                    return true;
                }
                // Multi-term base, so n > 0 here (n < 0 refused above;
                // an empty base stays empty through mulPoly). From
                // n >= 3 the power stays encoded across steps
                // (powPolyMulti, round 659); smaller powers and wide
                // bases keep the repeated mulPoly loop.
                if (n >= 3 && base.size() > 1) {
                    const int r = powPolyMulti(base, n, out);
                    if (r != 0) return r > 0;
                }
                out.clear();
                out[MonoKey{}] = 1.0L;
                for (int k = 0; k < n; ++k) {
                    PolyMap step;
                    if (!mulPoly(out, base, step)) return false;
                    out = std::move(step);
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
                const std::unordered_map<std::string, Id>& atoms, bool& neg,
                const char* skip = nullptr) {
        neg = coeff < 0.0L;
        const long double ac = neg ? -coeff : coeff;
        Id r = 0;
        bool have = false;
        // With a skipped atom (expandPoly grouping by power of x)
        // the key is never empty just from the skip, so the
        // constant-term test looks at the non-skipped factors.
        const bool bare = m.empty() ||
            (skip && m.size() == 1 && m.begin()->first == skip);
        if (ac != 1.0L || bare) { r = cst(ac); have = true; }
        for (const auto& [key, e] : m) {
            if (skip && key == skip) continue;
            auto it = atoms.find(key);
            if (it == atoms.end()) continue;
            const Id f = e == 1 ? it->second : ipw(it->second, e);
            r = have ? mul(r, f) : f;
            have = true;
        }
        return have ? r : cst(1.0L);
    }
    // Round 665 (heavy algebraic core, part 8): flat resolved
    // atoms for building the expanded output. monoNode paid an
    // unordered_map find (string hash + bucket + scattered node)
    // for every factor of every term -- ~16000 finds for
    // expand((a+b+c+d)^30). expandPoly resolves its atoms once
    // into a sorted flat vector and this merge walk (MonoKey
    // iterates in key order too) matches factors against it with
    // short string compares on one cache-resident array; a factor
    // whose key is absent is dropped, exactly as monoNode does.
    // The built tree is node-for-node the same, so output is
    // byte-identical. Other monoNode callers (small polynomials)
    // keep the hash path.
    struct FlatAtom { std::string key; Id id; };
    Id monoNodeFlat(const MonoKey& m, long double coeff,
                    const std::vector<FlatAtom>& flat, bool& neg,
                    const char* skip = nullptr) {
        neg = coeff < 0.0L;
        const long double ac = neg ? -coeff : coeff;
        Id r = 0;
        bool have = false;
        const bool bare = m.empty() ||
            (skip && m.size() == 1 && m.begin()->first == skip);
        if (ac != 1.0L || bare) { r = cst(ac); have = true; }
        std::size_t j = 0;
        for (const auto& [key, e] : m) {
            if (skip && key == skip) continue;
            while (j < flat.size() && flat[j].key < key) ++j;
            if (j >= flat.size() || flat[j].key != key) continue;
            const Id f = e == 1 ? flat[j].id : ipw(flat[j].id, e);
            r = have ? mul(r, f) : f;
            have = true;
        }
        return have ? r : cst(1.0L);
    }

    // Round 667 (heavy algebraic core, part 10): a multi-term
    // power at the expandPoly root builds its output tree
    // straight from the encoded accumulator. The old path
    // converted powPolyMulti's result back to PolyMap first --
    // one std::map node per term plus one per factor (~26000
    // allocations for expand((a+b+c+d)^30)) -- only for
    // expandPoly to walk those maps again extracting degrees,
    // sorting terms with a map-walking comparator and matching
    // factors to atoms by string. Here the terms sort and build
    // on the exponent vectors: the universe is sorted, so atom
    // index order is atom-key order and the term order (power
    // of x descending, rest degree descending, rest key
    // lexicographic) and the factor order inside each term are
    // exactly the PolyMap path's -- the built tree, and its
    // printing, are byte-identical. Guards and fallbacks are
    // polyOf's: a guard hit in the power returns f unchanged
    // with expandCapHit set, a wide (> 16 atoms) or monomial
    // base falls through to the general path.
    Id buildExpandedEnc(
            const std::vector<std::string>& uni,
            const std::vector<std::pair<MonoVec, long double>>& acc,
            const std::unordered_map<std::string, Id>& atoms) {
        if (acc.empty()) return cst(0.0L);
        const int na = static_cast<int>(uni.size());
        int xi = -1;
        std::vector<Id> ids(uni.size(), 0);
        std::vector<char> present(uni.size(), 0);
        for (int i = 0; i < na; ++i) {
            const std::size_t u = static_cast<std::size_t>(i);
            if (uni[u] == "x") xi = i;
            const auto it = atoms.find(uni[u]);
            if (it != atoms.end()) { ids[u] = it->second; present[u] = 1; }
        }
        struct EncTerm { int xe; int deg; const MonoVec* v; long double c; };
        std::vector<EncTerm> terms;
        terms.reserve(acc.size());
        std::size_t factors = 0;
        for (const auto& [v, c] : acc) {
            int deg = 0;
            for (int i = 0; i < na; ++i) {
                const int e = v.e[static_cast<std::size_t>(i)];
                if (e != 0 && i != xi) { deg += e > 0 ? e : -e; ++factors; }
            }
            terms.push_back({xi >= 0 ? v.e[static_cast<std::size_t>(xi)] : 0,
                             deg, &v, c});
        }
        t.reserve(t.size() + 2 * factors + 3 * terms.size() + 16);
        std::sort(terms.begin(), terms.end(),
                  [xi, na](const EncTerm& u, const EncTerm& v) {
            if (u.xe != v.xe) return u.xe > v.xe;
            if (u.deg != v.deg) return u.deg > v.deg;
            int i = 0, j = 0;
            for (;;) {
                while (i < na && (i == xi ||
                       u.v->e[static_cast<std::size_t>(i)] == 0)) ++i;
                while (j < na && (j == xi ||
                       v.v->e[static_cast<std::size_t>(j)] == 0)) ++j;
                if (i >= na || j >= na) return i >= na && j < na;
                if (i != j) return i < j;
                const int eu = u.v->e[static_cast<std::size_t>(i)];
                const int ev = v.v->e[static_cast<std::size_t>(j)];
                if (eu != ev) return eu < ev;
                ++i; ++j;
            }
        });
        auto monoEnc = [&](const MonoVec& v, long double coeff, bool& neg) {
            neg = coeff < 0.0L;
            const long double ac = neg ? -coeff : coeff;
            int nz = 0;
            for (int i = 0; i < na; ++i)
                if (v.e[static_cast<std::size_t>(i)] != 0) ++nz;
            const bool bare = nz == 0 ||
                (nz == 1 && xi >= 0 && v.e[static_cast<std::size_t>(xi)] != 0);
            Id r = 0;
            bool have = false;
            if (ac != 1.0L || bare) { r = cst(ac); have = true; }
            for (int i = 0; i < na; ++i) {
                if (i == xi) continue;
                const std::size_t u = static_cast<std::size_t>(i);
                const int e = v.e[u];
                if (e == 0 || !present[u]) continue;
                const Id f = e == 1 ? ids[u] : ipw(ids[u], e);
                r = have ? mul(r, f) : f;
                have = true;
            }
            return have ? r : cst(1.0L);
        };
        Id result = 0;
        bool haveResult = false;
        for (std::size_t s = 0; s < terms.size();) {
            std::size_t e = s;
            while (e < terms.size() && terms[e].xe == terms[s].xe) ++e;
            const int xe = terms[s].xe;
            Id coeff = 0;
            bool haveCoeff = false, coeffNeg = false;
            for (std::size_t k = s; k < e; ++k) {
                bool neg = false;
                const Id term = monoEnc(*terms[k].v, terms[k].c, neg);
                if (!haveCoeff) { coeff = (neg && e - s > 1) ? ng(term) : term; haveCoeff = true; coeffNeg = neg && e - s == 1; }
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
            s = e;
        }
        return result;
    }
    // Round 669: is this expression a monomial (or zero, or a
    // guard hit) by shape alone -- constants, atoms, and
    // products/quotients/negations/integer powers of monomials?
    // An Add/Sub anywhere makes it non-monomial by shape even
    // when it would cancel to one ((a+b)^15-(a+b)^15); those
    // keep the general path. A Pow with a non-integer-constant
    // exponent is an atom to polyOf, hence monomial. Only
    // called after scanEncAtoms accepted the whole expression,
    // so nesting is within its depth guard.
    bool monomialShape(Id i) {
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Add: case Op::Sub: return false;
            case Op::Mul: case Op::Div:
                return monomialShape(nd.a) && monomialShape(nd.b);
            case Op::Neg: return monomialShape(nd.a);
            case Op::PowI: return monomialShape(nd.a);
            case Op::Pow:
                if (t[nd.b].op == Op::Const &&
                    t[nd.b].v == std::floor(t[nd.b].v) &&
                    t[nd.b].v <= 1000000.0L && t[nd.b].v >= -1000000.0L)
                    return monomialShape(nd.a);
                return true;  // atom, as in polyOf
            default: return true;
        }
    }
    // Round 682: the general-path output builder, extracted from
    // expandPoly so the exact rational path below builds its tree
    // through the same grouping/ordering code (byte-identical
    // output for the same coefficient map).
    Id buildExpandedMap(const PolyMap& p,
                        const std::unordered_map<std::string, Id>& atoms) {
        if (p.empty()) return cst(0.0L);
        // Group by power of x (descending); coefficient = sum over
        // the rest. Round 662: one flat sort of borrowed keys
        // instead of a copied MonoKey (a std::map of strings) per
        // term plus a comparator recomputing both degrees on
        // every comparison. The order is unchanged: power of x
        // descending, then rest degree descending, then the rest
        // key (the x entry skipped) lexicographically -- so the
        // built tree, and its printing, are byte-identical.
        struct ExpTerm { int xe; int deg; const MonoKey* m; long double c; };
        std::vector<ExpTerm> terms;
        terms.reserve(p.size());
        std::size_t factors = 0;
        for (const auto& [m, c] : p) {
            int xe = 0, deg = 0;
            factors += m.size();
            for (const auto& [k, e] : m) {
                if (k == "x") xe = e;
                else deg += e > 0 ? e : -e;
            }
            terms.push_back({xe, deg, &m, c});
        }
        // Round 665: resolve atoms once (sorted flat vector for
        // monoNodeFlat) and reserve the node arena for the tree
        // about to be built (a factor node + a mul per factor, a
        // coefficient and an add per term, slack for the group
        // joins), so building thousands of term nodes does not
        // repeatedly reallocate and copy the arena. Capacity only;
        // node ids and content are unchanged.
        std::vector<FlatAtom> flat;
        flat.reserve(atoms.size());
        for (const auto& [k, id] : atoms) flat.push_back({k, id});
        std::sort(flat.begin(), flat.end(),
                  [](const FlatAtom& u, const FlatAtom& v) {
                      return u.key < v.key;
                  });
        t.reserve(t.size() + 2 * factors + 3 * terms.size() + 16);
        std::sort(terms.begin(), terms.end(),
                  [](const ExpTerm& u, const ExpTerm& v) {
            if (u.xe != v.xe) return u.xe > v.xe;
            if (u.deg != v.deg) return u.deg > v.deg;
            auto iu = u.m->begin(), iv = v.m->begin();
            for (;;) {
                while (iu != u.m->end() && iu->first == "x") ++iu;
                while (iv != v.m->end() && iv->first == "x") ++iv;
                if (iu == u.m->end() || iv == v.m->end())
                    return iu == u.m->end() && iv != v.m->end();
                if (*iu != *iv) return *iu < *iv;
                ++iu; ++iv;
            }
        });
        Id result = 0;
        bool haveResult = false;
        for (std::size_t s = 0; s < terms.size();) {
            std::size_t e = s;
            while (e < terms.size() && terms[e].xe == terms[s].xe) ++e;
            const int xe = terms[s].xe;
            Id coeff = 0;
            bool haveCoeff = false, coeffNeg = false;
            for (std::size_t k = s; k < e; ++k) {
                bool neg = false;
                const Id term = monoNodeFlat(*terms[k].m, terms[k].c, flat, neg, "x");
                if (!haveCoeff) { coeff = (neg && e - s > 1) ? ng(term) : term; haveCoeff = true; coeffNeg = neg && e - s == 1; }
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
            s = e;
        }
        return result;
    }

    // Round 682 (heavy algebraic core, part 25): exact rational
    // coefficients in expandPoly, first brick of the exact-rational
    // foundation. Coefficients were long double end to end, so an
    // exact cancellation left residue terms behind:
    // expand((a/3+b/3)^2-(a+b)^2/9) printed 1.35e-20*a*b+... and
    // expand((a/3+1/3)^10-(a+1)^10/59049) eleven residue terms
    // instead of 0. When the input tree is a polynomial whose leaf
    // constants are exact rationals (integers, or a folded fraction
    // like 1/3 recovered by continued fractions within ~1 ulp --
    // a typed 0.333333333333333 does not qualify, nor do pi/sqrt(2)
    // folds) and at least one fraction or division is present, the
    // expansion is collected in exact rational arithmetic (int64
    // numerator/denominator, cross-cancelled, every operation
    // overflow-checked; no compiler extensions) and only converted
    // to long double for the output tree, so exact zeros drop and
    // surviving coefficients are the correctly rounded p/q. Any
    // overflow, non-rational constant, structural refusal or size
    // past the estimate cap (4096 terms, 2M pairs) falls back to
    // the existing paths untouched, which reproduce every guard
    // and refusal exactly as before; integer-only expansions never
    // take this path (already exact in long double at these sizes,
    // and the encoded collectors stay the hot path). Guards mirror
    // polyOf: |atom exponent| <= 256 in products and monomial
    // division, multi-term base |n| <= 256, monomial power exempt
    // up to 1e6. Declared scope change: a wide (>16 atoms) small
    // fractional expansion can now succeed where the general
    // path's 4096-pair cap refused -- the value is exact.
    struct Rat {
        long long p = 0, q = 1;  // q > 0, reduced
    };
    static unsigned long long ratGcd(unsigned long long a,
                                     unsigned long long b) {
        while (b) { const unsigned long long r = a % b; a = b; b = r; }
        return a;
    }
    static unsigned long long ratAbs(long long v) {
        return v < 0 ? 0ULL - static_cast<unsigned long long>(v)
                     : static_cast<unsigned long long>(v);
    }
    // Checked product of two int64 magnitudes kept in int64 range.
    static bool ratMulLL(long long a, long long b, long long& r) {
        if (a == 0 || b == 0) { r = 0; return true; }
        const unsigned long long ua = ratAbs(a), ub = ratAbs(b);
        if (ua > 9223372036854775807ULL / ub) return false;
        const unsigned long long u = ua * ub;
        r = (a < 0) != (b < 0) ? -static_cast<long long>(u)
                               : static_cast<long long>(u);
        return true;
    }
    static bool ratMul(const Rat& a, const Rat& b, Rat& r) {
        if (a.p == 0 || b.p == 0) { r = Rat{}; return true; }
        const long long g1 = static_cast<long long>(
            ratGcd(ratAbs(a.p), static_cast<unsigned long long>(b.q)));
        const long long g2 = static_cast<long long>(
            ratGcd(ratAbs(b.p), static_cast<unsigned long long>(a.q)));
        long long p, q;
        if (!ratMulLL(a.p / g1, b.p / g2, p)) return false;
        if (!ratMulLL(a.q / g2, b.q / g1, q)) return false;
        r = {p, q};
        return true;
    }
    static bool ratAdd(const Rat& a, const Rat& b, Rat& r) {
        if (a.p == 0) { r = b; return true; }
        if (b.p == 0) { r = a; return true; }
        const long long g = static_cast<long long>(ratGcd(
            static_cast<unsigned long long>(a.q),
            static_cast<unsigned long long>(b.q)));
        long long t1, t2, q;
        if (!ratMulLL(a.p, b.q / g, t1) || !ratMulLL(b.p, a.q / g, t2) ||
            !ratMulLL(a.q / g, b.q, q))
            return false;
        if ((t2 > 0 && t1 > 9223372036854775807LL - t2) ||
            (t2 < 0 && t1 < -9223372036854775807LL - t2))
            return false;
        long long p = t1 + t2;
        if (p == 0) { r = Rat{}; return true; }
        const long long g2 = static_cast<long long>(
            ratGcd(ratAbs(p), static_cast<unsigned long long>(q)));
        r = {p / g2, q / g2};
        return true;
    }
    static bool ratPow(const Rat& a, int n, Rat& r) {
        Rat base = a;
        if (n < 0) {
            if (a.p == 0) return false;
            base = a.p > 0 ? Rat{a.q, a.p} : Rat{-a.q, -a.p};
            n = -n;
        }
        r = Rat{1, 1};
        while (n) {
            if (n & 1) { if (!ratMul(r, base, r)) return false; }
            n >>= 1;
            if (n) { if (!ratMul(base, base, base)) return false; }
        }
        return true;
    }
    // Leaf constant -> exact rational, when it is one: an integer
    // up to 9e15, or a fraction p/q (q <= 1e6) within ~1 ulp of the
    // stored value (a folded 1/3 is correctly rounded, error at
    // most half an ulp; anything typed or transcendental that is
    // not that close to a small-denominator rational is refused).
    static bool ratFromConst(long double v, Rat& r,
                             long long maxQ = 1000000) {
        if (!std::isfinite(v)) return false;
        if (v == std::floor(v)) {
            if (std::fabs(v) > 9.0e15L) return false;
            r = {static_cast<long long>(v), 1};
            return true;
        }
        const long double av = std::fabs(v);
        long double x = av;
        long long pm2 = 0, pm1 = 1, qm2 = 1, qm1 = 0;
        long long bp = 0, bq = 1;
        for (int it = 0; it < 64; ++it) {
            const long double fa = std::floor(x);
            if (fa > 9.0e15L) break;
            const long long a = static_cast<long long>(fa);
            const long double pn = fa * static_cast<long double>(pm1) +
                                   static_cast<long double>(pm2);
            const long double qn = fa * static_cast<long double>(qm1) +
                                   static_cast<long double>(qm2);
            if (pn > 9.0e15L || qn > static_cast<long double>(maxQ))
                break;
            bp = static_cast<long long>(pn);
            bq = static_cast<long long>(qn);
            pm2 = pm1; pm1 = bp; qm2 = qm1; qm1 = bq;
            const long double frac = x - fa;
            if (frac < 1.0e-18L) break;
            x = 1.0L / frac;
        }
        if (bq < 2) return false;
        const long double approx =
            static_cast<long double>(bp) / static_cast<long double>(bq);
        const long double tol = 2.5e-16L * (av > 1.0L ? av : 1.0L);
        if (std::fabs(av - approx) > tol) return false;
        r = {v < 0 ? -bp : bp, bq};
        return true;
    }
    // Applicability scan: mirrors polyOf's traversal (atoms are
    // leaves), estimates an upper bound on the term count, and
    // requires a fraction or a division somewhere. False means
    // "not exact-path material", never an error.
    bool exactScan(Id i, int depth, long long& est, bool& hasFrac) const {
        if (depth > 64) return false;
        const Node nd = t[i];
        long long ea = 1, eb = 1;
        switch (nd.op) {
            case Op::Const: {
                Rat r;
                if (!ratFromConst(nd.v, r)) return false;
                if (r.q > 1) hasFrac = true;
                est = 1;
                return true;
            }
            case Op::Add: case Op::Sub:
                if (!exactScan(nd.a, depth + 1, ea, hasFrac) ||
                    !exactScan(nd.b, depth + 1, eb, hasFrac))
                    return false;
                est = ea + eb;
                return est <= 4096;
            case Op::Neg:
                if (!exactScan(nd.a, depth + 1, ea, hasFrac)) return false;
                est = ea;
                return true;
            case Op::Mul:
                if (!exactScan(nd.a, depth + 1, ea, hasFrac) ||
                    !exactScan(nd.b, depth + 1, eb, hasFrac))
                    return false;
                if (ea > 4096 / eb) return false;
                est = ea * eb;
                return true;
            case Op::Div:
                if (!exactScan(nd.a, depth + 1, ea, hasFrac) ||
                    !exactScan(nd.b, depth + 1, eb, hasFrac))
                    return false;
                hasFrac = true;
                est = ea;
                return true;
            case Op::PowI: case Op::Pow: {
                int n;
                if (nd.op == Op::PowI) n = nd.n;
                else {
                    if (t[nd.b].op != Op::Const ||
                        t[nd.b].v != std::floor(t[nd.b].v) ||
                        t[nd.b].v > 1000000.0L || t[nd.b].v < -1000000.0L) {
                        est = 1;  // atom, as in polyOf
                        return true;
                    }
                    n = static_cast<int>(t[nd.b].v);
                }
                if (n == 0) { est = 1; return true; }
                if (!exactScan(nd.a, depth + 1, ea, hasFrac)) return false;
                if (ea == 1) { est = 1; return true; }
                if (n < 0 || n > 256) return false;
                // C(ea+n-1, min(n, ea-1)) with an early cap.
                const long long kk = n < ea - 1 ? n : ea - 1;
                long double c = 1.0L;
                for (long long k = 1; k <= kk; ++k) {
                    c = c * static_cast<long double>(ea + n - k) /
                        static_cast<long double>(k);
                    if (c > 4096.0L) return false;
                }
                est = static_cast<long long>(c) + 1;
                return true;
            }
            default:
                est = 1;  // atom
                return true;
        }
    }
    using RatMap = std::map<MonoKey, Rat>;
    long long exactPairs = 0;
    bool exactMulPoly(const RatMap& p, const RatMap& q, RatMap& out) {
        exactPairs += static_cast<long long>(p.size()) *
                      static_cast<long long>(q.size());
        if (exactPairs > 2000000) return false;
        out.clear();
        for (const auto& [m1, c1] : p) {
            for (const auto& [m2, c2] : q) {
                Rat c;
                if (!ratMul(c1, c2, c)) return false;
                MonoKey m = m1;
                for (const auto& [k, e] : m2) {
                    int& slot = m[k];
                    slot += e;
                    if (slot == 0) m.erase(k);
                    else if (slot > 256 || slot < -256) return false;
                }
                auto it = out.find(m);
                if (it == out.end()) {
                    out.emplace(std::move(m), c);
                    if (out.size() > 65536) return false;
                } else {
                    Rat s;
                    if (!ratAdd(it->second, c, s)) return false;
                    if (s.p == 0) out.erase(it);
                    else it->second = s;
                }
            }
        }
        return true;
    }
    // polyOf mirrored in exact rational arithmetic. False on any
    // overflow or structural refusal; the caller falls back.
    bool exactPolyOf(Id i, RatMap& out,
                     std::unordered_map<std::string, Id>& atoms,
                     int depth = 0) {
        if (depth > 64) return false;
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Const: {
                Rat r;
                if (!ratFromConst(nd.v, r)) return false;
                out.clear();
                if (r.p != 0) out[MonoKey{}] = r;
                return true;
            }
            case Op::Add: case Op::Sub: {
                RatMap p, q;
                if (!exactPolyOf(nd.a, p, atoms, depth + 1) ||
                    !exactPolyOf(nd.b, q, atoms, depth + 1))
                    return false;
                out = std::move(p);
                for (auto& [m, c] : q) {
                    if (nd.op == Op::Sub) c.p = -c.p;
                    auto it = out.find(m);
                    if (it == out.end()) out.emplace(m, c);
                    else {
                        Rat s;
                        if (!ratAdd(it->second, c, s)) return false;
                        if (s.p == 0) out.erase(it);
                        else it->second = s;
                    }
                }
                return out.size() <= 65536;
            }
            case Op::Neg:
                if (!exactPolyOf(nd.a, out, atoms, depth + 1)) return false;
                for (auto& [m, c] : out) c.p = -c.p;
                return true;
            case Op::Mul: {
                RatMap p, q;
                if (!exactPolyOf(nd.a, p, atoms, depth + 1) ||
                    !exactPolyOf(nd.b, q, atoms, depth + 1))
                    return false;
                return exactMulPoly(p, q, out);
            }
            case Op::Div: {
                RatMap p, q;
                if (!exactPolyOf(nd.a, p, atoms, depth + 1) ||
                    !exactPolyOf(nd.b, q, atoms, depth + 1))
                    return false;
                if (q.size() != 1) return false;
                const auto& [dm, dc] = *q.begin();
                if (dc.p == 0) return false;
                const Rat inv = dc.p > 0 ? Rat{dc.q, dc.p}
                                         : Rat{-dc.q, -dc.p};
                out.clear();
                for (const auto& [m, c] : p) {
                    MonoKey r = m;
                    for (const auto& [k, e] : dm) {
                        int& slot = r[k];
                        slot -= e;
                        if (slot == 0) r.erase(k);
                        else if (slot > 256 || slot < -256) return false;
                    }
                    Rat cc;
                    if (!ratMul(c, inv, cc)) return false;
                    out.emplace_hint(out.end(), std::move(r), cc);
                }
                return true;
            }
            case Op::PowI: case Op::Pow: {
                int n;
                if (nd.op == Op::PowI) n = nd.n;
                else {
                    if (t[nd.b].op != Op::Const ||
                        t[nd.b].v != std::floor(t[nd.b].v) ||
                        t[nd.b].v > 1000000.0L || t[nd.b].v < -1000000.0L)
                        break;  // atom below
                    n = static_cast<int>(t[nd.b].v);
                }
                if (n == 0) { out.clear(); out[MonoKey{}] = Rat{1, 1}; return true; }
                RatMap base;
                if (!exactPolyOf(nd.a, base, atoms, depth + 1)) return false;
                if (base.size() > 1 && (n > 256 || n < -256)) return false;
                if (n < 0 && base.size() != 1) return false;
                if (base.empty()) { out.clear(); return true; }
                if (base.size() == 1) {
                    const auto& [bm, bc] = *base.begin();
                    if (bc.p == 0) { out.clear(); return true; }
                    MonoKey m;
                    for (const auto& [key, e] : bm) {
                        const long long en = static_cast<long long>(e) * n;
                        if (en > 1000000 || en < -1000000) return false;
                        if (en != 0)
                            m.emplace_hint(m.end(), key,
                                           static_cast<int>(en));
                    }
                    Rat cc;
                    if (!ratPow(bc, n, cc)) return false;
                    out.clear();
                    out[m] = cc;
                    return true;
                }
                out.clear();
                out[MonoKey{}] = Rat{1, 1};
                for (int k = 0; k < n; ++k) {
                    RatMap step;
                    if (!exactMulPoly(out, base, step)) return false;
                    out = std::move(step);
                }
                return true;
            }
            default: break;
        }
        const std::string key = atomKey(i);
        atoms.emplace(key, i);
        out.clear();
        out[MonoKey{{key, 1}}] = Rat{1, 1};
        return true;
    }
    bool exactExpandPoly(Id f, PolyMap& p,
                         std::unordered_map<std::string, Id>& atoms) {
        long long est = 0;
        bool hasFrac = false;
        if (!exactScan(f, 0, est, hasFrac) || !hasFrac) return false;
        RatMap rm;
        exactPairs = 0;
        if (!exactPolyOf(f, rm, atoms)) return false;
        p.clear();
        for (const auto& [m, c] : rm)
            p.emplace_hint(p.end(), m,
                           static_cast<long double>(c.p) /
                               static_cast<long double>(c.q));
        return true;
    }
    Id expandPoly(Id f) {
        // Round 682: exact rational collection first when the
        // tree qualifies (see exactExpandPoly); on any miss the
        // paths below run exactly as before.
        {
            PolyMap ep;
            std::unordered_map<std::string, Id> eatoms;
            eatoms.emplace("x", X);
            if (exactExpandPoly(f, ep, eatoms))
                return buildExpandedMap(ep, eatoms);
        }
        const Node fd = t[f];
        if (fd.op == Op::PowI || fd.op == Op::Pow) {
            int n = 0;
            bool ok = true;
            if (fd.op == Op::PowI) n = fd.n;
            else if (t[fd.b].op == Op::Const &&
                     t[fd.b].v == std::floor(t[fd.b].v) &&
                     t[fd.b].v <= 1000000.0L && t[fd.b].v >= -1000000.0L)
                n = static_cast<int>(t[fd.b].v);
            else ok = false;
            if (ok && n >= 3 && n <= 256) {
                std::unordered_map<std::string, Id> atoms;
                atoms.emplace("x", X);
                PolyMap base;
                if (!polyOf(fd.a, base, atoms)) return f;
                if (base.size() > 1) {
                    std::vector<std::string> uni;
                    std::vector<std::pair<MonoVec, long double>> acc;
                    const int r = powPolyMultiEnc(base, n, uni, acc);
                    if (r < 0) return f;  // guard hit, as polyOf
                    if (r > 0) return buildExpandedEnc(uni, acc, atoms);
                    // Wide base: general path below.
                }
            }
        }
        // Round 668: Add/Sub/Mul/Neg root containing a power
        // n >= 3 of a non-atom base, at most 16 atoms overall:
        // evaluate encoded end to end (polyEncOf) and build the
        // output from the accumulator, skipping every PolyMap
        // conversion in between. A refusal or guard hit returns
        // f unchanged, exactly as the general path below does
        // for these roots.
        // Round 669 (heavy algebraic core, part 12): the same
        // encoded root for a Pow root with n == 1 or 2 and for
        // a Div root, when a big power sits inside --
        // expand(((a+b+c+d)^15+e)^2) paid every PolyMap
        // conversion of the inner expansion plus the squaring
        // product's, and expand((a+b+c+d)^20/(e*f)) the same
        // for a monomial denominator. A Div root only takes
        // the encoded path when the denominator is monomial by
        // shape (monomialShape below): a non-monomial
        // denominator is a structural refusal whose general
        // path recurses into numerator and denominator
        // separately, already encoded at those roots, so
        // trying encoded first would only compute the
        // numerator twice. On a structural refusal inside a
        // monomial-shaped Div (zero denominator, negative
        // power of a multi-term base) the encoded path
        // reproduces that same recursion; on a guard hit it
        // falls through to the general path, which recomputes
        // and reproduces the cap code and the partial
        // numerator/denominator recursion internal callers
        // see today (guard hits are refusals, not the hot
        // path). Pow n == 1/2 refusals and guard hits return
        // f unchanged, as the general path does.
        int rootPowN = 0;
        bool rootPow12 = false;
        if (fd.op == Op::PowI) { rootPowN = fd.n; rootPow12 = true; }
        else if (fd.op == Op::Pow && t[fd.b].op == Op::Const &&
                 t[fd.b].v == std::floor(t[fd.b].v) &&
                 t[fd.b].v <= 1000000.0L && t[fd.b].v >= -1000000.0L) {
            rootPowN = static_cast<int>(t[fd.b].v);
            rootPow12 = true;
        }
        rootPow12 = rootPow12 && (rootPowN == 1 || rootPowN == 2);
        if (fd.op == Op::Add || fd.op == Op::Sub ||
            fd.op == Op::Mul || fd.op == Op::Neg ||
            fd.op == Op::Div || rootPow12) {
            std::vector<std::string> uni;
            std::unordered_map<std::string, Id> encAtoms;
            encAtoms.emplace("x", X);
            bool bigPow = false;
            if (scanEncAtoms(f, 0, uni, encAtoms, bigPow) && bigPow &&
                (fd.op != Op::Div || monomialShape(fd.b))) {
                std::sort(uni.begin(), uni.end());
                EncTerms acc;
                const int r = polyEncOf(f, 0, uni, encAtoms, acc);
                if (r == 1) return buildExpandedEnc(uni, acc, encAtoms);
                if (fd.op == Op::Div) {
                    if (r == 0)
                        return dv(expandPoly(fd.a), expandPoly(fd.b));
                    // Guard hit: fall through to the general path.
                } else return f;
            }
        }
        PolyMap p;
        std::unordered_map<std::string, Id> atoms;
        atoms.emplace("x", X);
        if (!polyOf(f, p, atoms)) {
            if (t[f].op == Op::Div) return dv(expandPoly(t[f].a), expandPoly(t[f].b));
            return f;
        }
        return buildExpandedMap(p, atoms);
    }

    // ---------- symbolic derivative (x; partials in y/z: multivariable part 1) ----------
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
                            "piecewise: x substitution undecidable (symbolic threshold)");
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
                                  static_cast<int>(nd.v));
            } else if (nd.op == Op::AppellF1) {
                r = appellNode(appellParams[static_cast<std::size_t>(nd.n)],
                               rec(nd.a, mask), rec(nd.b, mask));
            } else if (nd.op == Op::SHyp2F1) {
                const auto p = symHypParams[static_cast<std::size_t>(nd.n)];
                r = shypNode(rec(p[0], mask), rec(p[1], mask),
                             rec(p[2], mask), rec(nd.a, mask));
            } else if (nd.op == Op::SBessel) {
                r = sbesselNode(static_cast<int>(nd.v),
                                rec(symBesselParams[static_cast<std::size_t>(nd.n)], mask),
                                rec(nd.a, mask));
            } else if (nd.op == Op::SHyp1F1) {
                const auto p = symHyp1Params[static_cast<std::size_t>(nd.n)];
                r = shyp1Node(rec(p[0], mask), rec(p[1], mask),
                              rec(nd.a, mask));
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
                            "piecewise: x substitution undecidable (symbolic threshold)");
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
                                  static_cast<int>(nd.v));
            } else if (nd.op == Op::AppellF1) {
                r = appellNode(appellParams[static_cast<std::size_t>(nd.n)],
                               rec(nd.a, mask), rec(nd.b, mask));
            } else if (nd.op == Op::SHyp2F1) {
                const auto p = symHypParams[static_cast<std::size_t>(nd.n)];
                r = shypNode(rec(p[0], mask), rec(p[1], mask),
                             rec(p[2], mask), rec(nd.a, mask));
            } else if (nd.op == Op::SBessel) {
                r = sbesselNode(static_cast<int>(nd.v),
                                rec(symBesselParams[static_cast<std::size_t>(nd.n)], mask),
                                rec(nd.a, mask));
            } else if (nd.op == Op::SHyp1F1) {
                const auto p = symHyp1Params[static_cast<std::size_t>(nd.n)];
                r = shyp1Node(rec(p[0], mask), rec(p[1], mask),
                              rec(nd.a, mask));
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
            case Op::LambertWm1:  // same derivative formula, W_{-1} branch
            case Op::LambertW:  // d/dx W(u) = e^{-W(u)}/(1+W(u)) u'
                // (W/z = e^{-W}, so this form is also right at
                // z = 0, where it gives u'; singular at z = -1/e)
                return mul(dv(mk(Op::Exp, ng(i)), add(cst(1), i)),
                           diffWrt(nd.a, var));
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
                // k=3/4 (round 538): d/dx gamma(a,i*z) =
                // (i*z)^(a-1) e^(-i*z) i z', magnitude
                // exp((a-1) ln|z|) z', phase
                // (a-1)*atan2(z,0) - z + pi/2.
                const Id a = nd.a, z = nd.b;
                if (nd.v >= 3.0L) {
                    const Id mag = mul(mk(Op::Exp, mul(sub(a, cst(1)),
                                                       mk(Op::Ln, mk(Op::Abs, z)))),
                                       diffWrt(z, var));
                    const Id phase = add(sub(mul(sub(a, cst(1)),
                                                 mk(Op::Atan2, z, cst(0))),
                                             z),
                                         cst(std::numbers::pi_v<long double> / 2.0L));
                    return mul(mag, mk(nd.v == 4.0L ? Op::Sin : Op::Cos,
                                       phase));
                }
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
            case Op::SHyp1F1: {
                // d/dx 1F1(a;b;z) = (a/b) 1F1(a+1;b+1;z) z'
                // (parameters are x-free by construction).
                const auto p = symHyp1Params[static_cast<std::size_t>(nd.n)];
                return mul(dv(p[0], p[1]),
                           mul(shyp1Node(add(p[0], cst(1)),
                                         add(p[1], cst(1)), nd.a),
                               diffWrt(nd.a, var)));
            }
            case Op::SBessel: {
                // d/dz J_nu = (J_{nu-1} - J_{nu+1})/2 (same for Y);
                // d/dz I_nu = (I_{nu-1} + I_{nu+1})/2;
                // d/dz K_nu = -(K_{nu-1} + K_{nu+1})/2
                // (order is x-free by construction).
                const int kind = static_cast<int>(nd.v);
                const Id nu = symBesselParams[static_cast<std::size_t>(nd.n)];
                const Id lo = sbesselNode(kind, sub(nu, cst(1)), nd.a);
                const Id hi = sbesselNode(kind, add(nu, cst(1)), nd.a);
                const Id comb = kind == 2 ? add(lo, hi)
                                : kind == 3 ? ng(add(lo, hi))
                                            : sub(lo, hi);
                return mul(mul(cst(0.5L), comb), diffWrt(nd.a, var));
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
                // d/dx ∫_a^x (x-t)^(n-1)/(n-1)! f dt = I^(n-1) f  (a constant)
                if (var != 0)
                    throw std::runtime_error("partial derivative of an integral in y/z not supported yet (multivariable part 1)");
                if (t[nd.c].op == Op::Var && !t[nd.b].hasX)
                    return nd.n > 1 ? mk(Op::Int, nd.a, nd.b, nd.c, nd.n - 1) : nd.a;
                throw std::runtime_error("derivative of an integral with general limits not supported");
            }
            default: return cst(0);
        }
    }

    // Symbolic-order Bessel value (round 594): order and z
    // evaluated in long double (unbound parameter -> NaN), kernel
    // bessel_ld; out of domain is NaN, never a silent real part.
    long double evalSBessel(const Node& nd, bool useL) {
        auto ev = [&](Id i) {
            return useL ? evalL(i) : static_cast<long double>(eval(i));
        };
        return bessel_ld(static_cast<int>(nd.v),
                         ev(symBesselParams[static_cast<std::size_t>(nd.n)]),
                         ev(nd.a));
    }
    // Real symbolic-parameter 1F1 value (round 596): parameters
    // and z evaluated in long double (unbound parameter -> NaN),
    // kernel hyp1f1_ld; a pole in b is NaN unless terminating.
    long double evalSHyp1(const Node& nd, bool useL) {
        const auto& p = symHyp1Params[static_cast<std::size_t>(nd.n)];
        auto ev = [&](Id i) {
            return useL ? evalL(i) : static_cast<long double>(eval(i));
        };
        return hyp1f1_ld(ev(p[0]), ev(p[1]), ev(nd.a));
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
        // Round 1088: relative threshold (see parser.hpp) --
        // a tiny complex value must read NaN here, not its
        // real part.
        if (fabsl(r.imag()) > 1e-12L * std::abs(r))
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
    // ---------- derivative-node evaluation (round 1212) ----------
    // Value of a registered derivative node i = g^(k) at x.  The
    // symbolic derivative tree cancels catastrophically for removable
    // forms at small x (probe r1193: d((sin x - x)/x^3) at 1e-6 gave
    // -83.25 in double and -0.0288 in long double, truth 1.67e-8;
    // d((1-cos x)/x^2) at 1e-8 gave 1e8).  Detector: evaluate the tree
    // in double and in long double; rounding cancellation scales with
    // eps, so agreement to 1e-13 relative (5e-16 in precise mode)
    // certifies the long-double value, and disagreement routes to the
    // Taylor/Laurent series of g around an exact centre (0 or a
    // written shift), summed at x (round 1210 jet machinery; centred
    // at x itself the jet would inherit the cancellation).  A g
    // containing abs/floor/piecewise/max/min can agree with itself
    // and still be wrong at an exact kink/jump (d(floor(x)) = 0 at
    // x = 1), so exact suspicion routes to one-sided difference
    // quotients.  When nothing certifies and the direct value is
    // finite, the direct long-double value stands; when it is not
    // finite, the quotient/limit decides (d(x*abs(x)) at 0 is 0), and
    // if that does not exist either the refusal is clean instead of
    // -nan/inf (d(abs(x)) at 0, d(sqrt(x)) at 0).
    bool derivHasNonAnalytic(Id g) {
        const auto it = derivNonAnalytic.find(g);
        if (it != derivNonAnalytic.end()) return it->second != 0;
        bool found = false;
        std::vector<Id> st{g};
        std::unordered_set<Id> seen;
        while (!st.empty() && !found) {
            const Id i = st.back(); st.pop_back();
            if (i == NIL || i >= t.size() || !seen.insert(i).second) continue;
            const Node nd = t[i];
            if (nd.op == Op::Abs || nd.op == Op::Floor || nd.op == Op::Pw ||
                nd.op == Op::Max || nd.op == Op::Min || nd.op == Op::Dirac)
                found = true;
            st.push_back(nd.a); st.push_back(nd.b); st.push_back(nd.c);
        }
        derivNonAnalytic[g] = found ? 1 : 0;
        return found;
    }
    // Shift centres written in g: subterms x-c, c-x, x+c, a*x-c and
    // kin contribute c (the removable point / kink location as
    // written, exact), plus 0 and the nearest integer/half/quarter.
    std::vector<long double> derivCentres(Id g, long double x) {
        std::vector<long double> cs{0.0L, std::round(x),
                                    std::round(2.0L * x) / 2.0L,
                                    std::round(4.0L * x) / 4.0L};
        std::vector<Id> st{g};
        std::unordered_set<Id> seen;
        auto affine = [&](Id i, long double& a, long double& b) -> bool {
            const Node nd = t[i];
            if (nd.op == Op::Var) { a = 1.0L; b = 0.0L; return true; }
            if (nd.op == Op::Mul) {
                const Node u = t[nd.a], v = t[nd.b];
                if (u.op == Op::Const && v.op == Op::Var) { a = u.v; b = 0.0L; return true; }
                if (v.op == Op::Const && u.op == Op::Var) { a = v.v; b = 0.0L; return true; }
            }
            if (nd.op == Op::Neg && t[nd.a].op == Op::Var) { a = -1.0L; b = 0.0L; return true; }
            return false;
        };
        while (!st.empty()) {
            const Id i = st.back(); st.pop_back();
            if (i == NIL || i >= t.size() || !seen.insert(i).second) continue;
            const Node nd = t[i];
            if (nd.op == Op::Add || nd.op == Op::Sub) {
                long double a = 0, b = 0;
                const long double sgn = nd.op == Op::Add ? 1.0L : -1.0L;
                if (affine(nd.a, a, b) && t[nd.b].op == Op::Const && a != 0.0L)
                    cs.push_back(-sgn * t[nd.b].v / a);
                else if (t[nd.a].op == Op::Const && affine(nd.b, a, b) && a != 0.0L)
                    cs.push_back(t[nd.a].v / (sgn * a));
            }
            st.push_back(nd.a); st.push_back(nd.b); st.push_back(nd.c);
        }
        std::sort(cs.begin(), cs.end(), [&](long double p, long double q) {
            return std::fabs(x - p) < std::fabs(x - q);
        });
        cs.erase(std::unique(cs.begin(), cs.end()), cs.end());
        if (cs.size() > 12) cs.resize(12);
        return cs;
    }
    // Derivative from the Taylor/Laurent series of g around a centre
    // c, summed at x: sum_n falling(n,k) c_n (x-c)^(n-k).  The jet
    // must be centred at an exact removable point (or a plain point
    // of analyticity), not at x itself: centred at x = 1e-6 the
    // numerator coefficient sin(x)-x already carries the cancellation
    // and the jet inherits it (measured: -0.0268 for 1.67e-8, same
    // order as the direct tree).  Certified per centre by agreement
    // of two truncation orders, a decaying tail and bounded term
    // cancellation; a non-analytic g never takes this path (a branch
    // series summed across a kink would certify the wrong branch).
    bool derivSeriesValue(Id g, int k, long double x, long double& out) {
        if (derivHasNonAnalytic(g)) return false;
        for (const long double c : derivCentres(g, x)) {
            const long double dx = x - c;
            long double sums[2] = {0.0L, 0.0L};
            bool ok = true;
            for (int trial = 0; trial < 2 && ok; ++trial) {
                tjK = k + (trial == 0 ? 40 : 88);
                tjMemo.clear();
                TaylorJet j;
                try { j = tjEval(g, c); }
                catch (const JetFail&) { ok = false; break; }
                catch (const JetRefuse&) { ok = false; break; }
                long double sum = 0.0L, maxTerm = 0.0L, tail = 0.0L;
                for (std::size_t idx = 0; idx < j.c.size(); ++idx) {
                    const int n = j.v + static_cast<int>(idx);
                    const long double coef = j.c[idx];
                    if (coef == 0.0L) continue;
                    long double fall = 1.0L;
                    for (int m = 0; m < k; ++m)
                        fall *= static_cast<long double>(n - m);
                    if (fall == 0.0L) continue;
                    if (dx == 0.0L && n < k) { ok = false; break; }
                    const long double term =
                        fall * coef * powil(dx, n - k);
                    if (!std::isfinite(term)) { ok = false; break; }
                    sum += term;
                    maxTerm = std::max(maxTerm, std::fabs(term));
                    if (idx + 6 >= j.c.size())
                        tail = std::max(tail, std::fabs(term));
                }
                if (!ok || !std::isfinite(sum)) { ok = false; break; }
                const long double scale =
                    std::max(std::fabs(sum), 1e-280L);
                if (tail > 1e-13L * scale) ok = false;
                if (maxTerm > 1e7L * scale && sum != 0.0L) ok = false;
                sums[trial] = sum;
            }
            if (!ok) continue;
            const long double tol = kPrecise ? 1e-15L : 1e-13L;
            if (std::fabs(sums[0] - sums[1]) <=
                tol * std::max(std::fabs(sums[1]), 1e-280L)) {
                out = sums[1];
                return true;
            }
        }
        return false;
    }
    // Exact kink/jump suspicion at x for a non-analytic g: an abs
    // argument exactly 0, a floor argument exactly integer, max/min
    // arguments exactly equal, or x exactly at a piecewise threshold.
    bool derivSuspicious(Id g, long double x) {
        const double savedX = xv;
        const long double savedXL = xvl;
        xv = static_cast<double>(x);
        xvl = x;
        bool found = false;
        std::vector<Id> st{g};
        std::unordered_set<Id> seen;
        while (!st.empty() && !found) {
            const Id i = st.back(); st.pop_back();
            if (i == NIL || i >= t.size() || !seen.insert(i).second) continue;
            const Node nd = t[i];
            if (nd.op == Op::Abs && evalL(nd.a) == 0.0L) found = true;
            else if (nd.op == Op::Floor) {
                const long double u = evalL(nd.a);
                if (std::isfinite(u) && u == std::floor(u)) found = true;
            } else if ((nd.op == Op::Max || nd.op == Op::Min) &&
                       evalL(nd.a) == evalL(nd.b))
                found = true;
            else if (nd.op == Op::Pw && evalL(nd.b) == x)
                found = true;
            st.push_back(nd.a); st.push_back(nd.b); st.push_back(nd.c);
        }
        xv = savedX;
        xvl = savedXL;
        return found;
    }
    // One-sided difference-quotient limits of g at x (k = 1): the
    // arbiter at an exact kink/jump and a fallback when the series
    // cannot certify.  Returns false when either side does not
    // converge or the sides disagree.
    bool derivQuotientValue(Id g, long double x, long double& out) {
        const double savedX = xv;
        const long double savedXL = xvl;
        xv = static_cast<double>(x);
        xvl = x;
        const long double gx = evalL(g);
        xv = savedX;
        xvl = savedXL;
        if (!std::isfinite(gx)) return false;
        auto quotient = [&](int s, long double& r) -> bool {
            auto F = [&](long double h) {
                // Below ulp(x) the shifted point rounds back to x and
                // the quotient collapses to 0 -- the deep-scale
                // consultation in limitSeqRetry would then "confirm"
                // 0 at a shifted kink (d(abs(x-1)) at 1, round 1212
                // harness).  Undefined there instead.
                if (x + h == x)
                    return std::numeric_limits<long double>::quiet_NaN();
                xv = static_cast<double>(x + h);
                xvl = x + h;
                const long double v = (evalL(g) - gx) / h;
                xv = savedX;
                xvl = savedXL;
                return v;
            };
            try { r = limitSeqL(F, 0.0L, s, "d"); }
            catch (const std::runtime_error&) { return false; }
            return std::isfinite(r);
        };
        long double lp = 0.0L, lm = 0.0L;
        const bool qp = quotient(+1, lp), qm = quotient(-1, lm);
        if (std::getenv("CALC_DEBUG_DERIV"))
            std::fprintf(stderr, "[quot] qp=%d lp=%.17Lg qm=%d lm=%.17Lg gx=%.17Lg\n", (int)qp, lp, (int)qm, lm, gx);
        if (!qp || !qm) return false;
        if (std::fabs(lp - lm) >
            1e-9L * std::max({std::fabs(lp), std::fabs(lm), 1e-280L}))
            return false;
        out = 0.5L * (lp + lm);
        return true;
    }
    long double derivValue(Id i, long double x) {
        const auto [g, k] = dmap.at(i);
        derivActive.insert(i);
        struct Guard {
            EngineBase& e; Id i;
            ~Guard() { e.derivActive.erase(i); }
        } guard{*this, i};
        const double savedX = xv;
        const long double savedXL = xvl;
        xv = static_cast<double>(x);
        xvl = x;
        const long double vL = evalLRaw(i);
        const double vD = evalRaw(i);
        xv = savedX;
        xvl = savedXL;
        const bool finiteL = std::isfinite(vL);
        const bool nonAnalytic = derivHasNonAnalytic(g);
        const bool suspicious = nonAnalytic && derivSuspicious(g, x);
        if (std::getenv("CALC_DEBUG_DERIV"))
            std::fprintf(stderr, "[deriv] i=%u g=%u k=%d x=%.17Lg vL=%.17Lg vD=%.17g nonAn=%d susp=%d\n",
                         i, g, k, x, vL, vD, (int)nonAnalytic, (int)suspicious);
        if (finiteL && std::isfinite(vD) && !suspicious) {
            const long double tol = kPrecise ? 5e-16L : 1e-13L;
            if (std::fabs(vL - static_cast<long double>(vD)) <=
                tol * std::max(std::fabs(vL), 1e-280L)) {
                // Exact agreement on 0 can still be cancellation
                // (d((tan x - x)/x^3) at 1e-10 is 2.7e-11, both
                // precisions round the tree to exactly 0): let the
                // series arbitrate before trusting it.
                if (vL != 0.0L) return vL;
                long double sv = 0.0L;
                if (derivSeriesValue(g, k, x, sv)) return sv;
                return vL;
            }
        }
        long double v = 0.0L;
        if (derivSeriesValue(g, k, x, v)) return v;
        if (k == 1 && (suspicious || !finiteL ||
                       (finiteL && std::isfinite(vD)))) {
            if (derivQuotientValue(g, x, v)) return v;
            if (suspicious)
                throw std::runtime_error(
                    "d: derivative does not exist at x");
        }
        if (finiteL) return vL;
        try {
            v = limitAtL(i, x, 0);
            if (std::isfinite(v)) return v;
        } catch (const std::runtime_error&) {
        }
        throw std::runtime_error(
            "d: derivative does not exist or is not finite at x");
    }
    // Value of a derivative base g itself at x, with the same
    // detector/series rescue (k = 0): int(d(g),a,b) evaluates g at
    // the endpoints through the antiderivative dispatch, and a
    // removable g cancels there exactly as its derivative did.
    long double derivBaseValue(Id i, long double x) {
        derivActive.insert(i);
        struct Guard {
            EngineBase& e; Id i;
            ~Guard() { e.derivActive.erase(i); }
        } guard{*this, i};
        const double savedX = xv;
        const long double savedXL = xvl;
        xv = static_cast<double>(x);
        xvl = x;
        const long double vL = evalLRaw(i);
        const double vD = evalRaw(i);
        xv = savedX;
        xvl = savedXL;
        if (std::isfinite(vL) && std::isfinite(vD) && vL != 0.0L) {
            const long double tol = kPrecise ? 5e-16L : 1e-13L;
            if (std::fabs(vL - static_cast<long double>(vD)) <=
                tol * std::max(std::fabs(vL), 1e-280L))
                return vL;
        }
        long double v = 0.0L;
        if (derivSeriesValue(i, 0, x, v)) return v;
        return vL;
    }
    bool isDerivBase(Id i) const {
        return derivBases.find(i) != derivBases.end() &&
               derivActive.find(i) == derivActive.end() &&
               dmap.find(i) == dmap.end();
    }
    bool isDerivNode(Id i) const {
        return dmap.find(i) != dmap.end() &&
               derivActive.find(i) == derivActive.end();
    }

    // ---------- recursive evaluation (reference and constant folding) ----------
    double eval(Id i) {
        if (isDerivNode(i))
            return static_cast<double>(derivValue(i, static_cast<long double>(xv)));
        if (isDerivBase(i))
            return static_cast<double>(derivBaseValue(i, static_cast<long double>(xv)));
        return evalRaw(i);
    }
    double evalRaw(Id i) {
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
            case Op::LambertW: return static_cast<double>(lambertw_ld(eval(nd.a)));
            case Op::LambertWm1: return static_cast<double>(lambertwm1_ld(eval(nd.a)));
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
                    nd.v >= 3.0L ? cgammainc_i_cld(eval(nd.a), eval(nd.b))
                                 : cgammainc_cld(eval(nd.a), eval(nd.b));
                return static_cast<double>(static_cast<int>(nd.v) % 2 == 0
                                               ? r.imag() : r.real());
            }
            case Op::AppellF1: {
                const auto& p = appellParams[static_cast<std::size_t>(nd.n)];
                return static_cast<double>(appellf1_ld(p[0], p[1], p[2],
                                                       eval(nd.a), eval(nd.b)));
            }
            case Op::SHyp2F1: return static_cast<double>(evalSHyp(nd, false));
            case Op::SBessel: return static_cast<double>(evalSBessel(nd, false));
            case Op::SHyp1F1: return static_cast<double>(evalSHyp1(nd, false));
            case Op::SCHyp2F1: return static_cast<double>(evalSCHyp(nd, false));
            case Op::Hypot: return std::hypot(eval(nd.a), eval(nd.b));
            case Op::Atan2: return std::atan2(eval(nd.a), eval(nd.b));
            case Op::Max: return std::fmax(eval(nd.a), eval(nd.b));
            case Op::Min: return std::fmin(eval(nd.a), eval(nd.b));
            case Op::Int: return evalInt(nd);
        }
        return 0.0;
    }

    // ---------- evaluation in long double (for the limit engine) ----------
    // Same traversal as eval, but in long double (eps ~1e-19): the numeric
    // limit evaluates f(a+h) with h -> 0, and in double the cancellation
    // (e.g. 1-cos(h) ~ h^2/2, ln(1+h) ~ h) destroys precision before the
    // extrapolation converges. Op::Int falls to evalInt in double (rare
    // inside a limit; quadrature is already the error source there).
    long double evalL(Id i) {
        if (isDerivNode(i)) return derivValue(i, xvl);
        if (isDerivBase(i)) return derivBaseValue(i, xvl);
        if (evalLMemoOn && i < evalLMemoStamp.size()) {
            if (evalLMemoStamp[i] == evalLMemoGen)
                return evalLMemoVal[i];
            const long double r = evalLRaw(i);
            if (i < evalLMemoStamp.size()) {
                evalLMemoStamp[i] = evalLMemoGen;
                evalLMemoVal[i] = r;
            }
            return r;
        }
        return evalLRaw(i);
    }
    long double evalLRaw(Id i) {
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
                // Cancellation-proof stable forms (item 9, part 7):
                // exp(X)-1 -> expm1, C^X-1 -> expm1(X*ln C),
                // 1-cos(X) -> 2*sin(X/2)^2, 1-cosh(X) -> -2*sinh(X/2)^2,
                // sqrt(X)-1 -> (X-1)/(sqrt(X)+1). Mathematically
                // identical; only the rounding error changes.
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
                        // sqrt(1+X)-1 = X/(sqrt(1+X)+1): evaluates X directly,
                        // without going through fl(1+X)-1 (which loses X when
                        // X << 1); otherwise, (u-1)/(sqrt(u)+1).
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
                // ln(1+X) -> log1pl(X): avoids the cancellation in 1+X
                // when X -> 0 (item 9, part 7).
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
            case Op::LambertW: return lambertw_ld(evalL(nd.a));
            case Op::LambertWm1: return lambertwm1_ld(evalL(nd.a));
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
                    nd.v >= 3.0L ? cgammainc_i_cld(evalL(nd.a), evalL(nd.b))
                                 : cgammainc_cld(evalL(nd.a), evalL(nd.b));
                return static_cast<int>(nd.v) % 2 == 0 ? r.imag() : r.real();
            }
            case Op::AppellF1: {
                const auto& p = appellParams[static_cast<std::size_t>(nd.n)];
                return appellf1_ld(p[0], p[1], p[2], evalL(nd.a), evalL(nd.b));
            }
            case Op::SHyp2F1: return evalSHyp(nd, true);
            case Op::SBessel: return evalSBessel(nd, true);
            case Op::SHyp1F1: return evalSHyp1(nd, true);
            case Op::SCHyp2F1: return evalSCHyp(nd, true);
            case Op::Hypot: return std::hypot(evalL(nd.a), evalL(nd.b));
            case Op::Atan2: return std::atan2(evalL(nd.a), evalL(nd.b));
            case Op::Max: return std::fmax(evalL(nd.a), evalL(nd.b));
            case Op::Min: return std::fmin(evalL(nd.a), evalL(nd.b));
            case Op::Int: {
                if (kPrecise) return evalIntL(nd);  // precise mode (item 9, part 1)
                const double s = xv;
                xv = static_cast<double>(xvl);
                const double r = evalInt(nd);
                xv = s;
                return static_cast<long double>(r);
            }
        }
        return 0.0L;
    }


    // Round 944: compiled batch program for the round-925/942
    // acceptance scan (Cat approved route (a) on 25/12: batch /
    // filter evaluation WITHOUT loosening the scan).  Nodes are
    // not interned, so diff(F) repeats structurally identical
    // subtrees under distinct Ids; the round-943 memo only
    // collapses sharing by Id, and the scan still re-evaluated
    // every structural duplicate (sin/cos/exp in long double)
    // at all 4095 grid points -- int(e^(2x)/cos(x)^3) still
    // took 7.0 s after round 943.  compileScanProg flattens f
    // and F' into one postorder instruction list with
    // structural deduplication (same op on the same child
    // registers, same n/v): each unique subexpression is
    // evaluated once per grid point, iteratively, with no
    // recursion and no memo stamps.  Every instruction mirrors
    // evalLRaw exactly, including the Sub/Ln cancellation-proof
    // peek variants (encoded as variant + extra operand), so
    // fv/dvv are bit-identical to the evalL path; the grid,
    // tolerance and excuse logic of the scan are untouched.
    // Instructions whose value the peek path would not use are
    // still computed (pure functions; an unused inf/NaN register
    // never propagates).  Any Op::Int in the tree, or a program
    // over the size cap, refuses compilation and the caller
    // keeps the round-943 evalL path unchanged.
    struct ScanIns {
        Op op;
        int a = -1, b = -1, c = -1, extra = -1;
        int n = 0;
        int variant = 0;
        long double v = 0.0L;
        Id src = 0;  // representative node (side-table ops)
    };
    struct ScanProg {
        std::vector<ScanIns> ins;
        int rootF = -1, rootD = -1;
        // Round 948: instruction count after building f alone;
        // the first fIns instructions evaluate f exactly (all
        // its dependencies precede it), which lets the staged
        // acceptance scan sample f densely without paying for
        // the F' instructions (kernels included).
        std::size_t fIns = 0;
        bool ok = false;
    };
    bool compileScanProg(Id f, Id dF, ScanProg& prog) {
        struct Key {
            Op op; int a, b, c, extra, n, variant;
            long double v;
            bool operator==(const Key& o) const {
                return op == o.op && a == o.a && b == o.b &&
                       c == o.c && extra == o.extra && n == o.n &&
                       variant == o.variant && v == o.v;
            }
        };
        struct KeyHash {
            std::size_t operator()(const Key& k) const {
                std::size_t h = static_cast<std::size_t>(k.op) + 0x9e3779b9u;
                auto mix = [&](std::size_t x) {
                    h ^= x + 0x9e3779b9u + (h << 6) + (h >> 2);
                };
                mix(static_cast<std::size_t>(k.a + 1));
                mix(static_cast<std::size_t>(k.b + 1));
                mix(static_cast<std::size_t>(k.c + 1));
                mix(static_cast<std::size_t>(k.extra + 1));
                mix(static_cast<std::size_t>(k.n));
                mix(static_cast<std::size_t>(k.variant));
                mix(std::hash<long double>{}(k.v));
                return h;
            }
        };
        std::unordered_map<Id, int> byId;
        std::unordered_map<Key, int, KeyHash> byStruct;
        auto arity = [](Op op) -> int {
            switch (op) {
                case Op::Const: case Op::Var: case Op::VarY:
                case Op::VarYp: case Op::VarZ: case Op::VarU:
                case Op::Param: return 0;
                case Op::Pw: return 3;
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min:
                case Op::Hyp2F1: case Op::CDilog:
                case Op::CGammaInc: case Op::AppellF1:
                case Op::SCHyp2F1: return 2;
                case Op::Int: return -1;
                default: return 1;
            }
        };
        std::function<int(Id)> build = [&](Id root) -> int {
            // Iterative postorder; byId collapses Id sharing,
            // byStruct collapses structural duplicates.
            std::vector<std::pair<Id, bool>> st;
            st.emplace_back(root, false);
            while (!st.empty()) {
                const auto [i, done] = st.back();
                st.pop_back();
                if (byId.count(i)) continue;
                const Node nd = t[i];
                const int ar = arity(nd.op);
                if (ar < 0) return -1;
                if (!done) {
                    st.emplace_back(i, true);
                    if (ar >= 1) st.emplace_back(nd.a, false);
                    if (ar >= 2) st.emplace_back(nd.b, false);
                    if (ar >= 3) st.emplace_back(nd.c, false);
                    continue;
                }
                ScanIns in;
                in.op = nd.op; in.n = nd.n; in.v = nd.v; in.src = i;
                if (ar >= 1) in.a = byId[nd.a];
                if (ar >= 2) in.b = byId[nd.b];
                if (ar >= 3) in.c = byId[nd.c];
                if (nd.op == Op::Sub) {
                    const Node l = t[nd.a], r = t[nd.b];
                    auto regOf = [&](Id j) {
                        auto it = byId.find(j);
                        return it == byId.end() ? -1 : it->second;
                    };
                    if (r.op == Op::Const && r.v == 1.0L) {
                        if (l.op == Op::Exp) { in.variant = 1; in.extra = regOf(l.a); }
                        else if (l.op == Op::Pow && t[l.a].op == Op::Const && t[l.a].v > 0.0L) {
                            in.variant = 2; in.extra = regOf(l.b);
                            in.v = std::log(t[l.a].v);
                        } else if (l.op == Op::Cos) { in.variant = 3; in.extra = regOf(l.a); }
                        else if (l.op == Op::PowI && l.n == 2 && t[l.a].op == Op::Cos) {
                            in.variant = 4; in.extra = regOf(t[l.a].a);
                        } else if (l.op == Op::Cosh) { in.variant = 5; in.extra = regOf(l.a); }
                        else if (l.op == Op::Sqrt) {
                            const Node sq = t[l.a];
                            in.extra = regOf(l.a);
                            if (sq.op == Op::Add && t[sq.a].op == Op::Const && t[sq.a].v == 1.0L) {
                                in.variant = 6; in.c = regOf(sq.b);
                            } else if (sq.op == Op::Add && t[sq.b].op == Op::Const && t[sq.b].v == 1.0L) {
                                in.variant = 7; in.c = regOf(sq.a);
                            } else in.variant = 8;
                        }
                    } else if (l.op == Op::Const && l.v == 1.0L) {
                        if (r.op == Op::Exp) { in.variant = 9; in.extra = regOf(r.a); }
                        else if (r.op == Op::Pow && t[r.a].op == Op::Const && t[r.a].v > 0.0L) {
                            in.variant = 10; in.extra = regOf(r.b);
                            in.v = std::log(t[r.a].v);
                        } else if (r.op == Op::Cos) { in.variant = 11; in.extra = regOf(r.a); }
                        else if (r.op == Op::PowI && r.n == 2 && t[r.a].op == Op::Cos) {
                            in.variant = 12; in.extra = regOf(t[r.a].a);
                        } else if (r.op == Op::Cosh) { in.variant = 13; in.extra = regOf(r.a); }
                        else if (r.op == Op::Sqrt) {
                            const Node sq = t[r.a];
                            in.extra = regOf(r.a);
                            if (sq.op == Op::Add && t[sq.a].op == Op::Const && t[sq.a].v == 1.0L) {
                                in.variant = 14; in.c = regOf(sq.b);
                            } else if (sq.op == Op::Add && t[sq.b].op == Op::Const && t[sq.b].v == 1.0L) {
                                in.variant = 15; in.c = regOf(sq.a);
                            } else in.variant = 16;
                        }
                    }
                    if (in.variant != 0 && in.extra < 0) return -1;
                } else if (nd.op == Op::Ln) {
                    const Node ch = t[nd.a];
                    if (ch.op == Op::Add) {
                        auto regOf = [&](Id j) {
                            auto it = byId.find(j);
                            return it == byId.end() ? -1 : it->second;
                        };
                        if (t[ch.a].op == Op::Const && t[ch.a].v == 1.0L) {
                            in.variant = 1; in.extra = regOf(ch.b);
                        } else if (t[ch.b].op == Op::Const && t[ch.b].v == 1.0L) {
                            in.variant = 2; in.extra = regOf(ch.a);
                        }
                        if (in.variant != 0 && in.extra < 0) return -1;
                    }
                }
                const Key key{in.op, in.a, in.b, in.c, in.extra,
                              in.n, in.variant, in.v};
                auto it = byStruct.find(key);
                int reg;
                if (it != byStruct.end()) {
                    reg = it->second;
                } else {
                    if (prog.ins.size() >= 262144) return -1;
                    reg = static_cast<int>(prog.ins.size());
                    prog.ins.push_back(in);
                    byStruct.emplace(key, reg);
                }
                byId[i] = reg;
            }
            return byId[root];
        };
        prog.rootF = build(f);
        if (prog.rootF < 0) return false;
        prog.fIns = prog.ins.size();
        prog.rootD = build(dF);
        if (prog.rootD < 0) return false;
        prog.ok = true;
        return true;
    }
    // Evaluate a compiled scan program at x (xvl must already be
    // x, as in the evalL path); regs is caller-owned scratch.
    void runScanProg(const ScanProg& prog, long double x,
                     std::vector<long double>& regs,
                     std::size_t limit = static_cast<std::size_t>(-1)) {
        regs.resize(prog.ins.size());
        const std::size_t nIns = std::min(limit, prog.ins.size());
        for (std::size_t pc = 0; pc < nIns; ++pc) {
            const ScanIns& in = prog.ins[pc];
            const long double A = in.a >= 0 ? regs[static_cast<std::size_t>(in.a)] : 0.0L;
            const long double B = in.b >= 0 ? regs[static_cast<std::size_t>(in.b)] : 0.0L;
            long double r = 0.0L;
            switch (in.op) {
                case Op::Const: r = in.v; break;
                case Op::Var: r = x; break;
                case Op::VarY: r = yv; break;
                case Op::VarYp: r = ypv; break;
                case Op::VarZ: r = zv; break;
                case Op::VarU: r = uv[static_cast<std::size_t>(in.n)]; break;
                case Op::Param: r = paramVals[static_cast<std::size_t>(in.n)]; break;
                case Op::Add: r = A + B; break;
                case Op::Sub: {
                    const long double E = in.extra >= 0 ? regs[static_cast<std::size_t>(in.extra)] : 0.0L;
                    const long double C = in.c >= 0 ? regs[static_cast<std::size_t>(in.c)] : 0.0L;
                    switch (in.variant) {
                        case 1: r = std::expm1(E); break;
                        case 2: r = std::expm1(E * in.v); break;
                        case 3: { const long double s = std::sin(E / 2.0L); r = -2.0L * s * s; } break;
                        case 4: { const long double s = std::sin(E); r = -s * s; } break;
                        case 5: { const long double s = std::sinh(E / 2.0L); r = 2.0L * s * s; } break;
                        case 6: case 7: r = C / (std::sqrt(E) + 1.0L); break;
                        case 8: r = (E - 1.0L) / (std::sqrt(E) + 1.0L); break;
                        case 9: r = -std::expm1(E); break;
                        case 10: r = -std::expm1(E * in.v); break;
                        case 11: { const long double s = std::sin(E / 2.0L); r = 2.0L * s * s; } break;
                        case 12: { const long double s = std::sin(E); r = s * s; } break;
                        case 13: { const long double s = std::sinh(E / 2.0L); r = -2.0L * s * s; } break;
                        case 14: case 15: r = -C / (std::sqrt(E) + 1.0L); break;
                        case 16: r = (1.0L - E) / (std::sqrt(E) + 1.0L); break;
                        default: r = A - B; break;
                    }
                } break;
                case Op::Mul: r = A * B; break;
                case Op::Div: r = A / B; break;
                case Op::Neg: r = -A; break;
                case Op::PowI: r = powil(A, in.n); break;
                case Op::Pow: r = real_powl(A, B); break;
                case Op::Sin: r = std::sin(A); break;
                case Op::Cos: r = std::cos(A); break;
                case Op::Tan: r = std::tan(A); break;
                case Op::Exp: r = std::exp(A); break;
                case Op::Ln:
                    r = in.variant != 0
                        ? std::log1p(regs[static_cast<std::size_t>(in.extra)])
                        : std::log(A);
                    break;
                case Op::Sqrt: r = std::sqrt(A); break;
                case Op::Abs: r = std::fabs(A); break;
                case Op::Floor: r = std::floor(A); break;
                case Op::Pw: r = x < B ? A : regs[static_cast<std::size_t>(in.c)]; break;
                case Op::Atan: r = std::atan(A); break;
                case Op::Sinh: r = std::sinh(A); break;
                case Op::Cosh: r = std::cosh(A); break;
                case Op::Tanh: r = std::tanh(A); break;
                case Op::Asin: r = std::asin(A); break;
                case Op::Acos: r = std::acos(A); break;
                case Op::Erf: r = std::erf(A); break;
                case Op::Erfi: r = erfi_ld(A); break;
                case Op::Ei: r = ei_ld(A); break;
                case Op::LambertW: r = lambertw_ld(A); break;
                case Op::LambertWm1: r = lambertwm1_ld(A); break;
                case Op::Li: r = li_ld(A); break;
                case Op::Si: r = si_ld(A); break;
                case Op::Ci: r = ci_ld(A); break;
                case Op::Dilog: r = dilog_ld(A); break;
                case Op::Clausen: r = clausen_ld(A); break;
                case Op::FresnelC: r = fresnelC_ld(A); break;
                case Op::FresnelS: r = fresnelS_ld(A); break;
                case Op::Cbrt: r = std::cbrt(A); break;
                case Op::Asinh: r = std::asinh(A); break;
                case Op::Acosh: r = std::acosh(A); break;
                case Op::Atanh: r = std::atanh(A); break;
                case Op::Log1p: r = std::log1p(A); break;
                case Op::Expm1: r = std::expm1(A); break;
                case Op::Hyp2F1: {
                    const auto& p = hypParams[static_cast<std::size_t>(in.n)];
                    using CL = std::complex<long double>;
                    const CL rr = hyp2f1_cld(CL(p[0], p[1]), CL(p[2], p[3]),
                                             CL(p[4], p[5]), CL(A, B));
                    r = in.v == 2.0L ? rr.imag() : rr.real();
                } break;
                case Op::CDilog: {
                    const std::complex<long double> rr =
                        cdilog_cld(std::complex<long double>(A, B));
                    r = in.v == 2.0L ? rr.imag() : rr.real();
                } break;
                case Op::CGammaInc: {
                    const std::complex<long double> rr =
                        in.v >= 3.0L ? cgammainc_i_cld(A, B)
                                     : cgammainc_cld(A, B);
                    r = static_cast<int>(in.v) % 2 == 0 ? rr.imag() : rr.real();
                } break;
                case Op::AppellF1: {
                    const auto& p = appellParams[static_cast<std::size_t>(in.n)];
                    r = appellf1_ld(p[0], p[1], p[2], A, B);
                } break;
                case Op::SHyp2F1: r = evalSHyp(t[in.src], true); break;
                case Op::SBessel: r = evalSBessel(t[in.src], true); break;
                case Op::SHyp1F1: r = evalSHyp1(t[in.src], true); break;
                case Op::SCHyp2F1: r = evalSCHyp(t[in.src], true); break;
                case Op::Hypot: r = std::hypot(A, B); break;
                case Op::Atan2: r = std::atan2(A, B); break;
                case Op::Max: r = std::fmax(A, B); break;
                case Op::Min: r = std::fmin(A, B); break;
                default: r = 0.0L; break;
            }
            regs[pc] = r;
        }
    }

    // Round 944, second stage: double filter with a propagated
    // error bound.  The compiled LD program alone only removed
    // duplicate evaluation; the remaining scan cost is genuine
    // long-double libm (sin/cos/exp) at 4095 points.  Evaluating
    // the same program in double is several times cheaper, and
    // each register carries an absolute error bound against the
    // long-double value (leaf bounds are exact: |x_LD - x_d| and
    // |v_LD - v_d|; each op propagates operand bounds through a
    // derivative bound plus a generous rounding term).  A grid
    // point is accepted without LD evaluation only when
    // err_d + e_f + e_d <= 1e-6 * scale_LB, which proves the LD
    // test err_LD <= 1e-6 * scale_LD passes; every other point
    // (near tolerance, non-finite in double, cancellation-blown
    // bound, kernel ops with no double version) is evaluated
    // exactly in LD and decided by the unchanged round-942
    // logic.  The filter can only skip work, never change a
    // decision: fmax is bracketed [LB, UB] and resolved exactly
    // if a point's decision depends on it, and the excuse
    // neighbourhood of a bad point is exact-evaluated.
    bool scanProgHasKernel(const ScanProg& prog) {
        for (const ScanIns& in : prog.ins) {
            switch (in.op) {
                case Op::Erfi: case Op::Ei: case Op::LambertW:
                case Op::LambertWm1: case Op::Li: case Op::Si:
                case Op::Ci: case Op::Dilog: case Op::Clausen:
                case Op::FresnelC: case Op::FresnelS:
                case Op::CDilog:
                case Op::CGammaInc:
                case Op::SHyp2F1: case Op::SBessel:
                case Op::SHyp1F1: case Op::SCHyp2F1:
                    return true;
                default: break;
            }
        }
        return false;
    }
    // Double evaluation + error bounds; xLD is the exact grid
    // point, regs/eb caller-owned scratch.  Bounds are absolute
    // |double value - long-double value| bounds (inf = unknown).
    void runScanProgD(const ScanProg& prog, long double xLD,
                      std::vector<double>& regs,
                      std::vector<double>& eb,
                      std::size_t limit = static_cast<std::size_t>(-1)) {
        const double x = static_cast<double>(xLD);
        const double ex = static_cast<double>(std::fabs(xLD - x));
        constexpr double EPS = 2.220446049250313e-16;
        const double INF = std::numeric_limits<double>::infinity();
        regs.resize(prog.ins.size());
        eb.resize(prog.ins.size());
        const std::size_t nIns = std::min(limit, prog.ins.size());
        for (std::size_t pc = 0; pc < nIns; ++pc) {
            const ScanIns& in = prog.ins[pc];
            const double A = in.a >= 0 ? regs[static_cast<std::size_t>(in.a)] : 0.0;
            const double B = in.b >= 0 ? regs[static_cast<std::size_t>(in.b)] : 0.0;
            const double eA = in.a >= 0 ? eb[static_cast<std::size_t>(in.a)] : 0.0;
            const double eB = in.b >= 0 ? eb[static_cast<std::size_t>(in.b)] : 0.0;
            double r = 0.0, e = INF;
            auto roundE = [&](double v) {
                return 32.0 * EPS * std::fabs(v) + 1e-290;
            };
            switch (in.op) {
                case Op::Const:
                    r = static_cast<double>(in.v);
                    e = static_cast<double>(std::fabs(in.v - r));
                    break;
                case Op::Var: r = x; e = ex; break;
                case Op::VarY: r = static_cast<double>(yv);
                    e = static_cast<double>(std::fabs(yv - r)); break;
                case Op::VarYp: r = static_cast<double>(ypv);
                    e = static_cast<double>(std::fabs(ypv - r)); break;
                case Op::VarZ: r = static_cast<double>(zv);
                    e = static_cast<double>(std::fabs(zv - r)); break;
                case Op::VarU: {
                    const long double u = uv[static_cast<std::size_t>(in.n)];
                    r = static_cast<double>(u);
                    e = static_cast<double>(std::fabs(u - r));
                } break;
                case Op::Param: {
                    const long double u = paramVals[static_cast<std::size_t>(in.n)];
                    r = static_cast<double>(u);
                    e = static_cast<double>(std::fabs(u - r));
                } break;
                case Op::Add: r = A + B; e = eA + eB + roundE(r); break;
                case Op::Sub: {
                    const double E = in.extra >= 0 ? regs[static_cast<std::size_t>(in.extra)] : 0.0;
                    const double eE = in.extra >= 0 ? eb[static_cast<std::size_t>(in.extra)] : 0.0;
                    const double C = in.c >= 0 ? regs[static_cast<std::size_t>(in.c)] : 0.0;
                    const double eC = in.c >= 0 ? eb[static_cast<std::size_t>(in.c)] : 0.0;
                    switch (in.variant) {
                        case 1: r = std::expm1(E); e = std::exp(E) * eE; break;
                        case 2: {
                            const double k = static_cast<double>(in.v);
                            r = std::expm1(E * k);
                            e = std::exp(E * k) * (std::fabs(k) * eE +
                                std::fabs(E) * static_cast<double>(std::fabs(in.v - k)));
                        } break;
                        case 3: { const double s = std::sin(E / 2.0); r = -2.0 * s * s; e = eE; } break;
                        case 4: { const double s = std::sin(E); r = -s * s; e = eE; } break;
                        case 5: { const double s = std::sinh(E / 2.0); r = 2.0 * s * s;
                                  e = std::fabs(std::sinh(E)) * eE; } break;
                        case 6: case 7: case 14: case 15: {
                            if (!(E > 0.0)) { r = 0.0; e = INF; break; }
                            const double sq = std::sqrt(E);
                            const double den = sq + 1.0;
                            r = C / den;
                            if (in.variant >= 14) r = -r;
                            e = eC / den + std::fabs(C) * eE /
                                (2.0 * sq * den * den);
                        } break;
                        case 8: case 16: {
                            if (!(E > 0.0)) { r = 0.0; e = INF; break; }
                            const double sq = std::sqrt(E);
                            r = (E - 1.0) / (sq + 1.0);
                            if (in.variant == 16) r = -r;
                            e = eE / (2.0 * sq);
                        } break;
                        case 9: r = -std::expm1(E); e = std::exp(E) * eE; break;
                        case 10: {
                            const double k = static_cast<double>(in.v);
                            r = -std::expm1(E * k);
                            e = std::exp(E * k) * (std::fabs(k) * eE +
                                std::fabs(E) * static_cast<double>(std::fabs(in.v - k)));
                        } break;
                        case 11: { const double s = std::sin(E / 2.0); r = 2.0 * s * s; e = eE; } break;
                        case 12: { const double s = std::sin(E); r = s * s; e = eE; } break;
                        case 13: { const double s = std::sinh(E / 2.0); r = -2.0 * s * s;
                                   e = std::fabs(std::sinh(E)) * eE; } break;
                        default: r = A - B; e = eA + eB; break;
                    }
                    e += roundE(r);
                } break;
                case Op::Mul:
                    r = A * B;
                    e = std::fabs(A) * eB + std::fabs(B) * eA + roundE(r);
                    break;
                case Op::Div:
                    r = A / B;
                    e = (B != 0.0) ? eA / std::fabs(B) +
                            std::fabs(r) * eB / std::fabs(B) + roundE(r)
                                   : INF;
                    break;
                case Op::Neg: r = -A; e = eA; break;
                case Op::PowI:
                    r = powi(A, in.n);
                    e = (A != 0.0 && in.n != 0)
                        ? std::fabs(static_cast<double>(in.n) * r / A) * eA + roundE(r)
                        : (in.n == 0 ? roundE(r) : INF);
                    break;
                case Op::Pow:
                    r = real_pow(A, B);
                    // Derivative bound |B*r/A| also holds on the
                    // negative-base odd-denominator branch, as
                    // long as A stays away from 0 within its
                    // bound; the exponent term needs A > 0.
                    e = (std::fabs(A) > eA && A != 0.0 &&
                         (A > 0.0 || eB == 0.0))
                        ? std::fabs(r * B / A) * eA +
                              (A > 0.0 ? std::fabs(r * std::log(A)) * eB
                                       : 0.0) + roundE(r)
                        : INF;
                    break;
                case Op::Sin: r = std::sin(A); e = eA + roundE(r); break;
                case Op::Cos: r = std::cos(A); e = eA + roundE(r); break;
                case Op::Tan:
                    r = std::tan(A);
                    e = (1.0 + r * r) * eA + roundE(r);
                    break;
                case Op::Exp:
                    r = std::exp(A);
                    e = std::fabs(r) * eA + roundE(r);
                    break;
                case Op::Ln: {
                    const double E = in.variant != 0
                        ? regs[static_cast<std::size_t>(in.extra)] : A;
                    const double eE = in.variant != 0
                        ? eb[static_cast<std::size_t>(in.extra)] : eA;
                    if (in.variant != 0) {
                        r = std::log1p(E);
                        e = (1.0 + E != 0.0) ? eE / std::fabs(1.0 + E) + roundE(r) : INF;
                    } else {
                        r = std::log(A);
                        e = (A != 0.0) ? eA / std::fabs(A) + roundE(r) : INF;
                    }
                } break;
                case Op::Sqrt:
                    r = std::sqrt(A);
                    e = (r > 0.0) ? eA / (2.0 * r) + roundE(r) : INF;
                    break;
                case Op::Abs: r = std::fabs(A); e = eA; break;
                case Op::Floor: {
                    r = std::floor(A);
                    const double frac = A - r;
                    e = (frac > eA + 4.0 * EPS * (1.0 + std::fabs(A)) &&
                         frac < 1.0 - eA - 4.0 * EPS * (1.0 + std::fabs(A)))
                        ? 0.0 : INF;
                } break;
                case Op::Pw: {
                    const double C = regs[static_cast<std::size_t>(in.c)];
                    const double eC = eb[static_cast<std::size_t>(in.c)];
                    if (x + ex < B - eB) { r = A; e = eA; }
                    else if (x - ex >= B + eB) { r = C; e = eC; }
                    else { r = (x < B ? A : C); e = INF; }
                } break;
                case Op::Atan: r = std::atan(A); e = eA + roundE(r); break;
                case Op::Sinh:
                    r = std::sinh(A);
                    e = std::cosh(A) * eA + roundE(r);
                    break;
                case Op::Cosh:
                    r = std::cosh(A);
                    e = std::fabs(std::sinh(A)) * eA + roundE(r);
                    break;
                case Op::Tanh: r = std::tanh(A); e = eA + roundE(r); break;
                case Op::Asin:
                    r = std::asin(A);
                    e = (std::fabs(A) < 1.0)
                        ? eA / std::sqrt(1.0 - A * A) + roundE(r) : INF;
                    break;
                case Op::Acos:
                    r = std::acos(A);
                    e = (std::fabs(A) < 1.0)
                        ? eA / std::sqrt(1.0 - A * A) + roundE(r) : INF;
                    break;
                case Op::Erf: r = std::erf(A); e = 1.2 * eA + roundE(r); break;
                case Op::Cbrt:
                    r = std::cbrt(A);
                    e = (r != 0.0) ? eA / (3.0 * r * r) + roundE(r) : INF;
                    break;
                case Op::Asinh: r = std::asinh(A); e = eA + roundE(r); break;
                case Op::Acosh:
                    r = std::acosh(A);
                    e = (A > 1.0) ? eA / std::sqrt(A * A - 1.0) + roundE(r) : INF;
                    break;
                case Op::Atanh:
                    r = std::atanh(A);
                    e = (std::fabs(A) < 1.0)
                        ? eA / (1.0 - A * A) + roundE(r) : INF;
                    break;
                case Op::Log1p:
                    r = std::log1p(A);
                    e = (1.0 + A != 0.0) ? eA / std::fabs(1.0 + A) + roundE(r) : INF;
                    break;
                case Op::Expm1:
                    r = std::expm1(A);
                    e = std::exp(A) * eA + roundE(r);
                    break;
                case Op::Hypot:
                    r = std::hypot(A, B);
                    e = eA + eB + roundE(r);
                    break;
                case Op::Atan2: {
                    r = std::atan2(A, B);
                    const double m = std::max(std::fabs(A), std::fabs(B));
                    e = (m > 0.0) ? (eA + eB) / m + roundE(r) : INF;
                } break;
                case Op::Max: r = std::fmax(A, B); e = std::max(eA, eB); break;
                case Op::Min: r = std::fmin(A, B); e = std::max(eA, eB); break;
                case Op::Hyp2F1: {
                    // Double 2F1 (round 944 template).  Bound:
                    // |d/dz| = |ab/c * 2F1(a+1,b+1,c+1,z)| times
                    // the z bound, plus a rounding term covering
                    // series/Taylor-stepping accumulation and
                    // parameter rounding; points where that is
                    // not enough fail the filter test and are
                    // exact-evaluated in LD.  Round 946: the
                    // rounding term drops 1e5 -> 2e3 eps.  The
                    // 1e5 was copied generosity, never measured:
                    // double-vs-long-double sweeps (real and
                    // complex parameters in [-4,4], |z| up to 5
                    // and z within 1e-6 of the branch point 1,
                    // 680 samples) put the worst relative error
                    // at 20 eps, so 2e3 eps keeps a 100x margin
                    // while proving the grid points that
                    // cancellation in F' had left exact (the
                    // exact-heavy 2F1 Timofeev cases).
                    const auto& p = hypParams[static_cast<std::size_t>(in.n)];
                    using CD = std::complex<double>;
                    const CD a2(p[0], p[1]), b2(p[2], p[3]),
                             c2(p[4], p[5]), z2(A, B);
                    // Round 945: derivative from the same
                    // evaluation (the stepping carries yp);
                    // was a second full hyp2f1_c(a+1,b+1,c+1,z)
                    // per grid point.
                    CD der;
                    const CD rr =
                        hyp2f1_c_impl(a2, b2, c2, z2, &der);
                    r = in.v == 2.0L ? rr.imag() : rr.real();
                    e = std::abs(der) * (eA + eB) +
                        2e3 * EPS * (1.0 + std::abs(rr));
                } break;
                case Op::AppellF1: {
                    // Round 945: double Appell F1 (templated
                    // kernel).  Bound from the Euler integral
                    // F1 = a int_0^1 t^(a-1) (1-u t)^-b1
                    // (1-v t)^-b2 dt (a > 0, u, v < 1, integrand
                    // positive): t/(1-u t) increases in t, so
                    // |dF1/du| <= |b1| F1/(1-u) and likewise
                    // |dF1/dv| <= |b2| F1/(1-v), with F1 >= 0.
                    // The factor 4 covers F1 varying between the
                    // double and long-double arguments (the
                    // relative change is itself bounded by the
                    // same terms, tiny unless u or v is within
                    // ~100 error bounds of 1, where the bound is
                    // refused and the point exact-evaluates).
                    // Rounding/quadrature: 1e4 eps.  Measured
                    // against the long-double kernel over a
                    // parameter sweep (a 1/4..2, b -2..3,
                    // u, v -1000..0.999) the worst double
                    // relative error was 904 eps (u = 0.999,
                    // large b); 1e4 eps is 11x that.  (1e5 eps,
                    // copied from 2F1, left 31-54% of grid
                    // points unproven in two Timofeev cases
                    // through cancellation amplification in
                    // F', and the wasted double evaluations made
                    // those cases slower than no filter.)
                    // Points where the bound is not enough fail
                    // the filter test and exact-evaluate in LD.
                    const auto& p =
                        appellParams[static_cast<std::size_t>(in.n)];
                    const double aa = static_cast<double>(p[0]);
                    const double b1 = static_cast<double>(p[1]);
                    const double b2 = static_cast<double>(p[2]);
                    r = appellf1_t<double>(aa, b1, b2, A, B);
                    e = (A < 1.0 - 100.0 * eA && B < 1.0 - 100.0 * eB)
                        ? 4.0 * (std::fabs(b1) * eA / (1.0 - A) +
                                 std::fabs(b2) * eB / (1.0 - B)) *
                                  (1.0 + std::fabs(r)) +
                              1e4 * EPS * (1.0 + std::fabs(r))
                        : INF;
                } break;
                default: r = 0.0; e = INF; break;  // kernel ops: caller refuses
            }
            if (!std::isfinite(r)) e = INF;
            regs[pc] = r;
            eb[pc] = e;
        }
    }

    // ---------- roots of f(x) = 0 (front 5, part 4: general equations) ----------
    // Unified long-double core behind solve/solveRootK and their precise
    // mirrors (the standard mode casts the result to double, as before).
    // Isolation: uniform scan of 65536 subintervals (was 64: sin(100x) on
    // [0,10] returned the 23rd root as the 5th; then 1024, which still
    // missed a narrow root pair whole -- a Gaussian bump of width 1e-4
    // of the interval crossing zero twice sat between grid points in
    // its flat tail, so solve returned a later wide root as the first,
    // silently wrong in count and order. solve is constant-folded at
    // parse time, so the denser scan costs parse time once, never
    // evaluation time). Sign-change brackets are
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
    // Sampling limit (documented): two roots closer than ~(b-a)/65536
    // whose centre is not written as a shift or expanded quadratic,
    // or a root and a pole inside one subinterval, can still be missed.
    // Round 1166: a narrow pair around a written centre (Gaussian bump
    // exp(-((x-0.6)^2)/1e-16)-0.5 on [0,1]) sat whole between grid
    // points, so solve reported no root -- and with a wide root beside
    // it, a silently wrong count. Written centres (quadCentres, round
    // 1164) therefore also get geometric samples c +- cell*2^-k on
    // both sides; sign changes between consecutive samples go through
    // the same refine + residual verification as the scan, so a pole
    // or jump at the centre is still rejected, and the dedup below
    // merges anything the scan already found.
    std::vector<long double> solveRootsLD(Id f, long double a, long double b) {
        if (!(a < b)) throw std::runtime_error("solve: invalid interval [a,b]");
        if (!t[f].hasX) throw std::runtime_error("solve: f does not depend on x");
        const double saved = xv;
        const long double savedL = xvl;
        auto restore = [&]() { xv = saved; xvl = savedL; };
        auto F = [&](long double x) { xv = static_cast<double>(x); xvl = x; return evalL(f); };
        std::vector<long double> roots;
        try {
            const long double fa = F(a), fb = F(b);
            if (!std::isfinite(fa) || !std::isfinite(fb))
                throw std::runtime_error("solve: f is not finite at one end of the interval");
            constexpr int kScan = 65536;
            std::vector<long double> xs(kScan + 1), fs(kScan + 1);
            for (int i = 0; i <= kScan; ++i) {
                xs[i] = a + (b - a) * static_cast<long double>(i) / kScan;
                fs[i] = (i == 0 ? fa : i == kScan ? fb : F(xs[i]));
            }
            // Local magnitude scale around each grid index (window of
            // +-512 cells, sliding-window maximum of |f|). A global
            // max|f| is poisoned by a huge tail elsewhere in the
            // interval: exp(x)-1e300 on [0,1000] has scale ~e^1000,
            // which made every point of the flat region pass the
            // touch-root tests below and returned grid points as
            // roots (round 914). The touch tests must compare against
            // the magnitude f actually has near the candidate; the
            // window is wide enough that a shallow V-shaped dip
            // (abs(x-r) between grid points) still registers.
            constexpr int kWin = 512;
            std::vector<long double> winMax(kScan + 1, 0.0L);
            {
                std::deque<int> dq;
                auto aval = [&](int j) {
                    return std::isfinite(fs[j]) ? std::fabs(fs[j]) : 0.0L;
                };
                for (int j = 0; j <= std::min(kScan, kWin); ++j) {
                    while (!dq.empty() && aval(dq.back()) <= aval(j)) dq.pop_back();
                    dq.push_back(j);
                }
                for (int i = 0; i <= kScan; ++i) {
                    while (!dq.empty() && dq.front() < i - kWin) dq.pop_front();
                    winMax[i] = dq.empty() ? 0.0L : aval(dq.front());
                    const int nxt = i + kWin + 1;
                    if (nxt <= kScan) {
                        while (!dq.empty() && aval(dq.back()) <= aval(nxt)) dq.pop_back();
                        dq.push_back(nxt);
                    }
                }
            }
            Id df = NIL;
            try { df = diff(f); } catch (const std::exception&) { df = NIL; }
            // Round 1138: the stopping width is relative to the
            // bracket location, not 4eps*(1+|x|): the absolute floor
            // stopped refinement at ~1e-19, so a root at 1e-30 came
            // back as 3.2e-19 (solve(x^3-1e-90,0,1)). A Newton
            // correction tiny against |x| also stops (the bracket
            // [0,hi] around a tiny root never gets narrow against
            // max(|lo|,|hi|) while lo stays 0). The cap is 2000:
            // high-multiplicity tiny roots shrink geometrically
            // (x^9-1e-270 needs ~490 iterations); ordinary roots
            // break in a few dozen, and the scan already paid
            // 65537 evaluations.
            // lo/hi by reference: the caller may inspect the final
            // bracket width (round 1166 centre acceptance).
            auto refine = [&](long double& lo, long double& hi, long double flo) {
                long double x = 0.5L * (lo + hi);
                for (int it = 0; it < 2000; ++it) {
                    const long double fx = F(x);
                    if (fx == 0.0L) break;
                    if (!std::isfinite(fx)) {  // stepped onto a pole: bisect
                        x = 0.5L * (lo + hi);
                        if (x <= lo || x >= hi) break;
                        continue;
                    }
                    if ((flo < 0) != (fx < 0)) hi = x; else { lo = x; flo = fx; }
                    if (hi - lo <= 4.0L * std::numeric_limits<long double>::epsilon() *
                                       std::max(std::fabs(lo), std::fabs(hi)))
                        break;
                    long double xn = 0.5L * (lo + hi);
                    if (df != NIL) {
                        xv = static_cast<double>(x); xvl = x;
                        const long double d = evalL(df);
                        if (std::isfinite(d) && d != 0.0L) {
                            const long double cand = x - fx / d;
                            if (cand > lo && cand < hi) {
                                xn = cand;
                                if (std::fabs(cand - x) <=
                                    4.0L * std::numeric_limits<long double>::epsilon() *
                                        std::fabs(x)) {
                                    x = cand;
                                    break;
                                }
                            }
                        }
                    }
                    if (xn == x) break;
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
                    long double blo = u, bhi = v;
                    const long double x = refine(blo, bhi, fu);
                    const long double fx = F(x);
                    // Residual verification: at a true root |f| collapses
                    // against both bracket endpoints; at a pole/jump it
                    // stays comparable to (or far above) them.
                    const long double endMin = std::min(std::fabs(fu), std::fabs(fv));
                    // Round 1138: purely relative -- the old absolute
                    // 1e-11 floor accepted any refined point of a
                    // sufficiently scaled-down f, pole included.
                    if (std::isfinite(fx) && std::fabs(fx) <= 1e-7L * endMin)
                        roots.push_back(x);
                    continue;
                }
                // Touch-root candidate at the right grid point v (needs
                // both neighbours, same sign, |f| a local minimum).
                const long double lscale =
                    (i + 2 <= kScan && std::isfinite(fu) && std::isfinite(fv) &&
                     std::isfinite(fs[i + 2]) && fv != 0.0L &&
                     ((fu < 0) == (fv < 0)) && ((fs[i + 2] < 0) == (fv < 0)) &&
                     std::fabs(fv) <= std::fabs(fu) &&
                     std::fabs(fv) <= std::fabs(fs[i + 2]))
                        ? winMax[i + 1]
                        : 0.0L;
                if (lscale > 0.0L &&
                    (std::fabs(fv) <= 2e-3L * lscale ||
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
                                           std::max(std::fabs(lo), std::fabs(hi)))
                            break;
                        if (g1 < g2) { hi = c2; c2 = c1; g2 = g1; c1 = hi - gr * (hi - lo); g1 = G(c1); }
                        else { lo = c1; c1 = c2; g1 = g2; c2 = lo + gr * (hi - lo); g2 = G(c2); }
                    }
                    const long double x = 0.5L * (lo + hi), gx = G(x);
                    // Round 1138: relative to the local scale only;
                    // the absolute 1e-13 floor made solve(x^2+1e-14)
                    // and solve(1e-200*(x^2+1)) return a false root.
                    if (gx <= 1e-13L * lscale) roots.push_back(x);
                }
            }
            // Round 1166: geometric samples around written centres
            // (see the sampling-limit note above).
            auto Fs = [&](long double x) {
                try { return F(x); }
                catch (const std::exception&) {
                    return std::numeric_limits<long double>::quiet_NaN();
                }
            };
            for (long double c : quadCentres(f, 0, a, b)) {
                std::vector<long double> pts{c};
                long double d = (b - a) / kScan;
                for (int k = 0; k < 90 && d > 0.0L; ++k, d /= 2.0L) {
                    if (c - d > a && c - d < c) pts.push_back(c - d);
                    if (c + d < b && c + d > c) pts.push_back(c + d);
                }
                std::sort(pts.begin(), pts.end());
                pts.erase(std::unique(pts.begin(), pts.end()), pts.end());
                long double pu = pts[0], fu = Fs(pu);
                if (fu == 0.0L) roots.push_back(pu);
                for (std::size_t i = 1; i < pts.size(); ++i) {
                    const long double pv = pts[i], fv = Fs(pv);
                    if (fv == 0.0L) roots.push_back(pv);
                    else if (std::isfinite(fu) && std::isfinite(fv) &&
                             fu != 0.0L && ((fu < 0) != (fv < 0))) {
                        long double blo = pu, bhi = pv;
                        const long double x = refine(blo, bhi, fu);
                        const long double fx = Fs(x);
                        const long double endMin =
                            std::min(std::fabs(fu), std::fabs(fv));
                        // 1e-4, not the scan's 1e-7: a root this
                        // steep (width 1e-24, slope ~1e12) cannot
                        // push |f| below ~1e-7 of the endpoints at
                        // long-double x resolution. The expanded
                        // quadratic form is worse: cancellation in
                        // x^2-1.2x+0.36 makes f itself noisy at
                        // ~1e-4 near the root, so the residual
                        // cannot collapse either -- but the bracket
                        // still shrinks to x resolution around the
                        // crossing, which a pole/jump also does
                        // while leaving |f| comparable to endMin.
                        // Accept a resolution-width bracket whose
                        // residual is at most 1e-2 of endMin.
                        const bool narrowBracket =
                            bhi - blo <= 64.0L *
                                std::numeric_limits<long double>::epsilon() *
                                std::max(1.0L, std::fabs(x));
                        if (std::isfinite(fx) &&
                            std::fabs(fx) <=
                                (narrowBracket ? 1e-2L : 1e-4L) * endMin)
                            roots.push_back(x);
                    }
                    pu = pv; fu = fv;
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
            throw std::runtime_error("solve: no isolated root in [a,b] (no valid sign change; a pole/discontinuity does not count)");
        return static_cast<double>(roots[0]);
    }
    double solveRootK(Id f, double a, double b, int k) {
        const auto roots = solveRootsLD(f, a, b);
        if (static_cast<int>(roots.size()) < k)
            throw std::runtime_error("solve: only " + std::to_string(roots.size()) +
                                     (roots.size() == 1 ? " root" : " roots") + " in [a,b]");
        return static_cast<double>(roots[static_cast<std::size_t>(k) - 1]);
    }
    long double solveRootL(Id f, long double a, long double b) {
        const auto roots = solveRootsLD(f, a, b);
        if (roots.empty())
            throw std::runtime_error("solve: no isolated root in [a,b] (no valid sign change; a pole/discontinuity does not count)");
        return roots[0];
    }
    long double solveRootKL(Id f, long double a, long double b, int k) {
        const auto roots = solveRootsLD(f, a, b);
        if (static_cast<int>(roots.size()) < k)
            throw std::runtime_error("solve: only " + std::to_string(roots.size()) +
                                     (roots.size() == 1 ? " root" : " roots") + " in [a,b]");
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
        if (!t[f].hasX) throw std::runtime_error("findroot: f does not depend on x");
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
            // Round 1138: equilibrate like nsolve (round 917) --
            // scale by max(|f(x0)|, |f'(x0)|*(1+|x0|)) with no
            // absolute floor. The old 1e-13*max(1,scale) accepted
            // a pole of a scaled-down f (findroot(1e-200/(x-1),0)
            // returned 0.512) and, with the absolute step floor
            // below, stopped at 3.7e-18 for a root at 1e-100.
            long double scale = std::isfinite(f0) ? std::fabs(f0) : 1.0L;
            {
                const long double d0 = deriv(x0, f0);
                if (std::isfinite(d0))
                    scale = std::max(scale, std::fabs(d0) * (1.0L + std::fabs(x0)));
            }
            const long double ftol = 1e-13L * scale;
            const long double offs[] = {0.0L, 1e-6L, -1e-6L, 1e-3L, -1e-3L,
                                        0.1L, -0.1L, 1.0L, -1.0L};
            // Round 919: an exact zero is trusted only with a sign
            // change across its neighbours or a nonzero neighbour at
            // 1e-9 relative distance (tangential root). An underflow
            // plateau is zero in a whole neighbourhood: exp(-x^2)
            // from 0 used to return 500000.000001, the Newton step
            // exploding once f and f' underflowed at different rates.
            auto zeroIsRoot = [&](long double x) {
                for (long double h : {1e-9L, 1e-6L, 1e-3L, 0.1L}) {
                    const long double hh = h * (1.0L + std::fabs(x));
                    const long double fl = F(x - hh), fr = F(x + hh);
                    if (std::isfinite(fl) && std::isfinite(fr) &&
                        fl != 0.0L && fr != 0.0L &&
                        (fl < 0.0L) != (fr < 0.0L))
                        return true;
                }
                return false;
            };
            auto zeroTrusted = [&](long double x) {
                if (zeroIsRoot(x)) return true;
                const long double hh = 1e-9L * (1.0L + std::fabs(x));
                const long double fl = F(x - hh), fr = F(x + hh);
                return (std::isfinite(fl) && fl != 0.0L) ||
                       (std::isfinite(fr) && fr != 0.0L);
            };
            for (long double off : offs) {
                long double x = x0 + off * (1.0L + std::fabs(x0));
                long double fx = F(x);
                if (!std::isfinite(fx)) continue;
                if (fx == 0.0L && zeroTrusted(x)) { restore(); return x; }
                // Round 1138: convergence is a step tiny against
                // |x| itself (relative), so tiny roots are resolved
                // relatively; the old 2e-18*(1+|x|) absolute floor
                // is only a deferred candidate, returned after the
                // iteration cap when x has shrunk to ~0 (a root at
                // exactly 0 never satisfies the relative test).
                // Cap 2000: multiplicity-m roots shrink by (m-1)/m
                // per step (x^3-1e-300 from 1 needs ~570).
                long double candAbs = 0.0L;
                bool haveCand = false;
                for (int it = 0; it < 2000; ++it) {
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
                    if (fx == 0.0L && zeroTrusted(x)) {
                        restore(); return x;
                    }
                    if (std::fabs(fx) <= ftol &&
                        moved <= 2e-18L * std::fabs(x)) {
                        restore(); return x;
                    }
                    if (std::fabs(fx) <= ftol &&
                        moved <= 2e-18L * (1.0L + std::fabs(x))) {
                        candAbs = x; haveCand = true;
                    }
                    if (moved == 0.0L) break;  // stagnated at ulp level
                }
                if (haveCand && std::fabs(candAbs) <= 4e-18L * (1.0L + std::fabs(x0))) {
                    restore(); return candAbs;
                }
            }
            // Round 919 (robustness sweep): plateau fallback. On a flat
            // plateau (tanh(100*(x-0.3)) from 0, erf(50*(x-0.3)) from 0)
            // f' ~ 0 where |f| ~ 1, so every Newton restart stalls and
            // a root 0.3 away was refused. Only after Newton fails:
            // expanding sign-change search, delta doubling from
            // 1e-3*(1+|x0|) to ~4096*(1+|x0|) on both sides, each new
            // sample checked against the previous one on its side,
            // then bisection. A bracket is accepted only with nonzero
            // opposite-sign ends at tiny width and a residual that did
            // not grow against the bracket's initial ends -- a pole
            // (1/(x-0.3)) makes both end residuals blow up as the
            // bracket shrinks and is rejected, and an exact zero is
            // trusted only with a sign change across its neighbours,
            // so an underflow plateau (exp(-x^2) far out) is not
            // returned as a root. Declared limits: root pairs narrower
            // than the local sample spacing, tangential roots, and
            // roots beyond ~4096*(1+|x0|) still refuse cleanly.
            {
                const long double base = 1.0L + std::fabs(x0);
                long double prevX[2] = {x0, x0};
                long double prevF[2] = {f0, f0};
                for (int k = 0; k <= 22; ++k) {
                    const long double delta =
                        1e-3L * base * std::ldexp(1.0L, k);
                    for (int side = 0; side < 2; ++side) {
                        const long double x =
                            x0 + (side == 0 ? -delta : delta);
                        const long double fx = F(x);
                        if (!std::isfinite(fx)) continue;
                        if (fx == 0.0L) {
                            if (zeroIsRoot(x)) { restore(); return x; }
                            continue;
                        }
                        const long double px = prevX[side];
                        const long double pf = prevF[side];
                        prevX[side] = x;
                        prevF[side] = fx;
                        if (!std::isfinite(pf) || pf == 0.0L ||
                            (pf < 0.0L) == (fx < 0.0L))
                            continue;
                        long double a = std::min(px, x), b = std::max(px, x);
                        long double fa = (a == px) ? pf : fx;
                        long double fb = (a == px) ? fx : pf;
                        const long double initMax =
                            std::max(std::fabs(fa), std::fabs(fb));
                        long double best = a, fbest = fa;
                        if (std::fabs(fb) < std::fabs(fbest)) {
                            best = b; fbest = fb;
                        }
                        for (int it = 0; it < 200; ++it) {
                            const long double mid = a + (b - a) / 2.0L;
                            if (mid <= a || mid >= b) break;
                            const long double fm = F(mid);
                            if (!std::isfinite(fm)) break;
                            if (fm == 0.0L) {
                                if (zeroIsRoot(mid)) {
                                    restore(); return mid;
                                }
                                a = mid; fa = fm;
                                continue;
                            }
                            if (std::fabs(fm) < std::fabs(fbest)) {
                                best = mid; fbest = fm;
                            }
                            if ((fm < 0.0L) == (fa < 0.0L)) {
                                a = mid; fa = fm;
                            } else {
                                b = mid; fb = fm;
                            }
                            if (b - a <= 4e-19L * std::max(std::fabs(a), std::fabs(b)))
                                break;
                        }
                        if (fa != 0.0L && fb != 0.0L &&
                            (fa < 0.0L) != (fb < 0.0L) &&
                            (b - a <= 1e-15L * std::max(std::fabs(a), std::fabs(b)) ||
                             b - a <= 1e-18L * (1.0L + std::fabs(x0))) &&
                            (std::fabs(fbest) <= ftol ||
                             std::min(std::fabs(fa), std::fabs(fb)) <=
                                 0.01L * initMax)) {
                            restore(); return best;
                        }
                    }
                }
            }
        } catch (...) { restore(); throw; }
        restore();
        throw std::runtime_error("findroot: did not converge from the guess (no nearby real root, or f non-finite along the way)");
    }

    // nsolve2/nsolve3: nonlinear system F(x,y[,z]) = 0 from a guess, by
    // Levenberg-Marquardt damped Newton with the symbolic Jacobian
    // (finite-difference fallback per entry). mu adapts: accepted step
    // (residual norm down) shrinks mu towards pure Newton, rejected
    // step grows it towards gradient descent -- this also handles a
    // singular Jacobian at the guess (e.g. tangent circles). Same
    // dual convergence test as findRoot (tiny step AND tiny residual
    // against the initial scale); otherwise a clear error.
    // Round 917 (robustness sweep): rows are equilibrated by their
    // own initial scale, max(|F_i(guess)|, ||J_i(guess)||inf *
    // (1+||guess||inf)), before forming the LM objective. Before,
    // one global ftol from the largest equation let a system like
    // 1e12*(x+y-3)=0, 1e-12*(x-y-1)=0 "converge" at (1.5,1.5),
    // satisfying only the large equation, and at 1e6 scaling it
    // refused outright. Multiplying an equation by a constant now
    // changes nothing. A final scale-free check guards stale
    // weights: at the accepted point each |F_i| must also be tiny
    // against |F_i| + ||J_i||inf*(1+||x||inf) there (roughly the
    // distance to the root in x units), so an equation whose
    // magnitude grows along the path cannot fake convergence.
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
        auto evalJac = [&](const std::vector<long double>& v,
                           const std::vector<long double>& Fvv) {
            std::vector<std::vector<long double>> J(static_cast<std::size_t>(n),
                                                    std::vector<long double>(static_cast<std::size_t>(n), 0.0L));
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    long double d = std::numeric_limits<long double>::quiet_NaN();
                    const Id jd = jac[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)];
                    if (jd != NIL) { setVars(v); d = evalL(jd); }
                    if (!std::isfinite(d)) {
                        const long double h = 3e-10L * (1.0L + std::fabs(v[static_cast<std::size_t>(j)]));
                        std::vector<long double> xp = v, xm = v;
                        xp[static_cast<std::size_t>(j)] += h; xm[static_cast<std::size_t>(j)] -= h;
                        const long double fp = evalF(xp)[static_cast<std::size_t>(i)];
                        const long double fm = evalF(xm)[static_cast<std::size_t>(i)];
                        if (std::isfinite(fp) && std::isfinite(fm)) d = (fp - fm) / (2.0L * h);
                        else if (std::isfinite(fp)) d = (fp - Fvv[static_cast<std::size_t>(i)]) / h;
                        else if (std::isfinite(fm)) d = (Fvv[static_cast<std::size_t>(i)] - fm) / h;
                    }
                    J[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] = d;
                }
            }
            return J;
        };
        auto rowInf = [](const std::vector<long double>& row) {
            long double m = 0;
            for (long double e : row)
                if (std::isfinite(e)) m = std::max(m, std::fabs(e));
            return m;
        };
        try {
            std::vector<long double> Fv = evalF(x);
            if (!std::isfinite(normInf(Fv)))
                throw std::runtime_error("nsolve: system non-finite at the guess");
            if (normInf(Fv) == 0.0L) { restore(); return x; }
            // Per-equation equilibration weights (round 917, above).
            std::vector<long double> w(static_cast<std::size_t>(n), 1.0L);
            {
                const auto J0 = evalJac(x, Fv);
                for (int i = 0; i < n; ++i) {
                    const long double scale =
                        std::max(std::fabs(Fv[static_cast<std::size_t>(i)]),
                                 rowInf(J0[static_cast<std::size_t>(i)]) * (1.0L + normInf(x)));
                    if (std::isfinite(scale) && scale > 1e-4900L)
                        w[static_cast<std::size_t>(i)] = 1.0L / scale;
                }
            }
            const long double ftol = 1e-13L;  // in weighted units
            long double mu = 1e-9L;
            // Round 1138: convergence needs each component's step
            // tiny against that component (relative), not against
            // 1+||x||inf -- nsolve2((x-1e-30)^3,y-2,1,1,1) stopped
            // at x=2.8e-13. The old absolute test is a deferred
            // candidate, honoured only after the cap when every
            // component is either relative-converged or ~0.
            const std::vector<long double> guess0 = x;
            std::vector<long double> lastDelta(static_cast<std::size_t>(n), 0.0L);
            bool lastOldOk = false;
            int itDone = 0;
            for (int it = 0; it < 2000; ++it) {
                itDone = it + 1;
                // Weighted Jacobian and residual at x.
                std::vector<std::vector<long double>> J = evalJac(x, Fv);
                std::vector<long double> Fw(static_cast<std::size_t>(n));
                for (int i = 0; i < n; ++i) {
                    Fw[static_cast<std::size_t>(i)] =
                        w[static_cast<std::size_t>(i)] * Fv[static_cast<std::size_t>(i)];
                    for (int j = 0; j < n; ++j)
                        J[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] *=
                            w[static_cast<std::size_t>(i)];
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
                            g += J[static_cast<std::size_t>(r)][static_cast<std::size_t>(i)] * Fw[static_cast<std::size_t>(r)];
                        A[static_cast<std::size_t>(i)][static_cast<std::size_t>(n)] = -g;
                        // Round 1138: damping relative to the
                        // diagonal itself. The old mu*(A_ii+1e-30)
                        // absolute term swamped A_ii once the
                        // Jacobian got tiny at a multiple root
                        // (A_ii ~ e^4), stalling the Newton step
                        // at error ~3e-13; a zero diagonal still
                        // gets the absolute term.
                        {
                            long double& aii =
                                A[static_cast<std::size_t>(i)][static_cast<std::size_t>(i)];
                            aii += mu * (aii > 0.0L ? aii : 1e-30L);
                        }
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
                    std::vector<long double> Fnw(static_cast<std::size_t>(n));
                    for (int i = 0; i < n; ++i)
                        Fnw[static_cast<std::size_t>(i)] =
                            w[static_cast<std::size_t>(i)] * Fn[static_cast<std::size_t>(i)];
                    const long double resN = normInf(Fnw);
                    // LM acceptance on the weighted L2 residual (the
                    // objective the normal equations minimise);
                    // normInf alone stalls in narrow valleys
                    // (Rosenbrock gradient).
                    long double res2 = 0, res2N = 0;
                    for (int i = 0; i < n; ++i) {
                        res2 += Fw[static_cast<std::size_t>(i)] * Fw[static_cast<std::size_t>(i)];
                        res2N += Fnw[static_cast<std::size_t>(i)] * Fnw[static_cast<std::size_t>(i)];
                    }
                    if (std::isfinite(resN) && (resN <= ftol || res2N < res2)) {
                        x = xn; Fv = Fn; stepped = true;
                        mu = std::max(mu / 10.0L, 1e-18L);
                        if (resN == 0.0L) { restore(); return x; }
                        lastDelta = delta;
                        bool relOk = true;
                        for (int i = 0; i < n; ++i)
                            if (std::fabs(delta[static_cast<std::size_t>(i)]) >
                                5e-17L * std::fabs(x[static_cast<std::size_t>(i)]))
                                relOk = false;
                        lastOldOk = false;
                        if (resN <= ftol &&
                            (relOk || moved <= 5e-17L * (1.0L + normInf(x)))) {
                            // Scale-free guard (round 917): stale
                            // weights must not fake convergence.
                            const auto Jn = evalJac(x, Fv);
                            bool qOk = true;
                            for (int i = 0; i < n; ++i) {
                                const long double fi = std::fabs(Fv[static_cast<std::size_t>(i)]);
                                const long double denom =
                                    fi + rowInf(Jn[static_cast<std::size_t>(i)]) * (1.0L + normInf(x));
                                const long double q = denom > 0.0L ? fi / denom : 0.0L;
                                if (!(q <= 1e-12L)) qOk = false;
                            }
                            if (qOk && relOk) { restore(); return x; }
                            lastOldOk = qOk;
                        }
                        break;
                    }
                    mu *= 4.0L;
                    if (mu > 1e14L) break;
                }
                if (!stepped) break;
            }
            if (itDone >= 2000 && lastOldOk) {
                bool ok = true;
                for (int i = 0; i < n; ++i) {
                    const std::size_t j = static_cast<std::size_t>(i);
                    if (std::fabs(x[j]) > 4e-18L * (1.0L + std::fabs(guess0[j])) &&
                        std::fabs(lastDelta[j]) > 5e-17L * std::fabs(x[j]))
                        ok = false;
                }
                if (ok) { restore(); return x; }
            }
        } catch (...) { restore(); throw; }
        restore();
        throw std::runtime_error("nsolve: did not converge from the guess (no nearby real solution, or system non-finite along the way)");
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
        if (A < 0.97L && al6 <= 1.05L) {
            if (constSign) return 0;
            if (alt) return -1;  // alternating but not monotone: Dirichlet may apply
            return -1;
        }
        // A extrapolated below 0.97 while alpha at 10^6 is still
        // well above 1 is the iterated-log form (alpha = 1 +
        // 1/log n + 1/(log n log log n) + ...), whose slower
        // corrections make the A + c/log n extrapolation overshoot
        // below 1 -- it classified the convergent triple-log
        // series as divergent. Those fall through to the beta and
        // gamma levels, which resolve or honestly refuse them.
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
            // be64 well above 1 with B extrapolated below 0.97 is
            // the triple-log form g ~ 1/(t log t (log log t)^c),
            // whose 1/(log t log log t) correction makes the
            // B + c/log t extrapolation overshoot below 1 (it
            // classified the convergent c = 2 as divergent);
            // those fall through to the gamma level instead.
            if (be64 <= 1.05L) return constSign ? 0 : -1;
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
        // Stable gamma only: a further log level h ~ 1/(u (log u)^c)
        // has gamma = 1 + c/log u, drifting down by ~0.2c between
        // u = 2 and 2.5 and still above 1.2 for c >= 1, divergent
        // at c = 1; the pure power h ~ u^-p drifts by ~0.001p.
        if (G > 1.2L && ga - gb < 0.1L) return 1;
        if (std::max(ga, gb) < 0.8L) {
            // beta stable slightly above 1 (f ~ 1/(x (log x)^1.01)
            // in g form) converges; beta decreasing to 1 is the
            // log form above. Distinguish by the beta trend.
            if (be64 > 1.005L && be64 >= be32 - 0.01L) return 1;
            if (be64 > 0.5L && be64 > be32 + 0.15L) return 1;
            return constSign ? 0 : -1;
        }
        // gamma ~ 1 at u = 2..3 is still the pure power form
        // h(u) ~ u^-p with p near 1 (f ~ 1/(x log x (log log x)^p)):
        // gammaAt is then accurate to ~1e-3 at u = 4..5 and stable,
        // while a further log level (h ~ 1/(u (log u)^c)) makes
        // gamma drift down by ~0.09c between those points. Resolve
        // only the stable case: extrapolated gamma (1/u model,
        // centres 4.25/5.25) below 0.9995 diverges (p = 1 gives
        // 0.99919, p = 1.001 gives 1.00019), extrapolated gamma
        // above 1.005 with drift < 1e-3 converges (p = 1.01 gives
        // 1.0087); anything between, or drifting, stays
        // inconclusive.
        {
            const long double ga2 = gammaAt(4.0L), gb2 = gammaAt(5.0L);
            if (std::isfinite(ga2) && std::isfinite(gb2) &&
                std::fabs(ga2) < 1e29L && std::fabs(gb2) < 1e29L) {
                const long double drift = std::fabs(gb2 - ga2);
                const long double gExt = 5.25L * gb2 - 4.25L * ga2;
                if (drift < 1e-3L && gExt > 1.005L) return 1;
                if (drift < 1e-2L && gExt < 0.9995L)
                    return constSign ? 0 : -1;
            }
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
                    throw std::runtime_error("seriesum: divergent series (term does not tend to zero)");
                out = 0; return true;
            }
            if (std::fabs(r) >= 1.0L)
                throw std::runtime_error("seriesum: divergent series (geometric with |r| >= 1)");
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
                    throw std::runtime_error("seriesum: divergent series (p-series with p <= 1)");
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
    // Round 965 (robustness sweep): the error estimate is the
    // QUADPACK-scaled one, resabs * min(1, (200*|K-G|/resabs)^1.5),
    // not the raw |K-G| difference. The raw difference estimates
    // the Gauss error, not the Kronrod one, and on the wide
    // doubling panels of seriesTailIntegral it stayed ~1e-12 for
    // 1/(x ln^2 x) while the integral itself was exact to the
    // printed digits -- so seriesum(1/(x*ln(x)^2),2) refused a
    // sum whose Euler-Maclaurin estimate was already stable at
    // 2.109742801236892 across every N doubling. The scaled
    // estimate is the standard dqk15 one; when |K-G| is comparable
    // to resabs (unresolved panel) it returns ~resabs, so
    // subdivision pressure on genuinely unresolved panels is
    // unchanged.
    template <typename Fn>
    std::pair<long double, long double> seriesGK(Fn& fn, long double a, long double b) {
        const long double m = 0.5L * (a + b), h = 0.5L * (b - a);
        const long double fc = fn(m);
        long double resk = fc * WGK[7], resg = fc * WG[3];
        long double resabs = std::fabs(fc) * WGK[7];
        for (int j = 0; j < 7; ++j) {
            const long double d = h * XGK[j];
            const long double fl = fn(m - d), fr = fn(m + d);
            const long double s = fl + fr;
            resk += WGK[j] * s;
            resabs += WGK[j] * (std::fabs(fl) + std::fabs(fr));
            if (j == 1) resg += WG[0] * s;
            else if (j == 3) resg += WG[1] * s;
            else if (j == 5) resg += WG[2] * s;
        }
        const long double diff = std::fabs(resk - resg) * std::fabs(h);
        resabs *= std::fabs(h);
        long double err = diff;
        if (resabs > 0.0L && std::isfinite(resabs)) {
            const long double scaled = 200.0L * diff / resabs;
            err = scaled >= 1.0L ? resabs
                                 : resabs * std::pow(scaled, 1.5L);
        }
        return {resk * h, err};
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
            int modelBudget = 40000;
            for (int k = 0; k < 80; ++k) {
                const long double wb = 2.0L * wa;
                // Round 965: adaptive panels here too -- a single
                // GK panel over the doubling w-interval left its
                // (ignored) error estimate at the mercy of the
                // panel width.
                auto [panel, err] = seriesGKAdapt(
                    integrand, wa, wb,
                    1e-19L * (1.0L + std::fabs(total)), 10, modelBudget);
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
        if (envFlagOn("CALC_DEBUG_SERIES"))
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
                    throw std::runtime_error("seriesum: non-finite term at x=" +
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
                throw std::runtime_error("seriesum: divergent series");
            const long double tol = kPrecise ? 5e-18L : 5e-16L;
            // Alternating: Euler transform, K agreement required.
            if (alt) {
                auto euler = [&](int K) -> long double {
                    std::vector<long double> d(static_cast<std::size_t>(K) + 1);
                    for (int j = 0; j <= K; ++j) {
                        const long double v = seriesF(f, static_cast<long double>(a + j));
                        if (!std::isfinite(v))
                            throw std::runtime_error("seriesum: non-finite term at x=" +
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
                // Precise mode: the plain long double difference table
                // stalls around 2-3e-17 (binomial cancellation in the
                // forward differences), above the 5e-18 tolerance, and
                // the K=40 truncation alone differs by ~5e-15, so the
                // agreement test could never pass. Run the table and
                // the sum in double-double long double (two-sum;
                // division by 2^k is exact) and compare the
                // K=60/80/100 truncations instead. The default path
                // above is unchanged.
                auto eulerDD = [&](int K) -> long double {
                    struct DD { long double hi, lo; };
                    auto twoSum = [](long double a, long double b) -> DD {
                        const long double s = a + b;
                        const long double bb = s - a;
                        return {s, (a - (s - bb)) + (b - bb)};
                    };
                    auto add = [&](DD a, DD b) -> DD {
                        const DD s = twoSum(a.hi, b.hi);
                        return twoSum(s.hi, s.lo + (a.lo + b.lo));
                    };
                    std::vector<DD> d(static_cast<std::size_t>(K) + 1);
                    for (int j = 0; j <= K; ++j) {
                        const long double v = seriesF(f, static_cast<long double>(a + j));
                        if (!std::isfinite(v))
                            throw std::runtime_error("seriesum: non-finite term at x=" +
                                                     std::to_string(a + j));
                        d[static_cast<std::size_t>(j)] = {(j % 2 ? -v : v), 0.0L};
                    }
                    DD s{0.0L, 0.0L};
                    long double pow2 = 2.0L;
                    for (int k = 0; k <= K; ++k) {
                        const DD d0 = d[0];
                        const DD term{((k % 2) ? -d0.hi : d0.hi) / pow2,
                                      ((k % 2) ? -d0.lo : d0.lo) / pow2};
                        s = add(s, term);
                        pow2 *= 2.0L;
                        for (int j = 0; j + k < K; ++j) {
                            const DD nxt = d[static_cast<std::size_t>(j) + 1];
                            const DD cur = d[static_cast<std::size_t>(j)];
                            d[static_cast<std::size_t>(j)] =
                                add(nxt, {-cur.hi, -cur.lo});
                        }
                    }
                    return s.hi + s.lo;
                };
                const long double e40 = kPrecise ? eulerDD(60) : euler(40);
                const long double e60 = kPrecise ? eulerDD(80) : euler(60);
                const long double e80 = kPrecise ? eulerDD(100) : euler(80);
                const long double scale = 1.0L + std::fabs(e80);
                if (std::fabs(e80 - e60) <= tol * scale &&
                    std::fabs(e60 - e40) <= 100 * tol * scale) {
                    restore(); return e80;
                }
                if (cls == 2 || cls == 1)
                    throw std::runtime_error("seriesum: Euler transform did not converge to the requested precision");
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
                        throw std::runtime_error("seriesum: non-finite term at x=" +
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
                if (envFlagOn("CALC_DEBUG_SERIES"))
                    std::fprintf(stderr, "EM N=%lld direct=%.17Lg integral=%.17Lg tailErr=%.3Lg est=%.17Lg\n",
                                 N, direct + comp, integral, tailErr, est);
                if (!std::isfinite(est))
                    throw std::runtime_error("seriesum: could not sum (tail integral non-finite; divergent series or outside the lean scope)");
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
                ? "seriesum: convergence inconclusive in the lean numeric tests"
                : "seriesum: sum did not converge to the requested precision (Euler-Maclaurin/Euler/epsilon)");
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
            throw std::runtime_error("seriesconv: inconclusive in the lean numeric tests (term/ratio/p-exponent/iterated log)");
        return cls == 0 ? 0 : 1;
    }

    // ---------- local tolerance of the adaptive RK4 (item 9, part 4) ----------
    // In precise mode, 1e-18 + 1e-17*max(|a|,|b|) and a step floor of 1e-18
    // (long double has eps ~1e-19, so there is headroom for Richardson
    // extrapolation); in standard mode, 1e-15 + 1e-14*max and floor 1e-15, as
    // before — the standard mode stays bit-identical.
    static long double odeTol(long double a, long double b) {
        return (kPrecise ? 1e-18L : 1e-15L) +
               (kPrecise ? 1e-17L : 1e-14L) * std::max(std::fabs(a), std::fabs(b));
    }
    static long double odeHMin(long double x) {
        return (kPrecise ? 1e-18L : 1e-15L) * std::max(1.0L, std::fabs(x));
    }


    // Round 1216 (probe r1198): a narrow Gaussian forcing vanished
    // whole in ode/ode2 -- ode(exp(-((x-0.5)/w)^2)/(w*sqrt(pi)),0,0,1)
    // returned 3.7e-105 for w=0.001 and 0 for w<=1e-4 (truth 1),
    // likewise with decay, off-centre and in ode2: on the flat tail
    // the adaptive step grows x5 per step and jumps clean over the
    // peak, and the step-doubling error estimate never sees it (a
    // Lorentzian of the same width was fine -- its tails warn the
    // stepper). Same remedy as the quadrature (rounds 1164-1172):
    // a written centre (quadCentres) that probes narrow
    // (quadNarrowAt on f(x, initial state), and on a perturbed
    // state so a feature multiplied by a factor that vanishes at
    // the initial state still shows) earns geometric breakpoints
    // c +- s, s doubling from an eighth of the profile width, and
    // the RK step is capped at the next breakpoint, so it must land
    // on the centre and refine inside the peak. No narrow centre:
    // no breakpoints, byte-identical path. Declared limit, as in
    // the quadrature: a narrow feature whose centre is not written
    // as a shift or expanded quadratic can still be jumped over.
    template <typename SampleFn>
    std::vector<long double> odeBreakpoints(Id f, long double x0,
                                            long double x1, SampleFn sample) {
        std::vector<long double> pts;
        const long double lo = std::min(x0, x1), hi = std::max(x0, x1);
        const long double total = hi - lo;
        if (!(total > 0)) return pts;
        auto probe = [&](long double x, long double& v) -> bool {
            try { v = sample(x); }
            catch (const std::exception&) { return false; }
            return std::isfinite(v);
        };
        for (long double c : quadCentres(f, 0, lo, hi)) {
            if (!quadNarrowAt(c, total, sample)) continue;
            long double fl, fr;
            if (!probe(c - total / 2, fl) || !probe(c + total / 2, fr))
                continue;
            const long double base = 0.5L * (fl + fr);
            long double fc;
            if (!probe(c, fc)) continue;
            long double peak = std::fabs(fc - base);
            long double wEst = 0;
            for (int k = 1; k <= 60; ++k) {
                const long double d = std::ldexp(total, -k);
                if (c - d == c && c + d == c) break;
                long double vl, vr;
                long double dev = 0;
                if (probe(c - d, vl)) dev = std::max(dev, std::fabs(vl - base));
                if (probe(c + d, vr)) dev = std::max(dev, std::fabs(vr - base));
                if (dev > peak) peak = dev;
                if (wEst == 0 && dev > 0.01L * peak && k > 1) {
                    // first (largest) offset still carrying >1% of the
                    // peak seen so far; refined below once peak is final
                    wEst = d;
                }
            }
            if (!(peak > 0)) continue;
            // Re-scan with the final peak: width = largest offset
            // whose deviation exceeds 1% of it (Gaussian: ~2.15w,
            // Lorentzian tails: ~10w, twin lobe: a few w).
            wEst = 0;
            for (int k = 1; k <= 60; ++k) {
                const long double d = std::ldexp(total, -k);
                if (c - d == c && c + d == c) break;
                long double vl, vr;
                long double dev = 0;
                if (probe(c - d, vl)) dev = std::max(dev, std::fabs(vl - base));
                if (probe(c + d, vr)) dev = std::max(dev, std::fabs(vr - base));
                if (dev > 0.01L * peak) { wEst = d; break; }
            }
            if (wEst == 0) wEst = std::ldexp(total, -60);
            pts.push_back(c);
            for (long double d = wEst / 8; d < total; d *= 2) {
                if (c - d > lo && c - d < c) pts.push_back(c - d);
                if (c + d < hi && c + d > c) pts.push_back(c + d);
                if (d > total / 2) break;
            }
        }
        std::sort(pts.begin(), pts.end());
        pts.erase(std::unique(pts.begin(), pts.end()), pts.end());
        if (x1 < x0) std::reverse(pts.begin(), pts.end());
        return pts;
    }
    // Merge breakpoint lists (several sample states / components)
    // into integration order, dropping near-duplicates.
    static std::vector<long double> odeMergeBreakpoints(
            std::vector<long double> pts, long double x0, long double x1) {
        std::sort(pts.begin(), pts.end());
        std::vector<long double> out;
        for (long double c : pts) {
            if (!out.empty() &&
                std::fabs(c - out.back()) <=
                    1e-18L * std::max(1.0L, std::fabs(c)))
                continue;
            out.push_back(c);
        }
        if (x1 < x0) std::reverse(out.begin(), out.end());
        return out;
    }
    // Sampling f at long-double x near a centre c quantises the
    // position to ulp(c) ~ 1e-19*max(1,|c|); against a peak of
    // width w that is a relative position noise ulp/w, which puts
    // a floor under the step-doubling error estimate of roughly
    // (step increment)*(ulp/w)/15 however small h gets. At
    // w=1e-11 in precise mode the 1e-18 tolerance sits below that
    // floor: the controller shrank h to 6e-19 and crawled past
    // the 200000-step cap (clean refusal, but a solvable peak).
    // When breakpoints exist, acceptance therefore also allows
    // err <= tol + 0.01*quant*|increment| with quant = ulp/wEst
    // (wEst ~ 8*minSeg): the global error then sits near the
    // quantisation limit of the x grid itself, which no sampling
    // of f(x) at long-double x can beat. No breakpoints: quant=0,
    // byte-identical acceptance.
    static long double odeBpQuant(const std::vector<long double>& bps,
                                  long double x0, long double x1) {
        if (bps.empty()) return 0;
        std::vector<long double> all = bps;
        all.push_back(x0); all.push_back(x1);
        std::sort(all.begin(), all.end());
        long double minSeg = std::fabs(x1 - x0);
        for (std::size_t i = 1; i < all.size(); ++i)
            if (all[i] > all[i - 1])
                minSeg = std::min(minSeg, all[i] - all[i - 1]);
        const long double scale =
            std::max({1.0L, std::fabs(x0), std::fabs(x1)});
        return 4e-19L * scale / (8.0L * minSeg);
    }
    // Smallest breakpoint spacing (endpoints included): the step
    // floor is lowered to a fraction of it when breakpoints exist,
    // so refining inside a peak narrower than odeHMin is allowed;
    // a true singularity at the centre probes non-finite, earns no
    // breakpoints and keeps the old floor.
    static long double odeBpFloor(const std::vector<long double>& bps,
                                  long double x0, long double x1) {
        if (bps.empty()) return 0;
        std::vector<long double> all = bps;
        all.push_back(x0); all.push_back(x1);
        std::sort(all.begin(), all.end());
        long double minSeg = std::fabs(x1 - x0);
        for (std::size_t i = 1; i < all.size(); ++i)
            if (all[i] > all[i - 1])
                minSeg = std::min(minSeg, all[i] - all[i - 1]);
        return minSeg * 1e-7L;
    }

    // ---------- IVP y' = f(x,y), y(x0) = y0 (backlog item 8, part 4) ----------
    // Classic RK4 with step doubling (error estimate) and an adaptive
    // step, all in long double; f evaluated by evalL with xvl/yv
    // (y in long double — which is why yv stopped being double). One full
    // step h against two half-steps: err = |y2 - y1|/15 (order 5);
    // accepted when err <= odeTol (1e-15 + 1e-14*max in standard mode; 1e-18 + 1e-17*max in precise). Returns y(x1).
    // x1 == x0 returns y0; x1 < x0 integrates backwards. Clear errors:
    // non-finite f, a diverging solution, a collapsing step, too many
    // steps (stiff/divergent). xvl/yv are restored on exit.
    long double odeSolve(Id f, long double x0, long double y0, long double x1) {
        if (x1 == x0) return y0;
        if (!std::isfinite(x0) || !std::isfinite(y0) || !std::isfinite(x1))
            throw std::runtime_error("ode: x0, y0 and x1 must be finite");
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
        xvl = x0; yv = y0;
        std::vector<long double> bps = odeBreakpoints(
            f, x0, x1, [&](long double x) { return F(x, y0); });
        {
            std::vector<long double> more = odeBreakpoints(
                f, x0, x1,
                [&](long double x) { return F(x, y0 + 1.0L + std::fabs(y0)); });
            bps.insert(bps.end(), more.begin(), more.end());
            bps = odeMergeBreakpoints(bps, x0, x1);
        }
        const long double bpFloor = odeBpFloor(bps, x0, x1);
        const long double bpQuant = odeBpQuant(bps, x0, x1);
        std::size_t bpi = 0;
        long double h = dir * total / 64;
        long double x = x0, y = y0;
        long double remain = total;
        int steps = 0;
        while (remain > 0) {
            if (++steps > 200000) {
                if (envFlagOn("CALC_DEBUG_ODE"))
                    std::fprintf(stderr, "ode debug: x=%.17Lg h=%.3Lg y=%.17Lg bps=%zu bpi=%zu\n",
                                 x, h, y, bps.size(), bpi);
                xvl = savedX; yv = savedY;
                throw std::runtime_error("ode: too many steps — solution may be stiff or divergent on the interval");
            }
            if (std::fabs(h) > remain) h = dir * remain;
            while (bpi < bps.size() &&
                   dir * (bps[bpi] - x) <= 1e-18L * std::max(1.0L, std::fabs(x)))
                ++bpi;
            if (bpi < bps.size() && std::fabs(h) > std::fabs(bps[bpi] - x))
                h = dir * std::fabs(bps[bpi] - x);
            const long double y1 = rk4(x, y, h);
            const long double ym = rk4(x, y, h / 2);
            const long double y2 = rk4(x + h / 2, ym, h / 2);
            if (!std::isfinite(y1) || !std::isfinite(y2)) {
                xvl = savedX; yv = savedY;
                throw std::runtime_error("ode: solution diverges on the interval (non-finite value)");
            }
            const long double err = std::fabs(y2 - y1) / 15;
            const long double tol = odeTol(y, y2) +
                0.01L * bpQuant * std::fabs(y2 - y);
            if (envFlagOn("CALC_DEBUG_ODE") && steps % 20000 == 0)
                std::fprintf(stderr, "ode dbg step=%d x=%.17Lg h=%.3Lg err=%.3Lg tol=%.3Lg y=%.6Lg\n",
                             steps, x, h, err, tol, y);
            long double fac = 5.0L;
            if (err > 0) {
                fac = 0.9L * std::pow(tol / err, 0.2L);
                if (fac > 5.0L) fac = 5.0L;
                if (fac < 0.2L) fac = 0.2L;
            }
            // accepted when err <= odeTol (item 9, part 4). The accepted
            // value uses Richardson extrapolation (y2 + (y2-y1)/15),
            // which cancels the RK4 O(h^5) term: without it, the local
            // error per step accumulated ~1e-10 in the global one; with it and the
            // 1e-14 tol, the global one stays ~1e-13 in standard mode (e.g. ode(y,0,1,1) errs
            // ~1e-13, ode(x*y,0,1,1) ~4e-13).
            if (err <= tol) {
                x += h; y = y2 + (y2 - y1) / 15; remain -= std::fabs(h);
            }
            h *= fac;
            if (std::fabs(h) < std::min(odeHMin(x),
                                        bpFloor > 0 ? bpFloor : odeHMin(x))) {
                xvl = savedX; yv = savedY;
                throw std::runtime_error("ode: step too small — solution may have a singularity on the interval");
            }
        }
        xvl = savedX; yv = savedY;
        return y;
    }

    // ---------- IVP y'' = f(x,y,y'), y(x0) = y0, y'(x0) = v0 (item 8, part 5) ----------
    // Reduction to a 1st-order system: u = y, v = y'; u' = v, v' = f(x,u,v).
    // Same RK4 with step doubling and adaptive step as odeSolve,
    // now on both components: one full step h against two half-
    // steps, err per component (|y2-y1|/15 and |v2-v1|/15, order 5),
    // accepted when both <= odeTol (item 9, part 4), accepted value
    // with Richardson extrapolation on both components (as in
    // odeSolve, it cancels the RK4 O(h^5) term). Returns the pair
    // (y(x1), y'(x1)). x1 == x0 returns (y0, v0); x1 < x0 integrates
    // backwards. Clear errors: non-finite f, a diverging solution, a collapsing
    // step, too many steps. xvl/yv/ypv are restored on exit.
    std::pair<long double, long double> ode2Solve(Id f, long double x0, long double y0, long double v0, long double x1) {
        if (x1 == x0) return {y0, v0};
        if (!std::isfinite(x0) || !std::isfinite(y0) || !std::isfinite(v0) || !std::isfinite(x1))
            throw std::runtime_error("ode2: x0, y0, y'0 and x1 must be finite");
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
        xvl = x0; yv = y0; ypv = v0;
        std::vector<long double> bps = odeBreakpoints(
            f, x0, x1, [&](long double x) { return F(x, y0, v0); });
        for (int pert = 0; pert < 2; ++pert) {
            std::vector<long double> more = odeBreakpoints(
                f, x0, x1, [&](long double x) {
                    return pert == 0
                        ? F(x, y0 + 1.0L + std::fabs(y0), v0)
                        : F(x, y0, v0 + 1.0L + std::fabs(v0));
                });
            bps.insert(bps.end(), more.begin(), more.end());
        }
        bps = odeMergeBreakpoints(bps, x0, x1);
        const long double bpFloor = odeBpFloor(bps, x0, x1);
        const long double bpQuant = odeBpQuant(bps, x0, x1);
        std::size_t bpi = 0;
        long double h = dir * total / 64;
        long double x = x0;
        St s{y0, v0};
        long double remain = total;
        int steps = 0;
        while (remain > 0) {
            if (++steps > 200000) {
                restore();
                throw std::runtime_error("ode2: too many steps — solution may be stiff or divergent on the interval");
            }
            if (std::fabs(h) > remain) h = dir * remain;
            while (bpi < bps.size() &&
                   dir * (bps[bpi] - x) <= 1e-18L * std::max(1.0L, std::fabs(x)))
                ++bpi;
            if (bpi < bps.size() && std::fabs(h) > std::fabs(bps[bpi] - x))
                h = dir * std::fabs(bps[bpi] - x);
            const St s1 = rk4(x, s, h);
            const St sm = rk4(x, s, h / 2);
            const St s2 = rk4(x + h / 2, sm, h / 2);
            if (!std::isfinite(s1.y) || !std::isfinite(s1.v) || !std::isfinite(s2.y) || !std::isfinite(s2.v)) {
                restore();
                throw std::runtime_error("ode2: solution diverges on the interval (non-finite value)");
            }
            const long double errY = std::fabs(s2.y - s1.y) / 15;
            const long double errV = std::fabs(s2.v - s1.v) / 15;
            const long double tolY = odeTol(s.y, s2.y) +
                0.01L * bpQuant * std::fabs(s2.y - s.y);
            const long double tolV = odeTol(s.v, s2.v) +
                0.01L * bpQuant * std::fabs(s2.v - s.v);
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
            if (std::fabs(h) < std::min(odeHMin(x),
                                        bpFloor > 0 ? bpFloor : odeHMin(x))) {
                restore();
                throw std::runtime_error("ode2: step too small — solution may have a singularity on the interval");
            }
        }
        restore();
        return {s.y, s.v};
    }

    // ---------- system y' = f1(x,y,z), z' = f2(x,y,z), y(x0) = y0, z(x0) = z0 (item 8, part 6) ----------
    // IVP of a 2x2 1st-order system. Same RK4 with step doubling,
    // step and adaptive step in long double as ode2Solve, now with
    // two user functions (f1 and f2) instead of the u'=v, v'=f reduction:
    // one full step h against two half-steps, error per component
    // (|y2-y1|/15 and |z2-z1|/15, order 5), accepted when both <=
    // odeTol (item 9, part 4), accepted value with Richardson
    // extrapolation on both components. Returns the pair (y(x1), z(x1)).
    // x1 == x0 returns (y0, z0); x1 < x0 integrates backwards. Clear
    // errors: non-finite f, a diverging solution, a collapsing step,
    // too many steps. xvl/yv/zv are restored on exit.
    std::pair<long double, long double> odeSysSolve(Id f1, Id f2, long double x0, long double y0, long double z0, long double x1) {
        if (x1 == x0) return {y0, z0};
        if (!std::isfinite(x0) || !std::isfinite(y0) || !std::isfinite(z0) || !std::isfinite(x1))
            throw std::runtime_error("odesys: x0, y0, z0 and x1 must be finite");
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
        xvl = x0; yv = y0; zv = z0;
        std::vector<long double> bps;
        for (int pert = 0; pert < 2; ++pert) {
            const long double py = pert ? y0 + 1.0L + std::fabs(y0) : y0;
            const long double pz = pert ? z0 + 1.0L + std::fabs(z0) : z0;
            std::vector<long double> b1 = odeBreakpoints(
                f1, x0, x1, [&](long double x) { return F1(x, py, pz); });
            std::vector<long double> b2 = odeBreakpoints(
                f2, x0, x1, [&](long double x) { return F2(x, py, pz); });
            bps.insert(bps.end(), b1.begin(), b1.end());
            bps.insert(bps.end(), b2.begin(), b2.end());
        }
        bps = odeMergeBreakpoints(bps, x0, x1);
        const long double bpFloor = odeBpFloor(bps, x0, x1);
        const long double bpQuant = odeBpQuant(bps, x0, x1);
        std::size_t bpi = 0;
        long double h = dir * total / 64;
        long double x = x0;
        St s{y0, z0};
        long double remain = total;
        int steps = 0;
        while (remain > 0) {
            if (++steps > 200000) {
                restore();
                throw std::runtime_error("odesys: too many steps — solution may be stiff or divergent on the interval");
            }
            if (std::fabs(h) > remain) h = dir * remain;
            while (bpi < bps.size() &&
                   dir * (bps[bpi] - x) <= 1e-18L * std::max(1.0L, std::fabs(x)))
                ++bpi;
            if (bpi < bps.size() && std::fabs(h) > std::fabs(bps[bpi] - x))
                h = dir * std::fabs(bps[bpi] - x);
            const St s1 = rk4(x, s, h);
            const St sm = rk4(x, s, h / 2);
            const St s2 = rk4(x + h / 2, sm, h / 2);
            if (!std::isfinite(s1.y) || !std::isfinite(s1.z) || !std::isfinite(s2.y) || !std::isfinite(s2.z)) {
                restore();
                throw std::runtime_error("odesys: solution diverges on the interval (non-finite value)");
            }
            const long double errY = std::fabs(s2.y - s1.y) / 15;
            const long double errZ = std::fabs(s2.z - s1.z) / 15;
            const long double tolY = odeTol(s.y, s2.y) +
                0.01L * bpQuant * std::fabs(s2.y - s.y);
            const long double tolZ = odeTol(s.z, s2.z) +
                0.01L * bpQuant * std::fabs(s2.z - s.z);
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
            if (std::fabs(h) < std::min(odeHMin(x),
                                        bpFloor > 0 ? bpFloor : odeHMin(x))) {
                restore();
                throw std::runtime_error("odesys: step too small — solution may have a singularity on the interval");
            }
        }
        restore();
        return {s.y, s.z};
    }

    // ---------- IVP of an n x n 1st-order system (backlog item 8, part 7) ----------
    // odesysn: y_i' = f_i(x, y1..yn), y_i(x0) = y0_i, i = 1..n, 2 <= n <= 16.
    // Generalises odeSysSolve (2x2): the same RK4 with step doubling
    // and adaptive step in long double, now with n user functions and
    // state in vector<long double> — one full step h against two
    // half-steps, error per component (|s2_i - s1_i|/15, order 5),
    // accepted when ALL components are within
    // odeTol (item 9, part 4), accepted value with Richardson
    // extrapolation on all components. Returns (y1(x1),..,yn(x1)).
    // x1 == x0 returns y0; x1 < x0 integrates backwards. Clear errors: f
    // non-finite, a diverging solution, a collapsing step, too many steps.
    // xvl/uv are restored on exit.
    std::vector<long double> odeSysNSolve(const std::vector<Id>& fs, long double x0,
                                          const std::vector<long double>& y0, long double x1) {
        const std::size_t n = fs.size();
        if (x1 == x0) return y0;
        if (!std::isfinite(x0) || !std::isfinite(x1))
            throw std::runtime_error("odesysn: x0 and x1 must be finite");
        for (std::size_t i = 0; i < n; ++i)
            if (!std::isfinite(y0[i]))
                throw std::runtime_error("odesysn: initial conditions must be finite");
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
        xvl = x0;
        for (std::size_t i = 0; i < n; ++i) uv[i] = y0[i];
        std::vector<long double> bps;
        for (int pert = 0; pert < 2; ++pert) {
            std::vector<long double> st0 = y0;
            if (pert)
                for (std::size_t i = 0; i < n; ++i)
                    st0[i] = y0[i] + 1.0L + std::fabs(y0[i]);
            for (std::size_t j = 0; j < n; ++j) {
                std::vector<long double> bj = odeBreakpoints(
                    fs[j], x0, x1,
                    [&](long double x) { return F(j, x, st0); });
                bps.insert(bps.end(), bj.begin(), bj.end());
            }
        }
        bps = odeMergeBreakpoints(bps, x0, x1);
        const long double bpFloor = odeBpFloor(bps, x0, x1);
        const long double bpQuant = odeBpQuant(bps, x0, x1);
        std::size_t bpi = 0;
        long double h = dir * total / 64;
        long double x = x0;
        std::vector<long double> s = y0;
        long double remain = total;
        int steps = 0;
        while (remain > 0) {
            if (++steps > 200000) {
                restore();
                throw std::runtime_error("odesysn: too many steps — solution may be stiff or divergent on the interval");
            }
            if (std::fabs(h) > remain) h = dir * remain;
            while (bpi < bps.size() &&
                   dir * (bps[bpi] - x) <= 1e-18L * std::max(1.0L, std::fabs(x)))
                ++bpi;
            if (bpi < bps.size() && std::fabs(h) > std::fabs(bps[bpi] - x))
                h = dir * std::fabs(bps[bpi] - x);
            const std::vector<long double> s1 = rk4(x, s, h);
            const std::vector<long double> sm = rk4(x, s, h / 2);
            const std::vector<long double> s2 = rk4(x + h / 2, sm, h / 2);
            long double ratio = 0;
            bool ok = true;
            for (std::size_t i = 0; i < n; ++i) {
                if (!std::isfinite(s1[i]) || !std::isfinite(s2[i])) {
                    restore();
                    throw std::runtime_error("odesysn: solution diverges on the interval (non-finite value)");
                }
                const long double err = std::fabs(s2[i] - s1[i]) / 15;
                const long double tol = odeTol(s[i], s2[i]) +
                    0.01L * bpQuant * std::fabs(s2[i] - s[i]);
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
            if (std::fabs(h) < std::min(odeHMin(x),
                                        bpFloor > 0 ? bpFloor : odeHMin(x))) {
                restore();
                throw std::runtime_error("odesysn: step too small — solution may have a singularity on the interval");
            }
        }
        restore();
        return s;
    }

    // odeSysLinSolve(A, n, x0, y0, x1): linear homogeneous IVP with
    // constant coefficients y' = A·y, y(x0) = y0 (A real n x n,
    // 1 <= n <= 64) — closed form y(x1) = expm(A·(x1−x0))·y0.
    // General-integration + symbolic-ODE front (rank 3), part 1
    // (11/12/2026, day phase): the matrix exponential by
    // scaling-and-squaring in complex<long double> — scales B = A·dt
    // by the infinity norm until ||B||∞/2^s ≤ 0.5, Taylor sum until the
    // term falls below 1e-21·scale (cap of 80 terms) and s
    // successive squarings. Covers complex eigenvalues and defective
    // matrices/Jordan blocks (where diagonalisation by
    // eigenvectors fails) without a spectral decomposition. Real input ⇒
    // real result: a residual imaginary part above
    // 1e-9·(1+|re|) is a clear error; a non-finite value (large dt with a
    // positive eigenvalue) too. x1 == x0 returns y0; x1 < x0 uses
    // negative dt in the same closed form.
    std::vector<long double> odeSysLinCore(const std::vector<long double>& A, int n,
                                           long double x0,
                                           const std::vector<long double>& y0,
                                           long double x1, const std::string& tag,
                                           int nmax) {
        using CL = std::complex<long double>;
        if (n < 1 || n > nmax || static_cast<int>(A.size()) != n * n ||
            static_cast<int>(y0.size()) != n)
            throw std::runtime_error(tag + ": dimension outside the supported limit");
        if (!std::isfinite(x0) || !std::isfinite(x1))
            throw std::runtime_error((tag + ": x0 and x1 must be finite"));
        for (long double v : A)
            if (!std::isfinite(v))
                throw std::runtime_error((tag + ": elements of A must be finite"));
        for (long double v : y0)
            if (!std::isfinite(v))
                throw std::runtime_error((tag + ": initial conditions must be finite"));
        const long double dt = x1 - x0;
        if (dt == 0) return y0;
        const std::size_t N = static_cast<std::size_t>(n);
        // B = A·dt (complex, imaginary part 0 on input).
        std::vector<CL> B(N * N);
        long double norm = 0;
        for (std::size_t i = 0; i < N; ++i) {
            long double row = 0;
            for (std::size_t j = 0; j < N; ++j) {
                const long double v = A[i * N + j] * dt;
                if (!std::isfinite(v))
                    throw std::runtime_error((tag + ": solution diverges on the interval (non-finite value)"));
                B[i * N + j] = CL(v, 0);
                row += std::fabs(v);
            }
            if (row > norm) norm = row;
        }
        // Scaling: s squarings suffice for ||B||/2^s <= 0.5.
        int s = 0;
        if (norm > 0.5L) {
            const long double lg = std::log2(norm / 0.5L);
            if (!(lg < 200.0L))
                throw std::runtime_error((tag + ": solution diverges on the interval (non-finite value)"));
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
        // Taylor: E = I + Bs + Bs^2/2! + ... until the term vanishes.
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
                throw std::runtime_error((tag + ": solution diverges on the interval (non-finite value)"));
            if (tmax <= 1e-21L * (1.0L + emax)) break;
        }
        for (int i = 0; i < s; ++i) E = mul(E, E);
        // y(x1) = E·y0; the real part is the result (real input).
        std::vector<long double> out(N);
        for (std::size_t i = 0; i < N; ++i) {
            CL acc(0, 0);
            for (std::size_t j = 0; j < N; ++j)
                acc += E[i * N + j] * CL(y0[j], 0);
            if (!std::isfinite(acc.real()) || !std::isfinite(acc.imag()) ||
                std::fabs(acc.imag()) > 1e-9L * (1.0L + std::fabs(acc.real())))
                throw std::runtime_error((tag + ": solution diverges on the interval (non-finite value)"));
            out[i] = acc.real();
        }
        return out;
    }

    // odeSysLinSolve(A, n, x0, y0, x1): public facade of the core
    // (A in double, as it comes from the mat(...) literal; n <= 64).
    std::vector<long double> odeSysLinSolve(const std::vector<double>& A, int n,
                                            long double x0,
                                            const std::vector<long double>& y0,
                                            long double x1) {
        std::vector<long double> AL(A.size());
        for (std::size_t i = 0; i < A.size(); ++i) AL[i] = static_cast<long double>(A[i]);
        return odeSysLinCore(AL, n, x0, y0, x1, "odesyslin", 64);
    }

    // ---------- limit of f(x) as x -> a (backlog item 7, part 1) ----------
    // limitSeq(F, a, s): one-sided limit of F(x) as x -> a from side
    // s (+1 right, -1 left), a finite. F evaluates in long double
    // (evalL). Geometric sequence h_k = h0 * 2^-k (h0 = 0.1*max(1,|a|))
    // with two accelerators: Richardson extrapolation (full Neville
    // table in h, in long double) and Aitken (delta^2) on the
    // raw sequence — Aitken covers non-analytic geometric convergence
    // in h (e.g. sqrt(x) at 0+, v_k ~ 2^-k/2) and Richardson
    // covers the analytic case (sin(x)/x) — plus a logarithmic fit
    // v_k = L + c/(k+a) for convergence ~1/ln(1/h) (e.g. ln(2x)/ln(x)
    // at inf), which neither accelerates. The Neville diagonal has a
    // noise floor (the cancellation in f(a+h) grows as h falls), so
    // the engine keeps the BEST diagonal (smallest |diag_k-diag_{k-1}|)
    // and stops when the error grows back 20x: returning the noisy tail
    // would be worse than the best diagonal (e.g. (1-cos x)/x^2 became 0
    // when cos(h) rounded to 1). Accepted when two successive
    // estimates of the same method agree to 1e-13 relative, or when
    // the raw sequence stabilises (the last 3 values agree — 2 is not
    // enough, the corrupted tail stabilises at 0), or when |v_k|
    // decays like O(h) to ~1e-12 (case x*sin(1/x) -> 0). Throws a clear
    // error when the values grow like 1/h (infinite limit),
    // when there are no finite values on the side (f undefined there) or
    // when nothing converges in 40 points (e.g. sin(1/x) at 0). limitAt
    // joins both sides (s = 0) and demands agreement to 1e-10 relative;
    // limitInf uses t = 1/x -> 0+ (x -> +inf) or t = -1/x -> 0+
    // (x -> -inf), the same one-sided engine.
    // limitSeqT<X>: the same engine, templated on the type of x (double in standard mode,
    // long double in precise mode — item 9, part 6): in precise mode, x = a + s*h
    // is computed in long double (without double's ulp(a) floor), the
    // acceptance tolerance is tolRel (1e-17 in precise mode, 1e-13 in standard),
    // the zero-limit detection floor is zeroTol and it goes up to kMax points
    // (60 in precise mode, h down to ~1e-19; 46 in standard). The fallback floors
    // of the best diagonal (1e-11 in h, 1e-9 in w) stay the same in both
    // modes: they are the cancellation noise floor in f(a+h), which does not vanish
    // in precise mode (e.g. (1-cos x)/x^2). limitAt's two-sided agreement
    // also tightens in precise mode (1e-13 instead of 1e-10) — no more than
    // that, because both sides carry the same noise floor.
    template <typename X>
    long double limitSeqT(const std::function<long double(X)>& F, X a, int s, const char* ctx,
                          long double tolRel, long double zeroTol, int kMax,
                          long double hScale = 1.0L) {
        const long double h0 = hScale * 0.1L * std::max(1.0L, std::fabs(static_cast<long double>(a)));
        std::vector<long double> hs, vs, ws;
        std::vector<int> ks;  // k index of each accepted value (for the log fit)
        hs.reserve(kMax + 1); vs.reserve(kMax + 1); ks.reserve(kMax + 1);
        // Second Neville table in w = 1/ln(1/h) (only when h0 < 1,
        // so w stays in (0,1) and tends to 0): covers logarithmic
        // convergence where v is analytic in 1/ln(1/h), e.g.
        // (ln x)^2/(ln 2x)^2 at inf = 1/(1+ln2*w)^2.
        const bool useW = h0 < 1.0L;
        if (useW) ws.reserve(kMax + 1);
        long double prevDiag = 0, prevDiagErr = 1e300L;  // Richardson in h
        long double bestDiag = 0, bestDiagErr = 1e300L;
        long double prevAit = 0, prevAitErr = 1e300L;    // Aitken
        long double prevLog = 0, prevLogErr = 1e300L;    // logarithmic fit
        long double prevDiagW = 0, prevDiagWErr = 1e300L;  // Richardson in w
        long double bestDiagW = 0, bestDiagWErr = 1e300L;
        bool wDone = false;  // table in w blew up: do not try again
        bool haveDiag = false, haveAit = false, haveLog = false, haveDiagW = false;
        // Fractional-power tables (round 922, robustness sweep): a
        // square-root singularity at a != 0 -- limit(asin(x),1),
        // limit(sqrt(1-x^2),1), limit(acos(x),1) -- refused cleanly
        // in both modes. Aitken on v = L + c*sqrt(h) + ... needs
        // h <~ 1e-11 for the h^(3/2) term to fall under tol, but by
        // then the x-quantisation noise delta_x/sqrt(h) is already
        // above tol (double x in standard mode, long double x in
        // precise mode: the floor is ~1e-12 resp. ~5e-17, both
        // above the acceptance bar). But v is analytic in
        // u = sqrt(h) (Puiseux), so a Neville table in u accepts at
        // moderate h, before the noise floor; likewise a table in
        // h^(1/3) for cube-root singularities (limit(cbrt(x-1),1)
        // refused in precise mode). Same acceptance as the other
        // tables (two successive steps <= tol, calm sequence), only
        // from n >= 8 and checked after the older methods, so cases
        // they accept at the same k are bit-identical. When a
        // fractional table's step grows back 20x past its floor
        // (precise asin: floor step ~3e-17, never two steps under
        // the 1e-17 bar), the best diagonal returns if its step is
        // <= 10*tolRel; otherwise that table is abandoned and the
        // others continue. A looser end-of-loop fallback
        // (<= 100*tolRel) only replaces a refusal.
        std::vector<long double> us, ts, sqs;  // sqrt(h), cbrt(h), h^2 nodes
        us.reserve(kMax + 1); ts.reserve(kMax + 1); sqs.reserve(kMax + 1);
        struct FracTab {
            long double prev = 0, prevErr = 1e300L;
            long double best = 0, bestErr = 1e300L;
            bool have = false, done = false;
        };
        FracTab tabU, tabT, tabSq;  // tabSq: nodes h^2, round 1218
        // Round 962: once the sequence has plunged (see the
        // transient guards below), acceptance tolerance is
        // relative to |L| only -- at the flat minimum of
        // exp(x)/x^100 the values ~1e-151 agree absolutely
        // within 1e-13 while still being a transient.
        bool everPlunged = false, everFastDecay = false;
        auto tol = [&](long double L) {
            return tolRel * (everPlunged ? std::fabs(L) : 1.0L + std::fabs(L));
        };
        // Neville diagonal (extrapolation to 0) at nodes xs, values vs.
        auto nevDiag = [&](const std::vector<long double>& xs) {
            std::vector<long double> col = vs;
            const std::size_t n = vs.size();
            for (std::size_t c = 1; c < n; ++c)
                for (std::size_t i = n - 1; i >= c; --i)
                    col[i] = (xs[i - c] * col[i] - xs[i] * col[i - 1]) / (xs[i - c] - xs[i]);
            return col[n - 1];
        };
        // Transient guards (round 962, robustness sweep): an
        // exponential-vs-polynomial race fools both early exits.
        // exp(x)/x^100 at inf (exp(1/x)*x^100 at 0+) starts at
        // ~1e-96 and plunges for a dozen steps before turning
        // around and diverging: the absolute tolerance accepted
        // the tiny transient as the limit. The mirror
        // x^100/exp(x) at inf grows hugely until x = 100 and the
        // growth detector threw "infinite" for a limit of 0.
        // So: (1) no acceptance while |v| is plunging by more
        // than 1e4 per step (a true nonzero limit cannot be
        // approached that way, and a true 0 is accepted once the
        // plunge underflows or slows); (2) no acceptance of an
        // exact 0 before k = 12 (exp(x)/x^100000 underflows to
        // 0 at every early point, then overflows); (3) the
        // growth detector only throws from k = 12 on, so a
        // transient hump can turn around; (4) overflow to +-inf
        // after huge growing finite values, confirmed by a
        // second +-inf point (a single one may be a pole the
        // sequence happens to hit, with finite values after),
        // throws "infinite" -- this is how the races above end
        // once they turn; (5) if any +-inf point was skipped,
        // the end-of-loop fallback does not return a value:
        // a clean refusal beats a plausible wrong number.
        bool sawInf = false, pendingOverflow = false, allZero = true;
        bool nonfiniteAfterFinite = false;  // round 963, see fallback
        int firstNonfiniteK = -1;
        long double vLo = 0, vHi = 0;       // range of finite values seen
        int infPoints = 0;
        for (int k = 0; k <= kMax; ++k) {
            const long double h = h0 * std::pow(0.5L, k);
            const X x = a + static_cast<X>(s) * h;
            if (x == a) break;  // h no longer moves a in X
            const long double fv = F(x);
            if (!std::isfinite(fv)) {
                if (!vs.empty() && !nonfiniteAfterFinite) {
                    nonfiniteAfterFinite = true;
                    firstNonfiniteK = k;
                }
                if (std::isinf(fv)) {
                    sawInf = true;
                    ++infPoints;
                    // Zeros (underflow) then repeated overflow:
                    // exp(x)/x^100000 -- the race turned.
                    if (infPoints >= 2 && allZero)
                        throw std::runtime_error(std::string(ctx) + ": infinite limit");
                    if (pendingOverflow)
                        throw std::runtime_error(std::string(ctx) + ": infinite limit");
                    const std::size_t m = vs.size();
                    if (m >= 2 && std::fabs(vs[m - 1]) > 1e6L &&
                        std::fabs(vs[m - 1]) >= 1.3L * std::fabs(vs[m - 2]))
                        pendingOverflow = true;
                }
                continue;  // point outside the domain: skip
            }
            pendingOverflow = false;  // finite again: transient/pole
            if (fv != 0.0L) allZero = false;
            if (vs.empty()) { vLo = vHi = fv; }
            else { vLo = std::min(vLo, fv); vHi = std::max(vHi, fv); }
            hs.push_back(h); vs.push_back(fv); ks.push_back(k);
            us.push_back(std::sqrt(h)); ts.push_back(std::cbrt(h));
            sqs.push_back(h * h);
            if (useW) ws.push_back(1.0L / std::log(1.0L / h));
            const std::size_t n = vs.size();
            // Growth ~1/h (or faster) for 3 steps: infinite limit
            // (only from k = 12: transient guard (3) above).
            if (n >= 3 && k >= 12) {
                const long double m0 = std::fabs(vs[n - 3]), m1 = std::fabs(vs[n - 2]), m2 = std::fabs(vs[n - 1]);
                if (m2 > 1e6L && m1 > 0 && m2 >= 1.3L * m1 && m1 >= 1.3L * m0)
                    throw std::runtime_error(std::string(ctx) + ": infinite limit");
            }
            // Transient guards (1) and (2): acceptances wait out a
            // plunge and an early exact 0.
            const bool plunging = n >= 2 && vs[n - 2] != 0.0L &&
                                  std::fabs(vs[n - 1]) < 1e-4L * std::fabs(vs[n - 2]);
            if (plunging) everPlunged = true;
            // Fast decay (ratio < 0.1, e.g. exp(sqrt(x))/x^10 at
            // inf, ratio ~4e-3, never a 1e-4 plunge): tiny values
            // reached that way may still be a transient minimum,
            // so acceptance of |v| < 1e-8 waits until k = 24 --
            // by then a race has turned or overflowed, while a
            // true tiny limit (1/x^7) is still there to accept.
            if (n >= 2 && vs[n - 2] != 0.0L &&
                std::fabs(vs[n - 1]) < 0.1L * std::fabs(vs[n - 2]))
                everFastDecay = true;
            // Round 963: an offset masks the plunge -- exp(x)/(exp(x)+x^100)+2
            // at inf sits at exactly 2 (the race term is below long double
            // resolution against the offset) before rising to 3, and raw
            // stabilisation accepted the transient 2; exp(x)/x^100+2 likewise
            // returned 2 instead of diverging. A sequence that has not moved
            // materially (range <= 1e-9 relative) may still be a masked
            // transient, so acceptance waits until k = 10 (not 12: at inf
            // exp(x) leaves long double range near x = 11356, k = 11, and
            // the turned sequence must be acceptably stable before the
            // non-finite tail; a race turning later refuses cleanly via
            // the fallback guard below); a genuinely near-constant limit
            // is still there to accept then.
            const bool barelyMoved = (vHi - vLo) <=
                1e-9L * (1.0L + std::max(std::fabs(vLo), std::fabs(vHi)));
            // Round 1208: an exactly-constant tail reached through
            // material scatter is cancellation rounding to a constant
            // (deep sequence of (x-sin x)/x^3: values scatter around
            // 1/6, then sin x rounds to x and the tail is exactly 0),
            // not convergence. Monotone saturation (logistic turn)
            // and oscillation already below 1e-7 stay acceptable.
            // Round 1218: this blocks every acceptance, not just
            // raw stabilisation -- the Neville diagonals also
            // converge geometrically to the rounded constant and
            // accepted it at deep k.
            auto scatterTail = [&]() {
                if (n < 5) return false;
                const long double amp = 1e-7L * (1.0L + std::fabs(vs[n - 1]));
                const std::size_t i0 = n > 16 ? n - 16 : 2;
                for (std::size_t i = i0; i + 1 < n - 2; ++i) {
                    const long double d0 = vs[i] - vs[i - 1], d1 = vs[i + 1] - vs[i];
                    if (std::fabs(d0) > amp && std::fabs(d1) > amp && (d0 > 0) != (d1 > 0))
                        return true;
                }
                return false;
            };
            const bool exactTailScatter = n >= 3 &&
                vs[n - 1] == vs[n - 2] && vs[n - 2] == vs[n - 3] &&
                scatterTail();
            const bool acceptOk = !plunging && !exactTailScatter &&
                                  !(vs[n - 1] == 0.0L && k < 12) &&
                                  !(barelyMoved && k < 10) &&
                                  !(everFastDecay && std::fabs(vs[n - 1]) < 1e-8L && k < 24);
            // Calm sequence (values not growing): in a convergent
            // sequence |v_k|/|v_{k-1}| -> 1 (or less, if L = 0); a
            // divergent one like 1/sqrt(x) grows 1.41x per step. The
            // extrapolation acceptances demand calm, otherwise a
            // diagonal can agree by accident with the wrong limit.
            const bool calm = n < 2 || std::fabs(vs[n - 1]) < 1.2L * std::fabs(vs[n - 2]);
            // --- Richardson: full Neville table over the n points.
            const long double diag = nevDiag(hs);
            if (haveDiag) {
                const long double err = std::fabs(diag - prevDiag);
                if (err < bestDiagErr) { bestDiagErr = err; bestDiag = diag; }
                // Accepted only with a calm sequence (see above).
                if (acceptOk && calm && err <= tol(diag) && prevDiagErr <= tol(prevDiag)) return diag;
                // The error grew back 20x after the floor: the tail only worsens.
                // Round 963: unless the raw sequence itself just stabilised
                // (last two values agree within tol) -- after a transient
                // turn, e.g. exp(x)/(exp(x)+x^100) at inf plunges to ~1e-156
                // then reaches 1, 1, 1, the poisoned Neville table's error
                // explosion pre-empted the raw-stabilisation acceptance one
                // point before it could fire and the limit refused cleanly
                // instead of returning 1. Continuing lets that acceptance
                // decide; if the third value disagrees, a later break or
                // the end-of-loop refusal still stands.
                const bool rawAgree = n >= 2 &&
                    std::fabs(vs[n - 1] - vs[n - 2]) <= tol(vs[n - 1]);
                if (acceptOk && calm && n >= 8 && !rawAgree && err > 20.0L * bestDiagErr) {
                    if (bestDiagErr <= 1e-11L * (everPlunged ? std::fabs(bestDiag) : 1.0L + std::fabs(bestDiag))) return bestDiag;
                    break;
                }
                prevDiagErr = err;
            }
            prevDiag = diag; haveDiag = true;
            // --- Aitken (delta^2) on the raw sequence. Only valid when the
            // differences are shrinking: in a DIVERGENT geometric sequence
            // (e.g. 1/x at 0+, v_k ~ 2^k) the formula would return
            // formally 0 — the same value it would give if it converged.
            if (n >= 3) {
                const long double d1 = vs[n - 1] - vs[n - 2], d0 = vs[n - 2] - vs[n - 3];
                const long double den = d1 - d0;
                if (std::fabs(d1) <= 0.99L * std::fabs(d0) && den != 0.0L &&
                    std::fabs(den) > 1e-30L * (1.0L + std::fabs(vs[n - 1]))) {
                    const long double ait = vs[n - 1] - d1 * d1 / den;
                    if (std::fabs(ait) < 1e300L) {
                        if (haveAit) {
                            const long double err = std::fabs(ait - prevAit);
                            if (acceptOk && err <= tol(ait) && prevAitErr <= tol(prevAit)) return ait;
                            prevAitErr = err;
                        }
                        prevAit = ait; haveAit = true;
                    }
                }
            }
            // --- Logarithmic fit: v_k = L + c/(k+a) (convergence
            // ~1/ln(1/h), e.g. ln(2x)/ln(x) at inf, where the spacing
            // in ln(1/h) is linear in k and neither Richardson nor Aitken
            // accelerates). From 3 consecutive values (k in sequence, no
            // skipped point) comes the exact L for this model: with
            // S = d1/d0 = (u-2)/u, u = k+a, L = v_k + d1*(u-1). Accepted
            // when two successive estimates agree (same rule
            // as the other methods); outside the model, L_k tends to L at the
            // speed of the raw sequence, with no false positive.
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
                                if (acceptOk && err <= tol(lg) && prevLogErr <= tol(prevLog)) return lg;
                                prevLogErr = err;
                            }
                            prevLog = lg; haveLog = true;
                        }
                    }
                }
            }
            // --- Richardson in w = 1/ln(1/h). Only from k >= 10:
            // the analytic cases have already converged via Richardson in h or
            // Aitken by then; what remains is logarithmic convergence,
            // where v is analytic in w (e.g. (ln x)^2/(ln 2x)^2 at inf).
            // Same acceptance rule (two agreements + calm sequence).
            if (useW && !wDone && k >= 10) {
                const long double diagW = nevDiag(ws);
                if (haveDiagW) {
                    const long double err = std::fabs(diagW - prevDiagW);
                    if (err < bestDiagWErr) { bestDiagWErr = err; bestDiagW = diagW; }
                    if (acceptOk && calm && err <= tol(diagW) && prevDiagWErr <= tol(prevDiagW))
                        return diagW;
                    // w nodes cluster near 0: after the floor, the
                    // error explodes (Lagrange weights); returns the best
                    // diagonal instead of the tail (same idea as the table in h).
                    // If the best is not enough, abandons only the table in w —
                    // the other methods continue.
                    if (acceptOk && calm && err > 20.0L * bestDiagWErr) {
                        if (bestDiagWErr <= 1e-9L * (everPlunged ? std::fabs(bestDiagW) : 1.0L + std::fabs(bestDiagW)))
                            return bestDiagW;
                        wDone = true;
                    }
                    prevDiagWErr = err;
                }
                prevDiagW = diagW; haveDiagW = true;
            }
            // --- Raw sequence stabilised (the last 3 agree).
            if (n >= 3) {
                const long double e1 = std::fabs(vs[n - 1] - vs[n - 2]);
                const long double e0 = std::fabs(vs[n - 2] - vs[n - 3]);
                const long double e2 = std::fabs(vs[n - 1] - vs[n - 3]);
                if (acceptOk && e1 <= tol(vs[n - 1]) && e0 <= tol(vs[n - 2]) && e2 <= tol(vs[n - 1]) &&
                    !(e1 == 0.0L && e0 == 0.0L && scatterTail()))
                    return vs[n - 1];
                // Decays like O(h) to ~zeroTol: limit 0 (e.g. x*sin(1/x)).
                if (acceptOk && !everPlunged && std::fabs(vs[n - 1]) <= zeroTol && std::fabs(vs[n - 2]) <= 2.5L * zeroTol &&
                    std::fabs(vs[n - 3]) <= 6.0L * zeroTol)
                    return vs[n - 1];
            }
            // --- Table in w = h^2 (round 1218, probe r1202):
            // when the cancelling argument is ~h^2 -- (sin x^2 -
            // x^2)/x^6, sin(x*y) along an mlimit path -- v is
            // analytic in h^2 and the h-table diagonal hits its
            // noise floor (~1e-9 steps) before the acceptance
            // bar, the sequence refuses, and the deep retry then
            // returned the rounded-to-constant tail (0). The h^2
            // diagonal reaches ~1e-12 steps at moderate h; when
            // its step grows back 20x past that floor (noise
            // onset), the best diagonal returns under a 1e-8 bar
            // -- looser than the h-table's 1e-11 because the
            // alternative measured was a silent wrong constant,
            // and a step that grows back is the noise-floor
            // signature, not slow convergence (whose steps shrink
            // monotonically and never trigger this).
            if (n >= 4 && !tabSq.done) {
                const long double diagSq = nevDiag(sqs);
                if (!std::isfinite(diagSq)) tabSq.done = true;
                else {
                    if (tabSq.have) {
                        const long double err = std::fabs(diagSq - tabSq.prev);
                        if (err < tabSq.bestErr) {
                            tabSq.bestErr = err; tabSq.best = diagSq;
                        }
                        if (acceptOk && calm && err <= tol(diagSq) &&
                            tabSq.prevErr <= tol(tabSq.prev))
                            return diagSq;
                        if (acceptOk && calm && err > 20.0L * tabSq.bestErr) {
                            if (tabSq.bestErr <=
                                1e-8L * (1.0L + std::fabs(tabSq.best)))
                                return tabSq.best;
                            tabSq.done = true;
                        }
                        tabSq.prevErr = err;
                    }
                    tabSq.prev = diagSq; tabSq.have = true;
                }
            }
            // --- Fractional-power tables in u = sqrt(h) and
            // t = h^(1/3) (round 922; see the state comment above).
            if (n >= 8) {
                for (auto [tab, nodes] :
                     {std::pair<FracTab*, const std::vector<long double>*>{&tabU, &us},
                      std::pair<FracTab*, const std::vector<long double>*>{&tabT, &ts}}) {
                    if (tab->done) continue;
                    const long double diagF = nevDiag(*nodes);
                    if (!std::isfinite(diagF)) { tab->done = true; continue; }
                    if (tab->have) {
                        const long double err = std::fabs(diagF - tab->prev);
                        if (err < tab->bestErr) { tab->bestErr = err; tab->best = diagF; }
                        if (acceptOk && calm && err <= tol(diagF) && tab->prevErr <= tol(tab->prev))
                            return diagF;
                        if (acceptOk && calm && err > 20.0L * tab->bestErr) {
                            if (tab->bestErr <= 10.0L * tolRel * (1.0L + std::fabs(tab->best)))
                                return tab->best;
                            tab->done = true;
                        }
                        tab->prevErr = err;
                    }
                    tab->prev = diagF; tab->have = true;
                }
            }
        }
        if (pendingOverflow)
            throw std::runtime_error(std::string(ctx) + ": infinite limit");
        if (vs.empty())
            throw std::runtime_error(std::string(ctx) + ": function undefined on this side of a");
        const std::size_t n = vs.size();
        // Round 1218: <=, not <: a sequence ending in exact
        // zeros (cancellation tail) is calm at the end, and the
        // best-diagonal fallbacks below are exactly what should
        // decide it; with < they were blocked and the refusal
        // fell to the deep retry's plateau.
        const bool calmEnd = n < 2 || std::fabs(vs[n - 1]) <= 1.2L * std::fabs(vs[n - 2]);
        // Transient guard (5): skipped +-inf points block the
        // fallback return (in-loop acceptance after them stands).
        // Round 963: so does a non-finite tail after finite values
        // (overflow to NaN, e.g. exp(x)/(exp(x)+x^10000)+2 at inf
        // once exp(x) leaves long double range): the fallback must
        // not return the masked transient; clean refusal instead.
        if (!sawInf && !nonfiniteAfterFinite && calmEnd && bestDiagErr <= 1e-11L * (everPlunged ? std::fabs(bestDiag) : 1.0L + std::fabs(bestDiag))) return bestDiag;
        // Fractional-table fallback (round 922): only replaces a
        // refusal, so the looser bar cannot degrade a value another
        // method would have accepted.
        if (!sawInf && !nonfiniteAfterFinite && calmEnd) {
            const FracTab* fb = nullptr;
            for (const FracTab* t : {&tabU, &tabT})
                if (t->have && t->bestErr <= 100.0L * tolRel * (1.0L + std::fabs(t->best)) &&
                    (!fb || t->bestErr < fb->bestErr))
                    fb = t;
            if (fb) return fb->best;
            // h^2-table fallback (round 1218): same 1e-8 bar as
            // its in-loop noise-floor return, for a loop that
            // broke on the h-table growback first.
            if (tabSq.have &&
                tabSq.bestErr <= 1e-8L * (1.0L + std::fabs(tabSq.best)))
                return tabSq.best;
        }
        // Round 963: raw-stabilisation fallback. A sequence that turned
        // and stabilised (last three finite values agree within tol) but
        // then hit a non-finite overflow tail before in-loop acceptance
        // could fire returns its stable value -- unless it barely moved
        // overall and the tail started late, which is exactly the
        // offset-masked transient above: that refuses cleanly here.
        // (Declared debt: a masked race turning only past the k = 10
        // acceptance point, e.g. exp(x)/(exp(x)+x^600)+2 at inf, can
        // still return the transient in-loop; it did before this round
        // too, and no sampled value distinguishes it from a genuinely
        // constant limit such as exp(x)/(exp(x)+1) = 1.) An early
        // overflow tail (exp(x^2)/(exp(x^2)+1) = 1, NaN from k = 4) is
        // not a masked race at these scales and keeps its value.
        if (n >= 3) {
            const bool barelyMovedEnd = (vHi - vLo) <=
                1e-9L * (1.0L + std::max(std::fabs(vLo), std::fabs(vHi)));
            const bool maskedTransient = barelyMovedEnd && nonfiniteAfterFinite &&
                                         firstNonfiniteK > 6;
            bool scatterEnd = false;
            if (n >= 5 && vs[n - 1] == vs[n - 2] && vs[n - 2] == vs[n - 3]) {
                const long double amp = 1e-7L * (1.0L + std::fabs(vs[n - 1]));
                const std::size_t i0 = n > 16 ? n - 16 : 2;
                for (std::size_t i = i0; i + 1 < n - 2 && !scatterEnd; ++i) {
                    const long double d0 = vs[i] - vs[i - 1], d1 = vs[i + 1] - vs[i];
                    scatterEnd = std::fabs(d0) > amp && std::fabs(d1) > amp && (d0 > 0) != (d1 > 0);
                }
            }
            if (!maskedTransient && !scatterEnd &&
                std::fabs(vs[n - 1] - vs[n - 2]) <= tol(vs[n - 1]) &&
                std::fabs(vs[n - 2] - vs[n - 3]) <= tol(vs[n - 2]))
                return vs[n - 1];
        }
        throw std::runtime_error(std::string(ctx) + ": limit does not exist or does not converge");
    }
    // Scale restart (round 918, robustness sweep): the fixed start
    // h0 = 0.1*max(1,|a|) poisons the Neville table when f varies on a
    // much finer scale than h0 -- sin(500x)/(500x) at 0 refused while
    // sin(100x)/(100x) returned 1, and (exp(10000x)-1)/(10000x) refused
    // too. The limit only depends on arbitrarily small h, so when the
    // sequence fails to converge (only that failure: infinite and
    // undefined-side errors stand), retry the identical acceptance
    // machinery from h0 scaled by 2^-12, 2^-24, 2^-36. A retry that
    // finds growth ~1/h reports the infinite limit; any other retry
    // failure keeps the original error. Cases that converged before
    // never reach a retry, so their results are bit-identical.
    template <typename X>
    long double limitSeqRetry(const std::function<long double(X)>& F, X a, int s,
                              const char* ctx, long double tolRel,
                              long double zeroTol, int kMax) {
        // Round 1208 (probe r1191): the old deep verification
        // (h0*2^-24, tiebreak 2^-36) silently replaced correct
        // limits with cancellation constants -- (x-sin x)/x^3 -> 0,
        // x*(sqrt(x^2+1)-x) at inf -> 0, (sin x/x)^(1/x^2) -> 1 --
        // because at that depth the numerator rounds to a constant;
        // and the power-of-two sampling aliased cos(pi x) at inf to
        // 1 (every sample an even integer), while a plateau before
        // an extreme-scale feature ((x-1e100)/(x+1e100) at inf)
        // accepted -1. Verification now: (a) an incommensurate
        // offset sequence (h scaled by 1/phi) at the same scale --
        // material oscillation or no finite values there vetoes an
        // aliased acceptance as does-not-exist, a quiet refusal
        // (noise floor) keeps the original; (b) deep scales
        // (2^-24/-96/-384, offset) are consulted only when the
        // original sequence barely moved (a plateau suspect: the
        // feature may live far below h0) or the offset candidate
        // materially disagrees; a deep candidate then overrides
        // only through a smooth ladder transition (total variation
        // and overshoot bounded), which separates a genuine
        // extreme-scale feature (rational shift, exp(-x/1e30))
        // from cancellation scatter (ln(1+1e-6 x)/x deep -> 0).
        // A sequence that moved materially and converged keeps its
        // value: deeper is cancellation territory, not truth.
        const long double phiInv = 0.6180339887498948482L;
        const long double h0 = 0.1L * std::max(1.0L, std::fabs(static_cast<long double>(a)));
        auto sampleRange = [&](long double scale, int kmax, int kmin = 0) {
            long double lo = 0, hi = 0;
            int cnt = 0;
            for (int k = kmin; k <= kmax; ++k) {
                const long double h = scale * h0 * std::ldexp(1.0L, -k);
                const X x = a + static_cast<X>(s) * h;
                if (x == a) break;
                const long double v = F(x);
                if (!std::isfinite(v)) continue;
                if (cnt == 0) { lo = hi = v; }
                else { lo = std::min(lo, v); hi = std::max(hi, v); }
                ++cnt;
            }
            const long double mx = cnt ? std::max(std::fabs(lo), std::fabs(hi)) : 0.0L;
            return std::tuple<int, long double, long double>{cnt, cnt ? hi - lo : 0.0L, mx};
        };
        // Tail oscillation sampler for the aliasing veto: material
        // sign-changing scatter among deep offset samples, or no
        // finite deep sample at all. Monotone slow decay toward the
        // candidate (sqrt(x+1)-sqrt(x) at inf in precise mode) has
        // a wide tail range but no scatter and must not veto.
        auto tailScatter = [&](long double first) {
            long double prev = 0, prevD = 0;
            int cnt = 0;
            bool scatter = false;
            for (int k = 20; k <= 36; ++k) {
                const long double h = phiInv * h0 * std::ldexp(1.0L, -k);
                const X x = a + static_cast<X>(s) * h;
                if (x == a) break;
                const long double v = F(x);
                if (!std::isfinite(v)) continue;
                if (cnt > 0) {
                    const long double d = v - prev;
                    if (cnt > 1 && std::fabs(d) > 1e-6L * (1.0L + std::fabs(first)) &&
                        std::fabs(prevD) > 1e-6L * (1.0L + std::fabs(first)) &&
                        (d > 0) != (prevD > 0))
                        scatter = true;
                    prevD = d;
                }
                prev = v; ++cnt;
            }
            return std::pair<int, bool>{cnt, scatter};
        };
        bool aliasVeto = false;
        try {
            const long double first =
                limitSeqT<X>(F, a, s, ctx, tolRel, zeroTol, kMax);
            const auto bar = [&](long double u, long double v) {
                return 1e-8L * (1.0L + std::max(std::fabs(u), std::fabs(v)));
            };
            // (a) incommensurate offset at the same scale.
            if (tailScatter(first).first == 0 &&
                std::get<0>(sampleRange(phiInv, 12)) == 0) {
                aliasVeto = true;
                throw std::runtime_error(std::string(ctx) +
                    ": limit does not exist or does not converge");
            }
            long double offset = first;
            bool haveOffset = false, offsetDisagrees = false;
            try {
                offset = limitSeqT<X>(F, a, s, ctx, tolRel, zeroTol, kMax, phiInv);
                haveOffset = true;
                offsetDisagrees = std::fabs(offset - first) > bar(first, offset);
            } catch (const std::runtime_error&) {
                const auto [cnt, scatter] = tailScatter(first);
                if (scatter || (cnt == 0 &&
                                 std::get<0>(sampleRange(phiInv, 12)) == 0)) {
                    aliasVeto = true;  // final: deep retries must not
                    // resurrect it ((-1)^x at huge x rounds to an even
                    // integer and formally equals 1 there)
                    throw std::runtime_error(std::string(ctx) +
                        ": limit does not exist or does not converge");
                }
                // Quiet refusal is the noise floor only when the
                // offset samples themselves stay near the candidate.
                // If they materially leave it, the offset table was
                // poisoned by a scale feature it crossed without
                // converging -- (1-cos(c x))/(c x)^2, c ~ 1e6: the
                // original sequence accepts the 6e-11 plateau, the
                // offset samples reach 0.46 on their way to 1/2 but
                // its Neville table breaks on the jump. Returning
                // the plateau then is the silent error; fall through
                // to the deep consultation below instead (deep
                // candidates that agree with the original, or a
                // non-smooth ladder, still keep it).
                long double dev = 0;
                for (int k = 0; k <= 24; ++k) {
                    const long double h = phiInv * h0 * std::ldexp(1.0L, -k);
                    const X x = a + static_cast<X>(s) * h;
                    if (x == a) break;
                    const long double v = F(x);
                    if (std::isfinite(v))
                        dev = std::max(dev, std::fabs(v - first));
                }
                if (dev <= bar(first, first))
                    return first;  // quiet refusal: noise floor
                offsetDisagrees = true;
            }
            // Plateau suspect: original samples barely moved.
            const auto [cnt0, range0, max0] = sampleRange(1.0L, 12);
            // Suspect plateau: barely moved, or a candidate tiny
            // against the sampled values ((1-cos(c x))/(c x)^2 with
            // c ~ 1e6 accepted 6e-11 while samples reached 3e-3 on
            // their way to 1/2). A material candidate matching its
            // samples ((x-sin x)/x^3 -> 1/6) is not suspect: deeper
            // scales there are cancellation, not truth.
            const bool suspect = cnt0 > 0 &&
                (range0 <= 1e-9L * (1.0L + std::fabs(first)) ||
                 (max0 > 1e-9L && std::fabs(first) <= 1e-6L * max0));
            if (!suspect && !offsetDisagrees) return first;
            // Round 1218 (probe r1202, mlimit paths): when the
            // cancelling argument is ~h^2 (sin(x*y) along a path,
            // (sin x^2 - x^2)/x^6 in 1D), cancellation onset moves
            // to h ~ 1e-5 and either the first sequence itself
            // accepts the rounded-to-constant tail (0) or the
            // offset sequence does and the deep consultation below
            // overrode a correct material first with it -- the
            // coarse ladder (step 2 in k) makes the abrupt
            // cancellation transition look smooth. Two guards:
            // (c) a coarse-scale consultation (h scaled up by
            // 2^6/2^10, where the argument is larger and
            // cancellation starts later): a materially different
            // coarse candidate wins only if the original-scale
            // samples themselves already sit near it (median
            // distance over k = 3..11 much smaller than to first),
            // which a genuine tiny-scale feature (samples on the
            // plateau) and a far-away feature both fail;
            // (d) when first is material (not suspect) and the
            // offset samples scatter materially (sign-changing
            // steps), the offset disagreement is its own noise
            // floor, not a feature: keep first.
            auto scatterAt = [&](long double scale) {
                const long double amp =
                    1e-7L * (1.0L + std::fabs(first));
                long double prev = 0, prevD = 0;
                int cnt = 0;
                for (int k = 0; k <= 40; ++k) {
                    const long double h = scale * h0 * std::ldexp(1.0L, -k);
                    const X x = a + static_cast<X>(s) * h;
                    if (x == a) break;
                    const long double v = F(x);
                    if (!std::isfinite(v)) continue;
                    if (cnt > 0) {
                        const long double d = v - prev;
                        if (cnt > 1 && std::fabs(d) > amp &&
                            std::fabs(prevD) > amp && (d > 0) != (prevD > 0))
                            return true;
                        prevD = d;
                    }
                    prev = v; ++cnt;
                }
                return false;
            };
            // A material first whose offset agrees is not
            // overridden from a coarse scale: the coarse start
            // can sit on a plateau before a fine feature
            // (exp(-((y-x^2)/1e-6)^2) along a straight path:
            // first = offset = 1, coarse start on the 0 plateau,
            // early samples all 0, median test passed for 0).
            // Coarse override is for a tiny/cancellation first
            // or an offset disagreement.
            const bool firstTiny = max0 > 1e-9L &&
                std::fabs(first) <= 1e-6L * max0;
            if (firstTiny || offsetDisagrees) {
                long double coarse = first;
                bool haveCoarse = false;
                for (int shift : {2, 4, 6, 10}) {
                    try {
                        const long double cand = limitSeqT<X>(
                            F, a, s, ctx, tolRel, zeroTol, kMax,
                            phiInv * std::ldexp(1.0L, shift));
                        if (std::fabs(cand - first) > bar(first, cand)) {
                            coarse = cand; haveCoarse = true;
                            break;
                        }
                    } catch (const std::runtime_error&) {}
                }
                if (haveCoarse) {
                    std::vector<long double> dFirst, dCoarse;
                    // Early samples only: the tail is cancellation
                    // noise/plateau and would support the wrong
                    // candidate by majority.
                    for (int k = 0; k <= 6; ++k) {
                        const long double h = h0 * std::ldexp(1.0L, -k);
                        const X x = a + static_cast<X>(s) * h;
                        if (x == a) break;
                        const long double v = F(x);
                        if (!std::isfinite(v)) continue;
                        dFirst.push_back(std::fabs(v - first));
                        dCoarse.push_back(std::fabs(v - coarse));
                    }
                    if (dFirst.size() >= 5) {
                        auto median = [](std::vector<long double> u) {
                            std::sort(u.begin(), u.end());
                            return u[u.size() / 2];
                        };
                        const long double mF = median(dFirst);
                        const long double mC = median(dCoarse);
                        if (mC < 0.5L * mF &&
                            mC < 0.25L * std::fabs(coarse - first))
                            return coarse;
                    }
                }
            }
            if (!suspect && offsetDisagrees && scatterAt(phiInv))
                return first;
            // (b) deep candidates, deepest materially-disagreeing wins
            // subject to a smooth ladder transition from first.
            long double deep = first;
            bool haveDeep = false;
            if (haveOffset && offsetDisagrees) { deep = offset; haveDeep = true; }
            for (int shift : {24, 96, 384}) {
                try {
                    const long double cand = limitSeqT<X>(
                        F, a, s, ctx, tolRel, zeroTol, kMax,
                        phiInv * std::ldexp(1.0L, -shift));
                    if (std::fabs(cand - first) > bar(first, cand)) {
                        deep = cand; haveDeep = true;
                    }
                } catch (const std::runtime_error&) {}
            }
            if (!haveDeep) return first;
            // Ladder smoothness of the transition first -> deep.
            std::vector<long double> lad;
            for (int k = 0; k <= 400; k += 2) {
                const long double h = phiInv * h0 * std::ldexp(1.0L, -k);
                const X x = a + static_cast<X>(s) * h;
                if (x == a) break;
                const long double v = F(x);
                if (std::isfinite(v)) lad.push_back(v);
            }
            const long double diff = std::fabs(deep - first);
            std::size_t cross = lad.size();
            for (std::size_t i = 0; i < lad.size(); ++i)
                if (std::fabs(lad[i] - deep) < std::fabs(lad[i] - first)) { cross = i; break; }
            if (cross == lad.size()) return first;
            // Round 1218: a plateau-to-plateau transition is a
            // genuine sharp feature even when it completes in
            // one ladder step (exp(-((c-1)t^2/1e-6)^2) along a
            // curved mlimit path: exactly 0, then exactly 1);
            // the single-step guard below would keep the wrong
            // plateau. Conversely, sign-changing scatter after
            // the crossing window is cancellation noise on the
            // way to a rounded tail (((x+y)^2-x^2-y^2)/(x*y)
            // along a curved path: deep candidate 0, ladder
            // values scatter around 2 for decades after the
            // first noise crossing) and blocks the override;
            // a genuine feature transition is monotone there.
            {
                bool plateau = true;
                for (std::size_t i = 0; i < lad.size() && plateau; ++i) {
                    const long double ref = i < cross ? first : deep;
                    if (std::fabs(lad[i] - ref) > 0.02L * diff)
                        plateau = false;
                }
                if (plateau) return deep;
                long double prevD = 0;
                for (std::size_t i = cross + 6; i < lad.size(); ++i) {
                    const long double d = lad[i] - lad[i - 1];
                    if (std::fabs(d) > 0.05L * diff &&
                        std::fabs(prevD) > 0.05L * diff &&
                        (d > 0) != (prevD > 0))
                        return first;
                    if (std::fabs(d) > 0.05L * diff) prevD = d;
                }
            }
            const std::size_t i0 = cross > 4 ? cross - 4 : 0;
            const std::size_t i1 = std::min(lad.size(), cross + 5);
            long double tv = 0, over = 0, maxStep = 0;
            const long double lo = std::min(first, deep), hi = std::max(first, deep);
            for (std::size_t i = i0; i < i1; ++i) {
                if (i > i0) {
                    tv += std::fabs(lad[i] - lad[i - 1]);
                    maxStep = std::max(maxStep,
                                       std::fabs(lad[i] - lad[i - 1]));
                }
                over = std::max({over, lo - lad[i], lad[i] - hi});
            }
            // Round 1218: a transition completed in a single
            // ladder step is cancellation onset (a constant
            // ((x+y)^2-x^2-y^2)/(2xy) along a curved path sits
            // at 2, then the numerator rounds and it is 0), not
            // a feature: genuine scale features (rational shift,
            // exp(-x/a), 1/(1+(x/a)^2)) cross over several
            // ladder steps. Keep first.
            if (maxStep > 0.9L * diff) return first;
            // Round 1218: a material first is not overridden
            // through a scattering transition window (cancellation
            // onset sampled coarsely can pass the tv/overshoot
            // bars above; a genuine feature transition is smooth
            // at this sampling too).
            if (!suspect) {
                const long double amp = 1e-7L * (1.0L + std::fabs(first));
                for (std::size_t i = i0 + 2; i < i1; ++i) {
                    const long double d0 = lad[i - 1] - lad[i - 2];
                    const long double d1 = lad[i] - lad[i - 1];
                    if (std::fabs(d0) > amp && std::fabs(d1) > amp &&
                        (d0 > 0) != (d1 > 0))
                        return first;
                }
            }
            if (tv <= 1.6L * diff + 1e-12L && over <= 0.25L * diff) return deep;
            return first;
        } catch (const std::runtime_error& firstErr) {
            if (aliasVeto) throw;
            if (std::string(firstErr.what()).find("does not exist or does not converge") ==
                std::string::npos)
                throw;
            // Distinguish our own aliasing veto above (already final)
            // from a first-sequence refusal: if the original scale
            // samples oscillate materially, no retry can rescue it.
            // (The veto message is identical; retrying an aliased
            // cos(pi x) at offset deep scales only refuses again,
            // so this is a cost guard, not a correctness one.)
            // Round 1218: a deep retry that lands far from a
            // clustered original-scale sample set is the
            // cancellation plateau, not a rescue -- the original
            // sequence refused at its noise floor while its
            // samples sat near the true value, and at deep scales
            // the numerator has rounded to a constant. A genuine
            // fine-scale feature (sin(500x)/(500x)) has scattered
            // original samples, so the cluster test does not veto
            // it. Vetoed candidates keep the clean refusal.
            std::vector<long double> orig;
            for (int k = 0; k <= 6; ++k) {
                const long double h = h0 * std::ldexp(1.0L, -k);
                const X x = a + static_cast<X>(s) * h;
                if (x == a) break;
                const long double v = F(x);
                if (std::isfinite(v)) orig.push_back(v);
            }
            long double med = 0, dev = 0;
            bool clustered = false;
            if (orig.size() >= 5) {
                std::vector<long double> sorted = orig;
                std::sort(sorted.begin(), sorted.end());
                med = sorted[sorted.size() / 2];
                for (long double v : orig)
                    dev = std::max(dev, std::fabs(v - med));
                clustered = dev <= 0.01L * (1.0L + std::fabs(med));
            }
            // Coarse-scale rescue (round 1218): the original
            // sequence refused at its noise floor while its early
            // samples clustered near the true value and later
            // samples scatter away (cancellation onset, e.g.
            // (ln(1+x)-x+x^2/2)/x^3 along a curved mlimit path,
            // where ln(1+u) rounding is amplified by 1/u^3).
            // At a coarser scale the argument is larger, onset
            // comes later, and the same acceptance machinery
            // converges; the candidate must sit near the early
            // cluster. A clean plateau (no later scatter) does
            // not take this exit, so a genuine deep feature
            // still gets its deep retry below.
            // Round 1218: with a cancelling argument ~h^3
            // (sin(x*y) along a curved mlimit path, sin(x*y*z)
            // on a diagonal) only the first ~4 original samples
            // sit near the true value before noise takes the
            // sequence to the rounded tail, so the k<=6 cluster
            // test above fails and the deep retry returned the
            // tail (0). An early cluster (k<=3) with later
            // scatter takes the same coarse rescue; a genuine
            // fine-scale feature has scattered early samples
            // and still gets its deep retry.
            if (!clustered && orig.size() >= 5) {
                std::vector<long double> early(orig.begin(),
                                               orig.begin() + 4);
                std::vector<long double> es = early;
                std::sort(es.begin(), es.end());
                const long double emed = es[es.size() / 2];
                long double edev = 0;
                for (long double v : early)
                    edev = std::max(edev, std::fabs(v - emed));
                if (edev <= 0.01L * (1.0L + std::fabs(emed))) {
                    long double laterDev = 0;
                    for (int k = 4; k <= 14; ++k) {
                        const long double h =
                            h0 * std::ldexp(1.0L, -k);
                        const X x = a + static_cast<X>(s) * h;
                        if (x == a) break;
                        const long double v = F(x);
                        if (std::isfinite(v))
                            laterDev = std::max(
                                laterDev, std::fabs(v - emed));
                    }
                    if (laterDev > 100.0L * edev + 1e-6L) {
                        for (int shift : {2, 4, 6, 10}) {
                            try {
                                const long double cand =
                                    limitSeqT<X>(
                                        F, a, s, ctx, tolRel, zeroTol,
                                        kMax,
                                        phiInv *
                                            std::ldexp(1.0L, shift));
                                if (std::fabs(cand - emed) <=
                                    100.0L * edev +
                                        1e-8L * (1.0L +
                                                 std::fabs(emed)))
                                    return cand;
                            } catch (const std::runtime_error&) {}
                        }
                    }
                }
            }
            if (clustered) {
                long double laterDev = 0;
                for (int k = 7; k <= 14; ++k) {
                    const long double h = h0 * std::ldexp(1.0L, -k);
                    const X x = a + static_cast<X>(s) * h;
                    if (x == a) break;
                    const long double v = F(x);
                    if (std::isfinite(v))
                        laterDev = std::max(laterDev,
                                            std::fabs(v - med));
                }
                if (laterDev > 100.0L * dev + 1e-6L) {
                    for (int shift : {2, 4, 6, 10}) {
                        try {
                            const long double cand = limitSeqT<X>(
                                F, a, s, ctx, tolRel, zeroTol, kMax,
                                phiInv * std::ldexp(1.0L, shift));
                            if (std::fabs(cand - med) <=
                                100.0L * dev + 1e-8L * (1.0L + std::fabs(med)))
                                return cand;
                        } catch (const std::runtime_error&) {}
                    }
                }
            }
            for (int shift : {12, 24, 36, 96, 384}) {
                try {
                    const long double cand = limitSeqT<X>(
                        F, a, s, ctx, tolRel, zeroTol, kMax,
                        phiInv * std::ldexp(1.0L, -shift));
                    if (clustered &&
                        std::fabs(cand - med) >
                            100.0L * dev + 1e-8L * (1.0L + std::fabs(med)))
                        continue;  // cancellation plateau: veto
                    return cand;
                } catch (const std::runtime_error& e) {
                    if (std::string(e.what()).find("infinite limit") != std::string::npos)
                        throw;
                }
            }
            throw;
        }
    }
    // Standard path (double): the same parameters as always (tol 1e-13,
    // zero floor 1e-13, 46 points) — bit-identical to pre-round.
    double limitSeq(const std::function<long double(double)>& F, double a, int s, const char* ctx) {
        return static_cast<double>(limitSeqRetry<double>(F, a, s, ctx, 1e-13L, 1e-13L, 46));
    }
    // Precise path (long double, item 9 part 6): x in long double,
    // tol 1e-17, zero floor 1e-17, 60 points.
    long double limitSeqL(const std::function<long double(long double)>& F, long double a, int s, const char* ctx) {
        return limitSeqRetry<long double>(F, a, s, ctx, 1e-17L, 1e-17L, 60);
    }
    // True when a one-sided limit failed only because f has no finite
    // value anywhere on that side (domain boundary, e.g. sqrt(x) left
    // of 0): the two-sided limit is then the limit over the domain,
    // as in Mathematica/SymPy (limit(x*ln(x),0) = 0, limit(sqrt(x),0)
    // = 0), not an error. Round 918.
    static bool limitUndefinedSide(const std::runtime_error& e) {
        return std::string(e.what()).find("function undefined on this side") !=
               std::string::npos;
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
        if (!t[f].hasX) return eval(f);  // constant: the limit is itself
        if (side != 0) return limitOneSided(f, a, side);
        double lp = 0, lm = 0;
        bool haveP = true, haveM = true;
        try { lp = limitOneSided(f, a, +1); }
        catch (const std::runtime_error& e) {
            if (!limitUndefinedSide(e)) throw;
            haveP = false;
        }
        try { lm = limitOneSided(f, a, -1); }
        catch (const std::runtime_error& e) {
            if (!limitUndefinedSide(e)) throw;
            haveM = false;
        }
        if (!haveP && !haveM)
            throw std::runtime_error("limit: function undefined on both sides of a");
        if (!haveP) return lm;
        if (!haveM) return lp;
        const long double d = std::fabs(static_cast<long double>(lp) - lm);
        if (d > 1e-10L * (1.0L + std::max(std::fabs(static_cast<long double>(lp)),
                                           std::fabs(static_cast<long double>(lm)))))
            throw std::runtime_error("limit: one-sided limits differ");
        return 0.5 * (lp + lm);
    }
    // Precise variant of limitAt (item 9, part 6): one-sided limits in long
    // double, two-sided agreement to 1e-13 relative (1000x tighter
    // than standard mode; not 1e-16, because both sides carry the
    // cancellation noise floor in f(a+h) — e.g. (1-cos x)/x^2).
    long double limitAtL(Id f, long double a, int side) {
        if (!t[f].hasX) return evalL(f);
        if (side != 0) return limitOneSidedL(f, a, side);
        long double lp = 0, lm = 0;
        bool haveP = true, haveM = true;
        try { lp = limitOneSidedL(f, a, +1); }
        catch (const std::runtime_error& e) {
            if (!limitUndefinedSide(e)) throw;
            haveP = false;
        }
        try { lm = limitOneSidedL(f, a, -1); }
        catch (const std::runtime_error& e) {
            if (!limitUndefinedSide(e)) throw;
            haveM = false;
        }
        if (!haveP && !haveM)
            throw std::runtime_error("limit: function undefined on both sides of a");
        if (!haveP) return lm;
        if (!haveM) return lp;
        const long double d = std::fabs(lp - lm);
        if (d > 1e-13L * (1.0L + std::max(std::fabs(lp), std::fabs(lm))))
            throw std::runtime_error("limit: one-sided limits differ");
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
    // Precise variant of limitInf (item 9, part 6): t = 1/x in long
    // double (x = sgn/t too), same precise one-sided engine.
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

    // ---------- Taylor coefficient by truncated series (round 1210) ----------
    // The old path differentiates symbolically k times; for high k the
    // derivative tree explodes (taylor(sqrt(1+x),0,20,10) refused and
    // taylor((sin(x)-x)/x^3,0,20,10) hit std::bad_alloc under a 1 GiB
    // cap, probe r1192).  Instead propagate a truncated Laurent series
    // ("jet": coefficients of t^v .. t^K, t = x - a, long double)
    // through the expression tree: arithmetic is convolution, division
    // factors out the valuation (so removable singularities like
    // (sin x - x)/x^3 keep every digit), and elementary functions use
    // the ODE recurrence y' = G(u, y) u'.  Anything the jet cannot
    // certify (non-analytic at a: abs/floor/max crossing, branch point,
    // pole inside an elementary function, unsupported op) throws
    // JetFail and the caller falls back to the derivative path, which
    // now has a node budget so it refuses cleanly instead of OOM.
    struct JetFail {};
    struct JetRefuse { const char* msg; };  // clean refusal, no fallback
    struct TaylorJet {
        int v = 0;                        // valuation (first power)
        std::vector<long double> c;       // c[i] = coeff of t^(v+i), up to K
    };
    int tjK = 0;                          // truncation order of the current jet run
    std::unordered_map<Id, TaylorJet> tjMemo;

    TaylorJet tjTrim(TaylorJet j) {
        std::size_t drop = 0;
        while (drop < j.c.size() && j.c[drop] == 0.0L) ++drop;
        if (drop == j.c.size()) return TaylorJet{tjK + 1, {}};
        if (drop) {
            j.c.erase(j.c.begin(), j.c.begin() + static_cast<std::ptrdiff_t>(drop));
            j.v += static_cast<int>(drop);
        }
        if (j.v > tjK) return TaylorJet{tjK + 1, {}};
        if (static_cast<int>(j.c.size()) > tjK - j.v + 1)
            j.c.resize(static_cast<std::size_t>(tjK - j.v + 1));
        return j;
    }
    long double tjAt(const TaylorJet& j, int p) {
        if (p < j.v || p > tjK) return 0.0L;
        const std::size_t i = static_cast<std::size_t>(p - j.v);
        return i < j.c.size() ? j.c[i] : 0.0L;
    }
    TaylorJet tjConst(long double v0) {
        if (v0 == 0.0L) return TaylorJet{tjK + 1, {}};
        TaylorJet j{0, std::vector<long double>(static_cast<std::size_t>(tjK + 1), 0.0L)};
        j.c[0] = v0;
        return j;
    }
    TaylorJet tjAdd(const TaylorJet& A, const TaylorJet& B, long double sgnB) {
        const int v = std::min(A.v, B.v);
        if (v > tjK) return TaylorJet{tjK + 1, {}};
        TaylorJet j{v, std::vector<long double>(static_cast<std::size_t>(tjK - v + 1), 0.0L)};
        for (int p = v; p <= tjK; ++p)
            j.c[static_cast<std::size_t>(p - v)] = tjAt(A, p) + sgnB * tjAt(B, p);
        return tjTrim(std::move(j));
    }
    TaylorJet tjScale(const TaylorJet& A, long double s) {
        if (s == 0.0L) return TaylorJet{tjK + 1, {}};
        TaylorJet j = A;
        for (auto& x : j.c) x *= s;
        return j;
    }
    TaylorJet tjMul(const TaylorJet& A, const TaylorJet& B) {
        const int v = A.v + B.v;
        if (v > tjK || A.c.empty() || B.c.empty()) return TaylorJet{tjK + 1, {}};
        TaylorJet j{v, std::vector<long double>(static_cast<std::size_t>(tjK - v + 1), 0.0L)};
        for (int p = v; p <= tjK; ++p) {
            long double s = 0.0L;
            for (int q = A.v; q <= p - B.v; ++q) s += tjAt(A, q) * tjAt(B, p - q);
            j.c[static_cast<std::size_t>(p - v)] = s;
        }
        return tjTrim(std::move(j));
    }
    TaylorJet tjDiv(const TaylorJet& A, const TaylorJet& B) {
        if (B.c.empty()) throw JetFail{};            // denominator 0 up to K
        if (A.c.empty()) return TaylorJet{tjK + 1, {}};
        const int v = A.v - B.v;
        if (v > tjK) return TaylorJet{tjK + 1, {}};
        TaylorJet j{v, std::vector<long double>(static_cast<std::size_t>(tjK - v + 1), 0.0L)};
        const long double b0 = B.c[0];
        for (int p = A.v; p <= tjK; ++p) {
            long double s = tjAt(A, p);
            for (int q = v; q < p - B.v; ++q) s -= tjAt(j, q) * tjAt(B, p - q);
            const int qp = p - B.v;
            if (qp > tjK) break;
            j.c[static_cast<std::size_t>(qp - v)] = s / b0;
        }
        return tjTrim(std::move(j));
    }
    TaylorJet tjPowI(const TaylorJet& A, int n) {
        if (n == 0) {
            if (A.c.empty() || (A.v > 0)) throw JetFail{};   // 0^0 form
            return tjConst(1.0L);
        }
        if (n < 0) return tjDiv(tjConst(1.0L), tjPowI(A, -n));
        TaylorJet r = tjConst(1.0L), base = A;
        while (n) {
            if (n & 1) r = tjMul(r, base);
            n >>= 1;
            if (n) base = tjMul(base, base);
        }
        return r;
    }
    // y' = G(y) * u', y(0) = y0; G must be analytic (valuation >= 0).
    template <typename GFun>
    TaylorJet tjOde(const TaylorJet& u, long double y0, GFun&& gfun) {
        if (u.v < 0 || !std::isfinite(static_cast<double>(y0))) throw JetFail{};
        TaylorJet y{0, std::vector<long double>(static_cast<std::size_t>(tjK + 1), 0.0L)};
        y.c[0] = y0;
        for (int n = 0; n < tjK; ++n) {
            const TaylorJet G = gfun(y);
            if (G.v < 0) throw JetFail{};
            long double s = 0.0L;
            for (int i = 0; i <= n; ++i)
                s += tjAt(G, i) * static_cast<long double>(n - i + 1) * tjAt(u, n - i + 1);
            y.c[static_cast<std::size_t>(n + 1)] = s / static_cast<long double>(n + 1);
            if (!std::isfinite(static_cast<double>(y.c[static_cast<std::size_t>(n + 1)])) &&
                !std::isfinite(y.c[static_cast<std::size_t>(n + 1)]))
                throw JetFail{};
        }
        return tjTrim(std::move(y));
    }
    // Coupled pair (s, c) with s' = c u', c' = -s u' (sin/cos) or
    // s' = c u', c' = s u' (sinh/cosh, sign = +1).
    std::pair<TaylorJet, TaylorJet> tjPair(const TaylorJet& u, long double s0,
                                           long double c0, long double sign) {
        if (u.v < 0) throw JetFail{};
        TaylorJet s{0, std::vector<long double>(static_cast<std::size_t>(tjK + 1), 0.0L)};
        TaylorJet c{0, std::vector<long double>(static_cast<std::size_t>(tjK + 1), 0.0L)};
        s.c[0] = s0; c.c[0] = c0;
        for (int n = 0; n < tjK; ++n) {
            long double ss = 0.0L, cc = 0.0L;
            for (int i = 0; i <= n; ++i) {
                const long double du = static_cast<long double>(n - i + 1) * tjAt(u, n - i + 1);
                ss += c.c[static_cast<std::size_t>(i)] * du;
                cc += sign * s.c[static_cast<std::size_t>(i)] * du;
            }
            s.c[static_cast<std::size_t>(n + 1)] = ss / static_cast<long double>(n + 1);
            c.c[static_cast<std::size_t>(n + 1)] = cc / static_cast<long double>(n + 1);
        }
        return {tjTrim(std::move(s)), tjTrim(std::move(c))};
    }
    TaylorJet tjExp(const TaylorJet& u) {
        const long double u0 = tjAt(u, 0);
        return tjOde(u, std::exp(u0), [&](const TaylorJet& y) { return y; });
    }
    TaylorJet tjLn(const TaylorJet& u) {
        const long double u0 = tjAt(u, 0);
        if (!(u0 > 0.0L)) throw JetFail{};
        return tjOde(u, std::log(u0),
                     [&](const TaylorJet&) { return tjDiv(tjConst(1.0L), u); });
    }
    TaylorJet tjSqrt(const TaylorJet& u) {
        if (u.c.empty()) return TaylorJet{tjK + 1, {}};
        if (u.v < 0) throw JetFail{};
        if (u.v > 0) {
            // sqrt(t^(2m) w) = |t|^m sqrt(w): analytic only for m even
            // (sqrt(x^2) = |x| must refuse, sqrt(x^4) = x^2 is fine).
            if (u.v % 4 != 0) throw JetFail{};
            TaylorJet w = u; w.v = 0;
            TaylorJet r = tjSqrt(w);
            r.v += u.v / 2;
            return tjTrim(std::move(r));
        }
        const long double u0 = u.c[0];
        if (!(u0 > 0.0L)) throw JetFail{};
        return tjOde(u, std::sqrt(u0), [&](const TaylorJet& y) {
            return tjDiv(tjConst(1.0L), tjScale(y, 2.0L));
        });
    }
    TaylorJet tjCbrt(const TaylorJet& u) {
        if (u.c.empty()) return TaylorJet{tjK + 1, {}};
        if (u.v < 0) throw JetFail{};
        if (u.v > 0) {
            if (u.v % 3 != 0) throw JetFail{};
            TaylorJet w = u; w.v = 0;
            TaylorJet r = tjCbrt(w);
            r.v += u.v / 3;
            return tjTrim(std::move(r));
        }
        const long double u0 = u.c[0];
        return tjOde(u, std::cbrt(u0), [&](const TaylorJet& y) {
            return tjDiv(tjConst(1.0L), tjScale(tjMul(y, y), 3.0L));
        });
    }

    TaylorJet tjEval(Id id, long double a) {
        const auto it = tjMemo.find(id);
        if (it != tjMemo.end()) return it->second;
        const Node nd = t[id];
        TaylorJet r;
        switch (nd.op) {
            case Op::Const: r = tjConst(nd.v); break;
            case Op::Var: {
                r = TaylorJet{0, std::vector<long double>(static_cast<std::size_t>(tjK + 1), 0.0L)};
                r.c[0] = a;
                if (tjK >= 1) r.c[1] = 1.0L;
                r = tjTrim(std::move(r));
                break;
            }
            case Op::Param: {
                const long double pv = paramVals[static_cast<std::size_t>(nd.n)];
                if (!std::isfinite(static_cast<double>(pv))) throw JetFail{};
                r = tjConst(pv);
                break;
            }
            case Op::Add: r = tjAdd(tjEval(nd.a, a), tjEval(nd.b, a), 1.0L); break;
            case Op::Sub: r = tjAdd(tjEval(nd.a, a), tjEval(nd.b, a), -1.0L); break;
            case Op::Mul: r = tjMul(tjEval(nd.a, a), tjEval(nd.b, a)); break;
            case Op::Div: r = tjDiv(tjEval(nd.a, a), tjEval(nd.b, a)); break;
            case Op::Neg: r = tjScale(tjEval(nd.a, a), -1.0L); break;
            case Op::PowI: r = tjPowI(tjEval(nd.a, a), nd.n); break;
            case Op::Pow: {
                const TaylorJet base = tjEval(nd.a, a);
                const TaylorJet expo = tjEval(nd.b, a);
                const long double b0 = tjAt(base, 0), w0 = tjAt(expo, 0);
                const bool expoConst =
                    [&] { for (int p = 1; p <= tjK; ++p)
                              if (tjAt(expo, p) != 0.0L) return false; return true; }();
                if (expoConst && w0 == std::floor(w0) && std::fabs(w0) <= 1000.0L) {
                    r = tjPowI(base, static_cast<int>(w0));
                } else if (b0 > 0.0L) {
                    r = tjExp(tjMul(expo, tjLn(base)));
                } else {
                    throw JetFail{};   // branch point / negative base
                }
                break;
            }
            case Op::Sin: case Op::Cos: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                auto pr = tjPair(u, std::sin(u0), std::cos(u0), -1.0L);
                r = nd.op == Op::Sin ? pr.first : pr.second;
                break;
            }
            case Op::Sinh: case Op::Cosh: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                auto pr = tjPair(u, std::sinh(u0), std::cosh(u0), 1.0L);
                r = nd.op == Op::Sinh ? pr.first : pr.second;
                break;
            }
            case Op::Tan: {
                const TaylorJet u = tjEval(nd.a, a);
                r = tjOde(u, std::tan(tjAt(u, 0)), [&](const TaylorJet& y) {
                    return tjAdd(tjConst(1.0L), tjMul(y, y), 1.0L);
                });
                break;
            }
            case Op::Tanh: {
                const TaylorJet u = tjEval(nd.a, a);
                r = tjOde(u, std::tanh(tjAt(u, 0)), [&](const TaylorJet& y) {
                    return tjAdd(tjConst(1.0L), tjMul(y, y), -1.0L);
                });
                break;
            }
            case Op::Exp: r = tjExp(tjEval(nd.a, a)); break;
            case Op::Ln: r = tjLn(tjEval(nd.a, a)); break;
            case Op::Sqrt: r = tjSqrt(tjEval(nd.a, a)); break;
            case Op::Cbrt: r = tjCbrt(tjEval(nd.a, a)); break;
            case Op::Abs: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                if (u0 > 0.0L) r = u;
                else if (u0 < 0.0L) r = tjScale(u, -1.0L);
                else throw JetFail{};   // |x| at the centre: not analytic
                break;
            }
            case Op::Floor: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                if (u0 == std::floor(u0))
                    throw JetRefuse{"taylor: function is not analytic at a (floor jump)"};
                r = tjConst(std::floor(u0));   // locally constant
                break;
            }
            case Op::Pw: {
                const TaylorJet thr = tjEval(nd.b, a);
                if (thr.v < 0 || (thr.c.size() > 1 && thr.c[1] != 0.0L)) throw JetFail{};
                const long double tv = tjAt(thr, 0);
                if (a < tv) r = tjEval(nd.a, a);
                else if (a > tv) r = tjEval(nd.c, a);
                else throw JetFail{};
                break;
            }
            case Op::Max: case Op::Min: {
                const TaylorJet A = tjEval(nd.a, a), B = tjEval(nd.b, a);
                const long double d0 = tjAt(A, 0) - tjAt(B, 0);
                if (d0 == 0.0L) throw JetFail{};   // crossing at the centre
                const bool takeA = (nd.op == Op::Max) == (d0 > 0.0L);
                r = takeA ? A : B;
                break;
            }
            case Op::Atan: {
                const TaylorJet u = tjEval(nd.a, a);
                r = tjOde(u, std::atan(tjAt(u, 0)), [&](const TaylorJet&) {
                    return tjDiv(tjConst(1.0L),
                                 tjAdd(tjConst(1.0L), tjMul(u, u), 1.0L));
                });
                break;
            }
            case Op::Asin: case Op::Acos: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                if (!(std::fabs(u0) < 1.0L)) throw JetFail{};
                const long double sgn = nd.op == Op::Asin ? 1.0L : -1.0L;
                const long double y0 = nd.op == Op::Asin ? std::asin(u0) : std::acos(u0);
                r = tjOde(u, y0, [&](const TaylorJet&) {
                    return tjScale(tjDiv(tjConst(1.0L),
                        tjSqrt(tjAdd(tjConst(1.0L), tjMul(u, u), -1.0L))), sgn);
                });
                break;
            }
            case Op::Asinh: {
                const TaylorJet u = tjEval(nd.a, a);
                r = tjOde(u, std::asinh(tjAt(u, 0)), [&](const TaylorJet&) {
                    return tjDiv(tjConst(1.0L),
                                 tjSqrt(tjAdd(tjConst(1.0L), tjMul(u, u), 1.0L)));
                });
                break;
            }
            case Op::Acosh: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                if (!(u0 > 1.0L)) throw JetFail{};
                r = tjOde(u, std::acosh(u0), [&](const TaylorJet&) {
                    return tjDiv(tjConst(1.0L),
                                 tjSqrt(tjAdd(tjMul(u, u), tjConst(1.0L), -1.0L)));
                });
                break;
            }
            case Op::Atanh: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                if (!(std::fabs(u0) < 1.0L)) throw JetFail{};
                r = tjOde(u, std::atanh(u0), [&](const TaylorJet&) {
                    return tjDiv(tjConst(1.0L),
                                 tjAdd(tjConst(1.0L), tjMul(u, u), -1.0L));
                });
                break;
            }
            case Op::Log1p: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                if (!(u0 > -1.0L)) throw JetFail{};
                r = tjOde(u, std::log1p(u0), [&](const TaylorJet&) {
                    return tjDiv(tjConst(1.0L), tjAdd(tjConst(1.0L), u, 1.0L));
                });
                break;
            }
            case Op::Expm1: {
                const TaylorJet u = tjEval(nd.a, a);
                r = tjOde(u, std::expm1(tjAt(u, 0)), [&](const TaylorJet& y) {
                    return tjAdd(y, tjConst(1.0L), 1.0L);
                });
                break;
            }
            case Op::Erf: case Op::Erfi: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                const long double sgn = nd.op == Op::Erf ? -1.0L : 1.0L;
                const long double y0 = nd.op == Op::Erf ? std::erf(u0) : erfi_ld(u0);
                const long double coef = 2.0L / std::sqrt(std::acos(-1.0L));
                r = tjOde(u, y0, [&](const TaylorJet&) {
                    return tjScale(tjExp(tjScale(tjMul(u, u), sgn)), coef);
                });
                break;
            }
            case Op::Ei: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                if (u0 == 0.0L) throw JetFail{};
                r = tjOde(u, ei_ld(u0), [&](const TaylorJet&) {
                    return tjDiv(tjExp(u), u);
                });
                break;
            }
            case Op::Li: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                if (!(u0 > 0.0L) || u0 == 1.0L) throw JetFail{};
                r = tjOde(u, li_ld(u0), [&](const TaylorJet&) {
                    return tjDiv(tjConst(1.0L), tjLn(u));
                });
                break;
            }
            case Op::Si: {
                const TaylorJet u = tjEval(nd.a, a);
                r = tjOde(u, si_ld(tjAt(u, 0)), [&](const TaylorJet&) {
                    if (u.c.empty()) return tjConst(1.0L);
                    const long double u0 = tjAt(u, 0);
                    auto pr = tjPair(u, std::sin(u0), std::cos(u0), -1.0L);
                    return tjDiv(pr.first, u);
                });
                break;
            }
            case Op::Ci: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                if (u0 == 0.0L) throw JetFail{};
                r = tjOde(u, ci_ld(u0), [&](const TaylorJet&) {
                    auto pr = tjPair(u, std::sin(u0), std::cos(u0), -1.0L);
                    return tjDiv(pr.second, u);
                });
                break;
            }
            case Op::Dilog: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                if (!(u0 < 1.0L)) throw JetFail{};
                r = tjOde(u, dilog_ld(u0), [&](const TaylorJet&) {
                    if (u.c.empty()) return tjConst(1.0L);
                    return tjScale(tjDiv(tjLn(tjAdd(tjConst(1.0L), u, -1.0L)), u), -1.0L);
                });
                break;
            }
            case Op::Clausen: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                if (std::sin(u0 / 2.0L) == 0.0L) throw JetFail{};
                r = tjOde(u, clausen_ld(u0), [&](const TaylorJet&) {
                    const TaylorJet half = tjScale(u, 0.5L);
                    auto pr = tjPair(half, std::sin(u0 / 2.0L), std::cos(u0 / 2.0L), -1.0L);
                    TaylorJet w = tjScale(pr.first, 2.0L);
                    if (tjAt(w, 0) < 0.0L) w = tjScale(w, -1.0L);   // ln|2 sin(u/2)|
                    return tjScale(tjLn(w), -1.0L);
                });
                break;
            }
            case Op::FresnelC: case Op::FresnelS: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                const long double y0 = nd.op == Op::FresnelC ? fresnelC_ld(u0)
                                                             : fresnelS_ld(u0);
                r = tjOde(u, y0, [&](const TaylorJet&) {
                    const TaylorJet w = tjScale(tjMul(u, u),
                                                std::acos(-1.0L) / 2.0L);
                    const long double w0 = tjAt(w, 0);
                    auto pr = tjPair(w, std::sin(w0), std::cos(w0), -1.0L);
                    return nd.op == Op::FresnelC ? pr.second : pr.first;
                });
                break;
            }
            case Op::LambertW: case Op::LambertWm1: {
                const TaylorJet u = tjEval(nd.a, a);
                const long double u0 = tjAt(u, 0);
                const long double y0 = nd.op == Op::LambertW ? lambertw_ld(u0)
                                                             : lambertwm1_ld(u0);
                if (!std::isfinite(y0) || y0 == -1.0L) throw JetFail{};
                if (u0 == 0.0L) {
                    // W0(u) = u e^{-W0(u)}: fixed-point on jets gains at
                    // least one order per pass (u vanishes at the centre);
                    // the ODE form would need y_{n+1} to get G_n here.
                    if (nd.op != Op::LambertW) throw JetFail{};
                    TaylorJet y{tjK + 1, {}};
                    for (int i = 0; i < tjK + 2; ++i)
                        y = tjMul(u, tjExp(tjScale(y, -1.0L)));
                    r = y;
                    break;
                }
                r = tjOde(u, y0, [&](const TaylorJet& y) {
                    return tjDiv(y, tjMul(u, tjAdd(tjConst(1.0L), y, 1.0L)));
                });
                break;
            }
            case Op::Hypot: {
                const TaylorJet A = tjEval(nd.a, a), B = tjEval(nd.b, a);
                r = tjSqrt(tjAdd(tjMul(A, A), tjMul(B, B), 1.0L));
                break;
            }
            case Op::Atan2: {
                const TaylorJet Y = tjEval(nd.a, a), X = tjEval(nd.b, a);
                const long double y0 = tjAt(Y, 0), x0 = tjAt(X, 0);
                if (x0 == 0.0L && y0 == 0.0L) throw JetFail{};
                // y' = (x Y' - Y x') / (x^2 + Y^2) as a plain series,
                // then integrate term by term.
                auto deriv = [&](const TaylorJet& j) {
                    if (j.v < 0) throw JetFail{};
                    TaylorJet d{0, std::vector<long double>(
                                       static_cast<std::size_t>(tjK + 1), 0.0L)};
                    for (int p = 0; p < tjK; ++p)
                        d.c[static_cast<std::size_t>(p)] =
                            static_cast<long double>(p + 1) * tjAt(j, p + 1);
                    return tjTrim(std::move(d));
                };
                const TaylorJet num = tjAdd(tjMul(X, deriv(Y)),
                                            tjMul(Y, deriv(X)), -1.0L);
                const TaylorJet den = tjAdd(tjMul(X, X), tjMul(Y, Y), 1.0L);
                const TaylorJet q = tjDiv(num, den);
                if (q.v < 0) throw JetFail{};
                TaylorJet y{0, std::vector<long double>(
                                   static_cast<std::size_t>(tjK + 1), 0.0L)};
                y.c[0] = std::atan2(y0, x0);
                for (int p = 1; p <= tjK; ++p)
                    y.c[static_cast<std::size_t>(p)] =
                        tjAt(q, p - 1) / static_cast<long double>(p);
                r = tjTrim(std::move(y));
                break;
            }
            default:
                throw JetFail{};   // Int, Hyp2F1, Bessel, ...: old path
        }
        tjMemo[id] = r;
        return r;
    }

    // k-th Taylor coefficient by jets, validated at two truncation
    // orders (the margin covers valuations factored out by divisions,
    // e.g. (sin x - x)/x^3 at k needs the numerator up to k+3; if the
    // two orders disagree the margin was not enough).  Throws JetFail
    // when the jet path cannot certify the coefficient.
    long double taylorCoefJet(Id f, long double a, int k) {
        long double prev = 0.0L;
        for (int trial = 0; trial < 2; ++trial) {
            tjK = k + (trial == 0 ? 40 : 88);
            tjMemo.clear();
            const TaylorJet j = tjEval(f, a);
            if (j.v < 0) throw JetFail{};   // pole at a: old path refuses
            const long double coef = tjAt(j, k);
            if (!std::isfinite(coef)) throw JetFail{};
            if (trial == 1 &&
                std::fabs(coef - prev) > 1e-12L * (1.0L + std::fabs(coef)))
                throw JetFail{};
            prev = coef;
        }
        return prev;
    }

    // Short extrapolation for the derivative limit at a (second chance
    // of taylorCoef, when the limit engine does not converge): evaluates r
    // at a + s*h_j (h_j = 0.1*2^-j, j = 0..9) in long double and extrapolates
    // to 0 with the Neville table in h, keeping the best diagonal.
    // Tolerance 1e-6, not 1e-13: the high-order symbolic derivative has
    // strong cancellation (terms ~1/h^(k+2)), so the noise floor sits
    // near 1e-7 — demanding 1e-13 here would ask the impossible. Only
    // valid when the best diagonal is stable; a pole and differing one-sided
    // limits still give a clear error (the two-sided agreement is
    // checked in the caller).
    long double taylorLimSide(Id r, double a, int s) {
        // h0 larger than the limit engine's (0.5 instead of 0.1): the
        // high-order derivative cancels far more (~1/h^(k+2)), so
        // starting farther out reduces the noise and the Neville table handles
        // the truncation.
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
            throw std::runtime_error("taylor: derivative does not converge with enough precision at a");
        return best;
    }

    // ---------- Taylor coefficient (backlog item 7, part 2) ----------
    // taylorCoef(f, a, k) = f^(k)(a) / k!: the k-th coefficient of the Taylor
    // series of f around a, i.e. f(x) = sum_k c_k (x-a)^k. The
    // k-th derivative is symbolic (diff, the same as d(f,k)) and evaluated
    // in long double (evalL); if the derived expression has no finite
    // value at a (removable singularity, e.g. ((1-cos x)/x^2)' at 0),
    // it falls to the limit engine (limitAt, part 1) and, if that also does not
    // converge at the fine tolerance, to the short extrapolation above (floor
    // ~1e-6). Clear error when not even the limit exists (pole, differing one-sided
    // limits, non-convergence).
    double taylorCoef(Id f, double a, int k) {
        try {
            return static_cast<double>(taylorCoefJet(f, static_cast<long double>(a), k));
        } catch (const JetFail&) {
        } catch (const JetRefuse& e) { throw std::runtime_error(e.msg); }
        Id r = f;
        const std::size_t nodeBudget = t.size() + 120000;
        for (int i = 0; i < k; ++i) {
            r = diff(r);
            if (t.size() > nodeBudget)
                throw std::runtime_error(
                    "taylor: derivative expression too large to evaluate reliably at a");
        }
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
                    throw std::runtime_error("taylor: one-sided limits of the derivative differ at a");
                v = 0.5L * (lp + lm);
            }
        }
        long double fact = 1.0L;
        for (int i = 2; i <= k; ++i) fact *= static_cast<long double>(i);
        return static_cast<double>(v / fact);
    }

    // Precise variant of taylorCoef (item 9, part 10b): the coefficient
    // comes out in long double (without the final cast to double) and the removable
    // singularity in the derivative falls to the precise limit engine (limitAtL,
    // part 6) instead of limitAt in double. The direct evaluation of the
    // derivative was already in long double (evalL) in both modes.
    long double taylorCoefL(Id f, long double a, int k) {
        try {
            return taylorCoefJet(f, a, k);
        } catch (const JetFail&) {
        } catch (const JetRefuse& e) { throw std::runtime_error(e.msg); }
        Id r = f;
        const std::size_t nodeBudget = t.size() + 120000;
        for (int i = 0; i < k; ++i) {
            r = diff(r);
            if (t.size() > nodeBudget)
                throw std::runtime_error(
                    "taylor: derivative expression too large to evaluate reliably at a");
        }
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
                    throw std::runtime_error("taylor: one-sided limits of the derivative differ at a");
                v = 0.5L * (lp + lm);
            }
        }
        long double fact = 1.0L;
        for (int i = 2; i <= k; ++i) fact *= static_cast<long double>(i);
        return v / fact;
    }

    // ---------- 2x2 linear system (backlog item 4, part 1) ----------
    // Solves a1*x + b1*y = c1, a2*x + b2*y = c2 by Gauss elimination
    // with complete pivoting (the largest entry of the 2x2 matrix becomes the
    // first pivot; the column permutation is undone at the end). The
    // elimination runs in long double and the result returns as double.
    // k = 1 returns x, k = 2 returns y. Clear error when the system has no
    // unique solution, distinguishing incompatible equations (no
    // solution) from dependent ones (infinitely many solutions). The singularity
    // threshold is relative (1e-14 of the coefficient scale):
    // a near-singular system has no reliable solution in double.
    double solveLin2(double a1, double b1, double c1, double a2, double b2, double c2, int k) {
        long double A[2][3] = {{a1, b1, c1}, {a2, b2, c2}};
        int perm[2] = {0, 1};  // perm[j] = original unknown of column j
        long double scale = 0;
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 3; ++j) scale = std::max(scale, std::abs(A[i][j]));
        if (scale == 0) throw std::runtime_error("lsolve2: system with no unique solution (all coefficients are zero)");
        const long double tol = 1e-14L * scale;
        // First pivot: largest |A[i][j]|, i,j in {0,1}.
        int pr = 0, pc = 0;
        long double best = 0;
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j)
                if (std::abs(A[i][j]) > best) { best = std::abs(A[i][j]); pr = i; pc = j; }
        if (best <= tol) {  // zero coefficient matrix: 0 = c?
            if (std::abs(A[0][2]) <= tol && std::abs(A[1][2]) <= tol)
                throw std::runtime_error("lsolve2: system with infinitely many solutions (dependent equations)");
            throw std::runtime_error("lsolve2: system with no solution (incompatible equations)");
        }
        if (pr == 1) std::swap(A[0], A[1]);
        if (pc == 1) {
            std::swap(A[0][0], A[0][1]);
            std::swap(A[1][0], A[1][1]);
            std::swap(perm[0], perm[1]);
        }
        // Eliminates the 2nd row and tests the 2nd pivot.
        const long double f = A[1][0] / A[0][0];
        for (int j = 0; j < 3; ++j) A[1][j] -= f * A[0][j];
        if (std::abs(A[1][1]) <= tol) {
            if (std::abs(A[1][2]) <= tol)
                throw std::runtime_error("lsolve2: system with infinitely many solutions (dependent equations)");
            throw std::runtime_error("lsolve2: system with no solution (incompatible equations)");
        }
        long double u[2];
        u[1] = A[1][2] / A[1][1];
        u[0] = (A[0][2] - A[0][1] * u[1]) / A[0][0];
        double r[2];
        r[perm[0]] = static_cast<double>(u[0]);
        r[perm[1]] = static_cast<double>(u[1]);
        return r[k - 1];
    }

    // ---------- n x n linear system (backlog item 4, part 2) ----------
    // Gauss elimination with complete pivoting in long double
    // (at each step the largest |A[i][j]| of the remaining subblock becomes the pivot,
    // with row and column permutations; the column permutation is
    // undone at the end). A is row by row (n*n), b has n entries; k
    // (1..n) chooses the returned unknown. n <= 16: above that the
    // flat-coefficient interface becomes impractical. Clear error
    // when the system has no unique solution, distinguishing incompatible
    // equations (no solution) from dependent ones (infinitely many solutions);
    // the singularity threshold is relative (1e-14 of the scale), as in
    // solveLin2. `who` is the CLI function name, for the messages.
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
        if (scale == 0) throw std::runtime_error(w + ": system with no unique solution (all coefficients are zero)");
        const long double tol = 1e-14L * scale;
        auto at = [&](int i, int j) -> long double& { return A[static_cast<std::size_t>(i) * (N + 1) + j]; };
        for (int s = 0; s < N; ++s) {
            int pr = s, pc = s;
            long double best = 0;
            for (int i = s; i < N; ++i)
                for (int j = s; j < N; ++j)
                    if (std::abs(at(i, j)) > best) { best = std::abs(at(i, j)); pr = i; pc = j; }
            if (best <= tol) {  // remaining subblock zero: 0 = rhs?
                for (int i = s; i < N; ++i)
                    if (std::abs(at(i, N)) > tol)
                        throw std::runtime_error(w + ": system with no solution (incompatible equations)");
                throw std::runtime_error(w + ": system with infinitely many solutions (dependent equations)");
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

    // ---------- coefficients of a*x + b*y + c (backlog item 4, part 5) ----------
    // Extracts (a, b, c) from an expression linear in x and y, or throws an error
    // when the expression is not linear (x*y, x^2, sin(x), x/y, ...). Nodes
    // without x and without y are already Const (mk's constant folding), so the constant
    // branch just evaluates the value. Used by solve2(eq1, eq2[, k]):
    // the equation LHS=RHS arrives as LHS-RHS = 0, and the system becomes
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
                throw std::runtime_error("solve2: equations must be linear in x and y (product of variables)");
            }
            case Op::Div: {
                if (!t[nd.b].hasX && !t[nd.b].hasY) {
                    const double v = eval(nd.b);
                    if (v == 0.0) throw std::runtime_error("solve2: division by zero");
                    const auto L = linCoef2(nd.a);
                    return {L[0] / v, L[1] / v, L[2] / v};
                }
                throw std::runtime_error("solve2: equations must be linear in x and y (division by a variable)");
            }
            case Op::PowI:
                if (nd.n == 1) return linCoef2(nd.a);
                throw std::runtime_error("solve2: equations must be linear in x and y (power of a variable)");
            default:
                throw std::runtime_error("solve2: equations must be linear in x and y");
        }
    }


    // equilibrateRowsColsLD(A, N, rowExp, colExp): in-place exact
    // power-of-two equilibration for slogdetMat/invMat (round 892).
    // Rows first, exactly as round 885 (row i scaled by 2^-e_i from
    // frexp of the row max), so Aeq = Dr^-1 A Dc^-1 with
    // Dr = diag(2^rowExp), Dc = diag(2^colExp). Row-only scaling
    // still fails when the grading sits on both sides: for
    // A = D A0 D with D = diag(1e10, 1, 1e-10, 1) the row-scaled
    // columns still span 1e+-20, the small pivots fall under the
    // tolerance relative to the global scale, det silently
    // returned 0 and inv declared the matrix singular (probe
    // round 892; true det -0.368...). So when the column maxima of
    // the row-scaled matrix span more than 2^30, alternate column
    // and row scaling (sequentially, each measured on the current
    // matrix -- applying both sides measured at once would count
    // diagonal grading twice, round 891) until every row/column
    // max is O(1). Below the trigger the path is byte-identical
    // to round 885. False on a zero row or (in the triggered
    // path) a zero column: singular either way.
    bool equilibrateRowsColsLD(std::vector<long double>& A, int N,
                               std::vector<int>& rowExp,
                               std::vector<int>& colExp) {
        auto at = [&](int i, int j) -> long double& { return A[static_cast<std::size_t>(i) * N + j]; };
        rowExp.assign(static_cast<std::size_t>(N), 0);
        colExp.assign(static_cast<std::size_t>(N), 0);
        for (int i = 0; i < N; ++i) {
            long double mx = 0;
            for (int j = 0; j < N; ++j) mx = std::max(mx, std::abs(at(i, j)));
            if (mx == 0) return false;
            int e = 0;
            std::frexp(static_cast<double>(mx), &e);
            rowExp[static_cast<std::size_t>(i)] = e;
            const long double f = std::ldexp(1.0L, -e);
            for (int j = 0; j < N; ++j) at(i, j) *= f;
        }
        auto colMaxExp = [&](int j, bool& zero) {
            long double mx = 0;
            for (int i = 0; i < N; ++i) mx = std::max(mx, std::abs(at(i, j)));
            zero = (mx == 0);
            int e = 0;
            if (!zero) std::frexp(static_cast<double>(mx), &e);
            return e;
        };
        int emin = 0, emax = 0;
        for (int j = 0; j < N; ++j) {
            bool zero;
            const int e = colMaxExp(j, zero);
            if (j == 0 || e < emin) emin = e;
            if (j == 0 || e > emax) emax = e;
        }
        if (emax - emin <= 30) return true;
        for (int sweep = 0; sweep < 20; ++sweep) {
            bool settled = true;
            for (int j = 0; j < N; ++j) {
                bool zero;
                const int e = colMaxExp(j, zero);
                if (zero) return false;
                if (e == 0) continue;
                settled = false;
                colExp[static_cast<std::size_t>(j)] += e;
                const long double f = std::ldexp(1.0L, -e);
                for (int i = 0; i < N; ++i) at(i, j) *= f;
            }
            for (int i = 0; i < N; ++i) {
                long double mx = 0;
                for (int j = 0; j < N; ++j) mx = std::max(mx, std::abs(at(i, j)));
                if (mx == 0) return false;
                int e = 0;
                std::frexp(static_cast<double>(mx), &e);
                if (e == 0) continue;
                settled = false;
                rowExp[static_cast<std::size_t>(i)] += e;
                const long double f = std::ldexp(1.0L, -e);
                for (int j = 0; j < N; ++j) at(i, j) *= f;
            }
            if (settled) break;
        }
        return true;
    }

    // ---------- n x n determinant (backlog item 5, part 1) ----------
    // slogdetMat(A, n, sign, logabs): sign (-1, 0, +1) and
    // ln|det(A)|, the NumPy slogdet pair (round 885, item 6 central
    // refinement). Rows are equilibrated by exact powers of two
    // first (row i scaled by 2^-e_i, e_i from frexp of the row max;
    // columns too when the grading is two-sided, round 892; the
    // exponents re-enter logabs), then Gauss elimination with
    // partial pivoting in long double on the scaled matrix, whose
    // entries are O(1): the pivot tolerance is relative to that
    // scaled matrix, so a graded matrix like diag(1e9, 1e-9) keeps
    // its determinant 1 (before round 885 detMat compared pivots
    // against 1e-14 * global scale and silently returned 0, and
    // invMat declared the same matrix singular). A pivot at most
    // 64*eps(long double) of the scaled scale counts as singular:
    // sign 0, logabs -inf. n <= 64. A arrives row by row (n*n).
    void slogdetMat(const std::vector<double>& Ain, int n,
                    int& sign, long double& logabs) {
        const int N = n;
        std::vector<long double> A(Ain.begin(), Ain.end());
        auto at = [&](int i, int j) -> long double& { return A[static_cast<std::size_t>(i) * N + j]; };
        // Row equilibration (round 885), plus alternating column
        // equilibration when the grading is two-sided (round 892,
        // equilibrateRowsColsLD); every exponent re-enters logabs.
        std::vector<int> rowExp, colExp;
        if (!equilibrateRowsColsLD(A, N, rowExp, colExp)) {
            sign = 0; logabs = -std::numeric_limits<long double>::infinity(); return;
        }
        long double expSum = 0;
        for (int e : rowExp) expSum += e;
        for (int e : colExp) expSum += e;
        long double scale = 0;
        for (long double v : A) scale = std::max(scale, std::abs(v));
        const long double tol = 64.0L * std::numeric_limits<long double>::epsilon() * scale;
        sign = 1;
        logabs = expSum * std::log(2.0L);
        for (int s = 0; s < N; ++s) {
            int pr = s;
            long double best = std::abs(at(s, s));
            for (int i = s + 1; i < N; ++i)
                if (std::abs(at(i, s)) > best) { best = std::abs(at(i, s)); pr = i; }
            if (best <= tol) { sign = 0; logabs = -std::numeric_limits<long double>::infinity(); return; }
            if (pr != s) {
                for (int j = 0; j < N; ++j) std::swap(at(pr, j), at(s, j));
                sign = -sign;
            }
            if (at(s, s) < 0) sign = -sign;
            logabs += std::log(std::abs(at(s, s)));
            for (int i = s + 1; i < N; ++i) {
                const long double f = at(i, s) / at(s, s);
                if (f == 0) continue;
                for (int j = s; j < N; ++j) at(i, j) -= f * at(s, j);
            }
        }
    }

    // det(A) itself, through slogdetMat so the graded case above is
    // fixed in the same place; a determinant past the double range
    // still answers inf / 0 by overflow, which is exactly what
    // logabsdet/signdet exist to avoid.
    double detMat(const std::vector<double>& Ain, int n) {
        int sign;
        long double logabs;
        slogdetMat(Ain, n, sign, logabs);
        if (sign == 0) return 0.0;
        return static_cast<double>(sign * std::exp(logabs));
    }

    // ---------- n x n inverse (backlog item 5, part 2) ----------
    // invMat(A, n, inv): inverse by Gauss-Jordan with partial
    // pivoting in long double (augmented matrix [A | I]; the pivot
    // row is normalised and the others zeroed in the column, so the right-hand
    // side becomes A^-1). Pivot <= 1e-14 * scale -> false (singular
    // matrix, no inverse — same threshold as detMat). n <= 64, as in
    // detMat. A arrives row by row (n*n); inv comes out row by row.
    bool invMat(const std::vector<double>& Ain, int n, std::vector<double>& inv) {
        const int N = n;
        std::vector<long double> A(Ain.begin(), Ain.end());
        std::vector<long double> B(static_cast<std::size_t>(N) * N, 0.0L);
        for (int i = 0; i < N; ++i) B[static_cast<std::size_t>(i) * N + i] = 1.0L;
        auto at = [&](int i, int j) -> long double& { return A[static_cast<std::size_t>(i) * N + j]; };
        // Equilibration by exact powers of two (rounds 885/892, as
        // in slogdetMat). The pivot tolerance is relative to the
        // scaled matrix; diag(1e9, 1e-9) inverts instead of reading
        // as singular against the global scale.
        // Row equilibration (round 885), plus alternating column
        // equilibration when the grading is two-sided (round 892,
        // equilibrateRowsColsLD): A = Dr Aeq Dc, so
        // A^-1 = Dc^-1 Aeq^-1 Dr^-1 and entry (i, j) of the result
        // is scaled by 2^(-colExp_i - rowExp_j) at the end.
        std::vector<int> rowExp, colExp;
        if (!equilibrateRowsColsLD(A, N, rowExp, colExp)) return false;
        long double scale = 0;
        for (long double v : A) scale = std::max(scale, std::abs(v));
        const long double tol = 64.0L * std::numeric_limits<long double>::epsilon() * scale;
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
        for (int a2 = 0; a2 < N; ++a2)
            for (int b2 = 0; b2 < N; ++b2)
                iv(a2, b2) *= std::ldexp(1.0L, -colExp[static_cast<std::size_t>(a2)]
                                                  - rowExp[static_cast<std::size_t>(b2)]);
        inv.assign(B.begin(), B.end());
        return true;
    }


    // balanceMat(Ain, n, B, s): diagonal similarity B = D A D^-1,
    // D = diag(s), by Osborne/Parlett-Reinsch scaling as in LAPACK
    // dgebal (scale-only; no permutation isolation): sweep rows,
    // multiply row i by f and column i by 1/f with f = sqrt(c/r)
    // (r, c = off-diagonal 1-norms of row/column i) rounded to a
    // power of two, so every scaling is EXACT in binary floating
    // point; accept only if r + c shrinks by at least 5%. Without
    // this, a badly scaled similarity (entries spanning 1e+-9)
    // returns eigenvalues wrong by orders of magnitude with no
    // warning (item 6, part 1; measured 20-22/12/2026: error 2.6e3
    // at 1e+-9 vs 3.6e-15 for LAPACK). Eigenvalues of B equal
    // those of A; an eigenvector y of B gives x_i = y_i / s_i for A.
    // Round 895: one-sided grading was invisible to Osborne --
    // a graded triangular matrix has r = 0 or c = 0 at the ends
    // and r = c in the middle, so no index ever scaled, and
    // eig of [[1,0,0],[1e8,2,0],[0,1e8,3]] returned 2.9992 and
    // 2.0008 for the exact diagonal 3 and 2, eigvec of the
    // upper twin returned (1,0,0) for lam=3 (the lam=2 vector),
    // all silently; geigvec and schur/hessen share this route.
    // LAPACK dgebal permutes such indices out; here the same
    // exact power-of-two similarity scales a one-sided index
    // until its nonzero side is comparable to the diagonal
    // scale (the zero side stays zero, nothing can overflow:
    // the growing direction multiplies exact zeros). Gated at
    // a ratio of 16 so mildly one-sided matrices keep the old
    // path byte-identically; the middle indices then rebalance
    // by the usual Osborne rule and the chain settles with
    // off-diagonals O(diagonal) even at 1e20 grading.
    void balanceMat(const std::vector<double>& Ain, int n,
                    std::vector<long double>& B, std::vector<long double>& s) {
        const int N = n;
        B.assign(Ain.begin(), Ain.end());
        s.assign(static_cast<std::size_t>(N), 1.0L);
        auto b = [&](int i, int j) -> long double& { return B[static_cast<std::size_t>(i) * N + j]; };
        long double diagMax = 0;
        for (int i = 0; i < N; ++i)
            diagMax = std::max(diagMax, std::abs(b(i, i)));
        for (int sweep = 0; sweep < 100; ++sweep) {
            bool changed = false;
            for (int i = 0; i < N; ++i) {
                long double r = 0, c = 0;
                for (int j = 0; j < N; ++j) {
                    if (j == i) continue;
                    r += std::abs(b(i, j));
                    c += std::abs(b(j, i));
                }
                if (r == 0 && c == 0) continue;
                long double f0;
                if (r == 0 || c == 0) {
                    // one-sided index (round 895, above)
                    const long double target =
                        b(i, i) != 0 ? std::abs(b(i, i))
                        : diagMax > 0 ? diagMax : 1.0L;
                    if (r == 0) {
                        if (c <= 16.0L * target) continue;
                        f0 = c / target;
                    } else {
                        if (r <= 16.0L * target) continue;
                        f0 = target / r;
                    }
                } else {
                    f0 = std::sqrt(c / r);
                }
                int e = 0;
                std::frexp(f0, &e);  // f0 = m * 2^e, m in [0.5, 1)
                const long double f1 = std::ldexp(1.0L, e - 1);
                const long double f2 = std::ldexp(1.0L, e);
                const long double f = (f0 / f1 < f2 / f0) ? f1 : f2;
                if (f == 1.0L) continue;
                if (r > 0 && c > 0 && f * r + c / f >= 0.95L * (r + c)) continue;
                for (int j = 0; j < N; ++j) if (j != i) b(i, j) *= f;
                for (int j = 0; j < N; ++j) if (j != i) b(j, i) /= f;
                s[static_cast<std::size_t>(i)] *= f;
                changed = true;
            }
            if (!changed) break;
        }
    }

    // eigQR(Ain, n, valsC): complex eigenvalues of a square
    // n>=3 NON-symmetric matrix (eigenvalue front, part 4). Reduction to
    // Hessenberg by Householder (real) + explicit QR iteration with a
    // simple complex shift (Wilkinson of the final 2x2 block; exceptional
    // shift every 10 iterations without deflation), all in
    // complex<long double>. Deflation: a subdiagonal <= 1e-18*scale
    // relative to the neighbouring diagonals zeroes; an isolated 2x2 block comes out
    // by the quadratic formula. Output SORTED: real part
    // descending, imaginary tie-break descending (same order as
    // eigMatC in parts 1-3). Return 0 ok | -1 did not converge.
    int eigQRexplicit(const std::vector<double>& Ain, int n,
              std::vector<std::complex<long double>>& valsC) {
        if (n < 3 || n > 64) return -1;
        const int N = n;
        using CL = std::complex<long double>;
        long double scale = 0;
        for (double v : Ain) scale = std::max(scale, std::abs(static_cast<long double>(v)));
        valsC.clear();
        if (scale == 0) { valsC.assign(static_cast<std::size_t>(N), CL(0, 0)); return 0; }
        // item 6, part 1: balance first (exact power-of-two
        // similarity; eigenvalues unchanged, badly scaled input
        // becomes moderate before Hessenberg/QR)
        std::vector<long double> Bal, bscale;
        balanceMat(Ain, N, Bal, bscale);
        std::vector<CL> H(static_cast<std::size_t>(N) * N);
        auto hh = [&](int i, int j) -> CL& { return H[static_cast<std::size_t>(i) * N + j]; };
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j)
                hh(i, j) = CL(Bal[static_cast<std::size_t>(i) * N + j], 0.0L);
        // Hessenberg (real Householder; the imaginary part stays 0)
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
                // exceptional shift (deterministic): breaks symmetry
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
            // Hnew = R * Q + shift*I, Q = G0^H G1^H ... (applied on the right)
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
        // tie-break by the imaginary part within groups of tied real
        // part (tol 1e-12*scale): without the grouping, the 1e-17 noise
        // between conjugates would invert the pair's order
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


    // eigQRfrancis(Ain, n, valsC): same contract as eigQRexplicit,
    // but the iteration is the implicit double-shift Francis QR in
    // REAL long double (item 6, central refinement (b), round 871):
    // balance, real Hessenberg by Householder, then bulge-chasing
    // sweeps with the trailing 2x2 block's eigenvalues as the shift
    // pair (exceptional shift pair every 10 sweeps without
    // deflation). The explicit complex single-shift version formed
    // the full shifted block and multiplied it out in
    // complex<long double> every sweep (~47 ms at n=64 measured
    // 23/12/2026, vs 1.27 ms for NumPy/LAPACK on the same matrix);
    // a Francis sweep is O(sz^2) real operations with a small
    // constant and needs no complex arithmetic until a 2x2 block
    // deflates. Only the active diagonal block is transformed:
    // off-block coupling cannot change the block eigenvalues.
    // Return 0 ok | -1 did not converge (caller falls back).
    int eigQRfrancis(const std::vector<double>& Ain, int n,
                     std::vector<std::complex<long double>>& valsC) {
        if (n < 3 || n > 64) return -1;
        const int N = n;
        using CL = std::complex<long double>;
        long double scale = 0;
        for (double v : Ain) scale = std::max(scale, std::abs(static_cast<long double>(v)));
        valsC.clear();
        if (scale == 0) { valsC.assign(static_cast<std::size_t>(N), CL(0, 0)); return 0; }
        std::vector<long double> Bal, bscale;
        balanceMat(Ain, N, Bal, bscale);
        std::vector<long double> H = Bal;
        auto hh = [&](int i, int j) -> long double& { return H[static_cast<std::size_t>(i) * N + j]; };
        // Hessenberg (real Householder)
        for (int k = 0; k < N - 2; ++k) {
            const int m = N - k - 1;
            long double normx = 0;
            for (int i = 0; i < m; ++i) { const long double t = hh(k + 1 + i, k); normx += t * t; }
            normx = std::sqrt(normx);
            if (normx == 0) continue;
            const long double x0 = hh(k + 1, k);
            const long double alpha = x0 >= 0 ? -normx : normx;
            std::vector<long double> v(static_cast<std::size_t>(m));
            for (int i = 0; i < m; ++i) v[static_cast<std::size_t>(i)] = hh(k + 1 + i, k);
            v[0] -= alpha;
            long double nv = 0;
            for (long double t : v) nv += t * t;
            if (nv == 0) continue;
            const long double beta = 2.0L / nv;
            for (int j = k; j < N; ++j) {
                long double sum = 0;
                for (int i = 0; i < m; ++i) sum += v[static_cast<std::size_t>(i)] * hh(k + 1 + i, j);
                sum *= beta;
                for (int i = 0; i < m; ++i) hh(k + 1 + i, j) -= v[static_cast<std::size_t>(i)] * sum;
            }
            for (int i = 0; i < N; ++i) {
                long double sum = 0;
                for (int j = 0; j < m; ++j) sum += hh(i, k + 1 + j) * v[static_cast<std::size_t>(j)];
                sum *= beta;
                for (int j = 0; j < m; ++j) hh(i, k + 1 + j) -= sum * v[static_cast<std::size_t>(j)];
            }
            hh(k + 1, k) = alpha;
            for (int i = k + 2; i < N; ++i) hh(i, k) = 0.0L;
        }
        std::vector<CL> eigs;
        int m = N;
        int since = 0;
        long long total = 0;
        while (m > 0) {
            for (int i = 1; i < m; ++i) {
                const long double tol = 1e-18L * (std::abs(hh(i - 1, i - 1)) + std::abs(hh(i, i))) + 1e-30L;
                if (std::abs(hh(i, i - 1)) <= tol) hh(i, i - 1) = 0.0L;
            }
            int l = m - 1;
            while (l > 0 && hh(l, l - 1) != 0.0L) --l;
            if (l == m - 1) {
                eigs.push_back(CL(hh(m - 1, m - 1), 0.0L));
                --m; since = 0; continue;
            }
            if (l == m - 2) {
                const long double a = hh(l, l), b = hh(l, l + 1);
                const long double c = hh(l + 1, l), d = hh(l + 1, l + 1);
                const long double mid = (a + d) * 0.5L;
                const long double disc = ((a - d) * 0.5L) * ((a - d) * 0.5L) + b * c;
                if (disc >= 0) {
                    const long double sq = std::sqrt(disc);
                    eigs.push_back(CL(mid + sq, 0.0L));
                    eigs.push_back(CL(mid - sq, 0.0L));
                } else {
                    const long double sq = std::sqrt(-disc);
                    eigs.push_back(CL(mid, sq));
                    eigs.push_back(CL(mid, -sq));
                }
                m -= 2; since = 0; continue;
            }
            if (++total > 60LL * N) return -1;
            ++since;
            // shift pair as (s = sum, t = product) of the two shifts
            long double s, t;
            if (since % 10 == 0) {
                // exceptional shift pair a +/- d (deterministic)
                const long double a = hh(m - 1, m - 1);
                const long double d = std::abs(hh(m - 1, m - 2)) + std::abs(hh(m - 2, m - 3));
                s = 2.0L * a;
                t = a * a - d * d;
            } else {
                s = hh(m - 2, m - 2) + hh(m - 1, m - 1);
                t = hh(m - 2, m - 2) * hh(m - 1, m - 1) - hh(m - 2, m - 1) * hh(m - 1, m - 2);
            }
            // first column of (H^2 - s H + t I) on the block
            long double p = hh(l, l) * hh(l, l) + hh(l, l + 1) * hh(l + 1, l)
                          - s * hh(l, l) + t;
            long double q = hh(l + 1, l) * (hh(l, l) + hh(l + 1, l + 1) - s);
            long double r = hh(l + 1, l) * hh(l + 2, l + 1);
            // bulge chase: reflector on rows k..k+sz-1, sz = 3
            // (sz = 2 for the last step k = m-2)
            for (int k = l; k <= m - 2; ++k) {
                const int sz = (k <= m - 3) ? 3 : 2;
                long double x[3];
                if (k == l) { x[0] = p; x[1] = q; x[2] = r; }
                else {
                    x[0] = hh(k, k - 1);
                    x[1] = hh(k + 1, k - 1);
                    x[2] = (sz == 3) ? hh(k + 2, k - 1) : 0.0L;
                }
                long double normx = 0;
                for (int i = 0; i < sz; ++i) normx += x[i] * x[i];
                normx = std::sqrt(normx);
                if (normx == 0) continue;
                const long double alpha = x[0] >= 0 ? -normx : normx;
                long double v[3] = {x[0] - alpha, x[1], x[2]};
                long double nv = 0;
                for (int i = 0; i < sz; ++i) nv += v[i] * v[i];
                if (nv == 0) continue;
                const long double beta = 2.0L / nv;
                const int j0 = (k == l) ? l : k - 1;
                for (int j = j0; j < m; ++j) {
                    long double sum = 0;
                    for (int i = 0; i < sz; ++i) sum += v[i] * hh(k + i, j);
                    sum *= beta;
                    for (int i = 0; i < sz; ++i) hh(k + i, j) -= v[i] * sum;
                }
                const int i1 = std::min(k + sz, m - 1);
                for (int i = l; i <= i1; ++i) {
                    long double sum = 0;
                    for (int j = 0; j < sz; ++j) sum += hh(i, k + j) * v[j];
                    sum *= beta;
                    for (int j = 0; j < sz; ++j) hh(i, k + j) -= sum * v[j];
                }
                if (k > l) {
                    hh(k, k - 1) = alpha;
                    hh(k + 1, k - 1) = 0.0L;
                    if (sz == 3) hh(k + 2, k - 1) = 0.0L;
                }
            }
        }
        valsC = eigs;
        std::stable_sort(valsC.begin(), valsC.end(), [](const CL& x, const CL& y) {
            return x.real() > y.real();
        });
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

    // eigQR: Francis double-shift first; the explicit complex
    // iteration stays as the convergence fallback (its cap is far
    // higher), so a pathological block degrades to the old speed,
    // never to a wrong or missing answer.
    int eigQR(const std::vector<double>& Ain, int n,
              std::vector<std::complex<long double>>& valsC) {
        if (eigQRfrancis(Ain, n, valsC) == 0) return 0;
        return eigQRexplicit(Ain, n, valsC);
    }

    // hessMatRaw(Ain, n, H, Q): upper Hessenberg reduction
    // H = Q^T A Q with Q orthogonal (item 6, central
    // refinement (c), round 872), by Householder reflectors
    // in long double, accumulating Q. No balancing: a
    // diagonal similarity is not orthogonal and could not be
    // absorbed into Q, so the named decomposition must
    // reproduce A itself, A = Q H Q^T. Subdiagonal sign
    // convention alpha = -sign(x0)*||x|| (the eigQR mould).
    // Return 0 ok | -1 n outside 1..64.
    int hessMatRaw(const std::vector<long double>& Ain, int n,
                   std::vector<long double>& H,
                   std::vector<long double>& Q) {
        if (n < 1 || n > 64) return -1;
        const int N = n;
        H.assign(Ain.begin(), Ain.end());
        Q.assign(static_cast<std::size_t>(N) * N, 0.0L);
        for (int i = 0; i < N; ++i) Q[static_cast<std::size_t>(i) * N + i] = 1.0L;
        auto hh = [&](int i, int j) -> long double& { return H[static_cast<std::size_t>(i) * N + j]; };
        for (int k = 0; k < N - 2; ++k) {
            const int m = N - k - 1;
            long double normx = 0;
            for (int i = 0; i < m; ++i) { const long double t = hh(k + 1 + i, k); normx += t * t; }
            normx = std::sqrt(normx);
            if (normx == 0) continue;
            const long double x0 = hh(k + 1, k);
            const long double alpha = x0 >= 0 ? -normx : normx;
            std::vector<long double> v(static_cast<std::size_t>(m));
            for (int i = 0; i < m; ++i) v[static_cast<std::size_t>(i)] = hh(k + 1 + i, k);
            v[0] -= alpha;
            long double nv = 0;
            for (long double t : v) nv += t * t;
            if (nv == 0) continue;
            const long double beta = 2.0L / nv;
            for (int j = k; j < N; ++j) {
                long double sum = 0;
                for (int i = 0; i < m; ++i) sum += v[static_cast<std::size_t>(i)] * hh(k + 1 + i, j);
                sum *= beta;
                for (int i = 0; i < m; ++i) hh(k + 1 + i, j) -= v[static_cast<std::size_t>(i)] * sum;
            }
            for (int i = 0; i < N; ++i) {
                long double sum = 0;
                for (int j = 0; j < m; ++j) sum += hh(i, k + 1 + j) * v[static_cast<std::size_t>(j)];
                sum *= beta;
                for (int j = 0; j < m; ++j) hh(i, k + 1 + j) -= sum * v[static_cast<std::size_t>(j)];
            }
            // Q := Q * P (P the embedded reflector)
            for (int i = 0; i < N; ++i) {
                long double sum = 0;
                for (int j = 0; j < m; ++j)
                    sum += Q[static_cast<std::size_t>(i) * N + k + 1 + j] * v[static_cast<std::size_t>(j)];
                sum *= beta;
                for (int j = 0; j < m; ++j)
                    Q[static_cast<std::size_t>(i) * N + k + 1 + j] -= sum * v[static_cast<std::size_t>(j)];
            }
            hh(k + 1, k) = alpha;
            for (int i = k + 2; i < N; ++i) hh(i, k) = 0.0L;
        }
        return 0;
    }

    // schurMatRaw(Ain, n, T, Z): real Schur decomposition
    // A = Z T Z^T with Z orthogonal and T quasi-upper-
    // triangular (item 6, central refinement (c), round
    // 872): hessMat, then the implicit double-shift Francis
    // iteration of eigQRfrancis accumulating every reflector
    // into Z and applying it to the full coupling blocks (left
    // over columns k-1..N-1, right over rows 0..k+sz-1, so
    // already-deflated blocks stay exact). A deflated 2x2
    // block with real eigenvalues is split by the rotation
    // whose first column is an eigenvector, so a nonzero
    // subdiagonal entry survives only inside a 2x2 block
    // carrying a complex conjugate pair (the LAPACK dgees /
    // SciPy real-Schur convention); eigenvalues read off the
    // diagonal blocks. No balancing, as in hessMat.
    // Deflation and exceptional shifts as in eigQRfrancis.
    // Return 0 ok | -1 n outside 1..64 or no convergence.
    int schurMatRaw(const std::vector<long double>& Ain, int n,
                    std::vector<long double>& T,
                    std::vector<long double>& Z) {
        if (n < 1 || n > 64) return -1;
        const int N = n;
        if (hessMatRaw(Ain, N, T, Z) != 0) return -1;
        auto tt = [&](int i, int j) -> long double& { return T[static_cast<std::size_t>(i) * N + j]; };
        int m = N;
        int since = 0;
        long long total = 0;
        while (m > 0) {
            for (int i = 1; i < m; ++i) {
                const long double tol = 1e-18L * (std::abs(tt(i - 1, i - 1)) + std::abs(tt(i, i))) + 1e-30L;
                if (std::abs(tt(i, i - 1)) <= tol) tt(i, i - 1) = 0.0L;
            }
            int l = m - 1;
            while (l > 0 && tt(l, l - 1) != 0.0L) --l;
            if (l == m - 1) { --m; since = 0; continue; }
            if (l == m - 2) {
                // 2x2 block: split it when its eigenvalues are
                // real, leave it when they are a complex pair
                const long double a = tt(l, l), b = tt(l, l + 1);
                const long double c = tt(l + 1, l), d = tt(l + 1, l + 1);
                const long double mid = (a + d) * 0.5L;
                const long double disc = ((a - d) * 0.5L) * ((a - d) * 0.5L) + b * c;
                if (disc >= 0) {
                    const long double sq = std::sqrt(disc);
                    const long double lam = mid + (mid >= 0 ? sq : -sq);
                    // eigenvector candidates (b, lam-a) and
                    // (lam-d, c); c != 0 here, so one is nonzero
                    long double vx = b, vy = lam - a;
                    const long double n1 = vx * vx + vy * vy;
                    const long double n2 = (lam - d) * (lam - d) + c * c;
                    if (n2 > n1) { vx = lam - d; vy = c; }
                    const long double nn = std::sqrt(vx * vx + vy * vy);
                    if (nn == 0) return -1;
                    vx /= nn; vy /= nn;
                    // T := Q2^T T Q2, Q2 = [[vx,-vy],[vy,vx]],
                    // Z := Z Q2 (restricted ranges as above)
                    for (int j = l; j < N; ++j) {
                        const long double t0 = tt(l, j), t1 = tt(l + 1, j);
                        tt(l, j) = vx * t0 + vy * t1;
                        tt(l + 1, j) = -vy * t0 + vx * t1;
                    }
                    for (int i = 0; i <= l + 1; ++i) {
                        const long double t0 = tt(i, l), t1 = tt(i, l + 1);
                        tt(i, l) = vx * t0 + vy * t1;
                        tt(i, l + 1) = -vy * t0 + vx * t1;
                    }
                    for (int i = 0; i < N; ++i) {
                        long double& z0 = Z[static_cast<std::size_t>(i) * N + l];
                        long double& z1 = Z[static_cast<std::size_t>(i) * N + l + 1];
                        const long double w0 = z0, w1 = z1;
                        z0 = vx * w0 + vy * w1;
                        z1 = -vy * w0 + vx * w1;
                    }
                    tt(l + 1, l) = 0.0L;
                }
                m -= 2; since = 0; continue;
            }
            if (++total > 100LL * N) return -1;
            ++since;
            long double s, t;
            if (since % 10 == 0) {
                // Exceptional shift pair a + 0.75 d +/-
                // i*sqrt(0.4375) d, d = sum of the last two
                // subdiagonals (the EISPACK/LAPACK form). The
                // symmetric real pair a +/- d used in
                // eigQRfrancis preserves the zero-diagonal
                // symmetry of e.g. a cyclic permutation and
                // cycles forever there (measured round 872:
                // even-order permutations never deflated);
                // eig survives via its explicit fallback, the
                // Schur form has none, so the shift itself
                // must break the symmetry.
                const long double a = tt(m - 1, m - 1);
                const long double dd = std::abs(tt(m - 1, m - 2)) + std::abs(tt(m - 2, m - 3));
                s = 2.0L * a + 1.5L * dd;
                t = a * a + 1.5L * a * dd + dd * dd;
            } else {
                s = tt(m - 2, m - 2) + tt(m - 1, m - 1);
                t = tt(m - 2, m - 2) * tt(m - 1, m - 1) - tt(m - 2, m - 1) * tt(m - 1, m - 2);
            }
            long double p = tt(l, l) * tt(l, l) + tt(l, l + 1) * tt(l + 1, l)
                          - s * tt(l, l) + t;
            long double q = tt(l + 1, l) * (tt(l, l) + tt(l + 1, l + 1) - s);
            long double r = tt(l + 1, l) * tt(l + 2, l + 1);
            for (int k = l; k <= m - 2; ++k) {
                const int sz = (k <= m - 3) ? 3 : 2;
                long double x[3];
                if (k == l) { x[0] = p; x[1] = q; x[2] = r; }
                else {
                    x[0] = tt(k, k - 1);
                    x[1] = tt(k + 1, k - 1);
                    x[2] = (sz == 3) ? tt(k + 2, k - 1) : 0.0L;
                }
                long double normx = 0;
                for (int i = 0; i < sz; ++i) normx += x[i] * x[i];
                normx = std::sqrt(normx);
                if (normx == 0) continue;
                const long double alpha = x[0] >= 0 ? -normx : normx;
                long double v[3] = {x[0] - alpha, x[1], x[2]};
                long double nv = 0;
                for (int i = 0; i < sz; ++i) nv += v[i] * v[i];
                if (nv == 0) continue;
                const long double beta = 2.0L / nv;
                const int j0 = (k == l) ? l : k - 1;
                for (int j = j0; j < N; ++j) {
                    long double sum = 0;
                    for (int i = 0; i < sz; ++i) sum += v[i] * tt(k + i, j);
                    sum *= beta;
                    for (int i = 0; i < sz; ++i) tt(k + i, j) -= v[i] * sum;
                }
                const int i1 = std::min(k + sz, m - 1);
                for (int i = 0; i <= i1; ++i) {
                    long double sum = 0;
                    for (int j = 0; j < sz; ++j) sum += tt(i, k + j) * v[j];
                    sum *= beta;
                    for (int j = 0; j < sz; ++j) tt(i, k + j) -= sum * v[j];
                }
                // Z := Z * P (P the embedded reflector)
                for (int i = 0; i < N; ++i) {
                    long double sum = 0;
                    for (int j = 0; j < sz; ++j)
                        sum += Z[static_cast<std::size_t>(i) * N + k + j] * v[j];
                    sum *= beta;
                    for (int j = 0; j < sz; ++j)
                        Z[static_cast<std::size_t>(i) * N + k + j] -= sum * v[j];
                }
                if (k > l) {
                    tt(k, k - 1) = alpha;
                    tt(k + 1, k - 1) = 0.0L;
                    if (sz == 3) tt(k + 2, k - 1) = 0.0L;
                }
            }
        }
        for (int i = 0; i < N; ++i)
            for (int j = 0; j + 1 < i; ++j) tt(i, j) = 0.0L;
        return 0;
    }


    // hessMat / schurMat (round 894): graded-similarity
    // guard around the raw orthogonal reductions above.
    // Orthogonal reduction is normwise backward stable but
    // componentwise blind: on A = D A0 D^-1 with D spanning
    // 1e+-6 the Schur block trace was already wrong by
    // ~4e-3, and at 1e+-8 the block structure itself was
    // garbage, silently (probe r894; eig, which balances,
    // stayed exact). When the Osborne balancing scales
    // span more than 2^20, reduce the balanced
    // B = diag(s) A diag(s)^-1 instead (exact powers of
    // two, the eig route) and return H/T at balanced scale
    // with the rows of Q/Z unscaled by 1/s_i, so
    // A = Q H Q^-1 / A = Z T Z^-1 holds exactly and the
    // diagonal blocks carry the true eigenvalues. Declared
    // semantics change under extreme grading only: Q/Z is
    // then the balanced-similarity factor, NOT orthogonal.
    // Below the trigger the raw path runs byte-identically.
    bool gradedBalance(const std::vector<double>& Ain, int n,
                       std::vector<long double>& B,
                       std::vector<long double>& s) {
        balanceMat(Ain, n, B, s);
        long double smax = 0, smin = 0;
        for (long double v : s) {
            smax = std::max(smax, v);
            smin = smin == 0 ? v : std::min(smin, v);
        }
        return smin > 0 && smax / smin > 1048576.0L;
    }
    int hessMat(const std::vector<double>& Ain, int n,
                std::vector<long double>& H,
                std::vector<long double>& Q) {
        if (n < 1 || n > 64) return -1;
        std::vector<long double> B, s;
        if (!gradedBalance(Ain, n, B, s)) {
            const std::vector<long double> Ald(Ain.begin(), Ain.end());
            return hessMatRaw(Ald, n, H, Q);
        }
        const int rc = hessMatRaw(B, n, H, Q);
        if (rc != 0) return rc;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                Q[static_cast<std::size_t>(i) * n + j] /=
                    s[static_cast<std::size_t>(i)];
        return 0;
    }
    int schurMat(const std::vector<double>& Ain, int n,
                 std::vector<long double>& T,
                 std::vector<long double>& Z) {
        if (n < 1 || n > 64) return -1;
        std::vector<long double> B, s;
        if (!gradedBalance(Ain, n, B, s)) {
            const std::vector<long double> Ald(Ain.begin(), Ain.end());
            return schurMatRaw(Ald, n, T, Z);
        }
        const int rc = schurMatRaw(B, n, T, Z);
        if (rc != 0) return rc;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                Z[static_cast<std::size_t>(i) * n + j] /=
                    s[static_cast<std::size_t>(i)];
        return 0;
    }

    // lyapMat(Ain, Qin, n, X): continuous Lyapunov equation
    // A X + X A^T = -Q (the MATLAB lyap sign convention;
    // SciPy solve_continuous_lyapunov(a, q) solves
    // A X + X A^H = q, i.e. q = -Q here), round 897.
    // Bartels-Stewart on the real Schur form (round 872):
    // A is balanced first by exact powers of two,
    // B = diag(s) A diag(s)^-1, which maps the equation to
    // B Y + Y B^T = -diag(s) Q diag(s) with
    // X_ij = Y_ij / (s_i s_j), so a graded similarity in A
    // (with Q graded by the matching congruence) stays
    // componentwise accurate instead of drowning the small
    // entries. With B = Z T Z^T, T quasi-upper-triangular,
    // the transformed equation T W + W T^T = -Z^T Qb Z is
    // solved block column by block column from the last:
    // each diagonal-block pair gives a Sylvester system of
    // size at most 2x2 (4 unknowns), solved by Gaussian
    // elimination with partial pivoting in long double.
    // The operator is singular iff lambda_i + lambda_j = 0
    // for some eigenvalue pair (then there is no solution
    // or no unique one): a clean error, never a plausible
    // wrong X. A symmetric Q gives a symmetric X, enforced
    // by averaging. The residual is checked in the
    // balanced variables before returning.
    // Return 0 ok | 1 singular operator | -1 other error.
    int lyapMat(const std::vector<double>& Ain,
                const std::vector<double>& Qin, int n,
                std::vector<long double>& X) {
        if (n < 1 || n > 64) return -1;
        const int N = n;
        std::vector<long double> B, s;
        balanceMat(Ain, N, B, s);
        auto at = [&](const std::vector<long double>& M, int i, int j) -> long double {
            return M[static_cast<std::size_t>(i) * N + j];
        };
        std::vector<long double> Qb(static_cast<std::size_t>(N) * N);
        bool qSym = true;
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j) {
                Qb[static_cast<std::size_t>(i) * N + j] =
                    s[static_cast<std::size_t>(i)] *
                    static_cast<long double>(Qin[static_cast<std::size_t>(i) * N + j]) *
                    s[static_cast<std::size_t>(j)];
                if (Qin[static_cast<std::size_t>(i) * N + j] !=
                    Qin[static_cast<std::size_t>(j) * N + i])
                    qSym = false;
            }
        std::vector<long double> T, Z;
        if (schurMatRaw(B, N, T, Z) != 0) return -1;
        // C = Z^T Qb Z
        std::vector<long double> C(static_cast<std::size_t>(N) * N, 0.0L);
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j) {
                long double sum = 0;
                for (int a = 0; a < N; ++a) {
                    long double inner = 0;
                    for (int b = 0; b < N; ++b)
                        inner += at(Qb, a, b) * at(Z, b, j);
                    sum += at(Z, a, i) * inner;
                }
                C[static_cast<std::size_t>(i) * N + j] = sum;
            }
        // diagonal blocks of T (size 2 iff a subdiagonal
        // entry survives, i.e. a complex conjugate pair)
        std::vector<int> blkStart, blkSize;
        for (int i = 0; i < N;) {
            const int sz = (i + 1 < N && at(T, i + 1, i) != 0.0L) ? 2 : 1;
            blkStart.push_back(i);
            blkSize.push_back(sz);
            i += sz;
        }
        const int nb = static_cast<int>(blkStart.size());
        std::vector<long double> W(static_cast<std::size_t>(N) * N, 0.0L);
        auto w = [&](int i, int j) -> long double& {
            return W[static_cast<std::size_t>(i) * N + j];
        };
        for (int bj = nb - 1; bj >= 0; --bj) {
            const int js = blkStart[static_cast<std::size_t>(bj)];
            const int mj = blkSize[static_cast<std::size_t>(bj)];
            for (int bi = nb - 1; bi >= 0; --bi) {
                const int is = blkStart[static_cast<std::size_t>(bi)];
                const int mi = blkSize[static_cast<std::size_t>(bi)];
                // RHS = -C_IJ - sum_{K>J} W_IK T_JK^T
                //             - sum_{K>I} T_IK W_KJ
                long double rhs[2][2] = {};
                for (int p = 0; p < mi; ++p)
                    for (int q = 0; q < mj; ++q) {
                        long double v = -at(C, is + p, js + q);
                        for (int bk = bj + 1; bk < nb; ++bk) {
                            const int ks = blkStart[static_cast<std::size_t>(bk)];
                            const int mk = blkSize[static_cast<std::size_t>(bk)];
                            for (int a = 0; a < mk; ++a)
                                v -= w(is + p, ks + a) * at(T, js + q, ks + a);
                        }
                        for (int bk = bi + 1; bk < nb; ++bk) {
                            const int ks = blkStart[static_cast<std::size_t>(bk)];
                            const int mk = blkSize[static_cast<std::size_t>(bk)];
                            for (int a = 0; a < mk; ++a)
                                v -= at(T, is + p, ks + a) * w(ks + a, js + q);
                        }
                        rhs[p][q] = v;
                    }
                // T_II Y + Y T_JJ^T = RHS, at most 4 unknowns
                const int m = mi * mj;
                long double M[4][5] = {};
                long double mscale = 0;
                for (int p = 0; p < mi; ++p)
                    for (int q = 0; q < mj; ++q) {
                        const int row = p * mj + q;
                        for (int a = 0; a < mi; ++a)
                            M[row][a * mj + q] += at(T, is + p, is + a);
                        for (int b = 0; b < mj; ++b)
                            M[row][p * mj + b] += at(T, js + q, js + b);
                        M[row][m] = rhs[p][q];
                        for (int k = 0; k < m; ++k)
                            mscale = std::max(mscale, std::abs(M[row][k]));
                    }
                for (int col = 0, row = 0; col < m; ++col, ++row) {
                    int piv = row;
                    for (int i = row + 1; i < m; ++i)
                        if (std::abs(M[i][col]) > std::abs(M[piv][col])) piv = i;
                    if (std::abs(M[piv][col]) <= 1e-17L * mscale)
                        return 1;  // lambda_i + lambda_j = 0
                    if (piv != row)
                        for (int k = col; k <= m; ++k) std::swap(M[row][k], M[piv][k]);
                    for (int i = row + 1; i < m; ++i) {
                        const long double f = M[i][col] / M[row][col];
                        if (f == 0.0L) continue;
                        for (int k = col; k <= m; ++k) M[i][k] -= f * M[row][k];
                    }
                }
                long double sol[4] = {};
                for (int i = m - 1; i >= 0; --i) {
                    long double v = M[i][m];
                    for (int k = i + 1; k < m; ++k) v -= M[i][k] * sol[k];
                    sol[i] = v / M[i][i];
                }
                for (int p = 0; p < mi; ++p)
                    for (int q = 0; q < mj; ++q)
                        w(is + p, js + q) = sol[p * mj + q];
            }
        }
        if (qSym)
            for (int i = 0; i < N; ++i)
                for (int j = i + 1; j < N; ++j) {
                    const long double avg = 0.5L * (w(i, j) + w(j, i));
                    w(i, j) = w(j, i) = avg;
                }
        // residual in the Schur variables:
        // ||T W + W T^T + C|| against its natural scale
        long double resMax = 0, tMax = 0, wMax = 0, cMax = 0;
        for (long double v : T) tMax = std::max(tMax, std::abs(v));
        for (long double v : W) wMax = std::max(wMax, std::abs(v));
        for (long double v : C) cMax = std::max(cMax, std::abs(v));
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j) {
                long double v = at(C, i, j);
                for (int k = 0; k < N; ++k)
                    v += at(T, i, k) * w(k, j) + w(i, k) * at(T, j, k);
                resMax = std::max(resMax, std::abs(v));
            }
        if (!(resMax <= 1e-12L * (tMax * wMax + cMax) + 1e-290L))
            return -1;
        // Y = Z W Z^T, X_ij = Y_ij / (s_i s_j)
        X.assign(static_cast<std::size_t>(N) * N, 0.0L);
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j) {
                long double sum = 0;
                for (int a = 0; a < N; ++a) {
                    long double inner = 0;
                    for (int b = 0; b < N; ++b)
                        inner += w(a, b) * at(Z, j, b);
                    sum += at(Z, i, a) * inner;
                }
                X[static_cast<std::size_t>(i) * N + j] =
                    sum / (s[static_cast<std::size_t>(i)] *
                           s[static_cast<std::size_t>(j)]);
            }
        return 0;
    }

    // dlyapMat(Ain, Qin, n, X): discrete Lyapunov equation
    // A X A^T - X = -Q (the MATLAB dlyap / SciPy
    // solve_discrete_lyapunov convention), round 899,
    // completing the lyap (897) / sylvester (898) family.
    // Bartels-Stewart on the real Schur form, exactly as
    // lyapMat: A is balanced first by exact powers of two,
    // B = diag(s) A diag(s)^-1, which maps the equation to
    // B Y B^T - Y = -diag(s) Q diag(s) with
    // X_ij = Y_ij / (s_i s_j), so a graded similarity in A
    // (with Q graded by the matching congruence) stays
    // componentwise accurate. With B = Z T Z^T, T
    // quasi-upper-triangular, the transformed equation
    // T W T^T - W = -Z^T Qb Z is solved block by block from
    // the last block row and column: (T W T^T)_IJ couples
    // block (I,J) only to blocks (K,L) with K >= I, L >= J,
    // so descending both indices leaves every coupling term
    // already known, and each diagonal-block pair gives a
    // system T_II Y T_JJ^T - Y = RHS of at most 4 unknowns,
    // solved by Gaussian elimination with partial pivoting
    // in long double. The operator is singular iff
    // lambda_i * lambda_j = 1 for some eigenvalue pair
    // (then there is no solution or no unique one): a clean
    // error, never a plausible wrong X. A symmetric Q gives
    // a symmetric X, enforced by averaging. The residual is
    // checked in the balanced variables before returning.
    // Return 0 ok | 1 singular operator | -1 other error.
    int dlyapMat(const std::vector<double>& Ain,
                 const std::vector<double>& Qin, int n,
                 std::vector<long double>& X) {
        if (n < 1 || n > 64) return -1;
        const int N = n;
        std::vector<long double> B, s;
        balanceMat(Ain, N, B, s);
        auto at = [&](const std::vector<long double>& M, int i, int j) -> long double {
            return M[static_cast<std::size_t>(i) * N + j];
        };
        std::vector<long double> Qb(static_cast<std::size_t>(N) * N);
        bool qSym = true;
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j) {
                Qb[static_cast<std::size_t>(i) * N + j] =
                    s[static_cast<std::size_t>(i)] *
                    static_cast<long double>(Qin[static_cast<std::size_t>(i) * N + j]) *
                    s[static_cast<std::size_t>(j)];
                if (Qin[static_cast<std::size_t>(i) * N + j] !=
                    Qin[static_cast<std::size_t>(j) * N + i])
                    qSym = false;
            }
        std::vector<long double> T, Z;
        if (schurMatRaw(B, N, T, Z) != 0) return -1;
        // C = Z^T Qb Z
        std::vector<long double> C(static_cast<std::size_t>(N) * N, 0.0L);
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j) {
                long double sum = 0;
                for (int a = 0; a < N; ++a) {
                    long double inner = 0;
                    for (int b = 0; b < N; ++b)
                        inner += at(Qb, a, b) * at(Z, b, j);
                    sum += at(Z, a, i) * inner;
                }
                C[static_cast<std::size_t>(i) * N + j] = sum;
            }
        std::vector<int> blkStart, blkSize;
        for (int i = 0; i < N;) {
            const int sz = (i + 1 < N && at(T, i + 1, i) != 0.0L) ? 2 : 1;
            blkStart.push_back(i);
            blkSize.push_back(sz);
            i += sz;
        }
        const int nb = static_cast<int>(blkStart.size());
        std::vector<long double> W(static_cast<std::size_t>(N) * N, 0.0L);
        auto w = [&](int i, int j) -> long double& {
            return W[static_cast<std::size_t>(i) * N + j];
        };
        for (int bj = nb - 1; bj >= 0; --bj) {
            const int js = blkStart[static_cast<std::size_t>(bj)];
            const int mj = blkSize[static_cast<std::size_t>(bj)];
            for (int bi = nb - 1; bi >= 0; --bi) {
                const int is = blkStart[static_cast<std::size_t>(bi)];
                const int mi = blkSize[static_cast<std::size_t>(bi)];
                // RHS = -C_IJ - sum over known couplings
                // T_IK W_KL T_JL^T, (K,L) != (I,J), K>=I, L>=J
                long double rhs[2][2] = {};
                for (int p = 0; p < mi; ++p)
                    for (int q = 0; q < mj; ++q) {
                        long double v = -at(C, is + p, js + q);
                        for (int bk = bi; bk < nb; ++bk) {
                            const int ks = blkStart[static_cast<std::size_t>(bk)];
                            const int mk = blkSize[static_cast<std::size_t>(bk)];
                            for (int bl = bj; bl < nb; ++bl) {
                                if (bk == bi && bl == bj) continue;
                                const int ls = blkStart[static_cast<std::size_t>(bl)];
                                const int ml = blkSize[static_cast<std::size_t>(bl)];
                                for (int a = 0; a < mk; ++a)
                                    for (int b = 0; b < ml; ++b)
                                        v -= at(T, is + p, ks + a) *
                                             w(ks + a, ls + b) *
                                             at(T, js + q, ls + b);
                            }
                        }
                        rhs[p][q] = v;
                    }
                // T_II Y T_JJ^T - Y = RHS, at most 4 unknowns
                const int m = mi * mj;
                long double M[4][5] = {};
                long double mscale = 0;
                for (int p = 0; p < mi; ++p)
                    for (int q = 0; q < mj; ++q) {
                        const int row = p * mj + q;
                        for (int a = 0; a < mi; ++a)
                            for (int b = 0; b < mj; ++b)
                                M[row][a * mj + b] +=
                                    at(T, is + p, is + a) *
                                    at(T, js + q, js + b);
                        M[row][row] -= 1.0L;
                        M[row][m] = rhs[p][q];
                        for (int k = 0; k < m; ++k)
                            mscale = std::max(mscale, std::abs(M[row][k]));
                    }
                for (int col = 0, row = 0; col < m; ++col, ++row) {
                    int piv = row;
                    for (int i = row + 1; i < m; ++i)
                        if (std::abs(M[i][col]) > std::abs(M[piv][col])) piv = i;
                    if (std::abs(M[piv][col]) <= 1e-17L * mscale)
                        return 1;  // lambda_i * lambda_j = 1
                    if (piv != row)
                        for (int k = col; k <= m; ++k) std::swap(M[row][k], M[piv][k]);
                    for (int i = row + 1; i < m; ++i) {
                        const long double f = M[i][col] / M[row][col];
                        if (f == 0.0L) continue;
                        for (int k = col; k <= m; ++k) M[i][k] -= f * M[row][k];
                    }
                }
                long double sol[4] = {};
                for (int i = m - 1; i >= 0; --i) {
                    long double v = M[i][m];
                    for (int k = i + 1; k < m; ++k) v -= M[i][k] * sol[k];
                    sol[i] = v / M[i][i];
                }
                for (int p = 0; p < mi; ++p)
                    for (int q = 0; q < mj; ++q)
                        w(is + p, js + q) = sol[p * mj + q];
            }
        }
        if (qSym)
            for (int i = 0; i < N; ++i)
                for (int j = i + 1; j < N; ++j) {
                    const long double avg = 0.5L * (w(i, j) + w(j, i));
                    w(i, j) = w(j, i) = avg;
                }
        // residual in the Schur variables:
        // ||T W T^T - W + C|| against its natural scale
        long double resMax = 0, tMax = 0, wMax = 0, cMax = 0;
        for (long double v : T) tMax = std::max(tMax, std::abs(v));
        for (long double v : W) wMax = std::max(wMax, std::abs(v));
        for (long double v : C) cMax = std::max(cMax, std::abs(v));
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j) {
                long double v = at(C, i, j) - w(i, j);
                for (int a = 0; a < N; ++a)
                    for (int b = 0; b < N; ++b)
                        v += at(T, i, a) * w(a, b) * at(T, j, b);
                resMax = std::max(resMax, std::abs(v));
            }
        if (!(resMax <= 1e-12L * ((tMax * tMax + 1.0L) * wMax + cMax) + 1e-290L))
            return -1;
        // Y = Z W Z^T, X_ij = Y_ij / (s_i s_j)
        X.assign(static_cast<std::size_t>(N) * N, 0.0L);
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j) {
                long double sum = 0;
                for (int a = 0; a < N; ++a) {
                    long double inner = 0;
                    for (int b = 0; b < N; ++b)
                        inner += w(a, b) * at(Z, j, b);
                    sum += at(Z, i, a) * inner;
                }
                X[static_cast<std::size_t>(i) * N + j] =
                    sum / (s[static_cast<std::size_t>(i)] *
                           s[static_cast<std::size_t>(j)]);
            }
        return 0;
    }

    // sylvesterMat(Ain, m, Bin, n, Cin, X): Sylvester equation
    // A X + X B = C with A m x m, B n x n, C and X m x n (the
    // MATLAB sylvester / SciPy solve_sylvester convention),
    // round 898, generalising lyapMat (round 897, the B = A^T,
    // C = -Q square case). Bartels-Stewart on both real Schur
    // forms: A and B are balanced first by exact powers of
    // two, BA = diag(sA) A diag(sA)^-1 and likewise BB, which
    // maps the equation to BA Y + Y BB = diag(sA) C diag(sB)^-1
    // with Y = diag(sA) X diag(sB)^-1, i.e.
    // X_ij = Y_ij * sB_j / sA_i, so graded similarities in A
    // and B stay componentwise accurate. With BA = U R U^T and
    // BB = V S V^T (R, S quasi-upper-triangular), the
    // transformed equation R W + W S = U^T Cb V is solved
    // block by block: R W couples a block row to the rows
    // below it and W S couples a block column to the columns
    // before it, so block columns go first-to-last and block
    // rows last-to-first; each diagonal-block pair gives a
    // Sylvester system of at most 4 unknowns, solved by
    // Gaussian elimination with partial pivoting in long
    // double. The operator is singular iff
    // lambda_i(A) + mu_j(B) = 0 for some eigenvalue pair (then
    // there is no solution or no unique one): a clean error,
    // never a plausible wrong X. The residual is checked in
    // the Schur variables before returning.
    // Return 0 ok | 1 singular operator | -1 other error.
    int sylvesterMat(const std::vector<double>& Ain, int m,
                     const std::vector<double>& Bin, int n,
                     const std::vector<double>& Cin,
                     std::vector<long double>& X) {
        if (m < 1 || m > 64 || n < 1 || n > 64) return -1;
        std::vector<long double> BA, sA, BB, sB;
        balanceMat(Ain, m, BA, sA);
        balanceMat(Bin, n, BB, sB);
        auto at = [](const std::vector<long double>& M, int cols,
                     int i, int j) -> long double {
            return M[static_cast<std::size_t>(i) * cols + j];
        };
        std::vector<long double> Cb(static_cast<std::size_t>(m) * n);
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < n; ++j)
                Cb[static_cast<std::size_t>(i) * n + j] =
                    sA[static_cast<std::size_t>(i)] *
                    static_cast<long double>(
                        Cin[static_cast<std::size_t>(i) * n + j]) /
                    sB[static_cast<std::size_t>(j)];
        std::vector<long double> R, U, S, V;
        if (schurMatRaw(BA, m, R, U) != 0) return -1;
        if (schurMatRaw(BB, n, S, V) != 0) return -1;
        // D = U^T Cb V
        std::vector<long double> D(static_cast<std::size_t>(m) * n, 0.0L);
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < n; ++j) {
                long double sum = 0;
                for (int a = 0; a < m; ++a) {
                    long double inner = 0;
                    for (int b = 0; b < n; ++b)
                        inner += at(Cb, n, a, b) * at(V, n, b, j);
                    sum += at(U, m, a, i) * inner;
                }
                D[static_cast<std::size_t>(i) * n + j] = sum;
            }
        auto blocks = [](const std::vector<long double>& T, int N,
                         std::vector<int>& start,
                         std::vector<int>& size) {
            for (int i = 0; i < N;) {
                const int sz = (i + 1 < N &&
                                T[static_cast<std::size_t>(i + 1) * N + i] != 0.0L)
                                   ? 2 : 1;
                start.push_back(i);
                size.push_back(sz);
                i += sz;
            }
        };
        std::vector<int> aStart, aSize, bStart, bSize;
        blocks(R, m, aStart, aSize);
        blocks(S, n, bStart, bSize);
        const int na = static_cast<int>(aStart.size());
        const int nb = static_cast<int>(bStart.size());
        std::vector<long double> W(static_cast<std::size_t>(m) * n, 0.0L);
        auto w = [&](int i, int j) -> long double& {
            return W[static_cast<std::size_t>(i) * n + j];
        };
        for (int bj = 0; bj < nb; ++bj) {
            const int js = bStart[static_cast<std::size_t>(bj)];
            const int mj = bSize[static_cast<std::size_t>(bj)];
            for (int bi = na - 1; bi >= 0; --bi) {
                const int is = aStart[static_cast<std::size_t>(bi)];
                const int mi = aSize[static_cast<std::size_t>(bi)];
                // RHS = D_IJ - sum_{K>I} R_IK W_KJ
                //             - sum_{K<J} W_IK S_KJ
                long double rhs[2][2] = {};
                for (int p = 0; p < mi; ++p)
                    for (int q = 0; q < mj; ++q) {
                        long double v = at(D, n, is + p, js + q);
                        for (int bk = bi + 1; bk < na; ++bk) {
                            const int ks = aStart[static_cast<std::size_t>(bk)];
                            const int mk = aSize[static_cast<std::size_t>(bk)];
                            for (int a = 0; a < mk; ++a)
                                v -= at(R, m, is + p, ks + a) *
                                     w(ks + a, js + q);
                        }
                        for (int bk = 0; bk < bj; ++bk) {
                            const int ks = bStart[static_cast<std::size_t>(bk)];
                            const int mk = bSize[static_cast<std::size_t>(bk)];
                            for (int a = 0; a < mk; ++a)
                                v -= w(is + p, ks + a) *
                                     at(S, n, ks + a, js + q);
                        }
                        rhs[p][q] = v;
                    }
                // R_II Y + Y S_JJ = RHS, at most 4 unknowns
                const int mm = mi * mj;
                long double M[4][5] = {};
                long double mscale = 0;
                for (int p = 0; p < mi; ++p)
                    for (int q = 0; q < mj; ++q) {
                        const int row = p * mj + q;
                        for (int a = 0; a < mi; ++a)
                            M[row][a * mj + q] += at(R, m, is + p, is + a);
                        for (int b = 0; b < mj; ++b)
                            M[row][p * mj + b] += at(S, n, js + b, js + q);
                        M[row][mm] = rhs[p][q];
                        for (int k = 0; k < mm; ++k)
                            mscale = std::max(mscale, std::abs(M[row][k]));
                    }
                for (int col = 0, row = 0; col < mm; ++col, ++row) {
                    int piv = row;
                    for (int i = row + 1; i < mm; ++i)
                        if (std::abs(M[i][col]) > std::abs(M[piv][col])) piv = i;
                    if (std::abs(M[piv][col]) <= 1e-17L * mscale)
                        return 1;  // lambda_i(A) + mu_j(B) = 0
                    if (piv != row)
                        for (int k = col; k <= mm; ++k) std::swap(M[row][k], M[piv][k]);
                    for (int i = row + 1; i < mm; ++i) {
                        const long double f = M[i][col] / M[row][col];
                        if (f == 0.0L) continue;
                        for (int k = col; k <= mm; ++k) M[i][k] -= f * M[row][k];
                    }
                }
                long double sol[4] = {};
                for (int i = mm - 1; i >= 0; --i) {
                    long double v = M[i][mm];
                    for (int k = i + 1; k < mm; ++k) v -= M[i][k] * sol[k];
                    sol[i] = v / M[i][i];
                }
                for (int p = 0; p < mi; ++p)
                    for (int q = 0; q < mj; ++q)
                        w(is + p, js + q) = sol[p * mj + q];
            }
        }
        // residual in the Schur variables:
        // ||R W + W S - D|| against its natural scale
        long double resMax = 0, rMax = 0, sMax = 0, wMax = 0, dMax = 0;
        for (long double v : R) rMax = std::max(rMax, std::abs(v));
        for (long double v : S) sMax = std::max(sMax, std::abs(v));
        for (long double v : W) wMax = std::max(wMax, std::abs(v));
        for (long double v : D) dMax = std::max(dMax, std::abs(v));
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < n; ++j) {
                long double v = -at(D, n, i, j);
                for (int k = 0; k < m; ++k) v += at(R, m, i, k) * w(k, j);
                for (int k = 0; k < n; ++k) v += w(i, k) * at(S, n, k, j);
                resMax = std::max(resMax, std::abs(v));
            }
        if (!(resMax <= 1e-12L * ((rMax + sMax) * wMax + dMax) + 1e-290L))
            return -1;
        // Y = U W V^T, X_ij = Y_ij * sB_j / sA_i
        X.assign(static_cast<std::size_t>(m) * n, 0.0L);
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < n; ++j) {
                long double sum = 0;
                for (int a = 0; a < m; ++a) {
                    long double inner = 0;
                    for (int b = 0; b < n; ++b)
                        inner += w(a, b) * at(V, n, j, b);
                    sum += at(U, m, i, a) * inner;
                }
                X[static_cast<std::size_t>(i) * n + j] =
                    sum * sB[static_cast<std::size_t>(j)] /
                    sA[static_cast<std::size_t>(i)];
            }
        return 0;
    }

    // eigVecQR(Ain, n, lam, vecC): unit complex eigenvector of
    // (A - lam*I) by Gaussian elimination with partial pivoting
    // (free column = 1, other free ones = 0, back-substitution).
    // Phase: dominant component real positive (part 3's mould).
    // Return 0 ok | -1 error.
    int eigVecQR(const std::vector<double>& Ain, int n,
                 std::complex<long double> lam,
                 std::vector<std::complex<long double>>& vecC) {
        if (n < 2 || n > 64) return -1;
        const int N = n;
        using CL = std::complex<long double>;
        // item 6, part 1: eliminate on the balanced matrix (the
        // pivot tolerance is meaningless against a 1e+-9 entry
        // spread); the eigenvector is unscaled below (x_i = y_i/s_i)
        std::vector<long double> Bal, bscale;
        balanceMat(Ain, N, Bal, bscale);
        long double scale = std::abs(lam);
        for (long double v : Bal) scale = std::max(scale, std::abs(v));
        if (scale == 0) scale = 1;
        const long double tol = 1e-12L * scale;
        std::vector<CL> M(static_cast<std::size_t>(N) * N);
        auto mm = [&](int i, int j) -> CL& { return M[static_cast<std::size_t>(i) * N + j]; };
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j)
                mm(i, j) = CL(Bal[static_cast<std::size_t>(i) * N + j], 0.0L) - (i == j ? lam : CL(0, 0));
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
            // numerically full rank: discards the row of smallest pivot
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
        for (int i = 0; i < N; ++i)
            x[static_cast<std::size_t>(i)] /= bscale[static_cast<std::size_t>(i)];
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

    // eigMat(A, n, vals): real eigenvalues of a square n x n matrix
    // (eigenvalue front, part 1), in DESCENDING order.
    // n == 2 (general): roots of l^2 - tr*l + det = 0 in long double,
    // stable form (q = (tr + sign(tr)*sqrt(D))/2; roots q and det/q);
    // D < 0 -> complex eigenvalues, no real conjugate pair: code 1.
    // n >= 3: symmetric via cyclic Jacobi rotations in long
    // double with the relative Demmel-Veselic criterion (item 6,
    // part 1); non-symmetric via balanced Hessenberg+QR (eigQR).
    // Return: 0 ok | 1 complex eigenvalues | 2 not symmetric
    // (legacy) | -1 other error (n outside 2..64). n <= 64
    // as in detMat/invMat.
    int eigMat(const std::vector<double>& Ain, int n, std::vector<double>& vals) {
        if (n < 2 || n > 64) return -1;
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
            // part 4: n>=3 non-symmetric via QR (eigQR)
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
        // symmetrise exactly (no-op bit for bit when already
        // symmetric: (a+a)/2 is exact) so the rotations see one
        // consistent triangle
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j) {
                const long double avg = (m(i, j) + m(j, i)) * 0.5L;
                m(i, j) = avg; m(j, i) = avg;
            }
        // Item 6, part 1: RELATIVE rotation criterion
        // (Demmel-Veselic): rotate while |a_pq| > 1e-18 *
        // sqrt(|a_pp a_qq|). The old absolute cutoff 1e-18*scale
        // silently mangled the middle eigenvalues of a graded
        // symmetric matrix D S D (scales 1e+-9: 5.225e-10 and
        // 1.187e-19 came back -9.5e-20 and -9.3e-11, out of order;
        // mpmath at 50 digits is the oracle here -- LAPACK itself
        // invents 30.34 for that eigenvalue, its tridiagonalisation
        // carrying absolute error ~eps*||B||). Jacobi with the
        // relative criterion keeps high relative accuracy there,
        // past LAPACK on this class.
        for (int sweep = 0; sweep < 100; ++sweep) {
            bool rotated = false;
            for (int p = 0; p < N; ++p) {
                for (int q = p + 1; q < N; ++q) {
                    const long double apq = m(p, q);
                    if (std::abs(apq) <= 1e-18L * std::sqrt(std::abs(m(p, p) * m(q, q)))) continue;
                    rotated = true;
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
            if (!rotated) break;
        }
        vals.resize(static_cast<std::size_t>(N));
        for (int i = 0; i < N; ++i) vals[static_cast<std::size_t>(i)] = static_cast<double>(m(i, i));
        std::sort(vals.begin(), vals.end(), [](double a, double b) { return a > b; });
        return 0;
    }

    // eigVecMat(A, n, k, vec): k-th eigenvector (1..n, in the SAME
    // descending order as eigMat's eigenvalues), normalised to Euclidean
    // norm 1; sign convention: the component of largest modulus
    // is positive (deterministic). Eigenvalue front, part 2.
    // n == 2 (general): eigenvalue by eigMat's stable form; vector from
    // (A - l*I) by rows: candidates (a01, l-a00) and (l-a11, a10),
    // the one of largest norm stays; both zero (scalar matrix l*I,
    // double eigenvalue) -> e1 = (1, 0). D < 0 -> code 1 (complex).
    // n >= 3: symmetric ONLY (same gate as eigMat, code 2);
    // cyclic Jacobi rotations in long double accumulating V
    // (columns = eigenvectors), stable descending sort.
    // Return: 0 ok | 1 complex (2x2, D<0) | 2 not symmetric (n>=3)
    // | -1 other error (n outside 2..64 or k outside 1..n).
    int eigVecMat(const std::vector<double>& Ain, int n, int k, std::vector<double>& vec) {
        if (n < 2 || n > 64 || k < 1 || k > n) return -1;
        const int N = n;
        auto A = [&](int i, int j) -> long double { return static_cast<long double>(Ain[static_cast<std::size_t>(i) * N + j]); };
        long double scale = 0;
        for (double v : Ain) scale = std::max(scale, std::abs(static_cast<long double>(v)));
        vec.assign(static_cast<std::size_t>(N), 0.0);
        if (scale == 0) { vec[0] = 1.0; return 0; }  // zero matrix: e1 (λ=0, any vector works)
        if (N == 2) {
            std::vector<double> vals;
            const int code = eigMat(Ain, N, vals);
            if (code != 0) return code;
            const long double lam = static_cast<long double>(vals[static_cast<std::size_t>(k - 1)]);
            // candidates: orthogonal rows of (A - l*I)
            long double c1x = A(0, 1), c1y = lam - A(0, 0);
            long double c2x = lam - A(1, 1), c2y = A(1, 0);
            const long double n1 = c1x * c1x + c1y * c1y;
            const long double n2 = c2x * c2x + c2y * c2y;
            long double vx, vy;
            if (n1 == 0 && n2 == 0) { vx = 1; vy = 0; }  // λI: double eigenvalue, e1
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
            // part 4: via QR + elimination on (A - lam*I)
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
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j) {
                const long double avg = (m(i, j) + m(j, i)) * 0.5L;
                m(i, j) = avg; m(j, i) = avg;
            }
        // relative rotation criterion, as in eigMat (item 6,
        // part 1): graded symmetric matrices keep their middle
        // eigenvalues and the matching eigenvectors
        for (int sweep = 0; sweep < 100; ++sweep) {
            bool rotated = false;
            for (int p = 0; p < N; ++p) {
                for (int q = p + 1; q < N; ++q) {
                    const long double apq = m(p, q);
                    if (std::abs(apq) <= 1e-18L * std::sqrt(std::abs(m(p, p) * m(q, q)))) continue;
                    rotated = true;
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
            if (!rotated) break;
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


    // eigMatC(A, n, valsC): complex eigenvalues (eigenvalue front,
    // part 3). Order: descending by real part, tie-break by
    // descending imaginary part. n==2 with D<0: conjugate pair
    // tr/2 +- i*sqrt(-D)/2 (k=1 Im>0, k=2 Im<0); other cases reuse
    // the real eigMat (Im=0). n>=3 non-symmetric stays code 2 (QR:
    // next part). Return: 0 ok | 2 not symmetric | -1 error.
    int eigMatC(const std::vector<double>& Ain, int n,
                std::vector<std::complex<long double>>& valsC) {
        if (n < 2 || n > 64) return -1;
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
            if (!sym) return eigQR(Ain, n, valsC);  // part 4
        }
        std::vector<double> vals;
        const int code = eigMat(Ain, n, vals);
        if (code != 0) return code;
        valsC.clear();
        for (double v : vals) valsC.emplace_back(static_cast<long double>(v), 0.0L);
        return 0;
    }

    // eigVecMatC(A, n, k, vecC): complex eigenvector of the k-th
    // eigenvalue (same order as eigMatC), Euclidean norm 1 (complex
    // moduli). Deterministic phase: the dominant component
    // (largest modulus; first within 1e-12 relative of the maximum)
    // becomes real positive, rotating the vector by its conjugate phase.
    // n==2 D<0: complex candidates from the rows of (A-lI), the one of
    // largest norm stays; other cases reuse the real eigVecMat (Im=0).
    // Return: 0 ok | 2 not symmetric | -1 error.
    int eigVecMatC(const std::vector<double>& Ain, int n, int k,
                   std::vector<std::complex<long double>>& vecC) {
        if (n < 2 || n > 64 || k < 1 || k > n) return -1;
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
                // part 4: QR + elimination on (A - lam*I)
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

    // geigSolve(A, B, n, kWanted, valsC, vecC): generalised
    // eigenproblem A x = lambda B x (item 6, central refinement
    // (d)). Order as eigMatC: descending real part, tie-break
    // descending imaginary part. kWanted=0 fills only valsC;
    // kWanted in 1..n also fills vecC with that eigenvector
    // (Euclidean norm 1, dominant component real positive, as
    // eigVecMatC). Two routes:
    //  - symmetric-definite (A symmetric, B symmetric positive
    //    definite, the LAPACK dsygv class): Cholesky B = L L^T
    //    reduces to the symmetric C = L^-1 A L^-T, solved by
    //    cyclic Jacobi in long double with the relative
    //    Demmel-Veselic criterion (as eigMat), so graded input
    //    keeps its small eigenvalues; x = L^-T y. Eigenvalues
    //    are real. This route never forms B^-1.
    //  - general B invertible: M = B^-1 A column by column
    //    through solveMat (equilibration + LU + iterative
    //    refinement), then eigMatC/eigVecMatC on M (balanced
    //    Hessenberg + Francis QR); eigenvectors of M are the
    //    generalised eigenvectors. Complex pairs come out as
    //    in eig. Accuracy carries a cond(B) factor where a
    //    QZ iteration would not -- declared, and the reason
    //    the symmetric-definite class takes the first route.
    // B singular (infinite eigenvalues, the QZ-only class) is
    // a clean error, code 3, never a plausible finite answer.
    // Return: 0 ok | 2 QR did not converge | 3 B singular |
    // -1 other error (n outside 1..64 or kWanted outside 0..n).
    int geigSolve(const std::vector<double>& Ain,
                  const std::vector<double>& Bin, int n, int kWanted,
                  std::vector<std::complex<long double>>& valsC,
                  std::vector<std::complex<long double>>& vecC) {
        if (n < 1 || n > 64 || kWanted < 0 || kWanted > n) return -1;
        const int N = n;
        auto A = [&](int i, int j) -> long double {
            return static_cast<long double>(Ain[static_cast<std::size_t>(i) * N + j]);
        };
        if (N == 1) {
            if (Bin[0] == 0) return 3;
            valsC = {std::complex<long double>(
                A(0, 0) / static_cast<long double>(Bin[0]), 0.0L)};
            vecC = {std::complex<long double>(1.0L, 0.0L)};
            return 0;
        }
        long double scaleA = 0;
        for (double v : Ain)
            scaleA = std::max(scaleA, std::abs(static_cast<long double>(v)));
        bool symA = true;
        for (int i = 0; i < N && symA; ++i)
            for (int j = i + 1; j < N; ++j)
                if (std::abs(A(i, j) - A(j, i)) > 1e-12L * scaleA) {
                    symA = false; break;
                }
        std::vector<long double> L;
        if (symA && cholMat(Bin, N, L) == 0) {
            auto l = [&](int i, int j) -> long double {
                return L[static_cast<std::size_t>(i) * N + j];
            };
            // X = L^-1 A_sym (forward substitution per column),
            // then C = X L^-T via L C^T = X^T; symmetrise.
            std::vector<long double> X(static_cast<std::size_t>(N) * N);
            for (int j = 0; j < N; ++j)
                for (int i = 0; i < N; ++i) {
                    long double s = 0.5L * (A(i, j) + A(j, i));
                    for (int k = 0; k < i; ++k)
                        s -= l(i, k) * X[static_cast<std::size_t>(k) * N + j];
                    X[static_cast<std::size_t>(i) * N + j] = s / l(i, i);
                }
            std::vector<long double> C(static_cast<std::size_t>(N) * N);
            for (int j = 0; j < N; ++j)  // column j of C^T = row j of C
                for (int i = 0; i < N; ++i) {
                    long double s = X[static_cast<std::size_t>(j) * N + i];
                    for (int k = 0; k < i; ++k)
                        s -= l(i, k) * C[static_cast<std::size_t>(j) * N + k];
                    C[static_cast<std::size_t>(j) * N + i] = s / l(i, i);
                }
            auto cm = [&](int i, int j) -> long double& {
                return C[static_cast<std::size_t>(i) * N + j];
            };
            for (int i = 0; i < N; ++i)
                for (int j = i + 1; j < N; ++j) {
                    const long double avg = (cm(i, j) + cm(j, i)) * 0.5L;
                    cm(i, j) = avg; cm(j, i) = avg;
                }
            std::vector<long double> V(static_cast<std::size_t>(N) * N, 0.0L);
            for (int i = 0; i < N; ++i) V[static_cast<std::size_t>(i) * N + i] = 1.0L;
            auto vv = [&](int i, int j) -> long double& {
                return V[static_cast<std::size_t>(i) * N + j];
            };
            for (int sweep = 0; sweep < 100; ++sweep) {
                bool rotated = false;
                for (int p = 0; p < N; ++p) {
                    for (int q = p + 1; q < N; ++q) {
                        const long double apq = cm(p, q);
                        if (std::abs(apq) <=
                            1e-18L * std::sqrt(std::abs(cm(p, p) * cm(q, q))))
                            continue;
                        rotated = true;
                        const long double app = cm(p, p), aqq = cm(q, q);
                        const long double tau = (aqq - app) / (2.0L * apq);
                        const long double t = (tau >= 0 ? 1.0L : -1.0L) /
                            (std::abs(tau) + std::sqrt(1.0L + tau * tau));
                        const long double c = 1.0L / std::sqrt(1.0L + t * t);
                        const long double s = t * c;
                        for (int k = 0; k < N; ++k) {
                            const long double mkp = cm(k, p), mkq = cm(k, q);
                            cm(k, p) = c * mkp - s * mkq;
                            cm(k, q) = s * mkp + c * mkq;
                        }
                        for (int k = 0; k < N; ++k) {
                            const long double mpk = cm(p, k), mqk = cm(q, k);
                            cm(p, k) = c * mpk - s * mqk;
                            cm(q, k) = s * mpk + c * mqk;
                        }
                        for (int k = 0; k < N; ++k) {
                            const long double vkp = vv(k, p), vkq = vv(k, q);
                            vv(k, p) = c * vkp - s * vkq;
                            vv(k, q) = s * vkp + c * vkq;
                        }
                    }
                }
                if (!rotated) break;
            }
            std::vector<int> idx(static_cast<std::size_t>(N));
            for (int i = 0; i < N; ++i) idx[static_cast<std::size_t>(i)] = i;
            std::stable_sort(idx.begin(), idx.end(),
                             [&](int a, int b) { return cm(a, a) > cm(b, b); });
            valsC.clear();
            for (int i = 0; i < N; ++i)
                valsC.emplace_back(cm(idx[static_cast<std::size_t>(i)],
                                      idx[static_cast<std::size_t>(i)]), 0.0L);
            if (kWanted > 0) {
                const int col = idx[static_cast<std::size_t>(kWanted - 1)];
                // x = L^-T y (back substitution on L^T x = y)
                std::vector<long double> x(static_cast<std::size_t>(N));
                for (int i = N - 1; i >= 0; --i) {
                    long double s = vv(i, col);
                    for (int k = i + 1; k < N; ++k)
                        s -= l(k, i) * x[static_cast<std::size_t>(k)];
                    x[static_cast<std::size_t>(i)] = s / l(i, i);
                }
                long double nn = 0;
                for (long double v : x) nn += v * v;
                nn = std::sqrt(nn);
                if (!(nn > 0) || !std::isfinite(nn)) return -1;
                long double maxmag = 0;
                for (long double v : x) maxmag = std::max(maxmag, std::abs(v));
                int dom = 0;
                for (int i = 0; i < N; ++i)
                    if (std::abs(x[static_cast<std::size_t>(i)]) >=
                        maxmag * (1.0L - 1e-12L)) { dom = i; break; }
                const long double sgn =
                    x[static_cast<std::size_t>(dom)] < 0 ? -1.0L : 1.0L;
                vecC.clear();
                for (int i = 0; i < N; ++i)
                    vecC.emplace_back(sgn * x[static_cast<std::size_t>(i)] / nn,
                                      0.0L);
            }
            return 0;
        }
        // General route: M = B^-1 A.
        std::vector<double> M(static_cast<std::size_t>(N) * N);
        for (int j = 0; j < N; ++j) {
            std::vector<long double> b(static_cast<std::size_t>(N)), x;
            for (int i = 0; i < N; ++i) b[static_cast<std::size_t>(i)] = A(i, j);
            if (solveMat(Bin, N, b, x) != 0) return 3;
            for (int i = 0; i < N; ++i) {
                const double v = static_cast<double>(x[static_cast<std::size_t>(i)]);
                if (!std::isfinite(v)) return 3;
                M[static_cast<std::size_t>(i) * N + j] = v;
            }
        }
        const int code = eigMatC(M, N, valsC);
        if (code != 0) return code;
        if (kWanted > 0) {
            const int vcode = eigVecMatC(M, N, kWanted, vecC);
            if (vcode != 0) return vcode;
        }
        return 0;
    }

    // svdMat(A, r, c, sigma, U, V): thin SVD A = U diag(sigma) V^T
    // of an r x c matrix (item 6, part 3), m = min(r,c) singular
    // values in DESCENDING order; U is r x m and V is c x m, both
    // row-major with orthonormal columns. One-sided Jacobi
    // (Hestenes) on the columns in long double: rotations
    // orthogonalise column pairs until |w_p . w_q| <= 1e-18 *
    // sqrt(|w_p|^2 |w_q|^2), the relative criterion of part 1, so
    // graded matrices keep high relative accuracy in the small
    // singular values where bidiagonalisation (LAPACK) only holds
    // absolute accuracy ~eps*sigma_max. Sign convention: the
    // component of largest modulus of each U column is positive
    // (V flips with it). Zero singular values get U columns by
    // Gram-Schmidt completion. Return 0 ok | -1 no convergence.
    // Round 879: a column at or below 1e-16 of the largest initial
    // column norm counts as converged and is not rotated further.
    // An exactly rank-deficient matrix leaves such a column as
    // rounding noise whose direction is arbitrary, so the relative
    // criterion alone never fires and the sweeps churn on noise
    // (measured: [[1,0,2],[0,1,3],[0,0,0]] did not converge in 100
    // sweeps, breaking svd/rank/pinv/lstsq there, not just the new
    // nullspace).
    // Round 896: that gate also froze GENUINE small columns under
    // grading, silently: column grading 1e8..1e-8 left the smallest
    // singular value 20% high (9.58e-9 for 7.99e-9, mpmath 50
    // digits) and U columns non-orthonormal by 0.54, row grading
    // 1e12 by 0.17 -- no absolute threshold separates a genuine
    // graded sigma (6e-20 of the largest column norm, measured)
    // from rank-deficient noise (3e-17). So run ungated first
    // (30 sweeps; graded cases converge in 2-5, the relative
    // criterion orthogonalises the small column against the large
    // ones exactly as Gram-Schmidt would); only if that churns --
    // the noise column's norm shrinks geometrically while its
    // direction stays in the span of the others, so the relative
    // criterion never fires -- fall back to the round-879 gated
    // pass, byte-identical to the old result there. Matrices with
    // no tiny column take the identical rotation sequence as
    // before. Consumers (rank/pinv/lstsq/nullspace/orth) only
    // gain: a genuine small sigma now reaches its true value
    // before their cutoff judges it, and noise sigma shrinks
    // toward zero instead of posing as a direction.
    int svdMat(const std::vector<double>& Ain, int r, int c,
               std::vector<long double>& sigma,
               std::vector<long double>& U,
               std::vector<long double>& V) {
        if (r < c) {
            // one-sided Jacobi needs at least as many rows as
            // columns (wide columns cannot all orthogonalise):
            // run on A^T and swap the roles of U and V
            std::vector<double> At(static_cast<std::size_t>(r) * c);
            for (int i = 0; i < r; ++i)
                for (int j = 0; j < c; ++j)
                    At[static_cast<std::size_t>(j) * r + i] = Ain[static_cast<std::size_t>(i) * c + j];
            std::vector<long double> Ut, Vt;
            const int code = svdMat(At, c, r, sigma, Ut, Vt);
            if (code != 0) return code;
            U = Vt; V = Ut;
            const int M = r;
            for (int k = 0; k < M; ++k) {
                int dom = 0;
                for (int i = 1; i < r; ++i)
                    if (std::abs(U[static_cast<std::size_t>(i) * M + k]) >
                        std::abs(U[static_cast<std::size_t>(dom) * M + k])) dom = i;
                if (U[static_cast<std::size_t>(dom) * M + k] < 0) {
                    for (int i = 0; i < r; ++i) U[static_cast<std::size_t>(i) * M + k] = -U[static_cast<std::size_t>(i) * M + k];
                    for (int i = 0; i < c; ++i) V[static_cast<std::size_t>(i) * M + k] = -V[static_cast<std::size_t>(i) * M + k];
                }
            }
            return 0;
        }
        const int R = r, C = c, M = std::min(r, c);
        std::vector<long double> W(Ain.begin(), Ain.end());  // R x C
        std::vector<long double> Vall(static_cast<std::size_t>(C) * C, 0.0L);
        for (int i = 0; i < C; ++i) Vall[static_cast<std::size_t>(i) * C + i] = 1.0L;
        auto w = [&](int i, int j) -> long double& { return W[static_cast<std::size_t>(i) * C + j]; };
        long double colScale2 = 0;
        for (int j = 0; j < C; ++j) {
            long double s2 = 0;
            for (int i = 0; i < R; ++i) s2 += w(i, j) * w(i, j);
            if (s2 > colScale2) colScale2 = s2;
        }
        const long double tiny2 = 1e-32L * colScale2;  // (1e-16)^2, see above
        const std::vector<long double> W0 = W;
        auto runSweeps = [&](bool gated, int maxSweep) {
            W = W0;
            Vall.assign(static_cast<std::size_t>(C) * C, 0.0L);
            for (int i = 0; i < C; ++i) Vall[static_cast<std::size_t>(i) * C + i] = 1.0L;
            bool converged = false;
            for (int sweep = 0; sweep < maxSweep && !converged; ++sweep) {
                converged = true;
                for (int p = 0; p < C; ++p) {
                    for (int q = p + 1; q < C; ++q) {
                        long double alpha = 0, beta = 0, gamma = 0;
                        for (int i = 0; i < R; ++i) {
                            alpha += w(i, p) * w(i, p);
                            beta += w(i, q) * w(i, q);
                            gamma += w(i, p) * w(i, q);
                        }
                        if (gated && (alpha <= tiny2 || beta <= tiny2)) continue;
                        if (std::abs(gamma) <= 1e-18L * std::sqrt(alpha * beta)) continue;
                        converged = false;
                        const long double zeta = (beta - alpha) / (2.0L * gamma);
                        const long double t = (zeta >= 0 ? 1.0L : -1.0L) /
                            (std::abs(zeta) + std::sqrt(1.0L + zeta * zeta));
                        const long double cs = 1.0L / std::sqrt(1.0L + t * t);
                        const long double sn = cs * t;
                        for (int i = 0; i < R; ++i) {
                            const long double wp = w(i, p), wq = w(i, q);
                            w(i, p) = cs * wp - sn * wq;
                            w(i, q) = sn * wp + cs * wq;
                        }
                        for (int i = 0; i < C; ++i) {
                            const long double vp = Vall[static_cast<std::size_t>(i) * C + p];
                            const long double vq = Vall[static_cast<std::size_t>(i) * C + q];
                            Vall[static_cast<std::size_t>(i) * C + p] = cs * vp - sn * vq;
                            Vall[static_cast<std::size_t>(i) * C + q] = sn * vp + cs * vq;
                        }
                    }
                }
            }
            return converged;
        };
        if (!runSweeps(false, 30) && !runSweeps(true, 100)) return -1;
        std::vector<long double> sig(static_cast<std::size_t>(C), 0.0L);
        for (int j = 0; j < C; ++j) {
            long double s = 0;
            for (int i = 0; i < R; ++i) s += w(i, j) * w(i, j);
            sig[static_cast<std::size_t>(j)] = std::sqrt(s);
        }
        std::vector<int> ord(static_cast<std::size_t>(C));
        for (int j = 0; j < C; ++j) ord[static_cast<std::size_t>(j)] = j;
        std::stable_sort(ord.begin(), ord.end(), [&](int a, int b) {
            return sig[static_cast<std::size_t>(a)] > sig[static_cast<std::size_t>(b)];
        });
        sigma.assign(static_cast<std::size_t>(M), 0.0L);
        U.assign(static_cast<std::size_t>(R) * M, 0.0L);
        V.assign(static_cast<std::size_t>(C) * M, 0.0L);
        for (int k = 0; k < M; ++k) {
            const int j = ord[static_cast<std::size_t>(k)];
            sigma[static_cast<std::size_t>(k)] = sig[static_cast<std::size_t>(j)];
            if (sig[static_cast<std::size_t>(j)] > 0)
                for (int i = 0; i < R; ++i)
                    U[static_cast<std::size_t>(i) * M + k] = w(i, j) / sig[static_cast<std::size_t>(j)];
            for (int i = 0; i < C; ++i)
                V[static_cast<std::size_t>(i) * M + k] = Vall[static_cast<std::size_t>(i) * C + j];
        }
        // complete U columns of zero singular values (rank-deficient
        // or wide A) by Gram-Schmidt against the columns already set
        for (int k = 0; k < M; ++k) {
            if (sigma[static_cast<std::size_t>(k)] > 0) continue;
            for (int e = 0; e < R; ++e) {
                std::vector<long double> u(static_cast<std::size_t>(R), 0.0L);
                u[static_cast<std::size_t>(e)] = 1.0L;
                for (int k2 = 0; k2 < M; ++k2) {
                    if (k2 == k) continue;
                    long double d = 0;
                    for (int i = 0; i < R; ++i) d += u[static_cast<std::size_t>(i)] * U[static_cast<std::size_t>(i) * M + k2];
                    for (int i = 0; i < R; ++i) u[static_cast<std::size_t>(i)] -= d * U[static_cast<std::size_t>(i) * M + k2];
                }
                long double nn = 0;
                for (long double v : u) nn += v * v;
                nn = std::sqrt(nn);
                if (nn > 0.5L) {
                    for (int i = 0; i < R; ++i) U[static_cast<std::size_t>(i) * M + k] = u[static_cast<std::size_t>(i)] / nn;
                    break;
                }
            }
        }
        // sign convention: dominant U component positive
        for (int k = 0; k < M; ++k) {
            int dom = 0;
            for (int i = 1; i < R; ++i)
                if (std::abs(U[static_cast<std::size_t>(i) * M + k]) >
                    std::abs(U[static_cast<std::size_t>(dom) * M + k])) dom = i;
            if (U[static_cast<std::size_t>(dom) * M + k] < 0) {
                for (int i = 0; i < R; ++i) U[static_cast<std::size_t>(i) * M + k] = -U[static_cast<std::size_t>(i) * M + k];
                for (int i = 0; i < C; ++i) V[static_cast<std::size_t>(i) * M + k] = -V[static_cast<std::size_t>(i) * M + k];
            }
        }
        return 0;
    }

    // qrMat(A, r, c, Q, R): thin QR factorisation A = Q R of an
    // r x c matrix (item 6, part 4), m = min(r,c); Q is r x m with
    // orthonormal columns and R is m x c upper trapezoidal, both
    // row-major. Householder reflections in long double (the
    // LAPACK route, dgeqrf): each reflector annihilates the
    // subdiagonal of its column, with alpha = -sign(x_1)*|x| so
    // the subtraction x - alpha*e_1 never cancels. Sign
    // convention: diag(R) >= 0 (columns of Q and rows of R flip
    // together), which pins the factorisation down for full-rank
    // A. Rank-deficient columns simply get a zero (or tiny)
    // diagonal entry and Q stays orthonormal -- no clean error,
    // the factorisation itself is always defined. Return 0.
    // Round 908 (robustness sweep): rows are first permuted into
    // decreasing row scale (max |entry|, stable for ties) and the
    // rows of Q are unpermuted at the end -- a row permutation P
    // is free in QR (P A = Q R gives A = (P^T Q) R with P^T Q
    // still orthonormal), and it is what makes the factorisation
    // survive extreme row grading. Without it, a reflector whose
    // column is dominated by a later row has two O(1) components
    // (v_1 ~ ||x|| from alpha, v_dom ~ x_dom) and the trailing
    // update cancels the dominant row against itself, burying
    // the small rows' information below the long-double epsilon:
    // at row grading 1e+-30 the old code returned Q entries off
    // by O(1) and R diagonal entries off by factors up to 1e17,
    // silently (normwise backward stable, entrywise wrong).
    // With the dominant row first, v is e_1 plus tiny components
    // and every trailing entry keeps its own scale. Column
    // grading needed no help (Householder is column-scale
    // invariant step by step) and is untouched.
    int qrMat(const std::vector<double>& Ain, int r, int c,
              std::vector<long double>& Q,
              std::vector<long double>& R) {
        const int m = std::min(r, c);
        std::vector<int> ord(static_cast<std::size_t>(r));
        std::vector<double> rowScale(static_cast<std::size_t>(r), 0.0);
        for (int i = 0; i < r; ++i) {
            ord[static_cast<std::size_t>(i)] = i;
            for (int j = 0; j < c; ++j)
                rowScale[static_cast<std::size_t>(i)] = std::max(
                    rowScale[static_cast<std::size_t>(i)],
                    std::abs(Ain[static_cast<std::size_t>(i) * c + j]));
        }
        std::stable_sort(ord.begin(), ord.end(), [&](int a, int b) {
            return rowScale[static_cast<std::size_t>(a)] >
                   rowScale[static_cast<std::size_t>(b)];
        });
        std::vector<long double> W(static_cast<std::size_t>(r) * c);  // permuted r x c
        for (int i = 0; i < r; ++i)
            for (int j = 0; j < c; ++j)
                W[static_cast<std::size_t>(i) * c + j] =
                    Ain[static_cast<std::size_t>(ord[static_cast<std::size_t>(i)]) * c + j];
        std::vector<long double> Qf(static_cast<std::size_t>(r) * r, 0.0L);
        for (int i = 0; i < r; ++i) Qf[static_cast<std::size_t>(i) * r + i] = 1.0L;
        auto w = [&](int i, int j) -> long double& { return W[static_cast<std::size_t>(i) * c + j]; };
        for (int k = 0; k < m; ++k) {
            long double nrm = 0;
            for (int i = k; i < r; ++i) nrm += w(i, k) * w(i, k);
            nrm = std::sqrt(nrm);
            if (nrm == 0) continue;  // column already annihilated
            const long double alpha = w(k, k) >= 0 ? -nrm : nrm;
            std::vector<long double> v(static_cast<std::size_t>(r - k));
            for (int i = k; i < r; ++i) v[static_cast<std::size_t>(i - k)] = w(i, k);
            v[0] -= alpha;
            long double vn = 0;
            for (long double t : v) vn += t * t;
            vn = std::sqrt(vn);
            if (vn == 0) continue;
            for (long double& t : v) t /= vn;
            // W[k..][k..] <- (I - 2 v v^T) W[k..][k..]
            for (int j = k; j < c; ++j) {
                long double d = 0;
                for (int i = k; i < r; ++i) d += v[static_cast<std::size_t>(i - k)] * w(i, j);
                for (int i = k; i < r; ++i) w(i, j) -= 2.0L * d * v[static_cast<std::size_t>(i - k)];
            }
            w(k, k) = alpha;
            for (int i = k + 1; i < r; ++i) w(i, k) = 0;
            // Qf <- Qf (I - 2 v v^T) on columns k.. (Q = H_0 H_1 ...)
            for (int i = 0; i < r; ++i) {
                long double d = 0;
                for (int j = k; j < r; ++j)
                    d += Qf[static_cast<std::size_t>(i) * r + j] * v[static_cast<std::size_t>(j - k)];
                for (int j = k; j < r; ++j)
                    Qf[static_cast<std::size_t>(i) * r + j] -= 2.0L * d * v[static_cast<std::size_t>(j - k)];
            }
        }
        Q.assign(static_cast<std::size_t>(r) * m, 0.0L);
        R.assign(static_cast<std::size_t>(m) * c, 0.0L);
        // unpermute the rows of Q (round 908, above): row i of Qf
        // belongs to original row ord[i].
        for (int i = 0; i < r; ++i)
            for (int j = 0; j < m; ++j)
                Q[static_cast<std::size_t>(ord[static_cast<std::size_t>(i)]) * m + j] =
                    Qf[static_cast<std::size_t>(i) * r + j];
        for (int i = 0; i < m; ++i)
            for (int j = i; j < c; ++j)
                R[static_cast<std::size_t>(i) * c + j] = w(i, j);
        // sign convention: diag(R) >= 0
        for (int k = 0; k < m; ++k) {
            if (R[static_cast<std::size_t>(k) * c + k] >= 0) continue;
            for (int i = 0; i < r; ++i) Q[static_cast<std::size_t>(i) * m + k] = -Q[static_cast<std::size_t>(i) * m + k];
            for (int j = k; j < c; ++j) R[static_cast<std::size_t>(k) * c + j] = -R[static_cast<std::size_t>(k) * c + j];
        }
        return 0;
    }

    // cholMat(A, n, L): Cholesky factorisation A = L L^T of a
    // symmetric positive definite n x n matrix (item 6,
    // refinement), L lower triangular with positive diagonal,
    // row-major. Banachiewicz form in long double (the LAPACK
    // dpotrf route). Unlike dpotrf, which reads one triangle
    // only, asymmetry beyond a relative tolerance is a clean
    // error -- silently ignoring half the input would hide
    // mistakes. A non-positive pivot (indefinite or singular
    // semidefinite input) is likewise a clean error: return 1
    // for asymmetry, 2 for not positive definite, 0 on success.
    // Graded SPD input (D S D with D spanning many decades)
    // keeps relative accuracy in the small entries, since each
    // pivot is formed from quantities of its own scale.
    int cholMat(const std::vector<double>& Ain, int n,
                std::vector<long double>& L) {
        auto a = [&](int i, int j) -> long double {
            return Ain[static_cast<std::size_t>(i) * n + j];
        };
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                const long double d = std::abs(a(i, j) - a(j, i));
                const long double sc = std::max(std::abs(a(i, j)), std::abs(a(j, i)));
                if (!(d <= 1e-12L * sc)) return 1;
            }
        L.assign(static_cast<std::size_t>(n) * n, 0.0L);
        auto l = [&](int i, int j) -> long double& {
            return L[static_cast<std::size_t>(i) * n + j];
        };
        for (int j = 0; j < n; ++j) {
            long double piv = 0.5L * (a(j, j) + a(j, j));
            for (int k = 0; k < j; ++k) piv -= l(j, k) * l(j, k);
            if (!(piv > 0)) return 2;
            l(j, j) = std::sqrt(piv);
            for (int i = j + 1; i < n; ++i) {
                long double v = 0.5L * (a(i, j) + a(j, i));
                for (int k = 0; k < j; ++k) v -= l(i, k) * l(j, k);
                l(i, j) = v / l(j, j);
            }
        }
        return 0;
    }

    // ldltMat(A, n, L, D, perm): symmetric indefinite
    // factorisation P A P^T = L D L^T (item 6, central
    // refinement; the LAPACK dsytrf route). Bunch-Kaufman
    // pivoting (alpha = (1+sqrt(17))/8) with 1x1 and 2x2
    // pivots in long double on the full symmetric trailing
    // matrix, so indefinite and singular input factorises
    // instead of erroring (chol covers the positive definite
    // case; a zero 1x1 pivot only occurs with a zero trailing
    // column, and then the multipliers are zero and D carries
    // the zero, as a zero diagonal does in lul/luu). L is unit
    // lower triangular (the subdiagonal inside a 2x2 pivot
    // block is 0), D is symmetric block diagonal with 1x1/2x2
    // blocks, and (P A P^T)[i][j] = A[perm[i]][perm[j]], so
    // perm lists the source index of each permuted row, as
    // lup does for rows. Inertia of A is the inertia of D
    // (Sylvester), readable off the D blocks. Asymmetry
    // beyond the chol relative tolerance returns 1; the
    // factorisation itself uses the symmetrised entries.
    int ldltMat(const std::vector<double>& Ain, int n,
                std::vector<long double>& L,
                std::vector<long double>& D,
                std::vector<int>& perm) {
        auto a = [&](int i, int j) -> long double {
            return Ain[static_cast<std::size_t>(i) * n + j];
        };
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                const long double d = std::abs(a(i, j) - a(j, i));
                const long double sc = std::max(std::abs(a(i, j)),
                                                std::abs(a(j, i)));
                if (!(d <= 1e-12L * sc)) return 1;
            }
        std::vector<long double> W(static_cast<std::size_t>(n) * n);
        auto w = [&](int i, int j) -> long double& {
            return W[static_cast<std::size_t>(i) * n + j];
        };
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                w(i, j) = 0.5L * (a(i, j) + a(j, i));
        L.assign(static_cast<std::size_t>(n) * n, 0.0L);
        D.assign(static_cast<std::size_t>(n) * n, 0.0L);
        perm.resize(static_cast<std::size_t>(n));
        for (int i = 0; i < n; ++i) {
            L[static_cast<std::size_t>(i) * n + i] = 1.0L;
            perm[static_cast<std::size_t>(i)] = i;
        }
        auto l = [&](int i, int j) -> long double& {
            return L[static_cast<std::size_t>(i) * n + j];
        };
        auto dd = [&](int i, int j) -> long double& {
            return D[static_cast<std::size_t>(i) * n + j];
        };
        const long double alpha = (1.0L + std::sqrt(17.0L)) / 8.0L;
        int k = 0;
        while (k < n) {
            if (k == n - 1) { dd(k, k) = w(k, k); break; }
            // Largest off-diagonal in column k and its row.
            long double lambda = 0;
            int r = k + 1;
            for (int i = k + 1; i < n; ++i)
                if (std::abs(w(i, k)) > lambda) {
                    lambda = std::abs(w(i, k)); r = i;
                }
            int piv = 1;  // 1: 1x1 at k; 2: 2x2 at k,k+1
            if (std::abs(w(k, k)) < alpha * lambda) {
                long double sigma = 0;
                for (int i = k; i < n; ++i)
                    if (i != r) sigma = std::max(sigma, std::abs(w(i, r)));
                if (std::abs(w(k, k)) * sigma >= alpha * lambda * lambda) {
                    piv = 1;
                } else if (std::abs(w(r, r)) >= alpha * sigma) {
                    // Swap r into position k, then a 1x1 pivot.
                    for (int j = 0; j < n; ++j) std::swap(w(k, j), w(r, j));
                    for (int i = 0; i < n; ++i) std::swap(w(i, k), w(i, r));
                    for (int j = 0; j < k; ++j) std::swap(l(k, j), l(r, j));
                    std::swap(perm[static_cast<std::size_t>(k)],
                              perm[static_cast<std::size_t>(r)]);
                    piv = 1;
                } else {
                    // Swap r into position k+1, then a 2x2 pivot.
                    if (r != k + 1) {
                        for (int j = 0; j < n; ++j)
                            std::swap(w(k + 1, j), w(r, j));
                        for (int i = 0; i < n; ++i)
                            std::swap(w(i, k + 1), w(i, r));
                        for (int j = 0; j < k; ++j)
                            std::swap(l(k + 1, j), l(r, j));
                        std::swap(perm[static_cast<std::size_t>(k + 1)],
                                  perm[static_cast<std::size_t>(r)]);
                    }
                    piv = 2;
                }
            }
            if (piv == 1) {
                const long double d = w(k, k);
                dd(k, k) = d;
                std::vector<long double> col(static_cast<std::size_t>(n), 0);
                for (int i = k + 1; i < n; ++i) {
                    col[static_cast<std::size_t>(i)] = w(i, k);
                    l(i, k) = d != 0 ? w(i, k) / d : 0.0L;
                }
                for (int i = k + 1; i < n; ++i)
                    for (int j = k + 1; j < n; ++j)
                        w(i, j) -= l(i, k) * col[static_cast<std::size_t>(j)];
                ++k;
            } else {
                const long double e11 = w(k, k), e12 = w(k, k + 1),
                                  e22 = w(k + 1, k + 1);
                const long double det = e11 * e22 - e12 * e12;
                // Bunch-Kaufman choice bounds |e11*e22| below
                // alpha^2 * lambda^2 < e12^2, so det != 0 here.
                dd(k, k) = e11; dd(k, k + 1) = e12;
                dd(k + 1, k) = e12; dd(k + 1, k + 1) = e22;
                std::vector<long double> c1(static_cast<std::size_t>(n), 0),
                                         c2(static_cast<std::size_t>(n), 0);
                for (int i = k + 2; i < n; ++i) {
                    c1[static_cast<std::size_t>(i)] = w(i, k);
                    c2[static_cast<std::size_t>(i)] = w(i, k + 1);
                    l(i, k) = (e22 * w(i, k) - e12 * w(i, k + 1)) / det;
                    l(i, k + 1) = (e11 * w(i, k + 1) - e12 * w(i, k)) / det;
                }
                for (int i = k + 2; i < n; ++i)
                    for (int j = k + 2; j < n; ++j)
                        w(i, j) -= l(i, k) * c1[static_cast<std::size_t>(j)]
                                 + l(i, k + 1) * c2[static_cast<std::size_t>(j)];
                k += 2;
            }
        }
        return 0;
    }

    // sqrtMat(A, n, S): principal square root S of a symmetric
    // positive semidefinite n x n matrix (item 6, refinement),
    // S symmetric PSD with S S = A, row-major. Cyclic Jacobi in
    // long double with the relative Demmel-Veselic rotation
    // criterion of part 1 (as in eigVecMat), accumulating V, so
    // S = V diag(sqrt(lambda_k)) V^T keeps relative accuracy on
    // graded input (D S D spanning many decades), where a
    // tridiagonalisation route would only hold absolute
    // eps*||A||. Unlike MATLAB sqrtm (general, complex-capable),
    // this is the symmetric PSD case only: asymmetry beyond a
    // relative tolerance returns 1, and a genuinely negative
    // eigenvalue returns 2 -- both clean errors at the parser,
    // never a silent clamp. A negative eigenvalue is clamped to
    // zero only when it is rounding noise for its eigenvector,
    // |lambda| <= 1e-16 * |v|^T |A| |v| (componentwise scale, so
    // diag(1e18, -1) still errors while a rank-deficient PSD
    // matrix with lambda ~ -eps*||A|| passes). The same
    // componentwise threshold zeroes a spurious tiny positive
    // eigenvalue of a rank-deficient matrix, whose sqrt would
    // otherwise pollute S at the sqrt(eps) level; a genuine
    // graded eigenvalue (diag(1e18, 1e-18)) sits at its own
    // componentwise scale and is kept.
    int sqrtMat(const std::vector<double>& Ain, int n,
                std::vector<long double>& S) {
        auto a = [&](int i, int j) -> long double {
            return Ain[static_cast<std::size_t>(i) * n + j];
        };
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                const long double d = std::abs(a(i, j) - a(j, i));
                const long double sc = std::max(std::abs(a(i, j)), std::abs(a(j, i)));
                if (!(d <= 1e-12L * sc)) return 1;
            }
        std::vector<long double> M(Ain.begin(), Ain.end());
        std::vector<long double> V(static_cast<std::size_t>(n) * n, 0.0L);
        for (int i = 0; i < n; ++i) V[static_cast<std::size_t>(i) * n + i] = 1.0L;
        auto m = [&](int i, int j) -> long double& { return M[static_cast<std::size_t>(i) * n + j]; };
        auto vv = [&](int i, int j) -> long double& { return V[static_cast<std::size_t>(i) * n + j]; };
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                const long double avg = (m(i, j) + m(j, i)) * 0.5L;
                m(i, j) = avg; m(j, i) = avg;
            }
        for (int sweep = 0; sweep < 100; ++sweep) {
            bool rotated = false;
            for (int pp = 0; pp < n; ++pp) {
                for (int qq = pp + 1; qq < n; ++qq) {
                    const long double apq = m(pp, qq);
                    if (std::abs(apq) <= 1e-18L * std::sqrt(std::abs(m(pp, pp) * m(qq, qq)))) continue;
                    rotated = true;
                    const long double app = m(pp, pp), aqq = m(qq, qq);
                    const long double tau = (aqq - app) / (2.0L * apq);
                    const long double t = (tau >= 0 ? 1.0L : -1.0L) /
                        (std::abs(tau) + std::hypot(1.0L, tau));
                    const long double c = 1.0L / std::sqrt(1.0L + t * t);
                    const long double sn = t * c;
                    for (int k = 0; k < n; ++k) {
                        const long double mkp = m(k, pp), mkq = m(k, qq);
                        m(k, pp) = c * mkp - sn * mkq;
                        m(k, qq) = sn * mkp + c * mkq;
                    }
                    for (int k = 0; k < n; ++k) {
                        const long double mpk = m(pp, k), mqk = m(qq, k);
                        m(pp, k) = c * mpk - sn * mqk;
                        m(qq, k) = sn * mpk + c * mqk;
                    }
                    for (int k = 0; k < n; ++k) {
                        const long double vkp = vv(k, pp), vkq = vv(k, qq);
                        vv(k, pp) = c * vkp - sn * vkq;
                        vv(k, qq) = sn * vkp + c * vkq;
                    }
                }
            }
            if (!rotated) break;
        }
        std::vector<long double> root(static_cast<std::size_t>(n));
        for (int k = 0; k < n; ++k) {
            long double lam = m(k, k);
            long double sc = 0;  // |v|^T |A| |v| for this eigenvector
            for (int i = 0; i < n; ++i) {
                long double row = 0;
                for (int j = 0; j < n; ++j)
                    row += std::abs(0.5L * (a(i, j) + a(j, i))) * std::abs(vv(j, k));
                sc += std::abs(vv(i, k)) * row;
            }
            if (lam < -1e-16L * sc) return 2;
            if (lam <= 1e-16L * sc) lam = 0;
            root[static_cast<std::size_t>(k)] = std::sqrt(lam);
        }
        S.assign(static_cast<std::size_t>(n) * n, 0.0L);
        for (int i = 0; i < n; ++i)
            for (int j = i; j < n; ++j) {
                long double sum = 0;
                for (int k = 0; k < n; ++k)
                    sum += vv(i, k) * root[static_cast<std::size_t>(k)] * vv(j, k);
                S[static_cast<std::size_t>(i) * n + j] = sum;
                S[static_cast<std::size_t>(j) * n + i] = sum;
            }
        return 0;
    }

    // logMat(A, n, L): principal logarithm L of a symmetric
    // positive definite n x n matrix (item 6, refinement),
    // L symmetric with exp(L) = A, row-major. Same cyclic
    // Jacobi in long double with the relative Demmel-Veselic
    // criterion as sqrtMat, L = V diag(log(lambda_k)) V^T, so
    // graded input (D S D spanning many decades) keeps its
    // small eigenvalues resolved at their own scale. Unlike
    // MATLAB logm (general, complex-capable), this is the
    // symmetric positive definite case only: asymmetry beyond
    // a relative tolerance returns 1, and a non-positive
    // eigenvalue returns 2 -- both clean errors at the parser,
    // never a silent clamp (log of a singular or indefinite
    // matrix is not a real symmetric matrix). An eigenvalue
    // at or below the componentwise rounding-noise scale
    // 1e-16 * |v|^T |A| |v| also returns 2: its log would be
    // the log of noise, while a genuine graded eigenvalue
    // (diag(1e18, 1e-18), log -41.4...) sits at its own
    // componentwise scale and is kept.
    int logMat(const std::vector<double>& Ain, int n,
               std::vector<long double>& L) {
        auto a = [&](int i, int j) -> long double {
            return Ain[static_cast<std::size_t>(i) * n + j];
        };
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                const long double d = std::abs(a(i, j) - a(j, i));
                const long double sc = std::max(std::abs(a(i, j)), std::abs(a(j, i)));
                if (!(d <= 1e-12L * sc)) return 1;
            }
        std::vector<long double> M(Ain.begin(), Ain.end());
        std::vector<long double> V(static_cast<std::size_t>(n) * n, 0.0L);
        for (int i = 0; i < n; ++i) V[static_cast<std::size_t>(i) * n + i] = 1.0L;
        auto m = [&](int i, int j) -> long double& { return M[static_cast<std::size_t>(i) * n + j]; };
        auto vv = [&](int i, int j) -> long double& { return V[static_cast<std::size_t>(i) * n + j]; };
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                const long double avg = (m(i, j) + m(j, i)) * 0.5L;
                m(i, j) = avg; m(j, i) = avg;
            }
        for (int sweep = 0; sweep < 100; ++sweep) {
            bool rotated = false;
            for (int pp = 0; pp < n; ++pp) {
                for (int qq = pp + 1; qq < n; ++qq) {
                    const long double apq = m(pp, qq);
                    if (std::abs(apq) <= 1e-18L * std::sqrt(std::abs(m(pp, pp) * m(qq, qq)))) continue;
                    rotated = true;
                    const long double app = m(pp, pp), aqq = m(qq, qq);
                    const long double tau = (aqq - app) / (2.0L * apq);
                    const long double t = (tau >= 0 ? 1.0L : -1.0L) /
                        (std::abs(tau) + std::hypot(1.0L, tau));
                    const long double c = 1.0L / std::sqrt(1.0L + t * t);
                    const long double sn = t * c;
                    for (int k = 0; k < n; ++k) {
                        const long double mkp = m(k, pp), mkq = m(k, qq);
                        m(k, pp) = c * mkp - sn * mkq;
                        m(k, qq) = sn * mkp + c * mkq;
                    }
                    for (int k = 0; k < n; ++k) {
                        const long double mpk = m(pp, k), mqk = m(qq, k);
                        m(pp, k) = c * mpk - sn * mqk;
                        m(qq, k) = sn * mpk + c * mqk;
                    }
                    for (int k = 0; k < n; ++k) {
                        const long double vkp = vv(k, pp), vkq = vv(k, qq);
                        vv(k, pp) = c * vkp - sn * vkq;
                        vv(k, qq) = sn * vkp + c * vkq;
                    }
                }
            }
            if (!rotated) break;
        }
        std::vector<long double> lg(static_cast<std::size_t>(n));
        for (int k = 0; k < n; ++k) {
            const long double lam = m(k, k);
            long double sc = 0;  // |v|^T |A| |v| for this eigenvector
            for (int i = 0; i < n; ++i) {
                long double row = 0;
                for (int j = 0; j < n; ++j)
                    row += std::abs(0.5L * (a(i, j) + a(j, i))) * std::abs(vv(j, k));
                sc += std::abs(vv(i, k)) * row;
            }
            if (!(lam > 1e-16L * sc)) return 2;
            lg[static_cast<std::size_t>(k)] = std::log(lam);
        }
        L.assign(static_cast<std::size_t>(n) * n, 0.0L);
        for (int i = 0; i < n; ++i)
            for (int j = i; j < n; ++j) {
                long double sum = 0;
                for (int k = 0; k < n; ++k)
                    sum += vv(i, k) * lg[static_cast<std::size_t>(k)] * vv(j, k);
                L[static_cast<std::size_t>(i) * n + j] = sum;
                L[static_cast<std::size_t>(j) * n + i] = sum;
            }
        return 0;
    }

    // powMat(A, n, pw, P): principal power P = A^pw of a
    // symmetric n x n matrix (item 6, refinement), row-major,
    // the sister of sqrtMat/logMat (pw = 1/2 is sqrtMat,
    // pw = -1/2 the inverse square root). Same cyclic Jacobi
    // in long double with the relative Demmel-Veselic
    // criterion, P = V diag(lambda_k^pw) V^T, so graded input
    // (D S D spanning many decades) keeps its small
    // eigenvalues resolved at their own scale. Domain, as in
    // sqrtMat/logMat: symmetric positive semidefinite for
    // pw > 0, positive definite for pw < 0 (a singular or
    // indefinite matrix has no real symmetric fractional /
    // negative power); pw = 0 gives the identity for any
    // symmetric A, the usual A^0 = I. Asymmetry beyond a
    // relative tolerance returns 1, an eigenvalue outside the
    // domain returns 2, and overflow of lambda^pw or of the
    // reconstruction returns 3 -- all clean errors at the
    // parser, never inf or a silent clamp. The componentwise
    // rounding-noise scale 1e-16 * |v|^T |A| |v| decides as in
    // sqrtMat: a noise eigenvalue is zeroed for pw > 0 (its
    // fractional power would pollute P) and errors for
    // pw < 0, while a genuine graded eigenvalue
    // (diag(1e18, 1e-18)) sits at its own scale and is kept.
    int powMat(const std::vector<double>& Ain, int n,
               long double pw, std::vector<long double>& P) {
        auto a = [&](int i, int j) -> long double {
            return Ain[static_cast<std::size_t>(i) * n + j];
        };
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                const long double d = std::abs(a(i, j) - a(j, i));
                const long double sc = std::max(std::abs(a(i, j)), std::abs(a(j, i)));
                if (!(d <= 1e-12L * sc)) return 1;
            }
        std::vector<long double> M(Ain.begin(), Ain.end());
        std::vector<long double> V(static_cast<std::size_t>(n) * n, 0.0L);
        for (int i = 0; i < n; ++i) V[static_cast<std::size_t>(i) * n + i] = 1.0L;
        auto m = [&](int i, int j) -> long double& { return M[static_cast<std::size_t>(i) * n + j]; };
        auto vv = [&](int i, int j) -> long double& { return V[static_cast<std::size_t>(i) * n + j]; };
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                const long double avg = (m(i, j) + m(j, i)) * 0.5L;
                m(i, j) = avg; m(j, i) = avg;
            }
        for (int sweep = 0; sweep < 100; ++sweep) {
            bool rotated = false;
            for (int pp = 0; pp < n; ++pp) {
                for (int qq = pp + 1; qq < n; ++qq) {
                    const long double apq = m(pp, qq);
                    if (std::abs(apq) <= 1e-18L * std::sqrt(std::abs(m(pp, pp) * m(qq, qq)))) continue;
                    rotated = true;
                    const long double app = m(pp, pp), aqq = m(qq, qq);
                    const long double tau = (aqq - app) / (2.0L * apq);
                    const long double t = (tau >= 0 ? 1.0L : -1.0L) /
                        (std::abs(tau) + std::hypot(1.0L, tau));
                    const long double c = 1.0L / std::sqrt(1.0L + t * t);
                    const long double sn = t * c;
                    for (int k = 0; k < n; ++k) {
                        const long double mkp = m(k, pp), mkq = m(k, qq);
                        m(k, pp) = c * mkp - sn * mkq;
                        m(k, qq) = sn * mkp + c * mkq;
                    }
                    for (int k = 0; k < n; ++k) {
                        const long double mpk = m(pp, k), mqk = m(qq, k);
                        m(pp, k) = c * mpk - sn * mqk;
                        m(qq, k) = sn * mpk + c * mqk;
                    }
                    for (int k = 0; k < n; ++k) {
                        const long double vkp = vv(k, pp), vkq = vv(k, qq);
                        vv(k, pp) = c * vkp - sn * vkq;
                        vv(k, qq) = sn * vkp + c * vkq;
                    }
                }
            }
            if (!rotated) break;
        }
        std::vector<long double> pwv(static_cast<std::size_t>(n));
        for (int k = 0; k < n; ++k) {
            const long double lam = m(k, k);
            long double sc = 0;  // |v|^T |A| |v| for this eigenvector
            for (int i = 0; i < n; ++i) {
                long double row = 0;
                for (int j = 0; j < n; ++j)
                    row += std::abs(0.5L * (a(i, j) + a(j, i))) * std::abs(vv(j, k));
                sc += std::abs(vv(i, k)) * row;
            }
            long double val;
            if (pw == 0.0L) {
                val = 1.0L;  // A^0 = I, any symmetric A
            } else if (lam < -1e-16L * sc) {
                return 2;
            } else if (lam <= 1e-16L * sc) {
                if (pw < 0.0L) return 2;
                val = 0.0L;  // noise eigenvalue, as in sqrtMat
            } else {
                val = std::pow(lam, pw);
                if (!std::isfinite(val)) return 3;
            }
            pwv[static_cast<std::size_t>(k)] = val;
        }
        P.assign(static_cast<std::size_t>(n) * n, 0.0L);
        for (int i = 0; i < n; ++i)
            for (int j = i; j < n; ++j) {
                long double sum = 0;
                for (int k = 0; k < n; ++k)
                    sum += vv(i, k) * pwv[static_cast<std::size_t>(k)] * vv(j, k);
                if (!std::isfinite(sum)) return 3;
                P[static_cast<std::size_t>(i) * n + j] = sum;
                P[static_cast<std::size_t>(j) * n + i] = sum;
            }
        return 0;
    }

    // General (non-symmetric) sqrtm/logm/powm (round 886).
    // The symmetric routes above keep their graded relative
    // accuracy and stay first choice; these cover the general
    // real case the probe found refused outright (a graded
    // similarity D A D^-1 of a triangular A). Principal branch:
    // no eigenvalue on the negative real axis (sqrt/log) --
    // Denman-Beavers iteration for the square root and inverse
    // scaling-and-squaring on top of it for the logarithm, all
    // in long double, with a residual check before anything is
    // returned: non-convergence (negative/singular spectrum,
    // eigenvalue hugging the branch cut) is a clean error at
    // the parser, never a plausible wrong matrix.
    using MatLD = std::vector<long double>;
    static long double froLD(const MatLD& A) {
        long double mx = 0;
        for (long double v : A) mx = std::max(mx, std::abs(v));
        if (!(mx > 0)) return 0;
        long double s = 0;
        for (long double v : A) { const long double t = v / mx; s += t * t; }
        return mx * std::sqrt(s);
    }
    static MatLD mulLD(const MatLD& A, const MatLD& B, int n) {
        MatLD C(static_cast<std::size_t>(n) * n, 0.0L);
        for (int i = 0; i < n; ++i)
            for (int k = 0; k < n; ++k) {
                const long double aik = A[static_cast<std::size_t>(i) * n + k];
                if (aik == 0) continue;
                for (int j = 0; j < n; ++j)
                    C[static_cast<std::size_t>(i) * n + j] +=
                        aik * B[static_cast<std::size_t>(k) * n + j];
            }
        return C;
    }
    // Inverse by LU with partial pivoting (luMat); false when a
    // pivot is exactly zero or the result is not finite.
    bool invLD(const MatLD& A, int n, MatLD& inv) {
        MatLD L, U;
        std::vector<int> perm;
        luMat(A, n, n, L, U, perm);
        for (int i = 0; i < n; ++i)
            if (U[static_cast<std::size_t>(i) * n + i] == 0) return false;
        inv.assign(static_cast<std::size_t>(n) * n, 0.0L);
        std::vector<long double> y(static_cast<std::size_t>(n));
        for (int col = 0; col < n; ++col) {
            for (int i = 0; i < n; ++i) {
                long double s = (perm[static_cast<std::size_t>(i)] == col) ? 1.0L : 0.0L;
                for (int j = 0; j < i; ++j)
                    s -= L[static_cast<std::size_t>(i) * n + j] * y[static_cast<std::size_t>(j)];
                y[static_cast<std::size_t>(i)] = s;
            }
            for (int i = n - 1; i >= 0; --i) {
                long double s = y[static_cast<std::size_t>(i)];
                for (int j = i + 1; j < n; ++j)
                    s -= U[static_cast<std::size_t>(i) * n + j] *
                         inv[static_cast<std::size_t>(j) * n + col];
                inv[static_cast<std::size_t>(i) * n + col] =
                    s / U[static_cast<std::size_t>(i) * n + i];
            }
        }
        for (long double v : inv) if (!std::isfinite(v)) return false;
        return true;
    }

    // balanceLD(A, n, B, g): Osborne balancing by exact powers
    // of two, B_ij = A_ij g_j/g_i with row and column 1-norms
    // (diagonal excluded) equilibrated. Denman-Beavers is
    // unstable on badly graded non-normal input (the probe's
    // D A D^-1 with D spanning 1e+-8 diverged); balancing
    // undoes the grading first, as in the eigenvalue route.
    // A function f(B) unscales as f(A)_ij = f(B)_ij g_i/g_j.
    static void balanceLD(const MatLD& A, int n, MatLD& B,
                          std::vector<long double>& g) {
        B = A;
        g.assign(static_cast<std::size_t>(n), 1.0L);
        auto b = [&](int i, int j) -> long double& {
            return B[static_cast<std::size_t>(i) * n + j];
        };
        for (int sweep = 0; sweep < 100; ++sweep) {
            bool changed = false;
            for (int i = 0; i < n; ++i) {
                long double r = 0, c = 0;
                for (int j = 0; j < n; ++j) {
                    if (j == i) continue;
                    r += std::abs(b(i, j));
                    c += std::abs(b(j, i));
                }
                int e = 0;
                if (r > 0 && c > 0) {
                    std::frexp(std::sqrt(r / c), &e);  // nearest pow2-ish
                } else if (r > 0 || c > 0) {
                    // One-sided grading (round 890): a triangular
                    // D A D^-1 has a zero off-diagonal row or
                    // column norm, so the Osborne ratio above
                    // never fires and the grading survives into
                    // Denman-Beavers (logm then needs ~log2 of
                    // the grading in square roots and refuses).
                    // Scale the lone norm toward the diagonal
                    // scale, but only under extreme grading
                    // (> 2^20), so moderate input keeps the
                    // exact old path.
                    const long double t =
                        std::max(1.0L, std::abs(b(i, i)));
                    const long double ratio =
                        (c == 0) ? r / t : t / c;
                    if (ratio <= 1048576.0L &&
                        ratio >= 1.0L / 1048576.0L)
                        continue;
                    std::frexp(ratio, &e);
                } else {
                    continue;
                }
                if (e == 0) continue;
                const long double f = std::ldexp(1.0L, e);
                for (int j = 0; j < n; ++j) {
                    if (j != i) { b(i, j) /= f; b(j, i) *= f; }
                }
                g[static_cast<std::size_t>(i)] *= f;
                changed = true;
            }
            if (!changed) break;
        }
    }
    static void unscaleLD(MatLD& F, int n,
                          const std::vector<long double>& g) {
        // Round 890: under extreme grading, rounding noise in
        // the balanced variables (~1e-20 relative, e.g. in a
        // structural zero filled by pivoting) is amplified by
        // g_i/g_j into a plausible wrong entry; snap entries
        // below 1e-17 of the balanced max to zero first.
        long double gmax = 0, gmin = 0, fmax = 0;
        for (long double v : g) {
            gmax = std::max(gmax, v);
            gmin = gmin == 0 ? v : std::min(gmin, v);
        }
        for (long double v : F) fmax = std::max(fmax, std::abs(v));
        const bool extreme = gmin > 0 && gmax / gmin > 1048576.0L;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                long double& v = F[static_cast<std::size_t>(i) * n + j];
                if (extreme && std::abs(v) <= 1e-17L * fmax) v = 0;
                v *= g[static_cast<std::size_t>(i)] / g[static_cast<std::size_t>(j)];
            }
    }
    // balanceGeoLD(A, n, B, g): geometric balancing (round
    // 890 fallback). Osborne equilibration is local: on a
    // graded triangular chain it stops with ~sqrt of the
    // grading still in B, and the expm residual check then
    // refuses a logarithm that exists. Here log g is the
    // least-squares solution of u_j - u_i = t - log|A_ij|
    // over the off-diagonal nonzeros (t = mean log|diag|),
    // rounded to exact powers of two, so every off-diagonal
    // entry of B lands near the diagonal scale at once.
    void balanceGeoLD(const MatLD& A, int n, MatLD& B,
                             std::vector<long double>& g) {
        long double t = 0;
        int td = 0;
        for (int i = 0; i < n; ++i) {
            const long double d = A[static_cast<std::size_t>(i) * n + i];
            if (d != 0) { t += std::log(std::abs(d)); ++td; }
        }
        if (td) t /= td;
        MatLD L(static_cast<std::size_t>(n) * n, 0.0L);
        std::vector<long double> rhs(static_cast<std::size_t>(n), 0.0L);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                if (i == j) continue;
                const long double a = A[static_cast<std::size_t>(i) * n + j];
                if (a == 0) continue;
                const long double w = t - std::log(std::abs(a));
                L[static_cast<std::size_t>(i) * n + i] += 1;
                L[static_cast<std::size_t>(j) * n + j] += 1;
                L[static_cast<std::size_t>(i) * n + j] -= 1;
                L[static_cast<std::size_t>(j) * n + i] -= 1;
                rhs[static_cast<std::size_t>(i)] -= w;
                rhs[static_cast<std::size_t>(j)] += w;
            }
        for (int i = 0; i < n; ++i)
            L[static_cast<std::size_t>(i) * n + i] += 1e-12L;
        MatLD Li;
        std::vector<long double> u(static_cast<std::size_t>(n), 0.0L);
        if (invLD(L, n, Li))
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j)
                    u[static_cast<std::size_t>(i)] +=
                        Li[static_cast<std::size_t>(i) * n + j] *
                        rhs[static_cast<std::size_t>(j)];
        g.assign(static_cast<std::size_t>(n), 1.0L);
        for (int i = 0; i < n; ++i)
            g[static_cast<std::size_t>(i)] = std::ldexp(
                1.0L, static_cast<int>(std::llround(
                          u[static_cast<std::size_t>(i)] / std::log(2.0L))));
        B = A;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (i != j)
                    B[static_cast<std::size_t>(i) * n + j] *=
                        g[static_cast<std::size_t>(j)] / g[static_cast<std::size_t>(i)];
    }
    // genSqrtMat(A, n, S): principal square root of a general
    // real matrix by scaled Denman-Beavers: prescale A by its
    // Frobenius norm (sqrt(A) = sqrt(s) sqrt(A/s), so huge or
    // tiny spectra neither overflow nor underflow the
    // iteration), Y0 = A/s, Z0 = I, Y <- (Y + Z^-1)/2,
    // Z <- (Z + Y^-1)/2. Quadratic convergence when no
    // eigenvalue lies on the negative real axis; the residual
    // ||S S - A||_F <= 1e-13 max(1, ||A||_F) is verified
    // before returning 0. Return 2 on non-convergence /
    // singular / residual failure.
    int genSqrtMatMode(const MatLD& Ain, int n, MatLD& S, bool geo) {
        const long double s = froLD(Ain);
        if (!(s > 0)) {  // zero matrix: root is zero
            S.assign(static_cast<std::size_t>(n) * n, 0.0L);
            return 0;
        }
        MatLD Ab;
        std::vector<long double> g;
        if (geo) balanceGeoLD(Ain, n, Ab, g);
        else balanceLD(Ain, n, Ab, g);
        const long double sb = froLD(Ab);
        MatLD Y(Ab.size()), Z(static_cast<std::size_t>(n) * n, 0.0L);
        for (std::size_t t = 0; t < Ab.size(); ++t) Y[t] = Ab[t] / sb;
        for (int i = 0; i < n; ++i) Z[static_cast<std::size_t>(i) * n + i] = 1.0L;
        bool ok = false;
        for (int it = 0; it < 100; ++it) {
            MatLD Zi, Yi;
            if (!invLD(Z, n, Zi) || !invLD(Y, n, Yi)) return 2;
            MatLD Yn(Y.size()), Zn(Z.size());
            long double diff = 0;
            for (std::size_t t = 0; t < Y.size(); ++t) {
                Yn[t] = 0.5L * (Y[t] + Zi[t]);
                Zn[t] = 0.5L * (Z[t] + Yi[t]);
                diff = std::max(diff, std::abs(Yn[t] - Y[t]));
            }
            Y = Yn; Z = Zn;
            if (!std::isfinite(froLD(Y))) return 2;
            if (diff <= 1e-18L * std::max(1.0L, froLD(Y))) { ok = true; break; }
        }
        if (!ok) return 2;
        const long double rs = std::sqrt(sb);
        S.assign(Y.size(), 0.0L);
        for (std::size_t t = 0; t < Y.size(); ++t) S[t] = Y[t] * rs;
        // Residual in the balanced variables (round 890, as
        // in genLogMat): in the original graded variables
        // S S cancels entries ~1e16 down to 0, below long
        // double resolution, and the check refuses a root
        // that is exact at balanced scale.
        MatLD R = mulLD(S, S, n);
        for (std::size_t t = 0; t < R.size(); ++t) R[t] -= Ab[t];
        if (!(froLD(R) <= 1e-13L * std::max(1.0L, sb))) return 2;
        unscaleLD(S, n, g);
        return 0;
    }
    // genLogMat(A, n, L): principal logarithm of a general
    // real matrix by inverse scaling-and-squaring: take
    // Denman-Beavers square roots until ||B - I||_F <= 0.25
    // (B = A^(1/2^k)), then log(B) = 2 atanh((B-I)(B+I)^-1)
    // by its Taylor series (||X|| <= ~0.14 there, so terms
    // fall by ~50x) and L = 2^k log(B). Return 2 when a root
    // fails (negative/singular spectrum) or k runs away.
    int genLogMatMode(const MatLD& Ain, int n, MatLD& L, bool geo) {
        MatLD B;
        std::vector<long double> g;
        if (geo) balanceGeoLD(Ain, n, B, g);
        else balanceLD(Ain, n, B, g);
        const MatLD Abal = B;  // balanced A, for the residual
        int k = 0;
        for (;;) {
            MatLD D = B;
            for (int i = 0; i < n; ++i) D[static_cast<std::size_t>(i) * n + i] -= 1.0L;
            if (froLD(D) <= 0.25L) break;
            if (k >= 60) return 2;
            MatLD Bn;
            if (genSqrtMat(B, n, Bn) != 0) return 2;
            B = Bn; ++k;
        }
        MatLD BmI = B, BpI = B;
        for (int i = 0; i < n; ++i) {
            BmI[static_cast<std::size_t>(i) * n + i] -= 1.0L;
            BpI[static_cast<std::size_t>(i) * n + i] += 1.0L;
        }
        MatLD BpIi;
        if (!invLD(BpI, n, BpIi)) return 2;
        const MatLD X = mulLD(BmI, BpIi, n);
        const MatLD X2 = mulLD(X, X, n);
        MatLD term = X, sum = X;
        for (int m = 1; m < 100; ++m) {
            term = mulLD(term, X2, n);
            const long double w = 1.0L / (2 * m + 1);
            long double mx = 0;
            for (std::size_t t = 0; t < sum.size(); ++t) {
                sum[t] += w * term[t];
                mx = std::max(mx, std::abs(w * term[t]));
            }
            if (mx <= 1e-19L * std::max(1.0L, froLD(sum))) break;
        }
        const long double scale = std::ldexp(2.0L, k);
        L.assign(sum.size(), 0.0L);
        for (std::size_t t = 0; t < sum.size(); ++t) L[t] = scale * sum[t];
        // Residual check, as in genSqrtMat: exp(L) must give A
        // back, else this is a clean error, not a plausible
        // wrong logarithm. Checked in the balanced variables
        // (round 890): exp of the unscaled graded L through
        // the double expm route cannot certify anything at
        // grading 2^60, while the balanced identity is the
        // same statement at sane scale.
        {
            MatLD E;
            if (!expmLD(L, n, E)) return 2;
            for (std::size_t t = 0; t < E.size(); ++t) E[t] -= Abal[t];
            if (!(froLD(E) <= 1e-9L * std::max(1.0L, froLD(Abal))))
                return 2;
        }
        unscaleLD(L, n, g);
        for (long double v : L) if (!std::isfinite(v)) return 2;
        return 0;
    }
    // Retry wrappers (round 890): the Osborne-balanced route
    // first (byte-identical old successes), geometric
    // balancing only when that refuses.
    int genSqrtMat(const MatLD& Ain, int n, MatLD& S) {
        const int rc = genSqrtMatMode(Ain, n, S, false);
        return rc == 0 ? 0 : genSqrtMatMode(Ain, n, S, true);
    }
    int genLogMat(const MatLD& Ain, int n, MatLD& L) {
        const int rc = genLogMatMode(Ain, n, L, false);
        return rc == 0 ? 0 : genLogMatMode(Ain, n, L, true);
    }
    // genPowMat(A, n, p, P): A^p for a general real matrix.
    // Integer p by binary powering (inverse first for p < 0,
    // so negative-spectrum input works there); otherwise
    // exp(p log A) column by column through odeSysLinSolve,
    // the expm route. Return 2 on failure, 3 on overflow.
    int genPowMat(const std::vector<double>& Ain, int n, long double p,
                  MatLD& P) {
        MatLD A(Ain.begin(), Ain.end());
        if (p == std::floor(p) && std::abs(p) <= 1024.0L) {
            long long e = static_cast<long long>(p);
            MatLD base = A;
            if (e < 0) {
                if (!invLD(A, n, base)) return 2;
                e = -e;
            }
            P.assign(static_cast<std::size_t>(n) * n, 0.0L);
            for (int i = 0; i < n; ++i) P[static_cast<std::size_t>(i) * n + i] = 1.0L;
            while (e > 0) {
                if (e & 1LL) P = mulLD(P, base, n);
                e >>= 1LL;
                if (e) base = mulLD(base, base, n);
                if (!std::isfinite(froLD(P)) || !std::isfinite(froLD(base)))
                    return 3;
            }
            return 0;
        }
        MatLD Lg;
        if (genLogMat(A, n, Lg) != 0) return 2;
        // Round 890: under extreme grading the unscaled p*log A
        // defeats the double expm route even when the logarithm
        // itself is now exact; exponentiate the balanced
        // similarity and unscale. Moderate input keeps the
        // exact old path.
        {
            MatLD Lb;
            std::vector<long double> g;
            balanceGeoLD(Lg, n, Lb, g);
            long double gmax = 0, gmin = 0;
            for (long double v : g) {
                gmax = std::max(gmax, v);
                gmin = gmin == 0 ? v : std::min(gmin, v);
            }
            if (gmin > 0 && gmax / gmin > 1048576.0L) {
                MatLD Mld(Lb.size());
                for (std::size_t t = 0; t < Lb.size(); ++t)
                    Mld[t] = p * Lb[t];
                if (!expmLD(Mld, n, P)) return 3;
                unscaleLD(P, n, g);
                for (long double v : P)
                    if (!std::isfinite(v)) return 3;
                return 0;
            }
        }
        std::vector<double> M(Lg.size());
        for (std::size_t t = 0; t < Lg.size(); ++t) {
            const long double v = p * Lg[t];
            if (!std::isfinite(v) || std::abs(v) > 1e300L) return 3;
            M[t] = static_cast<double>(v);
        }
        P.assign(static_cast<std::size_t>(n) * n, 0.0L);
        for (int j = 0; j < n; ++j) {
            std::vector<long double> ej(static_cast<std::size_t>(n), 0.0L);
            ej[static_cast<std::size_t>(j)] = 1.0L;
            try {
                const std::vector<long double> col =
                    odeSysLinSolve(M, n, 0.0L, ej, 1.0L);
                for (int i = 0; i < n; ++i)
                    P[static_cast<std::size_t>(i) * n + j] = col[static_cast<std::size_t>(i)];
            } catch (const std::runtime_error&) {
                return 3;
            }
        }
        for (long double v : P) if (!std::isfinite(v)) return 3;
        return 0;
    }

    // expmLD(M, m, E): exp(M) column by column through
    // odeSysLinSolve (the expm route); false on overflow or
    // non-finite entries. Round 893: under extreme grading
    // (a similarity D A D^-1 with D spanning 1e+-10) the
    // scaling-and-squaring route silently lost 13-71% --
    // the huge entries force ~33 squarings and the small
    // ones drown. Geometric balancing (exact powers of two,
    // balanceGeoLD) undoes the grading first and
    // exp(M)_ij = exp(B)_ij g_i/g_j unscales exactly, as in
    // sqrtm/logm (rounds 890-892). Below the 2^20 grading
    // trigger the old path is byte-identical. This also
    // fixes the general trig family, whose block expm
    // inherits the grading (sinm of a graded rotation used
    // to refuse cleanly on its residual).
    bool expmLD(const MatLD& M, int m, MatLD& E) {
        MatLD B;
        std::vector<long double> g;
        balanceGeoLD(M, m, B, g);
        long double gmax = 0, gmin = 0;
        for (long double v : g) {
            gmax = std::max(gmax, v);
            gmin = gmin == 0 ? v : std::min(gmin, v);
        }
        const bool extreme = gmin > 0 && gmax / gmin > 1048576.0L;
        const MatLD& src = extreme ? B : M;
        std::vector<double> Md(src.size());
        for (std::size_t t = 0; t < src.size(); ++t) {
            if (!std::isfinite(src[t]) || std::abs(src[t]) > 1e300L)
                return false;
            Md[t] = static_cast<double>(src[t]);
        }
        E.assign(M.size(), 0.0L);
        for (int j = 0; j < m; ++j) {
            std::vector<long double> ej(static_cast<std::size_t>(m), 0.0L);
            ej[static_cast<std::size_t>(j)] = 1.0L;
            try {
                const std::vector<long double> col =
                    odeSysLinSolve(Md, m, 0.0L, ej, 1.0L);
                for (int i = 0; i < m; ++i)
                    E[static_cast<std::size_t>(i) * m + j] =
                        col[static_cast<std::size_t>(i)];
            } catch (const std::runtime_error&) {
                return false;
            }
        }
        if (extreme) unscaleLD(E, m, g);
        for (long double v : E) if (!std::isfinite(v)) return false;
        return true;
    }
    // expmEntryMat(Ain, n, ii, jj, out): single entry
    // (ii, jj) (0-based) of exp(A), the parser's expm route.
    // Entry-wise, not whole-matrix: expm(diag(1000,0),2,2)=1
    // must survive the overflowing sibling entry. Same
    // balancing as expmLD under extreme grading; below the
    // trigger the old direct column solve, byte-identical.
    // False on overflow / non-finite.
    bool expmEntryMat(const std::vector<double>& Ain, int n,
                      int ii, int jj, long double& out) {
        const MatLD A(Ain.begin(), Ain.end());
        MatLD B;
        std::vector<long double> g;
        balanceGeoLD(A, n, B, g);
        long double gmax = 0, gmin = 0;
        for (long double v : g) {
            gmax = std::max(gmax, v);
            gmin = gmin == 0 ? v : std::min(gmin, v);
        }
        std::vector<long double> ej(static_cast<std::size_t>(n), 0.0L);
        ej[static_cast<std::size_t>(jj)] = 1.0L;
        try {
            if (!(gmin > 0 && gmax / gmin > 1048576.0L)) {
                out = odeSysLinSolve(Ain, n, 0.0L, ej, 1.0L)
                          [static_cast<std::size_t>(ii)];
                return std::isfinite(out);
            }
            std::vector<double> Bd(B.size());
            for (std::size_t t = 0; t < B.size(); ++t) {
                if (!std::isfinite(B[t]) || std::abs(B[t]) > 1e300L)
                    return false;
                Bd[t] = static_cast<double>(B[t]);
            }
            const std::vector<long double> col =
                odeSysLinSolve(Bd, n, 0.0L, ej, 1.0L);
            long double cmax = 0;
            for (long double v : col) cmax = std::max(cmax, std::abs(v));
            long double v = col[static_cast<std::size_t>(ii)];
            // Snap balanced-scale noise before unscaling, as
            // unscaleLD does (round 890).
            if (std::abs(v) <= 1e-17L * cmax) v = 0;
            out = v * g[static_cast<std::size_t>(ii)] /
                  g[static_cast<std::size_t>(jj)];
            return std::isfinite(out);
        } catch (const std::runtime_error&) {
            return false;
        }
    }
    // sinCosLD / sinhCoshLD(A, n, S, C): (sin, cos) resp.
    // (sinh, cosh) of a general real matrix by the real block
    // trick exp([[0,A],[-A,0]]) = [[cos A, sin A],[-sin A,
    // cos A]] resp. exp([[0,A],[A,0]]) = [[cosh A, sinh A],
    // [sinh A, cosh A]], residual-verified (sin^2+cos^2 = I
    // resp. cosh^2-sinh^2 = I, block structure). Return 0 ok,
    // 3 overflow, 9 residual failure.
    int sinCosLD(const MatLD& A, int n, MatLD& S, MatLD& C,
                 bool hyperbolic) {
        const int m = 2 * n;
        MatLD B(static_cast<std::size_t>(m) * m, 0.0L);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                const long double v = A[static_cast<std::size_t>(i) * n + j];
                B[static_cast<std::size_t>(i) * m + (n + j)] = v;
                B[static_cast<std::size_t>(n + i) * m + j] =
                    hyperbolic ? v : -v;
            }
        MatLD E;
        if (!expmLD(B, m, E)) return 3;
        S.assign(static_cast<std::size_t>(n) * n, 0.0L);
        C.assign(static_cast<std::size_t>(n) * n, 0.0L);
        long double structErr = 0;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                const long double c = E[static_cast<std::size_t>(i) * m + j];
                const long double s =
                    E[static_cast<std::size_t>(i) * m + (n + j)];
                C[static_cast<std::size_t>(i) * n + j] = c;
                S[static_cast<std::size_t>(i) * n + j] = s;
                structErr = std::max(structErr, std::abs(
                    E[static_cast<std::size_t>(n + i) * m + (n + j)] - c));
                structErr = std::max(structErr, std::abs(
                    E[static_cast<std::size_t>(n + i) * m + j] -
                    (hyperbolic ? s : -s)));
            }
        MatLD R = mulLD(C, C, n);
        const MatLD S2 = mulLD(S, S, n);
        for (std::size_t t = 0; t < R.size(); ++t)
            R[t] += hyperbolic ? -S2[t] : S2[t];
        for (int i = 0; i < n; ++i)
            R[static_cast<std::size_t>(i) * n + i] -= 1.0L;
        const long double scale =
            std::max(1.0L, froLD(S) * froLD(S) + froLD(C) * froLD(C));
        if (!(froLD(R) <= 1e-9L * scale)) return 9;
        if (!(structErr <= 1e-9L * std::sqrt(scale))) return 9;
        return 0;
    }
    // asinhLD / atanhLD / acoshLD(A, n, F): principal inverse
    // hyperbolic functions of a general real matrix on the
    // r886 machinery: asinh(A) = log(A + sqrt(A^2+I)),
    // atanh(A) = log((I+A)(I-A)^-1)/2, acosh(A) = log(A +
    // sqrt(A-I) sqrt(A+I)) with the residual cosh(F) = A
    // verified (branch check). Return 0 ok, 2 failure (no
    // real principal value, pole, or graded divergence --
    // the caller maps it to a clean error).
    int asinhLD(const MatLD& A, int n, MatLD& F) {
        MatLD A2 = mulLD(A, A, n);
        for (int i = 0; i < n; ++i)
            A2[static_cast<std::size_t>(i) * n + i] += 1.0L;
        MatLD Sq;
        if (genSqrtMat(A2, n, Sq) != 0) return 2;
        MatLD T = A;
        for (std::size_t t = 0; t < T.size(); ++t) T[t] += Sq[t];
        return genLogMat(T, n, F) == 0 ? 0 : 2;
    }
    int atanhLD(const MatLD& A, int n, MatLD& F) {
        MatLD IpA = A, ImA(A.size());
        for (std::size_t t = 0; t < A.size(); ++t) ImA[t] = -A[t];
        for (int i = 0; i < n; ++i) {
            IpA[static_cast<std::size_t>(i) * n + i] += 1.0L;
            ImA[static_cast<std::size_t>(i) * n + i] += 1.0L;
        }
        MatLD ImAi;
        if (!invLD(ImA, n, ImAi)) return 2;
        MatLD L;
        if (genLogMat(mulLD(IpA, ImAi, n), n, L) != 0) return 2;
        F.assign(L.size(), 0.0L);
        for (std::size_t t = 0; t < L.size(); ++t) F[t] = 0.5L * L[t];
        return 0;
    }
    int acoshLD(const MatLD& A, int n, MatLD& F) {
        MatLD AmI = A, ApI = A;
        for (int i = 0; i < n; ++i) {
            AmI[static_cast<std::size_t>(i) * n + i] -= 1.0L;
            ApI[static_cast<std::size_t>(i) * n + i] += 1.0L;
        }
        MatLD S1, S2;
        if (genSqrtMat(AmI, n, S1) != 0) return 2;
        if (genSqrtMat(ApI, n, S2) != 0) return 2;
        MatLD T = A;
        const MatLD P = mulLD(S1, S2, n);
        for (std::size_t t = 0; t < T.size(); ++t) T[t] += P[t];
        if (genLogMat(T, n, F) != 0) return 2;
        MatLD Sh, Ch;
        if (sinCosLD(F, n, Sh, Ch, true) != 0) return 2;
        for (std::size_t t = 0; t < Ch.size(); ++t) Ch[t] -= A[t];
        if (!(froLD(Ch) <= 1e-8L * std::max(1.0L, froLD(A))))
            return 2;
        return 0;
    }
    // genTrigMat(A, n, kind, F): the trigMat kinds of a
    // general (non-symmetric) real matrix (item 6,
    // refinement; closes the r886 declared debt). sin/cos
    // and sinh/cosh by the block trick, tan/sec/csc/cot and
    // tanh/sech/csch/coth as products with the inverse
    // (singular denominator = pole), asinh/acosh/atanh by
    // the log/sqrt identities, asin/acos/atan through the
    // real block representation of iA: asinh(iA) = i asin(A)
    // and atanh(iA) = i atan(A), so asin(A) resp. atan(A) is
    // the imaginary block Y of asinh/atanh([[0,-A],[A,0]]),
    // accepted only when the real block X vanishes (else
    // the principal value is not a real matrix); acos =
    // pi/2 I - asin. Trigonometric kinds refuse ||A||_F >
    // 1e9 (phase no longer resolved through the expm
    // scaling). Return codes as trigMat, plus 9 = no real
    // principal value / unresolved; never 1.
    int genTrigMat(const std::vector<double>& Ain, int n,
                   int kind, std::vector<long double>& F) {
        const MatLD A(Ain.begin(), Ain.end());
        MatLD S, C, inv;
        if (kind <= 5 || kind >= 12) {
            const bool hyp = kind == 2 || kind == 3 ||
                kind == 5 || kind >= 15;
            // Round 893: under extreme grading work in the
            // balanced similarity throughout (phase guard,
            // block expm and pole guard all read the
            // balanced scale; the result unscales exactly).
            // Below the 2^20 trigger the old path stands.
            MatLD Ab;
            std::vector<long double> g;
            balanceGeoLD(A, n, Ab, g);
            long double gmax = 0, gmin = 0;
            for (long double v : g) {
                gmax = std::max(gmax, v);
                gmin = gmin == 0 ? v : std::min(gmin, v);
            }
            const bool extreme =
                gmin > 0 && gmax / gmin > 1048576.0L;
            const MatLD& src = extreme ? Ab : A;
            if (!hyp && froLD(src) > 1e9L)
                return kind == 4 ? 4 : kind >= 12 ? 8 : 9;
            const int rc = sinCosLD(src, n, S, C, hyp);
            if (rc != 0) return rc;
            auto finish = [&](int code) {
                if (code == 0 && extreme) unscaleLD(F, n, g);
                return code;
            };
            // Near-pole guard, mirroring the symmetric
            // route's 1e-15 pole distance: a denominator
            // with ||D|| ||D^-1|| > 1e15 is an intended
            // pole (e.g. cos of the double nearest pi/2),
            // refused instead of returning ~1e16 noise.
            auto invPole = [&](const MatLD& D, MatLD& Di) {
                return invLD(D, n, Di) &&
                    froLD(D) * froLD(Di) <= 1e15L;
            };
            switch (kind) {
                case 0: case 2: F = S; return finish(0);
                case 1: case 3: F = C; return finish(0);
                case 4:  // tan = sin cos^-1
                    if (!invPole(C, inv)) return 4;
                    F = mulLD(S, inv, n); return finish(0);
                case 5:  // tanh = sinh cosh^-1
                    if (!invPole(C, inv)) return 9;
                    F = mulLD(S, inv, n); return finish(0);
                case 12: case 15:  // sec / sech
                    if (!invPole(C, F)) return kind == 12 ? 8 : 9;
                    return finish(0);
                case 13: case 16:  // csc / csch
                    if (!invPole(S, F)) return 8;
                    return finish(0);
                default:  // cot / coth
                    if (!invPole(S, inv)) return 8;
                    F = mulLD(C, inv, n); return finish(0);
            }
        }
        if (kind == 9) return asinhLD(A, n, F) == 0 ? 0 : 9;
        if (kind == 10) return acoshLD(A, n, F) == 0 ? 0 : 9;
        if (kind == 11) return atanhLD(A, n, F) == 0 ? 0 : 9;
        // asin (6), acos (7), atan (8) via the iA block.
        const int m = 2 * n;
        MatLD B(static_cast<std::size_t>(m) * m, 0.0L);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                const long double v = A[static_cast<std::size_t>(i) * n + j];
                B[static_cast<std::size_t>(i) * m + (n + j)] = -v;
                B[static_cast<std::size_t>(n + i) * m + j] = v;
            }
        MatLD G;
        const int rc = kind == 8 ? atanhLD(B, m, G)
                                 : asinhLD(B, m, G);
        if (rc != 0) return 9;
        MatLD X(static_cast<std::size_t>(n) * n, 0.0L);
        MatLD Y(static_cast<std::size_t>(n) * n, 0.0L);
        long double structErr = 0;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                const long double x = G[static_cast<std::size_t>(i) * m + j];
                const long double y =
                    G[static_cast<std::size_t>(n + i) * m + j];
                X[static_cast<std::size_t>(i) * n + j] = x;
                Y[static_cast<std::size_t>(i) * n + j] = y;
                structErr = std::max(structErr, std::abs(
                    G[static_cast<std::size_t>(n + i) * m + (n + j)] - x));
                structErr = std::max(structErr, std::abs(
                    G[static_cast<std::size_t>(i) * m + (n + j)] + y));
            }
        const long double scale = std::max(1.0L, froLD(Y));
        if (!(structErr <= 1e-9L * scale)) return 9;
        if (!(froLD(X) <= 1e-9L * scale)) return 9;
        F = Y;
        if (kind == 7) {
            const long double halfPi = std::acos(-1.0L) / 2.0L;
            for (std::size_t t = 0; t < F.size(); ++t) F[t] = -F[t];
            for (int i = 0; i < n; ++i)
                F[static_cast<std::size_t>(i) * n + i] += halfPi;
        }
        return 0;
    }

    // trigMat(A, n, kind, F): sine (kind 0), cosine (1),
    // hyperbolic sine (2), hyperbolic cosine (3), tangent
    // (4), hyperbolic tangent (5), arcsine (6), arccosine
    // (7), arctangent (8), inverse hyperbolic sine (9),
    // inverse hyperbolic cosine (10) or inverse hyperbolic
    // tangent (11), secant (12), cosecant (13),
    // cotangent (14), hyperbolic secant (15), hyperbolic
    // cosecant (16) or hyperbolic cotangent (17) of a
    // symmetric n x n
    // matrix (item 6, refinement),
    // F = sin(A) = A - A^3/3! + ..., cos(A) = I - A^2/2!
    // + ..., sinh(A) = A + A^3/3! + ..., cosh(A) = I +
    // A^2/2! + ..., tan(A) = sin(A) cos(A)^-1 or
    // tanh(A) = sinh(A) cosh(A)^-1, asin(A)/acos(A)/
    // atan(A) and asinh(A)/acosh(A)/atanh(A) the principal
    // inverse functions (eigenvalue wise), row-major,
    // the sisters of
    // sqrtMat/logMat/powMat. Same cyclic Jacobi in long
    // double with the relative Demmel-Veselic criterion,
    // F = V diag(f(lambda_k)) V^T, so graded input (D S D
    // spanning many decades) keeps its small eigenvalues
    // resolved at their own scale: sin/sinh of a tiny
    // graded eigenvalue stays tiny instead of being
    // swamped by eps*||A||. Unlike sqrtMat/logMat/powMat
    // there is no sign restriction: sin/cos/sinh/cosh/tanh
    // give a real symmetric F for any symmetric A
    // (indefinite, singular), with sin^2(A) + cos^2(A) = I,
    // cosh^2(A) - sinh^2(A) = I, cosh(A) +/- sinh(A) =
    // exp(+/-A) and tanh saturating to +/-1 on huge
    // eigenvalues without overflow. tan is the exception:
    // it has poles at lambda = pi/2 + k*pi, so an
    // eigenvalue within 1e-15 of a pole (the double nearest
    // pi/2 is ~6e-17 away, so an intended pole is caught)
    // or with |lambda| > 1e15 (phase no longer resolved at
    // long double spacing) returns 4. asin/acos need the
    // spectrum in [-1,1]: an eigenvalue beyond 1+1e-15 in
    // magnitude returns 5, an overshoot within that (Jacobi
    // noise on an intended endpoint) is clamped to +-1;
    // near the endpoints asin/acos are ill conditioned
    // (derivative blows up), so an eigenvalue 1-delta
    // carries an inherent ~sqrt(2*delta) uncertainty.
    // atan needs no restriction and saturates to +-pi/2.
    // asinh likewise needs no restriction (odd, grows
    // like log(2|lambda|), so 1e300 maps to ~691.47).
    // acosh needs the spectrum >= 1: an eigenvalue below
    // 1-1e-15 returns 6, an undershoot within that
    // (Jacobi noise on an intended 1) is clamped to 1;
    // the result is PSD, cosh(acosh(A)) = A, and near 1
    // it is ill conditioned like asin at its endpoints.
    // atanh needs the spectrum in (-1,1), poles at +-1:
    // an eigenvalue with |lambda| >= 1 returns 7 (no
    // clamping at a pole); near the poles atanh is ill
    // conditioned, so an eigenvalue 1-delta carries an
    // inherent ~delta_lambda/(2*delta) uncertainty.
    // sec = cos^-1 has the tan poles pi/2 + k*pi, csc =
    // sin^-1 and cot = cos/sin have poles at k*pi: an
    // eigenvalue within 1e-15 of a pole (|cos| resp.
    // |sin| that small) or beyond 1e15 in magnitude
    // (phase unresolved) returns 8. sech = cosh^-1 is
    // unrestricted and decays to 0, computed as
    // 2*exp(-|lambda|)/(1+exp(-2|lambda|)) so a huge
    // eigenvalue underflows cleanly instead of cosh
    // overflowing; csch = sinh^-1 and coth = cosh/sinh
    // have their only pole at lambda = 0 (exact zero
    // returns 8; a tiny nonzero eigenvalue is legitimately
    // huge), csch likewise via the exp form for large
    // |lambda|, coth = 1/tanh saturating to +-1.
    // Asymmetry beyond a
    // relative tolerance falls to genTrigMat (general real
    // matrix, block/log identities, residual-verified) and
    // overflow of
    // sinh/cosh of a large eigenvalue (or of the
    // reconstruction) returns 3 -- all clean errors at the
    // parser, never inf.
    // Eigenvalues are fed to the long double functions,
    // whose argument reduction keeps full precision far
    // beyond the double input range.
    int trigMat(const std::vector<double>& Ain, int n,
                int kind, std::vector<long double>& F) {
        auto a = [&](int i, int j) -> long double {
            return Ain[static_cast<std::size_t>(i) * n + j];
        };
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                const long double d = std::abs(a(i, j) - a(j, i));
                const long double sc = std::max(std::abs(a(i, j)), std::abs(a(j, i)));
                if (!(d <= 1e-12L * sc))
                    return genTrigMat(Ain, n, kind, F);
            }
        std::vector<long double> M(Ain.begin(), Ain.end());
        std::vector<long double> V(static_cast<std::size_t>(n) * n, 0.0L);
        for (int i = 0; i < n; ++i) V[static_cast<std::size_t>(i) * n + i] = 1.0L;
        auto m = [&](int i, int j) -> long double& { return M[static_cast<std::size_t>(i) * n + j]; };
        auto vv = [&](int i, int j) -> long double& { return V[static_cast<std::size_t>(i) * n + j]; };
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                const long double avg = (m(i, j) + m(j, i)) * 0.5L;
                m(i, j) = avg; m(j, i) = avg;
            }
        for (int sweep = 0; sweep < 100; ++sweep) {
            bool rotated = false;
            for (int pp = 0; pp < n; ++pp) {
                for (int qq = pp + 1; qq < n; ++qq) {
                    const long double apq = m(pp, qq);
                    if (std::abs(apq) <= 1e-18L * std::sqrt(std::abs(m(pp, pp) * m(qq, qq)))) continue;
                    rotated = true;
                    const long double app = m(pp, pp), aqq = m(qq, qq);
                    const long double tau = (aqq - app) / (2.0L * apq);
                    const long double t = (tau >= 0 ? 1.0L : -1.0L) /
                        (std::abs(tau) + std::hypot(1.0L, tau));
                    const long double c = 1.0L / std::sqrt(1.0L + t * t);
                    const long double sn = t * c;
                    for (int k = 0; k < n; ++k) {
                        const long double mkp = m(k, pp), mkq = m(k, qq);
                        m(k, pp) = c * mkp - sn * mkq;
                        m(k, qq) = sn * mkp + c * mkq;
                    }
                    for (int k = 0; k < n; ++k) {
                        const long double mpk = m(pp, k), mqk = m(qq, k);
                        m(pp, k) = c * mpk - sn * mqk;
                        m(qq, k) = sn * mpk + c * mqk;
                    }
                    for (int k = 0; k < n; ++k) {
                        const long double vkp = vv(k, pp), vkq = vv(k, qq);
                        vv(k, pp) = c * vkp - sn * vkq;
                        vv(k, qq) = sn * vkp + c * vkq;
                    }
                }
            }
            if (!rotated) break;
        }
        std::vector<long double> fv(static_cast<std::size_t>(n));
        for (int k = 0; k < n; ++k) {
            const long double lam = m(k, k);
            long double lamc = lam;
            if (kind == 6 || kind == 7) {
                if (std::abs(lam) > 1.0L + 1e-15L) return 5;
                lamc = std::max(-1.0L, std::min(1.0L, lam));
            }
            if (kind == 10) {
                if (lam < 1.0L - 1e-15L) return 6;
                lamc = std::max(1.0L, lam);
            }
            if (kind == 11 && std::abs(lam) >= 1.0L) return 7;
            if (kind >= 12 && kind <= 14) {
                if (std::abs(lam) > 1e15L) return 8;
                const long double d = kind == 12
                    ? std::abs(std::cos(lam))
                    : std::abs(std::sin(lam));
                if (d <= 1e-15L) return 8;
            }
            if ((kind == 16 || kind == 17) && lam == 0.0L)
                return 8;
            if (kind == 4) {
                // tan poles: |cos(lam)| is the distance to the
                // nearest pole (to first order); refuse an
                // intended pole and unresolved huge phases
                // instead of returning a plausible wrong value.
                if (std::abs(lam) > 1e15L) return 4;
                if (std::abs(std::cos(lam)) <= 1e-15L) return 4;
            }
            const long double val = kind == 0 ? std::sin(lam)
                : kind == 1 ? std::cos(lam)
                : kind == 2 ? std::sinh(lam)
                : kind == 3 ? std::cosh(lam)
                : kind == 4 ? std::tan(lam)
                : kind == 5 ? std::tanh(lam)
                : kind == 6 ? std::asin(lamc)
                : kind == 7 ? std::acos(lamc)
                : kind == 8 ? std::atan(lam)
                : kind == 9 ? std::asinh(lam)
                : kind == 10 ? std::acosh(lamc)
                : kind == 11 ? std::atanh(lam)
                : kind == 12 ? 1.0L / std::cos(lam)
                : kind == 13 ? 1.0L / std::sin(lam)
                : kind == 14 ? std::cos(lam) / std::sin(lam)
                : kind == 15 ? 2.0L * std::exp(-std::abs(lam)) /
                      (1.0L + std::exp(-2.0L * std::abs(lam)))
                : kind == 16 ? (std::abs(lam) > 1.0L
                      ? (lam > 0 ? 1.0L : -1.0L) * 2.0L *
                            std::exp(-std::abs(lam)) /
                            (1.0L - std::exp(-2.0L * std::abs(lam)))
                      : 1.0L / std::sinh(lam))
                : 1.0L / std::tanh(lam);
            if (!std::isfinite(val)) return 3;
            fv[static_cast<std::size_t>(k)] = val;
        }
        F.assign(static_cast<std::size_t>(n) * n, 0.0L);
        for (int i = 0; i < n; ++i)
            for (int j = i; j < n; ++j) {
                long double sum = 0;
                for (int k = 0; k < n; ++k)
                    sum += vv(i, k) * fv[static_cast<std::size_t>(k)] * vv(j, k);
                if (!std::isfinite(sum)) return 3;
                F[static_cast<std::size_t>(i) * n + j] = sum;
                F[static_cast<std::size_t>(j) * n + i] = sum;
            }
        return 0;
    }

    // luMat(A, r, c, L, U, perm): LU factorisation with partial
    // pivoting of an r x c matrix (item 6, refinement), the
    // LAPACK dgetrf route in long double: P A = L U with
    // m = min(r,c), L r x m unit lower trapezoidal, U m x c
    // upper trapezoidal, both row-major. perm[k] (0-based) is
    // the source row of A that became row k of P A, for
    // k = 0..r-1. Partial pivoting bounds every multiplier by
    // 1 in magnitude, so growth is controlled; a zero pivot
    // column (singular input) leaves the multipliers below it
    // at 0 and the factorisation is still exact, as in dgetrf
    // -- no clean error, the zero diagonal of U says it all.
    template <typename T>
    void luMat(const std::vector<T>& Ain, int r, int c,
               std::vector<long double>& L, std::vector<long double>& U,
               std::vector<int>& perm) {
        const int m = std::min(r, c);
        std::vector<long double> w(static_cast<std::size_t>(r) * c);
        for (std::size_t t = 0; t < w.size(); ++t) w[t] = Ain[t];
        auto at = [&](int i, int j) -> long double& {
            return w[static_cast<std::size_t>(i) * c + j];
        };
        perm.resize(static_cast<std::size_t>(r));
        for (int i = 0; i < r; ++i) perm[static_cast<std::size_t>(i)] = i;
        for (int k = 0; k < m; ++k) {
            int piv = k;
            for (int i = k + 1; i < r; ++i)
                if (std::abs(at(i, k)) > std::abs(at(piv, k))) piv = i;
            if (piv != k) {
                for (int j = 0; j < c; ++j) std::swap(at(k, j), at(piv, j));
                std::swap(perm[static_cast<std::size_t>(k)],
                          perm[static_cast<std::size_t>(piv)]);
            }
            if (at(k, k) == 0) continue;  // multipliers stay 0
            for (int i = k + 1; i < r; ++i) {
                at(i, k) /= at(k, k);
                const long double f = at(i, k);
                if (f == 0) continue;
                for (int j = k + 1; j < c; ++j) at(i, j) -= f * at(k, j);
            }
        }
        L.assign(static_cast<std::size_t>(r) * m, 0.0L);
        U.assign(static_cast<std::size_t>(m) * c, 0.0L);
        for (int i = 0; i < r; ++i)
            for (int j = 0; j < m; ++j)
                L[static_cast<std::size_t>(i) * m + j] =
                    i == j ? 1.0L : (i > j ? at(i, j) : 0.0L);
        for (int i = 0; i < m; ++i)
            for (int j = i; j < c; ++j)
                U[static_cast<std::size_t>(i) * c + j] = at(i, j);
    }

    // solveMat(A, n, b, x): solve A x = b for square n x n A
    // (item 6, refinement), the LAPACK expert-driver route
    // (dgesvx) in long double: rows and then columns are equilibrated by
    // exact powers of two so the largest entry of each lands
    // in [0.5, 1) -- implicit pivoting, so a badly graded
    // system (rows or columns spanning 1e+-9 and beyond)
    // pivots on relative size, not on the grading scale --
    // then the partial-pivoting LU above (luMat) and forward/
    // back substitution. Up to three steps of iterative
    // refinement follow, with the residual b - A x formed in
    // long double against the original (unscaled) A and b;
    // the iterate with the smallest componentwise backward
    // error max_i |r_i| / (|A| |x| + |b|)_i is kept, so
    // refinement can only help. Returns 1 when a pivot is
    // exactly zero (singular A, incl. a zero row), 0 on
    // success; near-singular input still solves, as in
    // dgesv, with cond(mat(...)) there to say how much to
    // trust it.
    int solveMat(const std::vector<double>& A, int n,
                 const std::vector<long double>& b,
                 std::vector<long double>& x) {
        auto a = [&](int i, int j) -> long double {
            return A[static_cast<std::size_t>(i) * n + j];
        };
        std::vector<long double> As(static_cast<std::size_t>(n) * n);
        std::vector<long double> sc(static_cast<std::size_t>(n));
        for (int i = 0; i < n; ++i) {
            long double mx = 0;
            for (int j = 0; j < n; ++j) mx = std::max(mx, std::abs(a(i, j)));
            if (!(mx > 0)) return 1;
            int e = 0;
            std::frexp(mx, &e);
            sc[static_cast<std::size_t>(i)] = std::ldexp(1.0L, -e);
            for (int j = 0; j < n; ++j)
                As[static_cast<std::size_t>(i) * n + j] =
                    a(i, j) * sc[static_cast<std::size_t>(i)];
        }
        // Column equilibration on the row-scaled matrix, also
        // by exact powers of two: A' = R A C with R, C diagonal,
        // solve A' y = R b, then x = C y. Without it a
        // column-graded system (columns spanning 1e+-9) loses
        // the small-column components entirely, however well
        // the rows are scaled.
        std::vector<long double> cs(static_cast<std::size_t>(n));
        for (int j = 0; j < n; ++j) {
            long double mx = 0;
            for (int i = 0; i < n; ++i)
                mx = std::max(mx, std::abs(
                    As[static_cast<std::size_t>(i) * n + j]));
            if (!(mx > 0)) return 1;
            int e = 0;
            std::frexp(mx, &e);
            cs[static_cast<std::size_t>(j)] = std::ldexp(1.0L, -e);
            for (int i = 0; i < n; ++i)
                As[static_cast<std::size_t>(i) * n + j] *=
                    cs[static_cast<std::size_t>(j)];
        }
        std::vector<long double> L, U;
        std::vector<int> perm;
        luMat(As, n, n, L, U, perm);
        for (int i = 0; i < n; ++i)
            if (U[static_cast<std::size_t>(i) * n + i] == 0) return 1;
        // Solve A y = rhs (original scale) through the scaled,
        // permuted factors: P (S A) = L U, so L U y = P (S rhs).
        auto solve = [&](const std::vector<long double>& rhs,
                         std::vector<long double>& y) {
            y.assign(static_cast<std::size_t>(n), 0.0L);
            for (int i = 0; i < n; ++i) {
                const int src = perm[static_cast<std::size_t>(i)];
                long double s = rhs[static_cast<std::size_t>(src)] *
                                sc[static_cast<std::size_t>(src)];
                for (int j = 0; j < i; ++j)
                    s -= L[static_cast<std::size_t>(i) * n + j] *
                         y[static_cast<std::size_t>(j)];
                y[static_cast<std::size_t>(i)] = s;
            }
            for (int i = n - 1; i >= 0; --i) {
                long double s = y[static_cast<std::size_t>(i)];
                for (int j = i + 1; j < n; ++j)
                    s -= U[static_cast<std::size_t>(i) * n + j] *
                         y[static_cast<std::size_t>(j)];
                y[static_cast<std::size_t>(i)] =
                    s / U[static_cast<std::size_t>(i) * n + i];
            }
            for (int i = 0; i < n; ++i)
                y[static_cast<std::size_t>(i)] *=
                    cs[static_cast<std::size_t>(i)];  // x = C y
        };
        auto backward = [&](const std::vector<long double>& y,
                            std::vector<long double>& res) {
            res.assign(static_cast<std::size_t>(n), 0.0L);
            long double eta = 0;
            for (int i = 0; i < n; ++i) {
                long double s = b[static_cast<std::size_t>(i)];
                long double den = std::abs(b[static_cast<std::size_t>(i)]);
                for (int j = 0; j < n; ++j) {
                    s -= a(i, j) * y[static_cast<std::size_t>(j)];
                    den += std::abs(a(i, j)) *
                           std::abs(y[static_cast<std::size_t>(j)]);
                }
                res[static_cast<std::size_t>(i)] = s;
                if (den > 0) eta = std::max(eta, std::abs(s) / den);
            }
            return eta;
        };
        solve(b, x);
        std::vector<long double> res;
        long double eta = backward(x, res);
        for (int step = 0; step < 3 && eta > 0; ++step) {
            std::vector<long double> d, cand = x, cres;
            solve(res, d);
            long double mx = 0, md = 0;
            for (int i = 0; i < n; ++i) {
                cand[static_cast<std::size_t>(i)] += d[static_cast<std::size_t>(i)];
                mx = std::max(mx, std::abs(cand[static_cast<std::size_t>(i)]));
                md = std::max(md, std::abs(d[static_cast<std::size_t>(i)]));
            }
            const long double ceta = backward(cand, cres);
            if (!(ceta < eta)) break;  // keep the best iterate
            x = cand;
            res = cres;
            eta = ceta;
            if (md <= 4.0L * std::numeric_limits<long double>::epsilon() * mx)
                break;
        }
        return 0;
    }

    // map: 0 none | 1 [base,inf): x=base+s/(1-s) | 2 (-inf,base]: x=base-s/(1-s) | 3 (-inf,inf): x=s/(1-s^2)
    struct Ctx { Id f; int n; double hi, inv, tol; int budget; int map = 0; double base = 0; bool capped = false; int var = 0; double tolScale = 1.0; bool subdivide = false; int panels = 0; bool endpointDone = false; int interiorDepth = 0; int forceSing = 0; };  // var: integration variable 0/1/2 = x/y/z (pint, part 3)
    int quadDepth = 0;  // nested quadrature depth (pint inside pint)
    mutable std::unordered_map<Id, char> containsIntMemo;
    bool containsInt(Id root) const {
        if (auto it = containsIntMemo.find(root); it != containsIntMemo.end())
            return it->second != 0;
        const bool r = containsIntWalk(root);
        containsIntMemo.emplace(root, r ? 1 : 0);
        return r;
    }
    bool containsIntWalk(Id root) const {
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
            if (nd.op == Op::SBessel)
                st.push_back(symBesselParams[static_cast<std::size_t>(nd.n)]);
            if (nd.op == Op::SHyp1F1)
                for (Id q : symHyp1Params[static_cast<std::size_t>(nd.n)]) st.push_back(q);
            if (nd.op == Op::SCHyp2F1)
                for (Id q : symCHypParams[static_cast<std::size_t>(nd.n)])
                    st.push_back(q);
        }
        return false;
    }

    // Round 923 (robustness sweep): initial panels at EVERY nesting
    // level, not only the outer one. Round 912 subdivided the outer
    // integral into 256 panels, but a nested inner integral still
    // started from a single GK15 panel over the whole interval, so
    // int2 of a Gaussian peak of width 1e-6 (sigma 1e-3) on the unit
    // square returned ~1e-271 for pi*1e-6: the outer panels sampled
    // the inner integral accurately, and the inner integral silently
    // missed the peak at every outer node. Panel counts by total
    // nesting depth keep the sampled-node product bounded: 256 for a
    // single integral (round 912), 96/64 for two levels, 16 per level
    // for three or more. A GK15 panel's widest node gap is ~0.104 of
    // the panel, and a sampled value above ~1e-9 of the peak forces
    // adaptive refinement, so peaks with sigma above roughly
    // interval/(87*panels) are detected; narrower peaks whose every
    // node lands in the flat tail can still be missed (declared
    // limit, as in round 912). Infinite limits get geometric
    // panels in round 924 (see runQuad).
    int quadNestTotal = 0;
    // Round 929: shared budget for relative-only subdivisions
    // across one top-level quadrature, charged by the cost of the
    // subtree below the panel (100 per nesting level remaining):
    // a per-integral budget multiplied combinatorially in cyl/sph
    // (width 1e-6 went from ~9 s to minutes), because every outer
    // node re-ran the middle and inner relative walks.
    long relWork = 0;
    // Round 1214: shared integrand-evaluation budget across one
    // top-level nested quadrature (int2/int3/polar/cyl/sph).
    // Per-integral budgets multiply combinatorially between
    // levels: int2(1/(1+x^2+y^2)) over the plane (divergent)
    // and even convergent nonseparable plane integrals ran for
    // minutes, and precise int2(exp(x^2+y^2)) on [0,100]^2 hung
    // subdividing against overflow. Every g/gL evaluation of a
    // nested quadrature charges this one budget; when it runs
    // out, g/gL return NaN without evaluating (so the remaining
    // panel tree is cheap) and the top-level integral refuses
    // cleanly instead of hanging. Single integrals are uncapped
    // (byte-identical). Declared limit: a nested integral that
    // needs more than the cap is refused, never approximated.
    long quadWork = 0;
    bool quadWorkExceeded = false;
    static constexpr long kQuadWorkCap = 25000000L;
    bool quadCharge() {
        if (quadWorkExceeded) return false;
        if (--quadWork < 0) { quadWorkExceeded = true; return false; }
        return true;
    }
    bool relCharge() {
        int rem = quadNestTotal - quadDepth;
        if (rem > 2) rem = 2;
        long charge = 1;
        for (int i = 0; i < rem; ++i) charge *= 100;
        if (relWork < charge) return false;
        relWork -= charge;
        return true;
    }
    int intNestDepth(Id root) const {
        std::unordered_map<Id, int> memo;
        std::function<int(Id)> rec = [&](Id i) -> int {
            if (i >= t.size()) return 0;
            if (auto it = memo.find(i); it != memo.end()) return it->second;
            const Node nd = t[i];
            int d = 0;
            if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY ||
                nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU ||
                nd.op == Op::Param) {
                d = 0;
            } else if (nd.op == Op::Int) {
                d = 1 + std::max({rec(nd.a), rec(nd.b), rec(nd.c)});
            } else {
                d = rec(nd.a);
                if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                    nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
                    nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min ||
                    nd.op == Op::Hyp2F1 || nd.op == Op::CDilog ||
                    nd.op == Op::CGammaInc || nd.op == Op::AppellF1 ||
                    nd.op == Op::SCHyp2F1)
                    d = std::max(d, rec(nd.b));
            }
            memo.emplace(i, d);
            return d;
        };
        return rec(root);
    }
    int quadPanels() const {
        if (quadNestTotal <= 1) return 256;
        if (quadNestTotal == 2) return quadDepth <= 1 ? 96 : 64;
        return 16;
    }

    // Round 1164 (robustness sweep): a peak far narrower than the
    // initial panel width (rounds 912/923) is sampled only in its
    // flat tail by every panel node, the error estimate accepts,
    // and the result is silently wrong: int(exp(-((x-0.6)^2)
    // /1e-20),1,0,1) returned 1.31e-9 for sqrt(pi*1e-20)=1.77e-10
    // in both modes, 0 on [0.5,0.7], and precise mode returned
    // 9.2e432 for width 1e-24 at x=0.123456789. The centre of such
    // a feature is normally written in the expression (affine
    // shift x-c, or the stationary point of an expanded quadratic
    // x^2-1.2x+0.36, as in rounds 1154/1160), so collect those
    // centres and probe each at two scales: the midpoint deviation
    // |f(c) - (f(c-d)+f(c+d))/2| at d = panel/2 and panel/32.
    // Smooth curvature shrinks the deviation 256x between the two
    // scales; a feature narrower than ~panel/16 keeps it. Only a
    // centre that probes narrow earns geometric breakpoints
    // c +- panel*2^-k around it, so smooth integrands keep the
    // exact equal-panel layout (byte-identical). A centre whose
    // value is non-finite is a singularity, left to the interior
    // singularity path (round 934). Declared limit: a narrow
    // feature whose centre is not written as a shift or expanded
    // quadratic can still be missed, as in round 912.
    bool affineVar(Id id, int var, long double& a, long double& b,
                   std::unordered_map<Id, std::pair<long double, long double>>& memo,
                   std::unordered_map<Id, char>& bad, int depth) {
        if (depth > 64 || id >= t.size()) return false;
        if (auto it = memo.find(id); it != memo.end()) { a = it->second.first; b = it->second.second; return true; }
        if (bad.count(id)) return false;
        const Node nd = t[id];
        const Op varOp = var == 0 ? Op::Var : var == 1 ? Op::VarY : Op::VarZ;
        const bool free = var == 0 ? nd.hasX : hasFreeVar(id, varOp);
        bool ok = false;
        if (!free) {
            a = 0.0L;
            try { b = evalL(id); ok = std::isfinite(b); }
            catch (const std::exception&) { ok = false; }
        } else if (nd.op == varOp) { a = 1.0L; b = 0.0L; ok = true; }
        else if (nd.op == Op::Neg) { ok = affineVar(nd.a, var, a, b, memo, bad, depth + 1); a = -a; b = -b; }
        else if (nd.op == Op::Add || nd.op == Op::Sub) {
            long double a2, b2;
            ok = affineVar(nd.a, var, a, b, memo, bad, depth + 1) &&
                 affineVar(nd.b, var, a2, b2, memo, bad, depth + 1);
            if (ok) { const long double s = nd.op == Op::Add ? 1.0L : -1.0L; a += s * a2; b += s * b2; }
        } else if (nd.op == Op::Mul) {
            long double a2, b2;
            ok = affineVar(nd.a, var, a, b, memo, bad, depth + 1) &&
                 affineVar(nd.b, var, a2, b2, memo, bad, depth + 1);
            if (ok && a == 0.0L) { a = b * a2; b = b * b2; }
            else if (ok && a2 == 0.0L) { a = b2 * a; b = b2 * b; }
            else ok = false;
        } else if (nd.op == Op::Div) {
            long double a2, b2;
            ok = affineVar(nd.a, var, a, b, memo, bad, depth + 1) &&
                 affineVar(nd.b, var, a2, b2, memo, bad, depth + 1);
            if (ok && a2 == 0.0L && b2 != 0.0L) { a /= b2; b /= b2; } else ok = false;
        } else if (nd.op == Op::PowI && nd.n == 1) ok = affineVar(nd.a, var, a, b, memo, bad, depth + 1);
        if (ok && std::isfinite(a) && std::isfinite(b)) { memo.emplace(id, std::pair{a, b}); return true; }
        bad.emplace(id, 1);
        return false;
    }
    // value = c + lin*v + quad*v^2 in the integration variable.
    bool poly2Var(Id id, int var, long double& c, long double& lin, long double& quad,
                  std::unordered_map<Id, std::array<long double, 3>>& memo,
                  std::unordered_map<Id, char>& bad, int depth) {
        if (depth > 64 || id >= t.size()) return false;
        if (auto it = memo.find(id); it != memo.end()) { c = it->second[0]; lin = it->second[1]; quad = it->second[2]; return true; }
        if (bad.count(id)) return false;
        const Node nd = t[id];
        const Op varOp = var == 0 ? Op::Var : var == 1 ? Op::VarY : Op::VarZ;
        const bool free = var == 0 ? nd.hasX : hasFreeVar(id, varOp);
        bool ok = false;
        c = lin = quad = 0.0L;
        if (!free) {
            try { c = evalL(id); ok = std::isfinite(c); }
            catch (const std::exception&) { ok = false; }
        } else if (nd.op == varOp) { lin = 1.0L; ok = true; }
        else if (nd.op == Op::Neg) {
            ok = poly2Var(nd.a, var, c, lin, quad, memo, bad, depth + 1);
            c = -c; lin = -lin; quad = -quad;
        } else if (nd.op == Op::Add || nd.op == Op::Sub) {
            long double c2, l2, q2;
            ok = poly2Var(nd.a, var, c, lin, quad, memo, bad, depth + 1) &&
                 poly2Var(nd.b, var, c2, l2, q2, memo, bad, depth + 1);
            if (ok) { const long double s = nd.op == Op::Add ? 1.0L : -1.0L; c += s * c2; lin += s * l2; quad += s * q2; }
        } else if (nd.op == Op::Mul) {
            long double c2, l2, q2;
            ok = poly2Var(nd.a, var, c, lin, quad, memo, bad, depth + 1) &&
                 poly2Var(nd.b, var, c2, l2, q2, memo, bad, depth + 1);
            if (ok && quad == 0.0L && q2 == 0.0L) {
                quad = lin * l2; lin = c * l2 + c2 * lin; c = c * c2;
            } else if (ok && lin == 0.0L && quad == 0.0L) { lin = c * l2; quad = c * q2; c = c * c2; }
            else if (ok && l2 == 0.0L && q2 == 0.0L) { lin = c2 * lin; quad = c2 * quad; c = c2 * c; }
            else ok = false;
        } else if (nd.op == Op::Div) {
            long double c2, l2, q2;
            ok = poly2Var(nd.a, var, c, lin, quad, memo, bad, depth + 1) &&
                 poly2Var(nd.b, var, c2, l2, q2, memo, bad, depth + 1);
            if (ok && l2 == 0.0L && q2 == 0.0L && c2 != 0.0L) { c /= c2; lin /= c2; quad /= c2; }
            else ok = false;
        } else if (nd.op == Op::PowI && nd.n == 1) {
            ok = poly2Var(nd.a, var, c, lin, quad, memo, bad, depth + 1);
        } else if (nd.op == Op::PowI && nd.n == 2) {
            ok = poly2Var(nd.a, var, c, lin, quad, memo, bad, depth + 1);
            if (ok && quad == 0.0L) { quad = lin * lin; lin = 2.0L * c * lin; c = c * c; }
            else ok = false;
        }
        if (ok && std::isfinite(c) && std::isfinite(lin) && std::isfinite(quad)) {
            memo.emplace(id, std::array<long double, 3>{c, lin, quad});
            return true;
        }
        bad.emplace(id, 1);
        return false;
    }
    std::vector<long double> quadCentres(Id f, int var, long double lo, long double hi) {
        std::vector<long double> out;
        if (f >= t.size()) return out;
        std::unordered_map<Id, std::pair<long double, long double>> aMemo;
        std::unordered_map<Id, char> aBad;
        std::unordered_map<Id, std::array<long double, 3>> pMemo;
        std::unordered_map<Id, char> pBad;
        std::vector<Id> st{f};
        std::vector<char> seen(t.size(), 0);
        while (!st.empty()) {
            const Id i = st.back(); st.pop_back();
            if (i >= t.size() || seen[i]) continue;
            seen[i] = 1;
            const Node nd = t[i];
            long double a, b;
            if (affineVar(i, var, a, b, aMemo, aBad, 0) && a != 0.0L) out.push_back(-b / a);
            long double c, lin, quad;
            if (poly2Var(i, var, c, lin, quad, pMemo, pBad, 0) && quad != 0.0L)
                out.push_back(-lin / (2.0L * quad));
            if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY ||
                nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU ||
                nd.op == Op::Param) continue;
            st.push_back(nd.a);  // Int: integrand only, not its limits
            if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
                nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min ||
                nd.op == Op::Hyp2F1 || nd.op == Op::CDilog ||
                nd.op == Op::CGammaInc || nd.op == Op::AppellF1 ||
                nd.op == Op::SCHyp2F1)
                st.push_back(nd.b);
        }
        std::vector<long double> kept;
        std::sort(out.begin(), out.end());
        for (long double c : out) {
            if (!std::isfinite(c) || !(c > lo && c < hi)) continue;
            if (!kept.empty() &&
                std::fabs(c - kept.back()) <= 1e-12L * std::max(1.0L, std::fabs(c)))
                continue;
            kept.push_back(c);
            if (kept.size() >= 16) break;
        }
        return kept;
    }
    template <typename Real, typename SampleFn>
    bool quadNarrowAt(Real c, Real panel, SampleFn sample) {
        auto probe = [&](Real x, Real& v) -> bool {
            try { v = sample(x); }
            catch (const std::exception&) { return false; }
            return std::isfinite(v);
        };
        Real fc, fl, fr;
        if (!probe(c, fc)) return false;
        auto dev = [&](Real d, Real& out) -> bool {
            if (!probe(c - d, fl) || !probe(c + d, fr)) return false;
            out = std::fabs(fc - 0.5L * (fl + fr));
            return true;
        };
        Real dev1, dev2;
        if (!dev(panel / 2, dev1)) return false;
        const Real farL = fl, farR = fr;
        if (!dev(panel / 32, dev2)) return false;
        if (dev1 > 1e-9L * (1.0L + std::fabs(fc)) && dev2 > 0.1L * dev1)
            return true;
        // Round 1168: twin-lobe narrow peak -- the integrand is
        // even (or odd) in the derivative of a narrow feature, so
        // it dips back to the baseline exactly at the written
        // centre and the deviation there is zero at every scale:
        // surfarea of a narrow ridge exp(-(x-0.6)^2/1e-12)
        // returned 1 for 2.99999..., because sqrt(1+fx^2) is 1
        // at x=0.6 with lobes of height ~8.6e5 at c+-7.1e-7, and
        // no geometric breakpoints were added. Probe geometric
        // offsets c+-panel*2^-k for a deviation concentrated at
        // some d <= panel/8, far above the far-field deviation
        // at panel/2 and falling toward the centre or the tail.
        // A smooth steep function has its largest deviation at
        // the largest d (linear: farDev = 4x the panel/8 value,
        // quadratic/cusp: 16x/4x), so it is rejected and the
        // smooth scope stays byte-identical.
        const Real farDev = std::max(std::fabs(farL - fc),
                                     std::fabs(farR - fc));
        Real prof[48];
        int np = 0;
        for (int k = 2; k < 50; ++k) {
            const Real d = std::ldexp(panel, -k);
            if (c - d == c && c + d == c) break;
            Real vl, vr;
            if (!probe(c - d, vl) || !probe(c + d, vr)) {
                prof[np++] = -1.0L;
                continue;
            }
            prof[np++] = std::max(std::fabs(vl - fc), std::fabs(vr - fc));
        }
        int bi = -1;
        for (int i = 0; i < np; ++i)
            if (prof[i] >= 0 && (bi < 0 || prof[i] > prof[bi])) bi = i;
        if (bi < 1) return false;  // best at d=panel/4: not concentrated
        const Real best = prof[bi];
        if (!(best > 1e-9L * (1.0L + std::fabs(fc)))) return false;
        if (!(best > 10.0L * farDev)) return false;
        auto at = [&](int i) -> Real {
            return (i >= 0 && i < np && prof[i] >= 0) ? prof[i] : best;
        };
        return at(bi + 3) < 0.5L * best || at(bi - 3) < 0.5L * best;
    }
    // A narrow bounded peak is misread as an interior pole by
    // the sampled singularity zoom (Lorentzian width 1e-10:
    // |f| grows like d^-2 until d ~ width, so the endpoint fit
    // declared divergence). When the suspected point sits at a
    // written centre that probes narrow and stays bounded on
    // geometric scales down to panel*2^-40, it is a peak, not a
    // pole: the geometric breakpoints resolve it and the split
    // is skipped. A true pole at the centre is non-finite or
    // grows past the bound, so it keeps the split.
    template <typename Real, typename SampleFn>
    bool quadNarrowNear(Id f, int var, Real A, Real B, Real panel, Real cc,
                        SampleFn sample) {
        if (f == 0 || !(panel > 0)) return false;
        for (long double cl : quadCentres(f, var, A, B)) {
            const Real c = static_cast<Real>(cl);
            if (std::fabs(c - cc) > 2 * panel) continue;
            if (!quadNarrowAt(c, panel, sample)) continue;
            Real fc;
            try { fc = sample(c); }
            catch (const std::exception&) { continue; }
            if (!std::isfinite(fc)) continue;
            const Real bound = 4.0L * (1.0L + std::fabs(fc));
            bool bounded = true;
            Real d = panel / 32;
            for (int k = 0; k < 36 && bounded; ++k) {
                for (Real x : {c - d, c + d}) {
                    Real v;
                    try { v = sample(x); }
                    catch (const std::exception&) { bounded = false; break; }
                    if (!std::isfinite(v) || std::fabs(v) > bound) bounded = false;
                }
                d /= 2;
            }
            if (bounded) return true;
        }
        return false;
    }

    // Round 1205 (improper/border divergence family, probes
    // r1181+r1203): a pole at a finite endpoint whose literal
    // value is finite escaped every guard -- int(tan(x),0,pi/2)
    // returned 32.91 (precise -2.2e6), sec and tan^2 likewise,
    // because singL/singR only test isfinite(f(endpoint)) and
    // tan(double pi/2) = 1.6e16. The same blind spot hid a
    // logarithmic endpoint layer: int(x^-0.9999,1e-300,1)
    // returned 74.68 for 667.46 (precise 3e277), and the shifted
    // 1/(x+1e-300) / (x+1e-300)^-0.9995 likewise -- the integral
    // is spread over ~1000 decades next to the endpoint and no
    // panel breakpoint reached them. Probe the endpoint layer
    // geometrically: sample f at distances half*2^-k inward.
    // Returns 0 ordinary (endpoint does not dominate the
    // half-point by 64x, or the layer saturates at panel scale),
    // 1 pole-like with exponent alpha >= 1.01 and no saturation
    // at representable distances (treat as singular endpoint:
    // endpointNear decides), 2 pole-like with 0.9 < alpha < 1.01
    // and saturation below representable resolution (the tail
    // past the deepest sample is not determined by the samples:
    // clean refusal, never the old number -- tan/sec at pi/2 and
    // (1-x+1e-20)^-0.9995 land here), 3 a resolved layer:
    // saturation distance dSat (where |f| reaches half the
    // endpoint value) well below panel scale, so geometric
    // breakpoints down to dSat resolve it at any width the
    // arithmetic can represent. A layer narrower than one ulp
    // of a nonzero endpoint whose samples underflow to zero
    // (exp(-(1-x)/1e-20)/1e-20 in pure quadrature) keeps the
    // old behaviour -- declared; the symbolic path closes it.
    template <typename Real, typename SampleFn>
    int endpointLayer(SampleFn sample, Real endpoint, int dir, Real half,
                      Real& dSat) {
        dSat = 0;
        auto probe = [&](Real x, Real& v) -> bool {
            try { v = sample(x); }
            catch (const std::exception&) { return false; }
            return std::isfinite(v);
        };
        Real fe, fHalf;
        if (!probe(endpoint, fe) || fe == 0) return 0;
        if (!probe(endpoint + dir * half, fHalf)) return 0;
        if (!(std::fabs(fe) > 64.0L * std::fabs(fHalf))) return 0;
        std::vector<Real> ds, fs;
        Real d = half;
        int satAt = -1;
        for (int k = 0; k < 1200; ++k) {
            const Real x = endpoint + dir * d;
            if (x == endpoint) break;
            Real f;
            if (!probe(x, f)) break;
            ds.push_back(std::fabs(x - endpoint));
            fs.push_back(f);
            if (satAt < 0 && (f > 0) == (fe > 0) &&
                std::fabs(f) >= 0.5L * std::fabs(fe))
                satAt = k;
            if (satAt >= 0 && std::fabs(f) > 4.0L * std::fabs(fe))
                satAt = -2;  // growth past the endpoint value: keep probing
            if (satAt >= 0 && k >= satAt + 20) break;
            d /= 2;
            if (d == 0) break;
        }
        if (ds.size() < 8) return 0;
        if (satAt >= 0) {
            dSat = ds[static_cast<std::size_t>(satAt)];
            return dSat < half / 64 ? 3 : 0;
        }
        // No saturation: exponent from F(d) = f*d over the
        // deepest samples, F ~ d^a with a = 1 - alpha.
        const int K = static_cast<int>(ds.size()) - 1;
        int m = 0;
        while (m < 30 && K - m > 0) {
            const Real f0 = fs[static_cast<std::size_t>(K - m)];
            const Real f1 = fs[static_cast<std::size_t>(K - m - 1)];
            if (f0 == 0 || f1 == 0 || (f0 > 0) != (f1 > 0)) break;
            ++m;
        }
        if (m < 8) return 0;
        const long double logFK = std::log(std::fabs(
            static_cast<long double>(fs[static_cast<std::size_t>(K)]))) +
            std::log(static_cast<long double>(ds[static_cast<std::size_t>(K)]));
        const long double logFm = std::log(std::fabs(
            static_cast<long double>(fs[static_cast<std::size_t>(K - m)]))) +
            std::log(static_cast<long double>(ds[static_cast<std::size_t>(K - m)]));
        const long double aEst = (logFK - logFm) /
            (std::log(static_cast<long double>(ds[static_cast<std::size_t>(K)])) -
             std::log(static_cast<long double>(ds[static_cast<std::size_t>(K - m)])));
        if (aEst <= -0.01L) return 1;
        if (aEst < 0.1L) return 2;
        dSat = ds[static_cast<std::size_t>(K)];
        return 3;
    }
    template <typename Real, typename SampleFn>
    std::vector<Real> quadBreakpoints(Id f, int var, Real A, Real B, int panels,
                                      SampleFn sample) {
        std::vector<Real> pts;
        for (int i = 0; i <= panels; ++i) pts.push_back(A + (B - A) * i / panels);
        if (panels <= 1 || !(B > A)) return pts;
        const Real panel = (B - A) / panels;
        // Round 1205: geometric breakpoints into a resolved
        // endpoint layer (see endpointLayer) -- down to the
        // saturation distance, however many decades that is.
        for (int side = 0; side < 2; ++side) {
            const Real e = side == 0 ? A : B;
            const int dir = side == 0 ? 1 : -1;
            Real dSat = 0;
            if (endpointLayer(sample, e, dir, (B - A) / 2, dSat) != 3)
                continue;
            Real d = (B - A) / 4;
            for (int k = 0; k < 1200 && d > dSat / 4; ++k) {
                const Real x = e + dir * d;
                if (x > A && x < B) pts.push_back(x);
                d /= 2;
                if (d == 0) break;
            }
        }
        if (f == 0) {
            std::sort(pts.begin(), pts.end());
            pts.erase(std::unique(pts.begin(), pts.end()), pts.end());
            return pts;
        }
        for (long double cl : quadCentres(f, var, A, B)) {
            const Real c = static_cast<Real>(cl);
            if (!(c > A && c < B) || !quadNarrowAt(c, panel, sample)) continue;
            pts.push_back(c);
            Real d = panel / 2;
            for (int k = 0; k < 60; ++k) {
                if (c - d > A && c - d < c) pts.push_back(c - d);
                if (c + d < B && c + d > c) pts.push_back(c + d);
                d /= 2;
                if (d == 0) break;
            }
        }
        // Round 1178: narrow boundary layer at a written centre
        // on, or within one panel of, an endpoint -- exp(-x/w)/w
        // on [0,1] returned 0 in std mode for w ~ 1e-8 (truth 1):
        // quadCentres keeps only strictly interior centres, so
        // the layer at c = A got no geometric breakpoints and
        // every GK15 node of the first panel landed in the flat
        // tail (error estimate ~0, silently accepted); precise
        // mode resolved it only because Simpson samples panel
        // endpoints. One-sided concentration probe at each end
        // with a written centre within one panel: the endpoint
        // deviation from the panel/2 value must decay below 10%
        // already at panel/32. A smooth steep function does not
        // decay that fast (exp(-x/0.01), 1/(x+0.001), sqrt(x)
        // keep the old panels byte-identical); a true endpoint
        // pole is non-finite at the endpoint and keeps the
        // endpointNear path. Geometric breakpoints from the
        // endpoint then resolve the layer at any width the
        // arithmetic can represent.
        for (int side = 0; side < 2; ++side) {
            const Real e = side == 0 ? A : B;
            const Real dir = side == 0 ? Real(1) : Real(-1);
            bool nearCentre = false;
            for (long double cl :
                 quadCentres(f, var, A - panel, B + panel)) {
                const Real c = static_cast<Real>(cl);
                if (std::fabs(c - e) <= panel) nearCentre = true;
            }
            if (!nearCentre) continue;
            auto probe = [&](Real x, Real& v) -> bool {
                try { v = sample(x); }
                catch (const std::exception&) { return false; }
                return std::isfinite(v);
            };
            Real fe, fFar, fNear;
            if (!probe(e, fe) || !probe(e + dir * panel / 2, fFar) ||
                !probe(e + dir * panel / 32, fNear))
                continue;
            const Real dev = std::fabs(fe - fFar);
            if (!(dev > 1e-9L * (1.0L + std::fabs(fe)))) continue;
            if (!(std::fabs(fNear - fFar) < 0.1L * dev)) continue;
            Real d = panel / 2;
            for (int k = 0; k < 60; ++k) {
                const Real x = e + dir * d;
                if (x > A && x < B) pts.push_back(x);
                d /= 2;
                if (d == 0) break;
            }
        }
        std::sort(pts.begin(), pts.end());
        pts.erase(std::unique(pts.begin(), pts.end()), pts.end());
        return pts;
    }

    double g(const Ctx& c, double s) {
        if (!quadCharge()) return std::numeric_limits<double>::quiet_NaN();
        double x = s, w = 1.0;
        if (c.map == 1) { const double u = 1.0 - s; x = c.base + s / u; w = 1.0 / (u * u); }
        else if (c.map == 2) { const double u = 1.0 - s; x = c.base - s / u; w = 1.0 / (u * u); }
        else if (c.map == 3) { const double u = 1.0 - s * s; x = s / u; w = (1.0 + s * s) / (u * u); }
        else if (c.map == 4) x = c.base + s;  // round 930: far octaves in the natural variable
        else if (c.map == 5) x = c.base - s;
        else if (c.map == 6) x = s;
        if (c.var == 0) xv = x; else if (c.var == 1) yv = x; else zv = x;
        const double k = c.n > 1 ? powi(c.hi - s, c.n - 1) * c.inv : 1.0;
        return k * w * eval(c.f);
    }
    // Returns {integral, error estimate, L1 estimate}: the L1 sum
    // (weights times |integrand|) tells a same-sign panel from a
    // cancelling one, which round 929's relative acceptance needs.
    std::array<double, 3> gk15(const Ctx& c, double A, double B) {
        const double m = 0.5 * (A + B), h = 0.5 * (B - A);
        const double fc = g(c, m);
        double resg = fc * WG[3], resk = fc * WGK[7];
        double resa = std::abs(fc) * WGK[7];
        for (int j = 0; j < 3; ++j) {
            const int q = 2 * j + 1;
            const double d = h * XGK[q];
            const double fl = g(c, m - d), fr = g(c, m + d);
            resg += WG[j] * (fl + fr);
            resk += WGK[q] * (fl + fr);
            resa += WGK[q] * (std::abs(fl) + std::abs(fr));
        }
        for (int j = 0; j < 4; ++j) {
            const int q = 2 * j;
            const double d = h * XGK[q];
            const double fl = g(c, m - d), fr = g(c, m + d);
            resk += WGK[q] * (fl + fr);
            resa += WGK[q] * (std::abs(fl) + std::abs(fr));
        }
        return {resk * h, std::abs(resk - resg) * std::abs(h),
                resa * std::abs(h)};
    }
    double panel(Ctx& c, double A, double B, double k, double err,
                 double l1, int depth) {
        // Round 929 (robustness sweep): absolute tolerance alone
        // accepts a panel that only samples the flat tail of a
        // narrow peak -- polar/cyl of a Gaussian of width 1e-8
        // returned ~1e-52/~1e-145 for pi*1e-8 / pi^1.5*1e-12,
        // because every initial panel's integral and error were
        // far below tol. The tail is not flat in relative terms,
        // though: Gauss and Kronrod disagree by O(panel integral)
        // until the panel resolves the peak. So a same-sign panel
        // (L1 comparable to |k|, no cancellation) must also meet a
        // relative error bound; subdivision then walks down the
        // tail gradient to the peak. Cancelling panels (L1 >> |k|)
        // keep the absolute criterion, so zero crossings and inner-
        // integral noise do not chase subdivision. A peak whose
        // tail underflows to exactly 0 at every node still leaves
        // no signal (declared limit).
        // The magnitude floor and the relative-subdivision budget
        // keep the walk finite: in long double the tail stays
        // nonzero for thousands of orders of magnitude, and without
        // them precise polar width 1e-8 subdivided for minutes
        // resolving tail shape that contributes nothing. A peak
        // whose sampled tail panel is below tol*1e-60 is missed
        // (declared limit, with the underflow case above).
        if (err <= c.tol &&
            (l1 > 4.0 * std::abs(k) || err <= 1e-8 * std::abs(k) ||
             std::abs(k) <= c.tol * 1e-60))
            return k;
        if (err <= c.tol && !relCharge()) return k;
        // Round 1214: nested panels also accept on a purely
        // relative error bound. The absolute tol floor (~1e-12)
        // left an inner integral at huge outer coordinate with
        // absolute noise ~1e-14 next to a true value ~1e-24;
        // the outer far-octave blocks then read noise x width
        // as a non-decaying tail and refused a convergent
        // integral. Relative acceptance keeps inner values
        // accurate in relative terms at every scale.
        if (quadNestTotal >= 2 && err <= 1e-11 * l1) return k;
        if (depth >= 30 || c.budget <= 0) { c.capped = true; return k; }
        --c.budget;
        const double m = 0.5 * (A + B);
        auto [kl, el, al] = gk15(c, A, m);
        auto [kr, er, ar] = gk15(c, m, B);
        return panel(c, A, m, kl, el, al, depth + 1) +
               panel(c, m, B, kr, er, ar, depth + 1);
    }
    // tanh-sinh on [A,B]: handles integrable singularities at the endpoints (1/sqrt(x), ln(x))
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
    // affineX/oscPeriod moved here in round 931: runQuad's
    // far-capped fallback needs the period (see oscMeanTail).
    bool affineX(Id id, long double& a, long double& b,
                 std::unordered_map<Id, std::pair<long double, long double>>& memo,
                 std::unordered_map<Id, char>& bad, int depth) {
        if (depth > 64) return false;
        if (auto it = memo.find(id); it != memo.end()) { a = it->second.first; b = it->second.second; return true; }
        if (bad.count(id)) return false;
        const Node nd = t[id];
        bool ok = false;
        if (!nd.hasX) { a = 0.0L; b = evalL(id); ok = std::isfinite(b); }
        else if (nd.op == Op::Var) { a = 1.0L; b = 0.0L; ok = true; }
        else if (nd.op == Op::Neg) { ok = affineX(nd.a, a, b, memo, bad, depth + 1); a = -a; b = -b; }
        else if (nd.op == Op::Add || nd.op == Op::Sub) {
            long double a2, b2;
            ok = affineX(nd.a, a, b, memo, bad, depth + 1) && affineX(nd.b, a2, b2, memo, bad, depth + 1);
            if (ok) { const long double sgn = nd.op == Op::Add ? 1.0L : -1.0L; a += sgn * a2; b += sgn * b2; }
        } else if (nd.op == Op::Mul) {
            long double a2, b2;
            ok = affineX(nd.a, a, b, memo, bad, depth + 1) && affineX(nd.b, a2, b2, memo, bad, depth + 1);
            if (ok && a == 0.0L) { a = b * a2; b = b * b2; }
            else if (ok && a2 == 0.0L) { b = b2 * b; a = b2 * a; }
            else ok = false;
        } else if (nd.op == Op::Div) {
            long double a2, b2;
            ok = affineX(nd.a, a, b, memo, bad, depth + 1) && affineX(nd.b, a2, b2, memo, bad, depth + 1);
            if (ok && a2 == 0.0L && b2 != 0.0L) { a /= b2; b /= b2; } else ok = false;
        } else if (nd.op == Op::PowI && nd.n == 1) ok = affineX(nd.a, a, b, memo, bad, depth + 1);
        if (ok && std::isfinite(a) && std::isfinite(b)) { memo.emplace(id, std::pair{a, b}); return true; }
        bad.emplace(id, 1);
        return false;
    }
    // Common period of the sin/cos(a*x+b) factors, or 0 if none applies.
    long double oscPeriod(Id f) {
        if (containsInt(f)) return 0.0L;
        std::vector<long double> om;
        std::vector<Id> st{f};
        std::vector<char> seen(t.size(), 0);
        std::unordered_map<Id, std::pair<long double, long double>> memo;
        std::unordered_map<Id, char> bad;
        while (!st.empty()) {
            const Id i = st.back(); st.pop_back();
            if (i >= t.size() || seen[i]) continue;
            seen[i] = 1;
            const Node nd = t[i];
            if (nd.op == Op::Sin || nd.op == Op::Cos || nd.op == Op::Tan) {
                long double a, b;
                if (affineX(nd.a, a, b, memo, bad, 0) && a != 0.0L) {
                    if (nd.op == Op::Tan) return 0.0L;  // poles on the path
                    om.push_back(std::fabs(a));
                }
            }
            if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY ||
                nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU ||
                nd.op == Op::Param) continue;
            st.push_back(nd.a);
            if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
                nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min || nd.op == Op::Hyp2F1 || nd.op == Op::CDilog || nd.op == Op::CGammaInc || nd.op == Op::AppellF1 || nd.op == Op::SCHyp2F1)
                st.push_back(nd.b);
            if (nd.op == Op::SHyp2F1)
                for (Id q : symHypParams[static_cast<std::size_t>(nd.n)]) st.push_back(q);
            if (nd.op == Op::SBessel)
                st.push_back(symBesselParams[static_cast<std::size_t>(nd.n)]);
            if (nd.op == Op::SHyp1F1)
                for (Id q : symHyp1Params[static_cast<std::size_t>(nd.n)]) st.push_back(q);
            if (nd.op == Op::SCHyp2F1)
                for (Id q : symCHypParams[static_cast<std::size_t>(nd.n)]) st.push_back(q);
        }
        if (om.empty()) return 0.0L;
        const long double w0 = om[0];
        long long lcm = 1;
        for (long double w : om) {
            const long double ratio = w / w0;
            int qfound = 0;
            for (int q = 1; q <= 12; ++q) {
                const long double r = ratio * q;
                if (std::fabs(r - std::round(r)) <= 1e-9L * std::max(1.0L, r)) { qfound = q; break; }
            }
            if (!qfound) return 0.0L;  // incommensurate frequencies
            { long long g = lcm, h = qfound; while (h) { const long long r = g % h; g = h; h = r; } lcm = lcm / g * qfound; }
            if (lcm > 60) return 0.0L;
        }
        return 2.0L * std::numbers::pi_v<long double> / w0 * static_cast<long double>(lcm);
    }

    // Round 931 (robustness sweep): a slow same-sign oscillatory
    // tail -- (2+sin x)/(x ln^2 x), (2+sin x)/x^1.01 -- capped the
    // far octave panels of round 930 and fell back to the mapped
    // tail panel, returning a plausible wrong number (28.2 for
    // 199.6). Decompose instead: the period mean g(d) of the
    // integrand at distance d from the base is smooth, so its
    // integral from d0 to infinity is summed over doubling blocks
    // (Gauss-Legendre on g, local least-squares period mean) with
    // the same power-law / ln-law tail model as the far blocks;
    // the zero-mean oscillatory remainder beyond d0 is summed
    // from the harmonic coefficients of the local fit at d0.
    // Blocks stop at
    // d=2^40: beyond that a double cannot even represent the
    // sample offsets inside one period. Returns 1 on success,
    // -1 for a divergent mean tail, 0 when unresolved (caller
    // then refuses cleanly if the sampled tail is material --
    // never the old silent fallback). Domain: real integrand,
    // sin/cos of affine arguments (oscPeriod), envelope slowly
    // varying over one period at d0.
    template <typename Real, typename SampleFn>
    int oscMeanTail(SampleFn sample, Real base, int dir, Real T, Real d0,
                    Real scale, Real& tail) {
        // Smooth period mean by local least squares: fit
        // {1, u, sin/cos(h*w*s), u*sin/cos(h*w*s), h=1..3} over
        // s in [d-T, d+T] (u=(s-d)/T) and take the intercept.
        // A plain trapezoid period mean still carries an
        // oscillatory component of amplitude ~env'(d) (envelope
        // slope coupling), and the wide Gauss-Legendre block
        // panels alias it into a ~1e-5 relative error; the fit
        // with linear-envelope harmonic terms removes it. The
        // oscillatory tail beyond d0 comes from the same fit at
        // d0 by Abel summation of each harmonic term.
        constexpr int N = 64, M = 14;
        const Real w = Real(2) * std::numbers::pi_v<Real> / T;
        auto meanAt = [&](Real d, Real* env, Real* coefOut) -> Real {
            Real ata[M][M] = {}, atb[M] = {}, vals[N];
            for (int i = 0; i < N; ++i) {
                const Real t = -T + (Real(i) + Real(0.5L)) * (2 * T / N);
                const Real v = sample(base + dir * (d + t));
                if (!std::isfinite(v)) return std::numeric_limits<Real>::quiet_NaN();
                vals[i] = v;
                const Real u = t / T;
                Real phi[M] = {1, u};
                for (int h = 1; h <= 3; ++h) {
                    const Real sn = std::sin(h * w * (d + t));
                    const Real cs = std::cos(h * w * (d + t));
                    phi[2 + 4 * (h - 1)] = sn;     phi[3 + 4 * (h - 1)] = cs;
                    phi[4 + 4 * (h - 1)] = u * sn; phi[5 + 4 * (h - 1)] = u * cs;
                }
                for (int r = 0; r < M; ++r) {
                    atb[r] += phi[r] * v;
                    for (int c = 0; c < M; ++c) ata[r][c] += phi[r] * phi[c];
                }
            }
            Real coef[M];
            for (int c = 0; c < M; ++c) {  // Gaussian elimination, partial pivot
                int piv = c;
                for (int r = c + 1; r < M; ++r)
                    if (std::fabs(ata[r][c]) > std::fabs(ata[piv][c])) piv = r;
                if (std::fabs(ata[piv][c]) <= Real(1e-30L))
                    return std::numeric_limits<Real>::quiet_NaN();
                if (piv != c) {
                    for (int k = c; k < M; ++k) std::swap(ata[piv][k], ata[c][k]);
                    std::swap(atb[piv], atb[c]);
                }
                for (int r = c + 1; r < M; ++r) {
                    const Real f = ata[r][c] / ata[c][c];
                    for (int k = c; k < M; ++k) ata[r][k] -= f * ata[c][k];
                    atb[r] -= f * atb[c];
                }
            }
            for (int c = M - 1; c >= 0; --c) {
                Real sum = atb[c];
                for (int k = c + 1; k < M; ++k) sum -= ata[c][k] * coef[k];
                coef[c] = sum / ata[c][c];
            }
            if (coefOut) for (int k = 0; k < M; ++k) coefOut[k] = coef[k];
            if (env) {
                *env = 0;
                for (int i = 0; i < N; ++i)
                    *env = std::max(*env, std::fabs(vals[i] - coef[0]));
            }
            return coef[0];
        };
        Real env = 0, coef0[M];
        const Real g0 = meanAt(d0, &env, coef0);
        if (!std::isfinite(g0)) return 0;
        Real osc = 0;
        for (int h = 1; h <= 3; ++h) {
            const Real a = coef0[2 + 4 * (h - 1)], b = coef0[3 + 4 * (h - 1)];
            const Real a1 = coef0[4 + 4 * (h - 1)], b1 = coef0[5 + 4 * (h - 1)];
            const Real ph = h * w * d0;
            osc += (a * std::cos(ph) - b * std::sin(ph)) / (h * w)
                 - (a1 * std::sin(ph) + b1 * std::cos(ph)) / (T * (h * w) * (h * w));
        }
        std::vector<Real> B, D;
        bool negligible = false;
        Real d = d0;
        while (d < Real(1099511627776.0L) && B.size() < 48) {  // 2^40
            const Real d1 = d * 2;
            // Fixed 10-point Gauss-Legendre on two subpanels: g is
            // smooth (period mean), and adaptive Simpson to a tight
            // tolerance cost tens of seconds of tape evaluations.
            static constexpr double kGlX[5] = {0.1488743389816312, 0.4333953941292472,
                                               0.6794095682990244, 0.8650633666889845,
                                               0.9739065285171717};
            static constexpr double kGlW[5] = {0.2955242247147529, 0.2692667193099963,
                                               0.2190863625159820, 0.1494513491505806,
                                               0.0666713443086881};
            auto gl10 = [&](Real a, Real b) -> Real {
                const Real m = (a + b) / 2, h = (b - a) / 2;
                Real sum = 0;
                for (int i = 0; i < 5; ++i) {
                    const Real gl = meanAt(m - h * Real(kGlX[i]), nullptr, nullptr);
                    const Real gr = meanAt(m + h * Real(kGlX[i]), nullptr, nullptr);
                    if (!std::isfinite(gl) || !std::isfinite(gr))
                        return std::numeric_limits<Real>::quiet_NaN();
                    sum += Real(kGlW[i]) * (gl + gr);
                }
                return sum * h;
            };
            const Real blk = gl10(d, d * Real(1.5L)) + gl10(d * Real(1.5L), d1);
            if (!std::isfinite(blk)) return 0;
            B.push_back(blk); D.push_back(d); d = d1;
            if (B.size() >= 6 && std::fabs(blk) <= Real(1e-14L) * scale &&
                std::fabs(blk) <= Real(0.9L) * std::fabs(B[B.size() - 2])) {
                negligible = true; break;
            }
        }
        Real meanSum = 0;
        for (Real b : B) meanSum += b;
        Real beyond = 0;
        const int m = static_cast<int>(B.size());
        if (!negligible && m >= 11 && std::fabs(B[m - 1]) > Real(1e-13L) * scale) {
            for (int j = m - 11; j < m; ++j)
                if (B[j] == 0 || (B[j] > 0) != (B[m - 1] > 0)) return 0;
            // Model selection by fit residual over the last 11
            // blocks: power law log B linear in block index, ln law
            // log B linear in log ln D. (A q-ratio threshold
            // misclassified the ln law at D~2^39, where -log q
            // shrinks only by a factor 0.87 over five blocks.)
            Real lb[11], xx[11];
            for (int j = 0; j < 11; ++j) {
                lb[j] = std::log(std::fabs(B[m - 11 + j]));
                xx[j] = std::log(std::log(D[m - 11 + j]));
            }
            const Real slope = (lb[10] - lb[0]) / 10;
            const Real q = std::exp(slope);
            Real resP = 0, resL = 0;
            const Real pFit = -(lb[10] - lb[0]) / (xx[10] - xx[0]);
            for (int j = 0; j < 11; ++j) {
                resP = std::max(resP, std::fabs(lb[j] - (lb[0] + slope * j)));
                resL = std::max(resL, std::fabs(lb[j] - (lb[0] - pFit * (xx[j] - xx[0]))));
            }
            if (resL < resP) {
                // Solve p from the exact ln-law block ratio
                // B(D) ~ (ln D)^-(p-1) - (ln 2D)^-(p-1) by bisection.
                const Real target = lb[10] - lb[0];
                auto logRatio = [&](Real pp) {
                    auto blk = [&](Real dd) {
                        return std::pow(std::log(dd), -(pp - 1)) -
                               std::pow(std::log(2 * dd), -(pp - 1));
                    };
                    return std::log(blk(D[m - 1]) / blk(D[m - 11]));
                };
                Real lo = Real(1.01L), hi = Real(10.0L);
                if (logRatio(lo) < target || logRatio(hi) > target) return 0;
                for (int it = 0; it < 80; ++it) {
                    const Real mid = (lo + hi) / 2;
                    if (logRatio(mid) > target) lo = mid; else hi = mid;
                }
                const Real pp = (lo + hi) / 2;
                if (!(pp > Real(1.25L))) return -1;
                const Real ratio = std::pow(std::log(2 * D[m - 1]) / std::log(D[m - 1]),
                                            pp - 1);
                beyond = B[m - 1] / (ratio - 1);
            } else {
                if (!(q < Real(0.9999L))) return -1;
                beyond = B[m - 1] * q / (1 - q);  // power law: geometric
            }
        }
        tail = meanSum + beyond + osc;
        const Real errEst = env * T * (T / d0);
        if (errEst > Real(1e-7L) * (scale + std::fabs(tail))) return 0;
        return 1;
    }
    // Round 932 (robustness sweep): a divergent or slow endpoint
    // singularity on a finite interval returned a plausible wrong
    // number -- int(1/x,0,1)=33.37, int(1/x^2,0,1)=1.9e14,
    // int(1/(x|ln x|),0,0.5)=6.93, int((2+sin(1/x))/x,0,1)=65.3,
    // and the slow convergent int(1/(x|ln x|^1.5),0,0.5)=2.327 for
    // 2.402 (precise: 1044.9 for the first, 2.340 for the last).
    // The adaptive panels cap out at the endpoint and tanh-sinh
    // either overflows (double: the capped panel sum stands) or
    // returns its last level (long double). This is the finite
    // analogue of rounds 930/931: integrate the half next to the
    // singular endpoint in u = -ln(distance/half), where the
    // endpoint is u -> infinity and F(u) = f(endpoint + dir*half
    // e^-u) * half e^-u. Unit blocks in u plus a tail model
    // log|F| = logC - a*u - p*log(u+c) fitted on integer-u samples
    // (a = 1-alpha for x^-alpha, p for 1/(x|ln x|^p), both for
    // mixed) decide: negligible blocks or a fitted tail give the
    // near integral accurately; q >= 0.9999 per unit u, a growing
    // block, or a ln-law with p <= 1.35 (a <= 0.0005) is a clear
    // divergence error; a sign-changing far field whose blocks do
    // not decay (sin(1/x)/x, cos(1/x)/x: conditionally convergent
    // but unresolved here) is a clean refusal, never the old
    // number; a sign-changing far field with decaying blocks
    // (sin(1/x)/sqrt(x)) keeps the old quadrature, which is
    // accurate there. Declared limits: x^-alpha with alpha >
    // 0.9999 and 1/(x|ln x|^p) with p <= 1.35 are reported
    // divergent/too slow; a finite-but-huge endpoint value does
    // not trigger this path; an interior singularity is out of
    // scope. Returns 0 ok (result set), 1 divergent, 2 unresolved,
    // 3 keep the old quadrature. Domain: real integrand, sample(x)
    // is the effective integrand (kernel included by the caller).
    template <typename Real, typename SampleFn>
    int endpointNear(SampleFn sample, Real endpoint, int dir, Real half,
                     Real& result) {
        const Real eps = std::numeric_limits<Real>::epsilon();
        // Round 933: blocks stop at the clean limit. Past
        // d ~ 1e8*eps*|endpoint| the rounded x = endpoint + dir*d
        // carries relative distance error eps*|endpoint|/(2d) that
        // polluted the block sum (int(1/sqrt(1-x),0,1) was off by
        // 2.2e-9, int(ln(1-x),0,1) by 1e-10); the fitted model tail
        // starts at the clean limit instead.
        int J = sizeof(Real) > 8 ? 64 : 48;
        while (J > 0 && endpoint != 0 &&
               half * std::exp(-static_cast<Real>(J)) <=
                   1e8L * eps * std::fabs(endpoint))
            --J;
        bool trackSign = false, badSample = false;
        Real posMax = 0, negMax = 0, blockMax = 0;
        // Round 936: at a nonzero endpoint the rounded
        // x = endpoint + dir*d sits at actual distance
        // d' = |x - endpoint| != d, so the sample is F(u') at
        // u' = -ln(d'/half), not F(u). Labelling it F(u) injected
        // log-noise ~alpha*eps*|endpoint|/d into the tail fit
        // (resid ~1e-10 at endpoint 1 vs ~1e-16 at endpoint 0) and
        // the window-spread gate then refused slow tails that are
        // in fact resolved -- int((1-x)^-0.9,0,1) and
        // int(1/((1-x)|ln(1-x)|^1.5),0.5,1) were clean refusals,
        // and accepted (1-x)^-0.75 carried 1e-11 of node-
        // displacement error. Return the actual node u' with the
        // value v*d' and run Simpson on the (barely) irregular
        // actual nodes; the fit below also reads u'. Endpoint 0
        // keeps u' = u exactly, byte-identical to before.
        auto F = [&](Real u) -> std::pair<Real, long double> {
            const Real d = half * std::exp(-u);
            const Real x = endpoint + dir * d;
            if (x == endpoint) return {0, u};
            Real v;
            try { v = sample(x); } catch (...) { badSample = true; return {0, u}; }
            long double ua = u;
            Real dd = d;
            if (endpoint != 0) {
                const long double dact = std::fabs(
                    static_cast<long double>(x) -
                    static_cast<long double>(endpoint));
                if (dact > 0) {
                    ua = -std::log(dact / static_cast<long double>(half));
                    dd = static_cast<Real>(dact);
                }
            }
            const Real r = v * dd;
            if (!std::isfinite(r)) { badSample = true; return {0, ua}; }
            if (trackSign) {
                if (r > posMax) posMax = r;
                if (-r > negMax) negMax = -r;
                if (std::fabs(r) > blockMax) blockMax = std::fabs(r);
            }
            return {r, ua};
        };
        // Simpson on three actual nodes (equal spacing keeps the
        // old formula exactly).
        auto simpW = [](long double x0, long double x1, long double x2,
                        Real f0, Real f1, Real f2) -> Real {
            const long double h0 = x1 - x0, h1 = x2 - x1, H = h0 + h1;
            if (h0 == h1)
                return static_cast<Real>(H) / 6 * (f0 + 4 * f1 + f2);
            return static_cast<Real>(H * (2 * h0 - h1) / (6 * h0)) * f0 +
                   static_cast<Real>(H * H * H / (6 * h0 * h1)) * f1 +
                   static_cast<Real>(H * (2 * h1 - h0) / (6 * h1)) * f2;
        };
        const Real tolF = sizeof(Real) > 8 ? 1e-16L : 2e-14;
        long budget = 0;
        bool capped = false;
        std::function<Real(long double, long double, long double,
                           Real, Real, Real, Real, Real, int)> simp =
            [&](long double a, long double b, long double m,
                Real fa, Real fb, Real fm, Real whole,
                Real tol, int depth) -> Real {
            if (depth <= 0 || budget <= 0) { capped = true; return whole; }
            budget -= 2;
            const auto [flm, lm] = F(static_cast<Real>(0.5L * (a + m)));
            const auto [frm, rm] = F(static_cast<Real>(0.5L * (m + b)));
            const Real left = simpW(a, lm, m, fa, flm, fm);
            const Real right = simpW(m, rm, b, fm, frm, fb);
            const Real delta = left + right - whole;
            if (std::fabs(delta) <= 15 * tol)
                return left + right + delta / 15;
            return simp(a, m, lm, fa, fm, flm, left, 0.5L * tol, depth - 1) +
                   simp(m, b, rm, fm, fb, frm, right, 0.5L * tol, depth - 1);
        };
        std::vector<Real> B, Fint, M;
        std::vector<long double> U;
        Real sum = 0, sumAbs = 0;
        bool negligible = false;
        int jUsed = 0;
        for (int j = 0; j < J; ++j) {
            const auto [fj, uj] = F(static_cast<Real>(j));
            const auto [fj1, uj1] = F(static_cast<Real>(j + 1));
            if (static_cast<int>(Fint.size()) == j) {
                Fint.push_back(fj);
                U.push_back(uj);
            }
            Fint.push_back(fj1);
            U.push_back(uj1);
            if (badSample) { if (envFlagOn("CALC_ENDPOINT_DEBUG")) std::fprintf(stderr,"endpointNear badSample j=%d\n",j); return j >= 12 ? 1 : 2; }
            trackSign = true;
            blockMax = 0;
            if (j == 12) { posMax = 0; negMax = 0; }
            const auto [fm, um] = F(j + 0.5L);
            const Real whole = simpW(uj, um, uj1, fj, fm, fj1);
            budget = j < 12 ? 65536 : 8192;
            capped = false;
            // Round 933 had a tolerance floor at the x-rounding
            // noise level eps*|endpoint|/d; round 936's actual-node
            // samples carry no such noise, and the floor itself
            // capped late blocks at ~3e-8 relative (the remaining
            // ~5e-13 in int((1-x)^-0.9,0,1)). Plain tolF it is.
            Real tol = tolF * (std::fabs(fj) + std::fabs(fj1)) + 1e-290L;
            const Real bj = simp(uj, uj1, um, fj, fj1, fm, whole, tol, 18);
            trackSign = false;
            if (badSample) { if (envFlagOn("CALC_ENDPOINT_DEBUG")) std::fprintf(stderr,"endpointNear badSample j=%d\n",j); return j >= 12 ? 1 : 2; }
            if (capped && j < 4 &&
                std::fabs(bj) > 1e-9L * (1 + sumAbs))
                { if (envFlagOn("CALC_ENDPOINT_DEBUG")) std::fprintf(stderr,"endpointNear capped j=%d bj=%Lg sumAbs=%Lg\n",j,(long double)bj,(long double)sumAbs); return 2; }  // interior pole / unresolved peak in near half
            B.push_back(bj);
            M.push_back(blockMax);
            sum += bj;
            sumAbs += std::fabs(bj);
            jUsed = j + 1;
            if (j >= 20 && std::fabs(bj) <= 1e-15L * sumAbs &&
                std::fabs(bj) <= 0.5L * std::fabs(B[static_cast<std::size_t>(j - 1)])) {
                negligible = true;
                break;
            }
        }
        const Real maxMag = std::max(posMax, negMax);
        const bool signChanging =
            maxMag > 0 && posMax > 1e-9L * maxMag && negMax > 1e-9L * maxMag;
        if (signChanging) {
            if (negligible) return 3;
            const int n = static_cast<int>(M.size());
            if (n < 16) return 2;
            Real last = 0, prev = 0;
            for (int j = n - 8; j < n; ++j) last += M[static_cast<std::size_t>(j)];
            for (int j = n - 16; j < n - 8; ++j) prev += M[static_cast<std::size_t>(j)];
            if (last > 1e-11L * sumAbs && last > 0.25L * prev) { if (envFlagOn("CALC_ENDPOINT_DEBUG")) std::fprintf(stderr,"endpointNear signChanging last=%Lg prev=%Lg sumAbs=%Lg negligible=%d\n",(long double)last,(long double)prev,(long double)sumAbs,(int)negligible); return 2; }
            return 3;
        }
        if (negligible) { result = sum; return 0; }
        const int n = static_cast<int>(B.size());
        if (n < 6) { if (envFlagOn("CALC_ENDPOINT_DEBUG")) std::fprintf(stderr,"endpointNear n<6\n"); return 2; }
        const Real blast = B[static_cast<std::size_t>(n - 1)];
        const Real bprev = B[static_cast<std::size_t>(n - 6)];
        if (blast == 0) { result = sum; return 0; }  // far field underflowed: tail negligible
        if (bprev == 0 || (blast > 0) != (bprev > 0)) { if (envFlagOn("CALC_ENDPOINT_DEBUG")) std::fprintf(stderr,"endpointNear blast sign %Lg %Lg\n",(long double)blast,(long double)bprev); return 2; }
        const Real q = std::pow(std::fabs(blast / bprev), 0.2L);
        // Round 1205: q >= 0.9999 used to declare divergence
        // outright, refusing the convergent x^-0.99995 /
        // x^-0.999999 (truths 20000 / 1e6) as "diverges". The
        // fitted model below separates a tiny positive a (power
        // law, convergent) from a = 0 with p <= 1 (divergent)
        // far more sharply than the block ratio; q only decides
        // when no model fits (see the noFit branch).
        const Real sign = blast > 0 ? 1 : -1;
        const Real tailEst = q < 1 ? std::fabs(blast) * q / (1 - q)
                                   : std::numeric_limits<Real>::infinity();
        if (tailEst <= tolF * sumAbs) { result = sum + sign * tailEst; return 0; }
        // Fit log|F(u)| = b0 - a*(u-jmid) - p*(log(u+c)-log(jmid+c))
        // [+ k1 e^-(u-j0) + k2 e^-2(u-j0)] on integer-u samples, in
        // long double with a centered basis (the uncentered normal
        // equations lose the tail to collinearity between a and p).
        // Round 933: the widest window first -- a late narrow window
        // is ill-conditioned for a ln-law tail (precise
        // int(1/(x|ln x|^1.5),0,0.5) was off by 2.3e-8 from the
        // 36..64 window). The e^-u/e^-2u terms, tried only when the
        // plain model does not fit, absorb an analytic-in-distance
        // correction factor (1/sqrt(x(1-x)) at either end: plain
        // resid 2.7e-5, corrected 6e-11); trying them first would
        // fit sample noise and wreck slow tails. The next accepted
        // window must agree on the tail, else the extrapolation is
        // not trustworthy at this endpoint (clean refusal, never a
        // wrong number; round 936 removed the x-rounding noise that
        // used to force that refusal at nonzero endpoints).
        struct Fit { bool ok = false; long double resid = 1e30L, c = 0;
                     long double coef[7] = {}; int j0 = 0; long double jmid = 0, u0 = 0;
                     long double tail = 0; };
        // mode: 0 full, 1 a=0 (pure ln-law), 2 p=0 (pure power).
        // A fitted a ~ 1e-16 is noise, but in the tail integral it
        // acts as a cutoff at u ~ 1/a and eats ~2/sqrt(1/a) of a
        // ln-law tail (1/(x|ln x|^1.5) lost 2e-8 that way), so the
        // simpler model wins whenever its resid ties the full one.
        auto fitWindow = [&](int j0, int extra, int mode) -> Fit {
            Fit out;
            out.j0 = j0;
            out.u0 = U[static_cast<std::size_t>(j0)];
            int cols[7], nb = 0;
            cols[nb++] = 0;
            if (mode != 1) cols[nb++] = 1;
            if (mode != 2) cols[nb++] = 2;
            if (extra) { cols[nb++] = 3; cols[nb++] = 4;
                             cols[nb++] = 5; cols[nb++] = 6; }
            const long double jmid = 0.5L * (U[static_cast<std::size_t>(j0)] + U[static_cast<std::size_t>(jUsed)]);
            out.jmid = jmid;
            auto fitFor = [&](long double c, long double* coef) -> long double {
                long double S[7][8] = {};
                const long double tmid = std::log(jmid + c);
                for (int j = j0; j <= jUsed; ++j) {
                    const Real fv = Fint[static_cast<std::size_t>(j)];
                    if (fv == 0 || !std::isfinite(fv) || (fv > 0) != (sign > 0))
                        return 1e30L;
                    const long double uj = U[static_cast<std::size_t>(j)];
                    long double basis[7] = {1, -(uj - jmid),
                                            -(std::log(uj + c) - tmid),
                                            std::exp(-0.5L * (uj - out.u0)),
                                            std::exp(-(uj - out.u0)),
                                            std::exp(-1.5L * (uj - out.u0)),
                                            std::exp(-2.0L * (uj - out.u0))};
                    const long double y = std::log(std::fabs(
                        static_cast<long double>(fv)));
                    for (int r = 0; r < nb; ++r) {
                        for (int t = 0; t < nb; ++t)
                            S[r][t] += basis[cols[r]] * basis[cols[t]];
                        S[r][nb] += basis[cols[r]] * y;
                    }
                }
                for (int col = 0; col < nb; ++col) {
                    int piv = col;
                    for (int r = col + 1; r < nb; ++r)
                        if (std::fabs(S[r][col]) > std::fabs(S[piv][col])) piv = r;
                    if (std::fabs(S[piv][col]) < 1e-290L) return 1e30L;
                    for (int t = col; t <= nb; ++t) std::swap(S[col][t], S[piv][t]);
                    for (int r = 0; r < nb; ++r) {
                        if (r == col) continue;
                        const long double f = S[r][col] / S[col][col];
                        for (int t = col; t <= nb; ++t) S[r][t] -= f * S[col][t];
                    }
                }
                for (int i = 0; i < 7; ++i) coef[i] = 0;
                for (int i = 0; i < nb; ++i) coef[cols[i]] = S[i][nb] / S[i][i];
                long double resid = 0;
                for (int j = j0; j <= jUsed; ++j) {
                    const long double uj = U[static_cast<std::size_t>(j)];
                    long double basis[7] = {1, -(uj - jmid),
                                            -(std::log(uj + c) - tmid),
                                            std::exp(-0.5L * (uj - out.u0)),
                                            std::exp(-(uj - out.u0)),
                                            std::exp(-1.5L * (uj - out.u0)),
                                            std::exp(-2.0L * (uj - out.u0))};
                    long double pred = 0;
                    for (int i = 0; i < 7; ++i) pred += coef[i] * basis[i];
                    resid = std::max(resid, std::fabs(
                        pred - std::log(std::fabs(static_cast<long double>(
                                   Fint[static_cast<std::size_t>(j)])))));
                }
                return resid;
            };
            long double bestC = 0, bestResid = 1e30L, bestCoef[7] = {};
            const long double grid[] = {-4, -2, -1, 0, 0.5L, 1, 2, 4, 8, 16, 32, 50};
            for (long double c : grid) {
                if (out.u0 + c <= 0.5L) continue;
                long double coef[7] = {};
                const long double r = fitFor(c, coef);
                if (r < bestResid) {
                    bestResid = r; bestC = c;
                    for (int i = 0; i < 7; ++i) bestCoef[i] = coef[i];
                }
            }
            long double lo = bestC - 2, hi = bestC + 2;
            if (lo < -out.u0 + 0.5L) lo = -out.u0 + 0.5L;
            for (int it = 0; it < 70; ++it) {
                const long double m1 = lo + 0.382L * (hi - lo),
                                  m2 = lo + 0.618L * (hi - lo);
                long double c1[7] = {}, c2[7] = {};
                if (fitFor(m1, c1) < fitFor(m2, c2)) hi = m2;
                else lo = m1;
            }
            {
                long double coef[7] = {};
                const long double r = fitFor(0.5L * (lo + hi), coef);
                if (r < bestResid) {
                    bestResid = r; bestC = 0.5L * (lo + hi);
                    for (int i = 0; i < 7; ++i) bestCoef[i] = coef[i];
                }
            }
            out.resid = bestResid;
            out.c = bestC;
            for (int i = 0; i < 7; ++i) out.coef[i] = bestCoef[i];
            out.ok = bestResid <= 1e-9L;
            return out;
        };
        auto tailOf = [&](Fit& f) -> bool {
            long double a = f.coef[1];
            if (a < 0) a = 0;  // caller rejects a < -1e-6 as divergent
            const long double b0 = f.coef[0], pp = f.coef[2];
            const long double c = f.c, jmid = f.jmid;
            const long double tmid = std::log(jmid + c);
            // Tail integral of the fitted model in t = log(u+c):
            // int exp(b0 - a*(e^t-c-jmid) - pp*(t-tmid)
            //         + k1 e^-(u-j0) + k2 e^-2(u-j0) + t) dt.
            auto model = [&](long double t) -> long double {
                const long double u = std::exp(t) - c;
                return std::exp(b0 - a * (u - jmid) - pp * (t - tmid) +
                                f.coef[3] * std::exp(-0.5L * (u - f.u0)) +
                                f.coef[4] * std::exp(-(u - f.u0)) +
                                f.coef[5] * std::exp(-1.5L * (u - f.u0)) +
                                f.coef[6] * std::exp(-2.0L * (u - f.u0)) + t);
            };
            const long double uEnd = U[static_cast<std::size_t>(jUsed)];
            const long double t0 = std::log(uEnd + c);
            // Round 1205: a pure ln-law model (a = 0, no correction
            // terms) is exp(e0 - (pp-1)(t-t0)) in t, so its tail is
            // model(t0)/(pp-1) exactly. The old Simpson range capped
            // at t0+60 truncated it: for pp = 1.2 the model decays
            // like e^-0.2t in t and the cut tail was 1.4e-5 absolute
            // (int(1/(x|ln x|^1.2),0,0.5) off by 2.6e-6 relative in
            // both modes, now that the classification accepts it).
            if (a == 0 && f.coef[3] == 0 && f.coef[4] == 0 &&
                f.coef[5] == 0 && f.coef[6] == 0) {
                if (!(pp > 1.0L)) { f.tail = 0; return false; }
                f.tail = model(t0) / (pp - 1.0L);
                return std::isfinite(f.tail);
            }
            long double t1 = t0 + 1;
            const long double e0 = b0 - a * (uEnd - jmid) -
                                   pp * (t0 - tmid) + t0;
            while (t1 < t0 + 400 &&
                   b0 - a * (std::exp(t1) - c - jmid) - pp * (t1 - tmid) + t1 >
                       e0 - 50)
                t1 += 1;
            const int N = 8192 * static_cast<int>(
                std::ceil(std::max(1.0L, (t1 - t0) / 60.0L)));
            long double acc = model(t0) + model(t1);
            for (int i = 1; i < N; ++i) {
                const long double t = t0 + (t1 - t0) * i / N;
                acc += (i % 2 ? 4 : 2) * model(t);
            }
            f.tail = acc * (t1 - t0) / (3 * N);
            return std::isfinite(f.tail);
        };
        Fit primary;
        bool havePrimary = false, spreadChecked = false;
        const int step = jUsed <= 20 ? 2 : 4;
        for (int j0 = 6; j0 + 8 <= jUsed; j0 += step) {
            Fit f;
            for (int extra = 0; extra <= 1 && !f.ok; ++extra) {
                Fit cand[3] = {fitWindow(j0, extra, 1),
                               fitWindow(j0, extra, 2),
                               fitWindow(j0, extra, 0)};
                long double minResid = 1e30L;
                for (const Fit& g : cand)
                    if (g.ok) minResid = std::min(minResid, g.resid);
                for (const Fit& g : cand)
                    if (g.ok && g.resid <= 8 * minResid + 4 * tolF) {
                        f = g;
                        break;
                    }
            }
            if (!f.ok) continue;
            if (!tailOf(f)) continue;
            if (!havePrimary) { primary = f; havePrimary = true; continue; }
            const long double spread = std::fabs(f.tail - primary.tail);
            if (envFlagOn("CALC_ENDPOINT_DEBUG"))
                std::fprintf(stderr,"endpointNear window j0=%d resid=%Lg tail=%Lg primaryTail=%Lg primaryResid=%Lg spread=%Lg a=%Lg pp=%Lg c=%Lg\n",j0,f.resid,f.tail,primary.tail,primary.resid,spread,f.coef[1],f.coef[2],f.c);
            if (spread > 100.0L * tolF * (sumAbs + std::fabs(primary.tail)))
                return 2;  // extrapolation not trustworthy here
            spreadChecked = true;
            break;
        }
        (void)spreadChecked;
        if (!havePrimary) {
            if (envFlagOn("CALC_ENDPOINT_DEBUG"))
                std::fprintf(stderr,"endpointNear noFit tailEst=%Lg sumAbs=%Lg jUsed=%d\n",(long double)tailEst,(long double)sumAbs,jUsed);
            if (!(q < 0.9999L)) return 1;  // blocks do not decay, no model
            if (tailEst > 1e-9L * sumAbs) return 2;
            result = sum + sign * tailEst;
            return 0;
        }
        const long double a = primary.coef[1], pp = primary.coef[2];
        if (envFlagOn("CALC_ENDPOINT_DEBUG"))
            std::fprintf(stderr,"endpointNear primary j0=%d resid=%Lg tail=%Lg a=%Lg pp=%Lg c=%Lg jUsed=%d\n",primary.j0,primary.resid,primary.tail,a,pp,primary.c,jUsed);
        if (a < -1e-6L) return 1;
        // Round 1205: the old a <= 0.0005 && p <= 1.35 cutoff
        // refused x^-0.9995 in std mode (fitted a a hair below
        // 0.0005, precise a hair above) and the convergent
        // ln-law 1/(x|ln x|^1.2). Divergence is a = 0 with
        // p <= 1 (pure 1/x is a = p = 0); any a > 0 power law
        // converges, and the fit resid + window spread already
        // gate the extrapolation. A tiny a is only trusted
        // when the model is essentially exact on the window
        // (resid at rounding level): a corrected divergent
        // 1/(x(1+eps*ln(1/x))) fits a ~ eps with resid orders
        // above rounding, and is a clean refusal instead.
        if (a <= 1e-9L && pp <= 1.000001L) return 1;
        if (a < 0.0005L && pp <= 1.35L &&
            primary.resid > 100.0L * tolF)
            return 2;  // tiny-a extrapolation not trustworthy here
        result = sum + sign * primary.tail;
        return 0;
    }

    // Round 934 (robustness sweep): an interior singularity on a
    // finite interval returned a plausible wrong number from the
    // capped panels -- int(1/abs(x-1),0,2)=23.77, int(1/(x-1)^2,0,2)
    // =178841, int(exp(1/(x-1)),0,2)=3e33, and the convergent
    // int(1/sqrt(abs(x-1)),0,2)=3.9919 for 4 (all CALC_SYMBOLIC=0;
    // precise 1/abs(x-1) gave 16.89). Locate it and split there:
    // each half then has the singularity at an endpoint, where
    // endpointNear (round 932/933) decides convergence, divergence
    // or clean refusal. Detection: a 256-cell scan for a strict
    // interior local maximum of |f| (or a nonfinite interior
    // sample), then a golden-section zoom on |f| inside the
    // bracketing cells. A pole/cusp grows without bound under the
    // zoom (ln|x-c| by ~6x from cell to ulp scale); a smooth bump
    // or oscillation saturates (growth ~1) and is left alone. A
    // very narrow smooth peak also grows and gets split at its
    // centre, which only helps the panels. Candidates within two
    // cells of an endpoint are not taken (that is endpointNear's
    // ground, and it keeps the split halves from re-detecting the
    // endpoint pole). Declared limits: a singularity masked on the
    // scan grid (numerator zero/oscillation at the pole, or a
    // stronger smooth variation hiding the local maximum), one
    // within two cells of an endpoint, and the tabulated F(x)
    // path (subdivide off) keep the old behaviour.
    template <typename Real, typename SampleFn>
    bool interiorSingularity(SampleFn sample, Real A, Real B, Real& cOut) {
        const int N = 256;
        std::vector<Real> av(N + 1, 0);
        std::vector<char> fin(N + 1, 0);
        auto probe = [&](Real x, Real& a) -> bool {
            try {
                const Real v = sample(x);
                if (!std::isfinite(v)) return false;
                a = std::fabs(v);
                return true;
            } catch (...) { return false; }
        };
        for (int i = 0; i <= N; ++i) {
            const Real x = A + (B - A) * i / N;
            fin[i] = probe(x, av[i]);
            if (!fin[i] && i > 0 && i < N) { cOut = x; return true; }
        }
        std::vector<int> cand;
        for (int i = 2; i <= N - 2; ++i)
            if (fin[i] && fin[i - 1] && fin[i + 1] && av[i] > 0 &&
                av[i] >= av[i - 1] && av[i] >= av[i + 1] &&
                (av[i] > av[i - 1] || av[i] > av[i + 1]))
                cand.push_back(i);
        std::sort(cand.begin(), cand.end(),
                  [&](int i, int j) { return av[i] > av[j]; });
        const Real eps = std::numeric_limits<Real>::epsilon();
        for (std::size_t ci = 0; ci < cand.size() && ci < 4; ++ci) {
            const int i = cand[ci];
            Real lo = A + (B - A) * (i - 1) / N;
            Real hi = A + (B - A) * (i + 1) / N;
            const Real gr = (std::sqrt(Real(5)) - 1) / 2;
            Real x1 = hi - gr * (hi - lo), x2 = lo + gr * (hi - lo);
            Real a1 = 0, a2 = 0;
            if (!probe(x1, a1)) { cOut = x1; return true; }
            if (!probe(x2, a2)) { cOut = x2; return true; }
            Real bestX = a1 > a2 ? x1 : x2, bestA = std::max(a1, a2);
            for (int it = 0; it < 160; ++it) {
                const Real mid = 0.5L * (lo + hi);
                if (hi - lo <= 16 * eps * std::max(Real(1), std::fabs(mid)))
                    break;
                if (a1 < a2) {
                    lo = x1; x1 = x2; a1 = a2;
                    x2 = lo + gr * (hi - lo);
                    if (!probe(x2, a2)) { cOut = x2; return true; }
                    if (a2 > bestA) { bestA = a2; bestX = x2; }
                } else {
                    hi = x2; x2 = x1; a2 = a1;
                    x1 = hi - gr * (hi - lo);
                    if (!probe(x1, a1)) { cOut = x1; return true; }
                    if (a1 > bestA) { bestA = a1; bestX = x1; }
                }
            }
            // The pole of an arithmetic expression sits on a
            // representable point (x-0.3 vanishes at double(0.3));
            // check the neighbouring ulps so the split point is
            // exact, not an ulp off (endpointNear's tail fit is
            // sensitive to that offset at a nonzero endpoint).
            Real up = bestX, dn = bestX;
            for (int k = 0; k < 8; ++k) {
                up = std::nextafter(up, B);
                dn = std::nextafter(dn, A);
                Real au = 0, ad = 0;
                if (!probe(up, au)) { cOut = up; return true; }
                if (!probe(dn, ad)) { cOut = dn; return true; }
                if (au > bestA) { bestA = au; bestX = up; }
                if (ad > bestA) { bestA = ad; bestX = dn; }
            }
            if (bestA > 4 * av[i]) { cOut = bestX; return true; }
            // Round 1205: a pole sitting on a grid point with a
            // finite huge value (tan(pi/2) = 1.6e16 on [0,pi],
            // where pi/2 is grid point 128) cannot grow 4x under
            // the zoom, so int(tan(x),0,pi) returned -0 from the
            // antiderivative across the pole. A value 1e8x its
            // two-cell neighbours that the zoom confirms is a
            // pole (or a peak narrower than panel/1e4, which the
            // written-centre bypass in the callers still clears).
            if (av[i] > 1e8L * std::max(av[i - 2], av[i + 2]) &&
                bestA >= 0.5L * av[i]) { cOut = bestX; return true; }
        }
        return false;
    }
    double runQuad(Ctx& c, double A, double B) {
        if (c.map >= 1 && c.map <= 3 && c.subdivide && c.n == 1) {
            // Round 1164: narrow peak on an infinite interval --
            // split off a finite window around the written centre
            // (geometric breakpoints resolve it there) and keep
            // the mapped tails outside the window.
            const double lo = c.map == 1 ? c.base : -std::numeric_limits<double>::infinity();
            const double hi = c.map == 2 ? c.base : std::numeric_limits<double>::infinity();
            auto sample = [&](double x) {
                if (c.var == 0) xv = x; else if (c.var == 1) yv = x; else zv = x;
                return eval(c.f);
            };
            for (long double cl : quadCentres(c.f, c.var, lo, hi)) {
                const double ctr = static_cast<double>(cl);
                if (!quadNarrowAt(ctr, 1.0, sample)) continue;
                double a = ctr - 2.0, b = ctr + 2.0;
                if (std::isfinite(lo)) a = std::max(a, lo);
                if (std::isfinite(hi)) b = std::min(b, hi);
                double r = 0.0;
                if (a > lo) {
                    Ctx cl2 = c;
                    if (std::isfinite(lo)) { cl2.map = 0; cl2.subdivide = true; r += runQuad(cl2, lo, a); }
                    else { cl2.map = 2; cl2.base = a; r += runQuad(cl2, 0.0, 1.0); }
                    c.capped = c.capped || cl2.capped;
                }
                { Ctx cf = c; cf.map = 0; cf.subdivide = true;
                  if (cf.panels <= 1) cf.panels = 256;
                  cf.endpointDone = false; cf.forceSing = 0;
                  r += runQuad(cf, a, b); c.capped = c.capped || cf.capped; }
                if (b < hi) {
                    Ctx cr = c;
                    if (std::isfinite(hi)) { cr.map = 0; cr.subdivide = true; r += runQuad(cr, b, hi); }
                    else { cr.map = 1; cr.base = b; r += runQuad(cr, 0.0, 1.0); }
                    c.capped = c.capped || cr.capped;
                }
                return r;
            }
        }
        if (c.map == 0 && c.subdivide && B > A) {
            // Round 934: split at an interior singularity (see
            // interiorSingularity); the halves decide at endpoints.
            double cc = 0;
            if (interiorSingularity([&](double x) { return g(c, x); },
                                    A, B, cc) &&
                !quadNarrowNear(c.f, c.var, A, B,
                                (B - A) / std::max(1, c.panels), cc,
                                [&](double x) { return g(c, x); })) {
                if (c.interiorDepth >= 8)
                    throw std::runtime_error(
                        "int: interior singularity unresolved");
                // Force the split point singular on both halves:
                // tan(pi/2) at the double nearest pi/2 is a finite
                // 1.6e16, so a finite-value check would miss it.
                Ctx cl = c, cr = c;
                cl.interiorDepth += 1; cr.interiorDepth += 1;
                cl.endpointDone = false; cr.endpointDone = false;
                cl.forceSing = 2; cr.forceSing = 1;
                return runQuad(cl, A, cc) + runQuad(cr, cc, B);
            }
        }
        if (c.map == 0 && !c.endpointDone && B > A) {
            // Round 932: singular finite endpoint (see endpointNear).
            auto endpointVal = [&](double x) {
                try { return g(c, x); }
                catch (...) { return std::numeric_limits<double>::quiet_NaN(); }
            };
            bool singL = (c.forceSing & 1) || !std::isfinite(endpointVal(A));
            bool singR = (c.forceSing & 2) || !std::isfinite(endpointVal(B));
            if (c.subdivide && (!singL || !singR)) {
                // Round 1205: finite-but-pole-like endpoint
                // (see endpointLayer).
                double dSat = 0;
                const int layL = singL ? 0 : endpointLayer(
                    [&](double x) { return g(c, x); }, A, +1,
                    0.5 * (B - A), dSat);
                const int layR = singR ? 0 : endpointLayer(
                    [&](double x) { return g(c, x); }, B, -1,
                    0.5 * (B - A), dSat);
                if (layL == 2 || layR == 2)
                    throw std::runtime_error(
                        "int: endpoint singularity unresolved (oscillatory or too slow)");
                if (layL == 1) singL = true;
                if (layR == 1) singR = true;
            }
            if (singL || singR) {
                const double mid = 0.5 * (A + B), half = 0.5 * (B - A);
                double left = 0, right = 0;
                int stL = 0, stR = 0;
                if (singL) stL = endpointNear(
                    [&](double x) { return g(c, x); }, A, +1, half, left);
                if (singR) stR = endpointNear(
                    [&](double x) { return g(c, x); }, B, -1, half, right);
                if ((stL == 1 || stR == 1) && !quadWorkExceeded)
                    throw std::runtime_error(
                        "int: integral diverges (endpoint singularity does not decay)");
                if ((stL == 2 || stR == 2) && !quadWorkExceeded)
                    throw std::runtime_error(
                        "int: endpoint singularity unresolved (oscillatory or too slow)");
                if (stL != 3 && stR != 3) {
                    if (!singL) { Ctx c2 = c; c2.endpointDone = true; c2.forceSing = 0; left = runQuad(c2, A, mid); }
                    if (!singR) { Ctx c2 = c; c2.endpointDone = true; c2.forceSing = 0; right = runQuad(c2, mid, B); }
                    return left + right;
                }
            }
        }
        auto [k0, e0, a0] = gk15(c, A, B);
        c.tol = c.tolScale * kTol * (1.0 + std::abs(k0));
        // Rounds 912/923: initial panels on a finite interval at
        // every nesting level (count in c.panels), so a narrow peak
        // or a fast oscillation is sampled instead of silently missed.
        double r;
        if (c.subdivide && c.panels > 1 && c.map != 0) {
            // Round 930 (robustness sweep): improper integrals whose
            // tail decays slowly -- or not at all -- returned a
            // plausible wrong number from the single mapped tail
            // panel beyond d=4095 (int(1,0,inf)=3.7e8,
            // int(1/x,1,inf)=29.2, int(exp(-x^0.1),0,inf)=1.28e6
            // for 3.63e6). The geometric octave panels now run to
            // d=2^50 (few panels per far octave: the tail there is
            // smooth or it is not resolved at all), and the last
            // octave blocks decide the tail: negligible blocks keep
            // the mapped tail; same-sign blocks decaying like a
            // power law (ratio q>0.99 per octave) get the geometric
            // tail b*q/(1-q), which the mapped panel cannot
            // represent for e.g. x^-1.001; blocks that grow, stay
            // constant (1/x: q=1), or decay like 1/(x ln x)
            // (fitted ln-exponent below 1.25) are a clear
            // divergence error, never a number. If the far panels
            // cap out (oscillation aliasing at huge width, e.g.
            // cos(x^2), whose mapped integral is correct), fall
            // back to the pre-930 sum (near panels + mapped tail).
            // Declared limits: a convergent tail with q>=0.9999
            // (x^-1.0001 and kin) is reported divergent, and a
            // narrow peak beyond d=4095 can still be missed.
            struct Seg { double a, b; int oct, side; };
            std::vector<Seg> nearSegs, farSegs, tailSegs, oldTailSegs;
            auto sOf = [&](double d) {
                if (c.map != 3) return d / (1.0 + d);
                return d == 0.0 ? 0.0
                                : (std::sqrt(1.0 + 4.0 * d * d) - 1.0) / (2.0 * d);
            };
            const int sides = c.map == 3 ? 2 : 1;
            for (int side = 0; side < sides; ++side) {
                for (int j = 0; j < 80; ++j) {
                    const double loD = j == 0 ? 0.0 : std::ldexp(1.0, j) - 1.0;
                    const double hiD = std::ldexp(1.0, j + 1) - 1.0;
                    // Round 1214: nested improper quadrature gets
                    // few panels per octave -- every outer node is
                    // a whole inner improper integral, so the
                    // single-integral panel counts multiplied into
                    // minutes even for convergent plane integrals.
                    // Peak detection on an infinite nested domain
                    // is correspondingly coarser (declared limit;
                    // finite nested panels are unchanged).
                    const int per = quadNestTotal >= 2
                        ? (j < 12 ? 4 : 1)
                        : (j < 12 ? std::max(4, c.panels / 2)
                                  : std::max(2, c.panels / 64));
                    for (int i = 0; i < per; ++i) {
                        const double d0 = loD + (hiD - loD) * i / per;
                        const double d1 = loD + (hiD - loD) * (i + 1) / per;
                        Seg sg = side == 0 ? Seg{sOf(d0), sOf(d1), j, side}
                                           : Seg{-sOf(d1), -sOf(d0), j, side};
                        if (j < 12) nearSegs.push_back(sg);
                        else farSegs.push_back(side == 0 ? Seg{d0, d1, j, side}
                                                         : Seg{-d1, -d0, j, side});
                    }
                }
                const double sOld = sOf(4095.0), sTail = sOf(std::ldexp(1.0, 50) - 1.0);
                oldTailSegs.push_back(side == 0 ? Seg{sOld, 1.0, 50, side}
                                                : Seg{-1.0, -sOld, 50, side});
                tailSegs.push_back(side == 0 ? Seg{sTail, 1.0, 50, side}
                                             : Seg{-1.0, -sTail, 50, side});
            }
            c.tol /= static_cast<double>(nearSegs.size() + farSegs.size() + tailSegs.size());
            double blocks[2][80] = {};
            double sumNear = 0.0, sumFar = 0.0, oldTail = 0.0;
            auto runSegs = [&](const std::vector<Seg>& segs, double& sum, bool record,
                               bool far = false) {
                for (const Seg& sg : segs) {
                    auto [ki, ei, ai] = gk15(c, sg.a, sg.b);
                    // Far panels can carry a huge integral (1 on
                    // [2^49,2^50] is ~5e14): the absolute tol would
                    // subdivide them to the budget cap and trigger
                    // the aliasing fallback, so far panels accept
                    // on a relative tolerance instead.
                    const double savedTol = c.tol;
                    if (far) c.tol = std::max(c.tol, 1e-11 * (1.0 + std::abs(ki)));
                    const double v = panel(c, sg.a, sg.b, ki, ei, ai, 0);
                    c.tol = savedTol;
                    sum += v;
                    if (record) blocks[sg.side][sg.oct] += v;
                }
            };
            runSegs(nearSegs, sumNear, true);
            runSegs(oldTailSegs, oldTail, false);
            const bool cappedBeforeFar = c.capped;
            c.capped = false;
            c.budget = 4000;
            c.map += 3;  // far octaves in d, not mapped s (mapped pole is self-similar: panels never accept)
            runSegs(farSegs, sumFar, true, true);
            c.map -= 3;
            bool farCapped = c.capped;
            if (!std::isfinite(sumFar) && !quadWorkExceeded)
                throw std::runtime_error("int: improper integral diverges (tail overflow)");
            double newTail[2] = {0.0, 0.0};  // model tail from last blocks below
            c.capped = cappedBeforeFar;
            if (farCapped) {
                // Round 931: first try the mean+oscillation
                // decomposition (oscMeanTail) per side; the near
                // panels already integrated d<4095 exactly.
                bool meanDone = false;
                if (c.var == 0) {
                    const long double T = oscPeriod(c.f);
                    if (T >= 0.5L && std::isfinite(T)) {
                        double meanTail = 0.0;
                        meanDone = true;
                        for (int side = 0; side < sides && meanDone; ++side) {
                            const int dir = c.map == 3 ? (side ? -1 : 1)
                                                       : (c.map == 1 ? 1 : -1);
                            const double base = c.map == 3 ? 0.0 : c.base;
                            double tail = 0.0;
                            auto sample = [&](double x) { xv = x; return eval(c.f); };
                            const int st = oscMeanTail(sample, base, dir,
                                                       static_cast<double>(T), 4095.0,
                                                       1.0 + std::abs(sumNear), tail);
                            if (st < 0)
                                throw std::runtime_error(
                                    "int: improper integral diverges (mean tail does not decay)");
                            if (st == 0) meanDone = false;
                            else meanTail += tail;
                        }
                        if (meanDone) r = sumNear + meanTail;
                    }
                }
                if (!meanDone) {
                // Far panels capped (oscillation aliasing): sampled
                // octave-block verdict -- a same-sign sampled block
                // decaying like 1/(x ln x) or slower is divergence
                // ((2+sin x)/(x ln x) fell back to a wrong number);
                // sign-changing sampled blocks (cos(x^2)) keep the
                // pre-930 fallback. Round 931: a same-sign sampled
                // tail that is still material beyond the near
                // panels is a clean refusal, never the silent
                // mapped-tail number (28.2 for 199.6).
                for (int side = 0; side < sides && !quadWorkExceeded; ++side) {
                    double B[5]; bool okS = true;
                    const int js[5] = {24, 28, 32, 36, 40};
                    for (int k = 0; k < 5 && okS; ++k) {
                        const double d0 = std::ldexp(1.0, js[k]) - 1.0;
                        const double width = std::ldexp(1.0, js[k]);
                        double sum = 0.0;
                        for (int i = 0; i < 48; ++i) {
                            const double d = d0 + width * (i + 0.5) / 48.0;
                            const double x = c.map == 1 ? c.base + d
                                             : c.map == 2 ? c.base - d
                                                          : (side ? -d : d);
                            if (c.var == 0) xv = x; else if (c.var == 1) yv = x; else zv = x;
                            const double v = eval(c.f);
                            if (!std::isfinite(v)) { okS = false; break; }
                            sum += v;
                        }
                        B[k] = width * sum / 48.0;
                    }
                    if (!okS || B[0] == 0.0) continue;
                    bool same = true;
                    for (int k = 1; k < 5; ++k)
                        if (B[k] == 0.0 || (B[k] > 0.0) != (B[0] > 0.0)) same = false;
                    if (!same) continue;
                    const double qq = std::pow(std::abs(B[4] / B[0]), 1.0 / 16.0);
                    if (!(qq < 0.9999) || (qq <= 0.99 && -std::log(qq) * 32.0 < 1.25))
                        throw std::runtime_error(
                            "int: improper integral diverges (sampled tail blocks do not decay)");
                    const double tailEst = std::abs(B[4]) * qq / (1.0 - qq);
                    if (tailEst > 1e-7 * (1.0 + std::abs(sumNear + oldTail)))
                        throw std::runtime_error(
                            "int: improper integral tail does not decay "
                            "(unresolved oscillatory tail)");
                }
                r = sumNear + oldTail;
                }
            } else {
                r = sumNear + sumFar;
                const double scale = 1.0 + std::abs(r);
                for (int side = 0; side < sides && !quadWorkExceeded; ++side) {
                    const double b44 = blocks[side][74], b48 = blocks[side][78],
                                 b49 = blocks[side][79];
                    const double bmax = std::max(std::abs(b48), std::abs(b49));
                    if (bmax <= 1e-11 * scale) { r += newTail[side]; continue; }
                    bool sameSign = true;
                    for (int j = 75; j <= 79; ++j)
                        if ((blocks[side][j] > 0.0) != (b44 > 0.0) || blocks[side][j] == 0.0)
                            sameSign = false;
                    if (!sameSign || b44 == 0.0)
                        throw std::runtime_error(
                            "int: improper integral tail does not decay "
                            "(divergent or unresolved oscillatory tail)");
                    const double qq = std::pow(std::abs(b49 / b44), 0.2);
                    if (!(qq < 0.9999))
                        throw std::runtime_error(
                            "int: improper integral diverges (tail blocks do not decay)");
                    if (qq <= 0.99 && -std::log(qq) * 54.0 < 1.25)
                        throw std::runtime_error(
                            "int: improper integral diverges (tail decays too slowly)");
                    // Tail model: power law keeps qq constant across
                    // octaves (geometric tail); ln law has -log qq
                    // shrinking like 1/j (tail ~ B*79/(p-1),
                    // p = -76 log qq). Compare qq at blocks 44-49.
                    const double qqOld = (blocks[side][44] != 0.0 &&
                                          (blocks[side][49] > 0.0) == (b49 > 0.0))
                        ? std::pow(std::abs(blocks[side][49] / blocks[side][44]), 0.2) : qq;
                    if (qq > 0.99 || qqOld <= 0.0 || qqOld >= 1.0 ||
                        -std::log(qq) > 0.85 * -std::log(qqOld))
                        r += b49 * qq / (1.0 - qq);
                    else {
                        const double p = -76.0 * std::log(qq);
                        r += p > 1.25 ? b49 * 79.0 / (p - 1.0) : newTail[side];
                    }
                }
            }
        } else if (c.subdivide && c.panels > 1 && c.map == 0) {
            // Round 924 (robustness sweep): infinite limits kept the
            // mapped single panel, so a narrow peak anywhere on the
            // half-line was silently missed (Gaussian width 1e-4 at
            // x=0.3713 on [0,inf) returned ~7e-13 for 0.0177; width
            // 1e-6 returned 0, also inside int2). Uniform panels in
            // the mapped variable s would only help near the base
            // (peak width in s shrinks like 1/(1+d)^2 at distance d),
            // so the panels are geometric in d: octave blocks
            // [0,1], [1,3], [3,7], ..., [2047,4095] from the base,
            // each split into panels/2 equal panels in d, plus one
            // adaptive mapped tail panel beyond d=4095 (both sides
            // for map 3). Detection: sigma above roughly
            // octaveWidth/(87*panelsPerOctave), i.e. a relative peak
            // width sigma/(1+d) above ~1/11000 for a single integral;
            // narrower or farther peaks can still be missed
            // (declared limit, as in rounds 912/923). Endpoint
            // singularities still fall back to tanh-sinh below.
            std::vector<double> pts;
            if (c.map == 0) {
                // Round 1164: equal panels plus geometric
                // breakpoints around a written narrow centre.
                pts = quadBreakpoints(c.f, c.var, A, B, c.panels,
                                      [&](double x) { return g(c, x); });
            } else {
                const int per = std::max(4, c.panels / 2);
                auto sOf = [&](double d) {
                    if (c.map != 3) return d / (1.0 + d);
                    return d == 0.0 ? 0.0
                                    : (std::sqrt(1.0 + 4.0 * d * d) - 1.0) / (2.0 * d);
                };
                std::vector<double> pos{0.0};
                double loD = 0.0;
                for (int j = 0; j < 12; ++j) {
                    const double hiD = std::ldexp(1.0, j + 1) - 1.0;
                    for (int i = 1; i <= per; ++i)
                        pos.push_back(loD + (hiD - loD) * i / per);
                    loD = hiD;
                }
                if (c.map == 3) {
                    pts.push_back(-1.0);
                    for (auto it = pos.rbegin(); it != pos.rend(); ++it)
                        if (*it > 0.0) pts.push_back(-sOf(*it));
                    pts.push_back(0.0);
                    for (double d : pos)
                        if (d > 0.0) pts.push_back(sOf(d));
                    pts.push_back(1.0);
                } else {
                    for (double d : pos) pts.push_back(sOf(d));
                    pts.push_back(1.0);
                }
            }
            c.tol /= static_cast<double>(pts.size() - 1);
            r = 0.0;
            for (std::size_t i = 0; i + 1 < pts.size(); ++i) {
                auto [ki, ei, ai] = gk15(c, pts[i], pts[i + 1]);
                r += panel(c, pts[i], pts[i + 1], ki, ei, ai, 0);
            }
        } else {
            r = panel(c, A, B, k0, e0, a0, 0);
        }
        bool ts = !std::isfinite(r);
        if (!ts && c.capped) {  // singularity at a finite endpoint?
            if (c.map == 0) ts = !std::isfinite(g(c, A)) || !std::isfinite(g(c, B));
            else if (c.map != 3) ts = !std::isfinite(g(c, A));  // A=0 corresponds to x = base
        }
        if (ts) {
            const double t = tanhSinh(c, A, B);
            if (std::isfinite(t)) r = t;
        }
        return r;
    }

    // --- oscillatory improper integrals (round 562) ---
    // The mapped variable x = base + s/(1-s) makes an algebraically
    // decaying oscillation (sin x / x and kin) oscillate infinitely fast
    // near s = 1: GK15/tanh-sinh alias and return a plausible wrong
    // number (int(sin(x)/x,1,0,inf) gave 5.0945, precise 3.808, vs pi/2).
    // Being a CAS, we can read the frequency off the tree instead:
    // sum whole-period blocks with the finite quadrature (exact there)
    // and Richardson-extrapolate the partial sums S(X) as a polynomial
    // in 1/X -> 0. At whole periods the tail is smooth in 1/X (the
    // cos(X)/X term becomes const/X); at half periods it alternates
    // and polynomial extrapolation explodes, hence whole periods only.
    // Domain/branch: real integrand, sin/cos of affine arguments with
    // commensurate frequencies; anything else returns period 0 and the
    // old mapped path runs unchanged. Acceptance needs the 8/10/12
    // point extrapolations to agree AND the sampled envelope to decay
    // (sin(x) alone has zero period blocks but diverges: envelope
    // constant, rejected). On any doubt: fall back, never guess.
    // Neville extrapolation of the last m partial sums to u = 1/X = 0.
    template <typename Real>
    static Real richardson0(const std::vector<Real>& u, const std::vector<Real>& S, int m) {
        const std::size_t n = S.size(), off = n - static_cast<std::size_t>(m);
        std::vector<Real> q(S.begin() + static_cast<std::ptrdiff_t>(off), S.end());
        for (int k = 1; k < m; ++k)
            for (int i = m - 1; i >= k; --i) {
                const Real den = u[off + static_cast<std::size_t>(i - k)] / u[off + static_cast<std::size_t>(i)] - Real(1);
                q[static_cast<std::size_t>(i)] += (q[static_cast<std::size_t>(i)] - q[static_cast<std::size_t>(i - 1)]) / den;
            }
        return q[static_cast<std::size_t>(m - 1)];
    }
    long double quadFiniteL(Id f, long double A, long double B, int var = 0);  // defined with the precise quadrature below
    bool lastQuadFiniteCapped = false;  // round 930: aliasing flag of the last quadFiniteL block
    template <typename Real, typename BlockFn, typename SampleFn>
    bool oscTail(Real start, int dir, Real T, Real tol, Real looseTol,
                 BlockFn block, SampleFn sample, Real& out) {
        // Round 956 (robustness sweep): fast oscillation with a
        // slowly decaying envelope -- exp(-x)*sin(1000*x) on
        // [0,inf) returned 0.00099992 for 0.000999999, sin(10000*x)
        // kin returned a wrong sign -- fell through every path:
        // 32 period blocks reach only x=0.2 at w=1000, where the
        // envelope has barely decayed and the 1/X extrapolation
        // cannot represent the exponential tail, so oscTail
        // rejected and the mapped panels aliased. Group whole
        // periods into blocks of width ~0.01, at most 32 periods
        // (one period when T >= 0.01, byte-identical to before
        // there; wider blocks alias in the GK15 error estimate at
        // w >= 10000, measured) and, when the
        // legacy 16/24/32-block acceptance fails, keep summing to
        // doubling checkpoints (Richardson over the checkpoints,
        // whose u = 1/X are ratio-2 spaced and well conditioned,
        // unlike consecutive blocks at large counts). Direct
        // acceptance when the sampled envelope times the period is
        // below looseTol (the oscillatory tail is then ~env*T/2pi).
        // Declared limit: an envelope decaying on a scale far
        // beyond the checkpoint cap (exp(-x/1000)*sin(1000*x))
        // still falls back to the mapped panels.
        const int group = T < Real(0.01L)
            ? std::min(32, static_cast<int>(std::ceil(Real(0.01L) / T)))
            : 1;
        const Real W = group * T;  // block width (whole periods)
        std::vector<Real> S, u;
        Real sum = 0;
        int done = 0;
        const Real offset = (dir > 0 ? start : -start) / W;  // u_k = 1/(k+offset)
        auto envelope = [&](int blk) {
            Real mx = 0;
            for (int j = 0; j < 24; ++j) {
                const Real x = start + dir * (blk * W + Real(j + 0.5L) / 24 * T);
                const Real v = std::fabs(sample(x));
                if (std::isfinite(v)) mx = std::max(mx, v);
            }
            return mx;
        };
        auto advance = [&](int target) -> bool {
            while (done < target) {
                const Real A = start + dir * done * W, B = start + dir * (done + 1) * W;
                const Real v = block(std::min(A, B), std::max(A, B));
                if (!std::isfinite(v)) return false;
                sum += v;
                ++done;
                if (done <= 32 && done + offset > 0) {
                    S.push_back(sum);
                    u.push_back(Real(1) / (done + offset));
                }
            }
            return true;
        };
        Real prevE8 = 0;
        bool havePrev = false;
        std::vector<Real> cS, cu;  // doubling checkpoints for round 956
        for (int target : {16, 24, 32}) {
            if (!advance(target)) return false;
            if (target != 24 && target + offset > 0) {
                cS.push_back(sum);
                cu.push_back(Real(1) / (target + offset));
            }
            if (S.size() < 8) continue;
            // Windows 6/7/8, not larger: Neville weights for clustered
            // u = 1/X grow fast with m and amplify block noise (measured
            // round 562: m=12 at 64 blocks was 1e5x worse than m=8 at 24).
            const Real e8 = richardson0(u, S, 6), e10 = richardson0(u, S, 7), e12 = richardson0(u, S, 8);
            // Acceptance is convergence of the m=8 estimate across
            // targets: |e7-e8| is dominated by e7 truncation (~100x the
            // e8 error), so it is only a sanity bound against tails the
            // 1/X expansion cannot represent (e.g. sin(x)/sqrt(x), whose
            // tail is in 1/sqrt(X): windows disagree by ~1e-3 there and
            // the mapped path, which already handles it, keeps the case).
            const Real err = havePrev ? std::fabs(e12 - prevE8) : Real(1e300L);
            const Real sanity = std::fabs(e12 - e10);
            if (envFlagOn("CALC_OSC_DEBUG"))
                std::fprintf(stderr, "oscTail target=%d e8=%.17Lg e10=%.17Lg e12=%.17Lg err=%.3Lg env2=%.3Lg envLast=%.3Lg\n",
                             target, (long double)e8, (long double)e10, (long double)e12, (long double)err,
                             (long double)envelope(2), (long double)envelope(done - 1));
            const bool last = target == 32;
            prevE8 = e12;
            havePrev = true;
            if (err <= (last ? looseTol : tol) * (1 + std::fabs(e12)) &&
                sanity <= std::max(Real(30) * tol, Real(3) * looseTol) * (1 + std::fabs(e12))) {
                const Real envEarly = envelope(2), envLast = envelope(done - 1);
                if (envLast > Real(0.6L) * envEarly && envLast * T > looseTol) break;
                out = e12;
                return std::isfinite(out);
            }
        }
        // Round 956/957 extended checkpoints (see above). Round 957:
        // the checkpoint cap alone left a slow exponential envelope
        // (exp(-0.05*x)*sin(1000*x): at 16384 blocks the envelope is
        // still 3.4e-5, env*T = 2e-7 > looseTol, and the 1/X
        // Richardson cannot represent an exponential tail), so the
        // mapped panels aliased. But at whole periods an exponential
        // tail is exactly geometric in the distance: with checkpoint
        // spacings h then 2h and q = exp(-a*h), the increments obey
        // d1/d0 = q*(1+q) and the remaining tail is
        // d1*q^2/(1-q^2). Accept that estimate only with the full
        // exponential signature: same-sign increments, q in (0,1),
        // q squaring from one doubling to the next (h doubles),
        // successive estimates agreeing to looseTol, and the sampled
        // envelope down to a tenth of its early value -- an algebraic
        // tail fails the q-squaring check and keeps the Richardson
        // path. The block cap also doubles to 32768 as a backstop,
        // and past it summation continues (to 131072) only while
        // the sampled envelope falls at least 4x per doubling --
        // a polynomial prefactor (x*exp(-0.05*x)*sin(500*x)) needs
        // one more doubling for the direct bound, while a barely
        // decaying envelope keeps the declared fallback limit.
        const Real envEarly = envelope(2);
        Real prevC = 0;
        bool havePrevC = false;
        Real prevGeo = 0, prevQ = 0;
        bool havePrevGeo = false;
        Real envPrevCkpt = 0, envPrevPrevCkpt = 0;
        for (int target = 64; target <= 131072 && target * W <= Real(8192.0L);
             target *= 2) {
            if (target > 32768 &&
                !(envPrevCkpt <= Real(0.25L) * envPrevPrevCkpt))
                break;
            if (!advance(target)) return false;
            if (target + offset > 0) {
                cS.push_back(sum);
                cu.push_back(Real(1) / (target + offset));
            }
            const Real envLast = envelope(done - 1);
            envPrevPrevCkpt = envPrevCkpt;
            envPrevCkpt = envLast;
            if (envFlagOn("CALC_OSC_DEBUG"))
                std::fprintf(stderr, "oscTail checkpoint=%d sum=%.17Lg envLast=%.3Lg\n",
                             target, (long double)sum, (long double)envLast);
            if (envLast * T <= looseTol * (1 + std::fabs(sum))) {
                out = sum;
                return std::isfinite(out);
            }
            if (cS.size() >= 3) {
                const std::size_t n = cS.size();
                const Real d0 = cS[n - 2] - cS[n - 3];
                const Real d1 = cS[n - 1] - cS[n - 2];
                if (d0 != 0 && ((d0 > 0) == (d1 > 0))) {
                    const Real ratio = d1 / d0;
                    if (ratio > 0 && ratio < 2) {
                        const Real q = (std::sqrt(Real(1) + 4 * ratio) - 1) / 2;
                        const Real geo = sum + d1 * q * q / (1 - q * q);
                        if (envFlagOn("CALC_OSC_DEBUG"))
                            std::fprintf(stderr, "oscTail geo target=%d q=%.17Lg geo=%.17Lg\n",
                                         target, (long double)q, (long double)geo);
                        if (havePrevGeo &&
                            std::fabs(q - prevQ * prevQ) <= Real(0.02L) + Real(0.02L) * q &&
                            std::fabs(geo - prevGeo) <=
                                looseTol * (1 + std::fabs(geo)) &&
                            envLast <= Real(0.1L) * envEarly) {
                            out = geo;
                            return std::isfinite(out);
                        }
                        prevGeo = geo;
                        prevQ = q;
                        havePrevGeo = true;
                    } else havePrevGeo = false;
                } else havePrevGeo = false;
            }
            if (cS.size() < 8) continue;
            const Real e10 = richardson0(cu, cS, 7), e12 = richardson0(cu, cS, 8);
            const Real err = havePrevC ? std::fabs(e12 - prevC) : Real(1e300L);
            const Real sanity = std::fabs(e12 - e10);
            prevC = e12;
            havePrevC = true;
            if (err <= looseTol * (1 + std::fabs(e12)) &&
                sanity <= std::max(Real(30) * tol, Real(3) * looseTol) *
                              (1 + std::fabs(e12)) &&
                (envLast <= Real(0.1L) * envEarly ||
                 envLast * T <= looseTol * (1 + std::fabs(e12)))) {
                out = e12;
                return std::isfinite(out);
            }
        }
        return false;
    }
    // Round 930: an oscillatory improper integral whose envelope
    // does not decay (sin(x) alone) diverges; oscTail rejects it,
    // and the mapped fallback then returned garbage
    // (int(sin(x),0,inf)=-1.8e6). Sample the envelope over one
    // period near the base and at two far distances; non-decay at
    // both far distances is a clear divergence error. A decaying
    // envelope keeps the old fallback (declared: slow oscillatory
    // tails oscTail cannot extrapolate may still be inaccurate).
    bool oscEnvelopeDiverges(Id f, long double base, int dir, long double T) {
        auto envelope = [&](long double dist) {
            long double mx = 0.0L;
            for (int j = 0; j < 24; ++j) {
                xvl = base + dir * (dist + (j + 0.5L) / 24.0L * T);
                const long double v = std::fabs(evalL(f));
                if (std::isfinite(v)) mx = std::max(mx, v);
            }
            return mx;
        };
        const long double early = envelope(2.0L * T);
        const long double late1 = envelope(std::max(1.0e6L, 1000.0L * T));
        const long double late2 = envelope(std::max(1.0e7L, 10000.0L * T));
        return late1 > 0.6L * early && late2 > 0.6L * early && late2 * T > 1e-9L;
    }

    // Round 1134 (robustness sweep): oscillatory Gaussian floor.
    // int(exp(-x^2)*cos(b*x),-inf,inf) returned ~1e-19 of pure
    // rounding noise for b >= 15 (true value 6.6e-25 at b=15, wrong
    // sign returned) in both modes: the period blocks of oscTail
    // are long double, and the integral of |integrand| is ~1.13, so
    // block rounding alone floors the result near eps_LD * L1.
    // Finer quadrature cannot beat that; the closed form can.
    // Pattern: const * exp(quadratic, leading coeff < 0) times an
    // optional sin/cos of an affine argument, over the whole line:
    //   int exp(-a(x-h)^2+K) cos(bx+c) dx
    //     = sqrt(pi/a) exp(K - b^2/(4a)) cos(bh+c)   (sin likewise)
    // Several exp factors merge (their exponents add); a constant
    // factor and division by a constant are absorbed. Anything
    // else returns false and the old quadrature path runs intact.
    // Domain: real coefficients, a > 0; overflow-range exponents
    // bail to quadrature so its overflow behaviour is unchanged.
    bool gaussPoly2(Id i, long double cf[3], int depth) {
        if (depth > 64 || i >= t.size()) return false;
        const Node nd = t[i];
        cf[0] = cf[1] = cf[2] = 0.0L;
        if (!nd.hasX) {
            // x-free subtree: constant value (bound parameter, pi, ...)
            if (nd.op == Op::Int) return false;
            const long double v = evalL(i);
            if (!std::isfinite(v)) return false;
            cf[0] = v;
            return true;
        }
        switch (nd.op) {
            case Op::Var: cf[1] = 1.0L; return true;
            case Op::Neg: {
                if (!gaussPoly2(nd.a, cf, depth + 1)) return false;
                cf[0] = -cf[0]; cf[1] = -cf[1]; cf[2] = -cf[2];
                return true;
            }
            case Op::Add: case Op::Sub: {
                long double u[3], w[3];
                if (!gaussPoly2(nd.a, u, depth + 1) ||
                    !gaussPoly2(nd.b, w, depth + 1)) return false;
                const long double s = nd.op == Op::Add ? 1.0L : -1.0L;
                for (int k = 0; k < 3; ++k) cf[k] = u[k] + s * w[k];
                return true;
            }
            case Op::Mul: {
                long double u[3], w[3];
                if (!gaussPoly2(nd.a, u, depth + 1) ||
                    !gaussPoly2(nd.b, w, depth + 1)) return false;
                const int du = u[2] != 0.0L ? 2 : u[1] != 0.0L ? 1 : 0;
                const int dw = w[2] != 0.0L ? 2 : w[1] != 0.0L ? 1 : 0;
                if (du + dw > 2) return false;
                cf[0] = u[0] * w[0];
                cf[1] = u[0] * w[1] + u[1] * w[0];
                cf[2] = u[0] * w[2] + u[1] * w[1] + u[2] * w[0];
                return std::isfinite(cf[0]) && std::isfinite(cf[1]) &&
                       std::isfinite(cf[2]);
            }
            case Op::Div: {
                long double w[3];
                if (!gaussPoly2(nd.b, w, depth + 1)) return false;
                if (w[1] != 0.0L || w[2] != 0.0L || w[0] == 0.0L)
                    return false;
                if (!gaussPoly2(nd.a, cf, depth + 1)) return false;
                for (int k = 0; k < 3; ++k) cf[k] /= w[0];
                return true;
            }
            case Op::PowI: {
                if (nd.n < 0 || nd.n > 2) return false;
                long double u[3];
                if (!gaussPoly2(nd.a, u, depth + 1)) return false;
                if (nd.n == 0) { cf[0] = 1.0L; return true; }
                if (nd.n == 1) { for (int k = 0; k < 3; ++k) cf[k] = u[k]; return true; }
                if (u[2] != 0.0L) return false;  // degree 4
                cf[0] = u[0] * u[0];
                cf[1] = 2.0L * u[0] * u[1];
                cf[2] = u[1] * u[1];
                return true;
            }
            case Op::Pow: {
                if (t[nd.b].hasX) return false;
                const long double e = evalL(nd.b);
                if (e != 0.0L && e != 1.0L && e != 2.0L) return false;
                long double u[3];
                if (!gaussPoly2(nd.a, u, depth + 1)) return false;
                if (e == 0.0L) { cf[0] = 1.0L; return true; }
                if (e == 1.0L) { for (int k = 0; k < 3; ++k) cf[k] = u[k]; return true; }
                if (u[2] != 0.0L) return false;
                cf[0] = u[0] * u[0];
                cf[1] = 2.0L * u[0] * u[1];
                cf[2] = u[1] * u[1];
                return true;
            }
            default: return false;
        }
    }
    bool gaussOscLine(Id f, long double& out) {
        // flatten the product
        std::vector<Id> fac;
        std::vector<Id> st{f};
        long double scale = 1.0L;
        while (!st.empty()) {
            const Id i = st.back(); st.pop_back();
            if (i >= t.size()) return false;
            const Node nd = t[i];
            if (nd.op == Op::Mul) { st.push_back(nd.a); st.push_back(nd.b); }
            else if (nd.op == Op::Neg) { scale = -scale; st.push_back(nd.a); }
            else if (nd.op == Op::Div && !t[nd.b].hasX) {
                // numerator factors continue; the Div node itself stays
                // in fac as the constant 1/evalL(b) for the loop below
                fac.push_back(i);
                st.push_back(nd.a);
            }
            else fac.push_back(i);
            if (fac.size() + st.size() > 64) return false;
        }
        long double quad[3] = {0.0L, 0.0L, 0.0L};
        bool haveExp = false, haveTrig = false, trigSin = false;
        long double b = 0.0L, c = 0.0L;
        for (Id i : fac) {
            const Node nd = t[i];
            if (!nd.hasX) {
                if (nd.op == Op::Int) return false;
                const long double v = evalL(i);
                if (!std::isfinite(v)) return false;
                scale *= v;
                continue;
            }
            if (nd.op == Op::Div && !t[nd.b].hasX) {
                const long double d = evalL(nd.b);
                if (!std::isfinite(d) || d == 0.0L) return false;
                scale /= d;
                continue;
            }
            if (nd.op == Op::Exp) {
                long double cf[3];
                if (!gaussPoly2(nd.a, cf, 0)) return false;
                for (int k = 0; k < 3; ++k) quad[k] += cf[k];
                haveExp = true;
                continue;
            }
            if (nd.op == Op::Sin || nd.op == Op::Cos) {
                if (haveTrig) return false;
                long double cf[3];
                if (!gaussPoly2(nd.a, cf, 0)) return false;
                if (cf[2] != 0.0L) return false;
                b = cf[1]; c = cf[0];
                trigSin = nd.op == Op::Sin;
                haveTrig = true;
                continue;
            }
            return false;
        }
        if (!haveExp || quad[2] >= 0.0L) return false;
        const long double a = -quad[2];
        const long double h = quad[1] / (2.0L * a);
        const long double K = quad[0] + a * h * h;
        const long double expo = K - b * b / (4.0L * a);
        if (!std::isfinite(expo) || !std::isfinite(h)) return false;
        if (expo > 11000.0L) return false;  // overflow: quadrature decides
        const long double amp = std::sqrt(std::numbers::pi_v<long double> / a) *
                                std::exp(expo);
        const long double ph = b * h + c;
        out = scale * amp * (haveTrig ? (trigSin ? std::sin(ph) : std::cos(ph))
                                      : 1.0L);
        return std::isfinite(out) || out == 0.0L;
    }

    double evalInt(Node nd) {
        ++quadDepth;
        struct Guard {
            EngineBase& e; int savedTotal;
            ~Guard() { --e.quadDepth; e.quadNestTotal = savedTotal; }
        } guard{*this, quadNestTotal};
        if (quadDepth == 1) { quadNestTotal = 1 + intNestDepth(nd.a); relWork = 100000;
            quadWork = quadNestTotal >= 3 ? 6000000L : quadNestTotal == 2 ? kQuadWorkCap : (1L << 60);
            quadWorkExceeded = false; }
        double lo = eval(nd.b), hi = eval(nd.c);
        if (lo == hi) return 0.0;
        const int order = nd.n > 0 ? nd.n : 1;  // n < 0: pint, order 1
        double inv = 1.0;
        for (int k = 2; k < order; ++k) inv /= k;  // 1/(n-1)!
        const double saved = xv;
        const long double savedY = yv, savedZ = zv;
        double r;
        if (std::isinf(lo) || std::isinf(hi)) {  // infinite limits: order 1 only
            if (order != 1) r = std::numeric_limits<double>::quiet_NaN();
            else {
                double sign = 1.0;
                if (lo > hi) { std::swap(lo, hi); sign = -1.0; }
                if (nd.n >= 0 && std::isinf(lo) && std::isinf(hi)) {
                    long double gv;
                    if (gaussOscLine(nd.a, gv)) {  // round 1134
                        xv = saved; yv = savedY; zv = savedZ;
                        return sign * static_cast<double>(gv);
                    }
                }
                Ctx c{nd.a, 1, 0.0, 1.0, 0.0, quadDepth > 1 ? 1000 : 4000};
                c.var = nd.n < 0 ? -nd.n - 1 : 0;
                // Nested quadrature (part 3): inner-integral noise would
                // stall the outer error estimate, so relax tol per level
                // (outer 10x, deeper 3x in double; precise below).
                if (containsInt(nd.a)) c.tolScale = quadDepth <= 1 ? 10.0 : 3.0;
                // Round 924: geometric initial panels on infinite
                // limits too (see runQuad), unless a limit is the
                // tabulated variable F(x) = int(f,1,x,inf).
                c.subdivide = !(t[nd.b].op == Op::Var || t[nd.c].op == Op::Var);
                c.panels = quadPanels();
                double A = 0.0, B = 1.0;
                if (std::isinf(lo) && std::isinf(hi)) { c.map = 3; A = -1.0; }
                else if (std::isinf(hi)) { c.map = 1; c.base = lo; }
                else { c.map = 2; c.base = hi; }
                bool oscOk = false;
                long double oscR = 0.0L;
                if (c.var == 0 && quadDepth <= 1) {
                    const long double T = oscPeriod(nd.a);
                    if (envFlagOn("CALC_OSC_DEBUG")) std::fprintf(stderr, "evalInt osc T=%Lg var=%d depth=%d\n", T, c.var, quadDepth);
                    if (T > 0.0L && std::isfinite(T)) {
                        auto block = [&](long double p, long double q) { return quadFiniteL(nd.a, p, q); };
                        auto sample = [&](long double x) { xvl = x; return evalL(nd.a); };
                        if (c.map == 3) {
                            long double rp, rm;
                            oscOk = oscTail(0.0L, +1, T, 3e-11L, 3e-10L, block, sample, rp) &&
                                    oscTail(0.0L, -1, T, 3e-11L, 3e-10L, block, sample, rm);
                            oscR = rp + rm;
                        } else {
                            oscOk = oscTail(static_cast<long double>(c.base), c.map == 1 ? +1 : -1, T, 3e-11L, 3e-10L, block, sample, oscR);
                        }
                    }
                }
                if (!oscOk && c.var == 0 && quadDepth <= 1) {
                    const long double T = oscPeriod(nd.a);
                    if (T > 0.0L && std::isfinite(T) &&
                        ((c.map == 3 && (oscEnvelopeDiverges(nd.a, 0.0L, +1, T) ||
                                         oscEnvelopeDiverges(nd.a, 0.0L, -1, T))) ||
                         (c.map != 3 && oscEnvelopeDiverges(
                                            nd.a, static_cast<long double>(c.base),
                                            c.map == 1 ? +1 : -1, T))))
                        throw std::runtime_error(
                            "int: improper integral diverges (oscillatory envelope does not decay)");
                }
                r = sign * (oscOk ? static_cast<double>(oscR) : runQuad(c, A, B));
            }
        } else {
            Ctx c{nd.a, order, hi, inv, 0.0, quadDepth > 1 ? 1000 : 4000};
            c.var = nd.n < 0 ? -nd.n - 1 : 0;
            if (containsInt(nd.a)) c.tolScale = quadDepth <= 1 ? 10.0 : 3.0;
            // Round 912: subdivide a definite integral, not F(x)
            // tabulated over many x (see tape.hpp).
            c.subdivide = !(t[nd.c].op == Op::Var && !t[nd.b].hasX);
            c.panels = quadPanels();
            r = runQuad(c, lo, hi);
        }
        xv = saved; yv = savedY; zv = savedZ;
        if (quadDepth == 1 && envFlagOn("CALC_DEBUG_QUADWORK"))
            std::fprintf(stderr, "quadwork remaining=%ld exceeded=%d\n",
                         quadWork, quadWorkExceeded ? 1 : 0);
        if (quadDepth == 1 && quadWorkExceeded)
            throw std::runtime_error(
                "int: nested quadrature work budget exceeded (divergent or unresolved)");
        return r;
    }

    // ---------- quadrature in long double (precise mode, item 9, part 1) ----------
    // Mirror of the double quadrature above, but with the integrand evaluated
    // by evalL (eps ~1e-19) and 1e-17 relative tolerance: adaptive Simpson
    // (no tables — Gauss-Kronrod in double would cap at ~1e-16) with a
    // budget of 200000 evaluations, and tanh-sinh in long double for
    // infinite limits and for an integrable singularity at an endpoint.
    // Infinite limits go straight to tanh-sinh: Simpson evaluates at the
    // endpoints, where the map x = base + s/(1-s) blows up.
    struct CtxL { Id f; int n; long double hi, inv, tol; int budget; int map = 0; long double base = 0; bool capped = false; int var = 0; long double tolScale = 1.0L; bool nested = false; bool subdivide = false; int panels = 0; bool endpointDone = false; int interiorDepth = 0; int forceSing = 0; };

    long double gL(const CtxL& c, long double s) {
        if (!quadCharge()) return std::numeric_limits<long double>::quiet_NaN();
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
        // Round 1168: relative acceptance floor -- when the whole
        // interval Simpson estimate is ~0 (narrow twin lobes the
        // endpoints/midpoint miss), the per-panel tol is ~1e-21
        // and unreachable next to a lobe panel integral of ~0.5,
        // so recursion burned the whole evaluation budget and
        // capped panels returned coarse Simpson values (precise
        // int(|f'|) of a narrow Gaussian: 2.0044 for 2).
        if (depth <= 0 || std::fabs(delta) <= 15.0L * tol ||
            std::fabs(delta) <=
                1e-16L * (std::fabs(left) + std::fabs(right)))
            return left + right + delta / 15.0L;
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
        for (int level = 1; level <= (c.nested ? (quadNestTotal >= 3 ? 6 : 9) : 12); ++level) {  // round 1214: nested cap, see quadWork
            h *= 0.5L;
            for (long double t = h; t <= TMAX; t += 2.0L * h) sum += pt(t) + pt(-t);
            prev = I;
            I = h * sum;
            // only stops from level 6 on: the difference between levels
            // underestimates the error in the first levels (it stopped at ~4e-17
            // on infinite limits, e.g. int(1/(1+x^2),1,0,inf))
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
    std::array<long double, 3> gk15L(const CtxL& c, long double A, long double B) {
        const long double m = 0.5L * (A + B), h = 0.5L * (B - A);
        const long double fc = gL(c, m);
        long double resg = fc * WG[3], resk = fc * WGK[7];
        long double resa = std::fabs(fc) * WGK[7];
        for (int j = 0; j < 3; ++j) {
            const int q = 2 * j + 1;
            const long double d = h * XGK[q];
            const long double fl = gL(c, m - d), fr = gL(c, m + d);
            resg += WG[j] * (fl + fr);
            resk += WGK[q] * (fl + fr);
            resa += WGK[q] * (std::fabs(fl) + std::fabs(fr));
        }
        for (int j = 0; j < 4; ++j) {
            const int q = 2 * j;
            const long double d = h * XGK[q];
            const long double fl = gL(c, m - d), fr = gL(c, m + d);
            resk += WGK[q] * (fl + fr);
            resa += WGK[q] * (std::fabs(fl) + std::fabs(fr));
        }
        return {resk * h, std::fabs(resk - resg) * std::fabs(h),
                resa * std::fabs(h)};
    }
    long double panelL(CtxL& c, long double A, long double B, long double k,
                       long double err, long double l1, int depth) {
        // Round 929: same relative acceptance for same-sign panels
        // as the double panel() above (precise polar width 1e-8
        // returned ~1e-52 for pi*1e-8 too).
        if (err <= c.tol &&
            (l1 > 4.0L * std::fabs(k) || err <= 1e-8L * std::fabs(k) ||
             std::fabs(k) <= c.tol * 1e-60L))
            return k;
        if (err <= c.tol && !relCharge()) return k;
        if (quadNestTotal >= 2 && err <= 1e-13L * l1) return k;  // round 1214, see panel()
        if (depth >= 30 || c.budget <= 0) { c.capped = true; return k; }
        --c.budget;
        const long double m = 0.5L * (A + B);
        auto [kl, el, al] = gk15L(c, A, m);
        auto [kr, er, ar] = gk15L(c, m, B);
        return panelL(c, A, m, kl, el, al, depth + 1) +
               panelL(c, m, B, kr, er, ar, depth + 1);
    }
    long double runQuadL(CtxL& c, long double A, long double B) {
        if (c.map >= 1 && c.map <= 3 && c.subdivide && c.n == 1) {
            // Round 1164: narrow peak on an infinite interval
            // (see runQuad).
            const long double lo = c.map == 1 ? c.base : -std::numeric_limits<long double>::infinity();
            const long double hi = c.map == 2 ? c.base : std::numeric_limits<long double>::infinity();
            auto sample = [&](long double x) {
                if (c.var == 0) xvl = x; else if (c.var == 1) yv = x; else zv = x;
                return evalL(c.f);
            };
            for (long double ctr : quadCentres(c.f, c.var, lo, hi)) {
                if (!quadNarrowAt(ctr, 1.0L, sample)) continue;
                long double a = ctr - 2.0L, b = ctr + 2.0L;
                if (std::isfinite(lo)) a = std::max(a, lo);
                if (std::isfinite(hi)) b = std::min(b, hi);
                long double r = 0.0L;
                if (a > lo) {
                    CtxL cl2 = c;
                    if (std::isfinite(lo)) { cl2.map = 0; cl2.subdivide = true; r += runQuadL(cl2, lo, a); }
                    else { cl2.map = 2; cl2.base = a; r += runQuadL(cl2, 0.0L, 1.0L); }
                    c.capped = c.capped || cl2.capped;
                }
                { CtxL cf = c; cf.map = 0; cf.subdivide = true;
                  if (cf.panels <= 1) cf.panels = 256;
                  cf.endpointDone = false; cf.forceSing = 0;
                  r += runQuadL(cf, a, b); c.capped = c.capped || cf.capped; }
                if (b < hi) {
                    CtxL cr = c;
                    if (std::isfinite(hi)) { cr.map = 0; cr.subdivide = true; r += runQuadL(cr, b, hi); }
                    else { cr.map = 1; cr.base = b; r += runQuadL(cr, 0.0L, 1.0L); }
                    c.capped = c.capped || cr.capped;
                }
                return r;
            }
        }
        if (c.map != 0) return tanhSinhL(c, A, B);  // infinite limits: tanh-sinh only
        if (c.subdivide && B > A) {
            // Round 934: interior singularity split (see runQuad).
            long double cc = 0;
            if (interiorSingularity(
                    [&](long double x) { return gL(c, x); }, A, B, cc) &&
                !quadNarrowNear(c.f, c.var, A, B,
                                (B - A) / std::max(1, c.panels), cc,
                                [&](long double x) { return gL(c, x); })) {
                if (c.interiorDepth >= 8)
                    throw std::runtime_error(
                        "int: interior singularity unresolved");
                CtxL cl = c, cr = c;
                cl.interiorDepth += 1; cr.interiorDepth += 1;
                cl.endpointDone = false; cr.endpointDone = false;
                cl.forceSing = 2; cr.forceSing = 1;
                return runQuadL(cl, A, cc) + runQuadL(cr, cc, B);
            }
        }
        if (!c.endpointDone && B > A) {
            // Round 932: singular finite endpoint (see endpointNear).
            auto endpointVal = [&](long double x) {
                try { return gL(c, x); }
                catch (...) { return std::numeric_limits<long double>::quiet_NaN(); }
            };
            bool singL = (c.forceSing & 1) || !std::isfinite(endpointVal(A));
            bool singR = (c.forceSing & 2) || !std::isfinite(endpointVal(B));
            if (c.subdivide && (!singL || !singR)) {
                // Round 1205: finite-but-pole-like endpoint
                // (see endpointLayer).
                long double dSat = 0;
                const int layL = singL ? 0 : endpointLayer(
                    [&](long double x) { return gL(c, x); }, A, +1,
                    0.5L * (B - A), dSat);
                const int layR = singR ? 0 : endpointLayer(
                    [&](long double x) { return gL(c, x); }, B, -1,
                    0.5L * (B - A), dSat);
                if (layL == 2 || layR == 2)
                    throw std::runtime_error(
                        "int: endpoint singularity unresolved (oscillatory or too slow)");
                if (layL == 1) singL = true;
                if (layR == 1) singR = true;
            }
            if (singL || singR) {
                const long double mid = 0.5L * (A + B), half = 0.5L * (B - A);
                long double left = 0, right = 0;
                int stL = 0, stR = 0;
                if (singL) stL = endpointNear(
                    [&](long double x) { return gL(c, x); }, A, +1, half, left);
                if (singR) stR = endpointNear(
                    [&](long double x) { return gL(c, x); }, B, -1, half, right);
                if ((stL == 1 || stR == 1) && !quadWorkExceeded)
                    throw std::runtime_error(
                        "int: integral diverges (endpoint singularity does not decay)");
                if ((stL == 2 || stR == 2) && !quadWorkExceeded)
                    throw std::runtime_error(
                        "int: endpoint singularity unresolved (oscillatory or too slow)");
                if (stL != 3 && stR != 3) {
                    if (!singL) { CtxL c2 = c; c2.endpointDone = true; c2.forceSing = 0; left = runQuadL(c2, A, mid); }
                    if (!singR) { CtxL c2 = c; c2.endpointDone = true; c2.forceSing = 0; right = runQuadL(c2, mid, B); }
                    return left + right;
                }
            }
        }
        if (c.nested) {
            auto [k0, e0, a0] = gk15L(c, A, B);
            c.tol = c.tolScale * 1e-17L * (1.0L + std::fabs(k0));
            // Round 923: same initial panels per nesting level as the
            // double path (a single panel missed narrow peaks in the
            // inner integral of int2/int3 in precise mode too).
            long double r;
            if (c.subdivide && c.panels > 1) {
                // Round 1164: geometric breakpoints around a
                // written narrow centre (see quadBreakpoints).
                const std::vector<long double> pts = quadBreakpoints(
                    c.f, c.var, A, B, c.panels,
                    [&](long double x) { return gL(c, x); });
                c.tol /= static_cast<long double>(pts.size() - 1);
                r = 0.0L;
                for (std::size_t i = 0; i + 1 < pts.size(); ++i) {
                    auto [ki, ei, ai] = gk15L(c, pts[i], pts[i + 1]);
                    r += panelL(c, pts[i], pts[i + 1], ki, ei, ai, 0);
                }
            } else {
                r = panelL(c, A, B, k0, e0, a0, 0);
            }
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
        // Round 1205: when an endpoint value dwarfs the midpoint
        // (a resolved endpoint layer: 1/(x+1e-300) has fa = 1e300,
        // fm = 2, integral 690.78), the whole-interval Simpson
        // estimate is ~fa/6 and the tolerance derived from it
        // accepted every geometric panel at ~1e-6 relative in
        // precise mode. Scale the tolerance by the midpoint
        // instead; the relative acceptance floors in simpL/panelL
        // keep genuinely huge integrands from burning the budget.
        const long double tolScaleWhole =
            (std::fabs(fa) > 1e6L * (1.0L + std::fabs(fm)) ||
             std::fabs(fb) > 1e6L * (1.0L + std::fabs(fm)))
                ? (B - A) * (1.0L + std::fabs(fm))
                : std::fabs(whole);
        c.tol = c.tolScale * 1e-17L * (1.0L + tolScaleWhole);
        // Round 912: same initial subdivision in precise mode. Simpson
        // samples only panel ends/midpoints, so it needs more panels
        // (2048) for the same peak-detection width as GK15's 256.
        long double r = 0.0L;
        if (!c.subdivide) {
            r = simpL(c, A, B, fa, fb, fm, whole, c.tol, 30);
        } else {
            constexpr int kPanels = 2048;
            // Round 1164: geometric breakpoints around a written
            // narrow centre (see quadBreakpoints).
            const std::vector<long double> pts = quadBreakpoints(
                c.f, c.var, A, B, kPanels,
                [&](long double x) { return gL(c, x); });
            const long double ptol = c.tol / static_cast<long double>(pts.size() - 1);
            for (std::size_t i = 0; i + 1 < pts.size(); ++i) {
                const long double pA = pts[i], pB = pts[i + 1];
                // Round 1205: a geometric endpoint-layer panel
                // (width far below the equal-panel width, e.g.
                // one octave of x^-0.9999 next to 1e-300) is
                // integrated by GK15, not Simpson: Simpson on
                // ~1000 octave panels burns the whole budget on
                // the first panels and returns coarse values for
                // the rest, while GK15 is near-exact on an
                // octave of a power law.
                if (pB - pA < (B - A) * 1e-7L) {
                    auto [ki, ei, ai] = gk15L(c, pA, pB);
                    const long double savedTol = c.tol;
                    // Per-panel relative floor: ptol alone (scaled
                    // by the midpoint, ~1e-20 here) made panelL
                    // chase absolute error far below the panel
                    // integral (~0.69 per octave) until the budget
                    // capped and later panels returned coarse
                    // values -- precise layer cases timed out or
                    // came back at 2.5e-5 relative. 1e-13 of the
                    // panel integral bounds the summed error over
                    // ~1000 octaves at ~1e-13 relative.
                    c.tol = std::max(ptol, 1e-13L * std::fabs(ki));
                    r += panelL(c, pA, pB, ki, ei, ai, 0);
                    c.tol = savedTol;
                    continue;
                }
                const long double pfa = gL(c, pA), pfb = gL(c, pB);
                const long double pfm = gL(c, 0.5L * (pA + pB));
                const long double pwhole = (pB - pA) / 6.0L * (pfa + 4.0L * pfm + pfb);
                r += simpL(c, pA, pB, pfa, pfb, pfm, pwhole, ptol, 30);
            }
        }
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
        struct Guard {
            EngineBase& e; int savedTotal;
            ~Guard() { --e.quadDepth; e.quadNestTotal = savedTotal; }
        } guard{*this, quadNestTotal};
        if (quadDepth == 1) { quadNestTotal = 1 + intNestDepth(nd.a); relWork = 100000;
            quadWork = quadNestTotal >= 3 ? 6000000L : quadNestTotal == 2 ? kQuadWorkCap : (1L << 60);
            quadWorkExceeded = false; }
        long double lo = evalL(nd.b), hi = evalL(nd.c);
        if (lo == hi) return 0.0L;
        const int order = nd.n > 0 ? nd.n : 1;
        long double inv = 1.0L;
        for (int k = 2; k < order; ++k) inv /= k;  // 1/(n-1)!
        const long double saved = xvl, savedY = yv, savedZ = zv;
        long double r;
        if (!std::isfinite(lo) || !std::isfinite(hi)) {  // infinite limits: order 1 only
            if (order != 1) r = std::numeric_limits<long double>::quiet_NaN();
            else {
                long double sign = 1.0L;
                if (lo > hi) { std::swap(lo, hi); sign = -1.0L; }
                if (nd.n >= 0 && !std::isfinite(lo) && !std::isfinite(hi)) {
                    long double gv;
                    if (gaussOscLine(nd.a, gv)) {  // round 1134
                        xvl = saved; yv = savedY; zv = savedZ;
                        return sign * gv;
                    }
                }
                CtxL c{nd.a, 1, 0.0L, 1.0L, 0.0L, quadDepth > 1 ? 20000 : 200000};
                c.var = nd.n < 0 ? -nd.n - 1 : 0;
                c.subdivide = true;  // round 1164: narrow-centre split
                c.panels = quadPanels();
                // Tol ratio per nesting level: inner noise must stay
                // well under the outer error threshold.
                c.nested = containsInt(nd.a) || quadDepth > 1;
                if (containsInt(nd.a)) c.tolScale = quadDepth <= 1 ? 1000.0L : 100.0L;
                else if (quadDepth > 1) c.tolScale = 10.0L;
                long double A = 0.0L, B = 1.0L;
                if (!std::isfinite(lo) && !std::isfinite(hi)) { c.map = 3; A = -1.0L; }
                else if (!std::isfinite(hi)) { c.map = 1; c.base = lo; }
                else { c.map = 2; c.base = hi; }
                bool oscOk = false;
                long double oscR = 0.0L;
                if (c.var == 0 && quadDepth <= 1 && !c.nested) {
                    const long double T = oscPeriod(nd.a);
                    if (T > 0.0L && std::isfinite(T)) {
                        auto block = [&](long double p, long double q) { return quadFiniteL(nd.a, p, q); };
                        auto sample = [&](long double x) { xvl = x; return evalL(nd.a); };
                        if (c.map == 3) {
                            long double rp, rm;
                            oscOk = oscTail(0.0L, +1, T, 3e-12L, 3e-11L, block, sample, rp) &&
                                    oscTail(0.0L, -1, T, 3e-12L, 3e-11L, block, sample, rm);
                            oscR = rp + rm;
                        } else {
                            oscOk = oscTail(c.base, c.map == 1 ? +1 : -1, T, 3e-12L, 3e-11L, block, sample, oscR);
                        }
                    }
                }
                // Round 931: precise slow same-sign oscillatory
                // tails returned the mapped tanh-sinh number
                // (73.5 for 199.6). Mean+oscillation decomposition
                // (oscMeanTail) with the near part summed over
                // period chunks to d0>=4095; unresolved is a clean
                // refusal, never the silent number.
                bool meanOk = false;
                long double meanR = 0.0L;
                if (!oscOk && c.var == 0 && quadDepth <= 1 && !c.nested) {
                    const long double T = oscPeriod(nd.a);
                    if (T >= 2.0L && std::isfinite(T)) {
                        const int ndirs2 = c.map == 3 ? 2 : 1;
                        meanOk = true;
                        for (int di = 0; di < ndirs2 && meanOk; ++di) {
                            const int dir = c.map == 3 ? (di ? -1 : 1)
                                                       : (c.map == 1 ? 1 : -1);
                            const long double base = c.map == 3 ? 0.0L : c.base;
                            const long long nper =
                                static_cast<long long>(std::ceil(4095.0L / T));
                            const long double d0 = nper * T;
                            const long long perChunk =
                                std::max(1LL, static_cast<long long>(100.0L / T));
                            long double near = 0.0L;
                            for (long long k0 = 0; k0 < nper; k0 += perChunk) {
                                const long long k1 = std::min(nper, k0 + perChunk);
                                const long double p = base + dir * k0 * T;
                                const long double qq2 = base + dir * k1 * T;
                                near += quadFiniteL(nd.a, std::min(p, qq2),
                                                    std::max(p, qq2));
                            }
                            long double tail = 0.0L;
                            auto sample = [&](long double x) { xvl = x; return evalL(nd.a); };
                            const int st = oscMeanTail(sample, base, dir, T, d0,
                                                       1.0L + std::fabs(near), tail);
                            if (st < 0)
                                throw std::runtime_error(
                                    "int: improper integral diverges (mean tail does not decay)");
                            if (st == 0) meanOk = false;
                            else meanR += near + tail;
                        }
                        if (!meanOk)
                            throw std::runtime_error(
                                "int: improper integral tail does not decay "
                                "(unresolved oscillatory tail)");
                    }
                }
                if (!oscOk && !meanOk && c.var == 0 && quadDepth <= 1 && !c.nested) {
                    const long double T = oscPeriod(nd.a);
                    if (T > 0.0L && std::isfinite(T) &&
                        ((c.map == 3 && (oscEnvelopeDiverges(nd.a, 0.0L, +1, T) ||
                                         oscEnvelopeDiverges(nd.a, 0.0L, -1, T))) ||
                         (c.map != 3 && oscEnvelopeDiverges(nd.a, c.base,
                                                            c.map == 1 ? +1 : -1, T))))
                        throw std::runtime_error(
                            "int: improper integral diverges (oscillatory envelope does not decay)");
                    // Round 930: precise mode integrates infinite
                    // limits by mapped tanh-sinh only, which gave
                    // int(1,0,inf)=3e19 and int(1/x,1,inf)=44.9.
                    // Same-sign octave blocks at 2^40 and 2^49 that
                    // do not decay are a clear divergence; capped
                    // (aliasing) blocks, e.g. cos(x^2), keep the
                    // tanh-sinh result.
                    const int dirs[2] = {+1, -1};
                    const int ndirs = c.map == 3 ? 2 : 1;
                    for (int di = 0; di < ndirs; ++di) {
                        const int dir = c.map == 3 ? dirs[di] : (c.map == 1 ? +1 : -1);
                        const long double base = c.map == 3 ? 0.0L : c.base;
                        auto blockAt = [&](int k) {
                            const long double p = base + dir * std::ldexp(1.0L, k);
                            const long double qq2 = base + dir * std::ldexp(1.0L, k + 1);
                            return quadFiniteL(nd.a, std::min(p, qq2), std::max(p, qq2));
                        };
                        const long double b40 = blockAt(40);
                        const bool cap40 = lastQuadFiniteCapped;
                        const long double b49 = blockAt(49);
                        const bool cap49 = lastQuadFiniteCapped;
                        if (cap40 || cap49 || b40 == 0.0L || b49 == 0.0L) continue;
                        if ((b49 > 0.0L) != (b40 > 0.0L)) continue;
                        if (std::fabs(b49) <= 1e-11L * (1.0L + std::fabs(b40))) continue;
                        const long double qq = std::pow(std::fabs(b49 / b40), 1.0L / 9.0L);
                        if (!(qq < 0.9999L) ||
                            (qq <= 0.99L && -std::log(qq) * 34.0L < 1.25L))
                            throw std::runtime_error(
                                "int: improper integral diverges (tail blocks do not decay)");
                    }
                }
                // Round 1214: the same octave-block divergence
                // verdict for a nested precise improper integral
                // (int2 over the plane): mapped tanh-sinh alone
                // truncates a divergent tail into a plausible
                // number (279 for int2(1/(1+x^2+y^2)) over the
                // plane). Blocks integrate the inner integral
                // over [2^40,2^41] and [2^49,2^50] in the outer
                // variable; same-sign blocks that do not decay
                // refuse cleanly. Capped/sign-changing blocks
                // keep the tanh-sinh result, as in round 930.
                if (c.nested && quadDepth == 1) {
                    const int dirs[2] = {+1, -1};
                    const int ndirs = c.map == 3 ? 2 : 1;
                    for (int di = 0; di < ndirs; ++di) {
                        const int dir = c.map == 3 ? dirs[di] : (c.map == 1 ? +1 : -1);
                        const long double base = c.map == 3 ? 0.0L : c.base;
                        auto blockAt = [&](int k) {
                            const long double p = base + dir * std::ldexp(1.0L, k);
                            const long double qq2 = base + dir * std::ldexp(1.0L, k + 1);
                            return quadFiniteL(nd.a, std::min(p, qq2),
                                               std::max(p, qq2), c.var);
                        };
                        const long double b40 = blockAt(40);
                        const bool cap40 = lastQuadFiniteCapped;
                        const long double b49 = blockAt(49);
                        const bool cap49 = lastQuadFiniteCapped;
                        if (quadWorkExceeded) break;
                        if (cap40 || cap49 || b40 == 0.0L || b49 == 0.0L) continue;
                        if ((b49 > 0.0L) != (b40 > 0.0L)) continue;
                        if (std::fabs(b49) <= 1e-11L * (1.0L + std::fabs(b40))) continue;
                        const long double qq = std::pow(std::fabs(b49 / b40), 1.0L / 9.0L);
                        if (!(qq < 0.9999L) ||
                            (qq <= 0.99L && -std::log(qq) * 34.0L < 1.25L))
                            throw std::runtime_error(
                                "int: improper integral diverges (tail blocks do not decay)");
                    }
                }
                r = sign * (oscOk ? oscR : meanOk ? meanR : runQuadL(c, A, B));
            }
        } else {
            // Round 1168: budget 200k capped Simpson next to
            // narrow twin lobes (geometric panels each need ~12
            // subdivision levels); 2M at the top level only.
            CtxL c{nd.a, order, hi, inv, 0.0L, quadDepth > 1 ? 20000 : 2000000};
            c.var = nd.n < 0 ? -nd.n - 1 : 0;
            c.nested = containsInt(nd.a) || quadDepth > 1;
            if (containsInt(nd.a)) c.tolScale = quadDepth <= 1 ? 1000.0L : 100.0L;
            else if (quadDepth > 1) c.tolScale = 10.0L;
            c.subdivide = !(t[nd.c].op == Op::Var && !t[nd.b].hasX);
            c.panels = quadPanels();
            r = runQuadL(c, lo, hi);
        }
        xvl = saved; yv = savedY; zv = savedZ;
        if (quadDepth == 1 && envFlagOn("CALC_DEBUG_QUADWORK"))
            std::fprintf(stderr, "quadwork remaining=%ld exceeded=%d\n",
                         quadWork, quadWorkExceeded ? 1 : 0);
        if (quadDepth == 1 && quadWorkExceeded)
            throw std::runtime_error(
                "int: nested quadrature work budget exceeded (divergent or unresolved)");
        return r;
    }
};


inline long double EngineBase::quadFiniteL(Id f, long double A, long double B, int var) {
    // GK15 (nested path), not adaptive Simpson: Simpson samples dyadic
    // points, which are all zeros of e.g. sin(x)*cos(x)/x on a period
    // block -- it returned ~0 per block (round 562). GK nodes are at
    // irrational offsets and cannot align with the oscillation.
    CtxL bc{f, 1, 0.0L, 1.0L, 0.0L, 4000};
    bc.var = var;
    bc.nested = true;
    bc.tolScale = 100.0L;
    const long double r = runQuadL(bc, A, B);
    lastQuadFiniteCapped = bc.capped;
    return r;
}

}  // namespace
