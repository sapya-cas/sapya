// sapya_capi.cpp -- C ABI over the Sapya engine (round 968, wrapper
// Python slice 1: ABI + reentrancy).  Mirrors the CLI's single-shot
// path in calc.cpp: same --set/--assume semantics, same symbolic-vs-
// numeric decision, same formatting.  The assume-string parsing below
// is copied from calc.cpp (the CLI keeps its own copy; parity is
// covered by the harness) so this slice does not refactor the CLI.
#include <cerrno>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <numeric>  // std::gcd/lcm used by the engine headers
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "parser.hpp"
#include "tape.hpp"
#include "sapya_capi.h"

namespace {

// Per-thread configuration, frozen from the environment on first use
// on each thread (the CLI does the same once in main).  The globals
// themselves are thread_local (round 968), so a per-call tol/precise
// override below cannot race another thread's call.
void initThreadConfig() {
    static thread_local bool done = false;
    if (done) return;
    // Round 1005: the environment was read with bare strtod/strtol,
    // so CALC_TOL=nan/inf/abc, CALC_DIGITS=-5 (tol = 1e5) and
    // CALC_SYMBOLIC/PRECISE/VMATH=banana (silently 0) were all
    // accepted through the ABI, while the CLI has rejected them
    // since round 994.  Mirror the CLI contract and messages here:
    // the literal is consumed in full, overflow/underflow is an
    // error, tol stays positive and finite.  Everything is
    // validated into locals first and applied only on success, and
    // `done` is set last, so a bad environment errors on every
    // call (and fixing it lets the next call through) instead of
    // freezing a half-read configuration.
    double tol = kTol;
    bool vexp = kVexp, vscalar = true;  // CLI default (CALC_VSCALAR=0 disables)
    bool vmath = kVmath, symbolic = kSymbolicDefault;
    bool cheb = kCheb, precise = kPrecise;
    auto parseDouble = [](const char* s, double& value) {
        if (!*s) return false;
        errno = 0;
        char* end = nullptr;
        value = std::strtod(s, &end);
        if (end == s || *end != '\0') return false;
        return !(errno == ERANGE && (std::isinf(value) || value == 0.0));
    };
    auto envTol = [&](const char* name, bool digits) {
        const char* s = std::getenv(name);
        if (!s) return;
        double v = 0.0;
        bool ok = parseDouble(s, v);
        if (ok && digits) {
            const double t = std::pow(10.0, -v);
            ok = std::isfinite(v) && v >= 0.0 && t > 0.0 && std::isfinite(t);
            if (ok) tol = t;
        } else if (ok) {
            ok = std::isfinite(v) && v > 0.0;
            if (ok) tol = v;
        }
        if (!ok)
            throw std::runtime_error(
                std::string(name) + " expects " +
                (digits ? "a digit count N >= 0 (tol = 10^-N)"
                        : "a positive finite tolerance"));
    };
    auto envFlag = [&](const char* name, bool& dst) {
        const char* s = std::getenv(name);
        if (!s) return;
        errno = 0;
        char* end = nullptr;
        const long v = std::strtol(s, &end, 10);
        if (end == s || *end != '\0' || errno == ERANGE ||
            v < -1000000L || v > 1000000L)
            throw std::runtime_error(
                std::string(name) + " expects an integer (0 or 1)");
        dst = v != 0;
    };
    envTol("CALC_TOL", false);
    envFlag("CALC_VEXP", vexp);
    envFlag("CALC_VSCALAR", vscalar);
    envFlag("CALC_VMATH", vmath);
    envFlag("CALC_SYMBOLIC", symbolic);
    envFlag("CALC_CHEB", cheb);
    envTol("CALC_DIGITS", true);
    envFlag("CALC_PRECISE", precise);
    kTol = tol;
    kVexp = vexp;
    kVscalar = vscalar;
    kVmath = vmath;
    kSymbolicDefault = symbolic;
    kCheb = cheb;
    kPrecise = precise;
    done = true;
}

// A per-call tol follows the header contract (<= 0 keeps the
// default), but a non-finite one is a caller bug, not a default:
// inf would make quadrature accept any error estimate and nan
// silently fell through to the default (round 1005; the Python
// wrapper already rejected both).
// Internal debug/budget variables are re-read by the engine on every
// call, so validate them on every call too (round 1006): junk set
// after the first call must not sneak past initThreadConfig's
// once-per-thread public-env validation.
void checkInternalEnv() {
    if (const std::string bad = validateInternalEnv(); !bad.empty())
        throw std::runtime_error(bad);
}

void checkTolArg(double tol) {
    if (!std::isfinite(tol) && !(tol < 0.0))
        throw std::runtime_error(
            "tol must be positive and finite, or <= 0 for the default");
}

// Restore tol/precise after a call that overrode them.
struct ConfigGuard {
    double tol = kTol;
    bool precise = kPrecise;
    ~ConfigGuard() { kTol = tol; kPrecise = precise; }
};

char* dupStr(const std::string& s) {
    char* p = static_cast<char*>(std::malloc(s.size() + 1));
    if (p) std::memcpy(p, s.c_str(), s.size() + 1);
    return p;
}

// Tape-unsafe shapes (copied from calc.cpp hasPint): pint nodes and
// the special-function nodes with no tape form evaluate on the tree.
bool tapeUnsafe(const Engine& e, Id root) {
    std::vector<Id> st{root};
    std::vector<char> seen(e.t.size(), 0);
    while (!st.empty()) {
        const Id i = st.back(); st.pop_back();
        if (seen[i]) continue;
        seen[i] = 1;
        const Node& n = e.t[i];
        if (n.op == Op::Int && n.n < 0) return true;
        if (e.dmap.find(i) != e.dmap.end()) return true;  // registered derivative node: tree eval routes through derivValue (round 1212), the tape would cancel
        if (n.op == Op::Hyp2F1 || n.op == Op::CDilog || n.op == Op::CGammaInc ||
            n.op == Op::AppellF1 || n.op == Op::SHyp2F1 || n.op == Op::SCHyp2F1 ||
            n.op == Op::SBessel || n.op == Op::SHyp1F1) return true;
        if (n.op == Op::Const || n.op == Op::Var || n.op == Op::VarY ||
            n.op == Op::VarYp || n.op == Op::VarZ || n.op == Op::VarU ||
            n.op == Op::Param) continue;
        st.push_back(n.a);
        if (n.op == Op::Add || n.op == Op::Sub || n.op == Op::Mul ||
            n.op == Op::Div || n.op == Op::Pow || n.op == Op::Hypot ||
            n.op == Op::Atan2 || n.op == Op::Max || n.op == Op::Min ||
            n.op == Op::Hyp2F1 || n.op == Op::CDilog || n.op == Op::CGammaInc ||
            n.op == Op::AppellF1 || n.op == Op::SCHyp2F1) st.push_back(n.b);
        if (n.op == Op::SHyp2F1)
            for (Id q : e.symHypParams[static_cast<std::size_t>(n.n)]) st.push_back(q);
        if (n.op == Op::SBessel)
            st.push_back(e.symBesselParams[static_cast<std::size_t>(n.n)]);
        if (n.op == Op::SHyp1F1)
            for (Id q : e.symHyp1Params[static_cast<std::size_t>(n.n)]) st.push_back(q);
        if (n.op == Op::SCHyp2F1)
            for (Id q : e.symCHypParams[static_cast<std::size_t>(n.n)]) st.push_back(q);
        if (n.op == Op::Int || n.op == Op::Pw) { st.push_back(n.b); st.push_back(n.c); }
    }
    return false;
}

// Round 993: --set values were parsed with strtold and no end-pointer
// or errno check, so "a=2junk" bound 2, "a=abc"/"a=" bound 0 and
// "a=1e9999" bound inf, all silently; a malformed or reserved name
// bound a dead parameter no expression can reference.  The Python
// wrapper guarded this since rounds 984-985; the origin now does
// too, with the same contract: explicit inf literals stay
// allowed, nan is rejected (round 1000, below), a finite literal that overflows long double or
// underflows to 0 is a clean error, surrounding space is trimmed.
static bool parseSetBinding(const std::string& kv, std::string& name,
                            long double& value) {
    auto trim = [](const std::string& s) {
        const std::size_t b = s.find_first_not_of(" \t");
        if (b == std::string::npos) return std::string();
        return s.substr(b, s.find_last_not_of(" \t") - b + 1);
    };
    const std::size_t eq = kv.find('=');
    if (eq == std::string::npos) return false;
    name = trim(kv.substr(0, eq));
    const std::string vs = trim(kv.substr(eq + 1));
    auto ident = [](const std::string& v) {
        return !v.empty() &&
            v.find_first_not_of("abcdefghijklmnopqrstuvwxyz"
                                "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_") ==
                std::string::npos &&
            !(v[0] >= '0' && v[0] <= '9');
    };
    if (!ident(name) || vs.empty()) return false;
    // Names the parser never resolves as parameters (parser.hpp
    // atom()): variables, scoped variables and constants, plus the
    // y<1-2 digits> scoped forms.
    if (name == "x" || name == "y" || name == "z" || name == "yp" ||
        name == "w" || name == "pi" || name == "e" || name == "inf")
        return false;
    if (name.size() >= 2 && name.size() <= 3 && name[0] == 'y' &&
        name.find_first_not_of("0123456789", 1) == std::string::npos)
        return false;
    errno = 0;
    char* end = nullptr;
    value = std::strtold(vs.c_str(), &end);
    if (end == vs.c_str() || *end != '\0') return false;
    if (errno == ERANGE && (std::isinf(value) || value == 0.0L))
        return false;
    // Round 1000: an explicit nan binding was accepted and then
    // silently vanished -- NaN is the engine-wide sentinel for an
    // unbound parameter (paramVals), so "a=nan" left a free and
    // a*x came back symbolic as if nothing was bound.  Reject it
    // at the boundary; explicit inf still binds and evaluates.
    if (std::isnan(value)) return false;
    return true;
}

// Round 1001: a bare --assume naming a reserved identifier
// ("x>0", "a>pi", "a>inf") routed straight to assumeParam/
// assumeRel and declared an assumption about a dead parameter
// the parser never resolves (the Python wrapper already rejected
// this; the CLI/ABI origin did not).  "nan" is an ordinary
// parameter name in expressions, but in an assumption it reads
// as the NaN value, against which every comparison is false --
// reject it there too rather than silently assuming about a
// parameter the user almost certainly did not mean.
static bool assumeNameReserved(const std::string& v) {
    if (v == "x" || v == "y" || v == "z" || v == "yp" || v == "w" ||
        v == "pi" || v == "e" || v == "inf" || v == "nan")
        return true;
    return v.size() >= 2 && v.size() <= 3 && v[0] == 'y' &&
           v.find_first_not_of("0123456789", 1) == std::string::npos;
}

// Apply --set bindings and --assume declarations to a fresh Engine,
// exactly as the CLI does.  Throws std::runtime_error on bad input.
void applyBindings(Engine& e, const char* const* set_kv, std::size_t n_set,
                   const char* const* assume, std::size_t n_assume) {
    for (std::size_t i = 0; i < n_set; ++i) {
        const std::string kv = set_kv[i] ? set_kv[i] : "";
        std::string nm; long double val = 0.0L;
        if (!parseSetBinding(kv, nm, val))
            throw std::runtime_error("set expects name=value with a numeric value (finite literal in long-double range, or explicit inf; nan cannot be bound; name not reserved)");
        e.bindParam(nm, val);
    }
    std::vector<std::pair<std::string, int>> assumptions;
    std::vector<std::tuple<std::string, int, std::string, long double>> relAssumptions;
    std::vector<std::tuple<std::string, int, std::string>> exprAssumptions;
    for (std::size_t i = 0; i < n_assume; ++i) {
        const std::string kv = assume[i] ? assume[i] : "";
        std::size_t pos = std::string::npos;
        int mask = 0, kind = 0;
        std::size_t oplen = 0;
        int depth = 0;
        for (std::size_t j = 0; j < kv.size(); ++j) {
            if (kv[j] == '(') ++depth;
            else if (kv[j] == ')') --depth;
            else if (depth == 0 && (kv[j] == '<' || kv[j] == '>' || kv[j] == '!')) {
                pos = j;
                const std::string op = kv.substr(j, 2);
                if (op == ">=") { mask = 3; kind = 1; oplen = 2; }
                else if (op == "<=") { mask = 6; kind = -1; oplen = 2; }
                else if (op == "!=") { mask = 5; kind = 0; oplen = 2; }
                else if (kv[j] == '>') { mask = 1; kind = 2; oplen = 1; }
                else if (kv[j] == '<') { mask = 4; kind = -2; oplen = 1; }
                break;
            }
        }
        const std::string nm = pos == std::string::npos ? "" : kv.substr(0, pos);
        const std::string rhs = (pos == std::string::npos || !oplen) ? "" : kv.substr(pos + oplen);
        auto nameOk = [](const std::string& v) {
            return !v.empty() &&
                v.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_") == std::string::npos &&
                !(v[0] >= '0' && v[0] <= '9');
        };
        errno = 0;
        char* endp = nullptr;
        const long double rhsNum = rhs.empty() ? 0.0L : std::strtold(rhs.c_str(), &endp);
        const int rhsErrno = errno;
        const bool numFull = endp && *endp == '\0' && endp != rhs.c_str();
        const bool numOk = numFull &&
                           std::isfinite(static_cast<double>(rhsNum));
        if (!mask || nm.empty() || rhs.empty())
            throw std::runtime_error("assume expects name>0, name>=0, name<0, name<=0, name!=0, name>name, name>number or expression>expression without x (same for >=, <, <=, !=)");
        // Round 1001: dead/non-finite assumptions were silently
        // accepted ("a>nan", "a>1e9999" becoming a>inf,
        // "a>1e-9999" becoming a>0, "x>0"/"a>pi" about a dead
        // parameter).  Reject them cleanly; compound forms are
        // checked after parsing below.
        if (nameOk(nm) && (rhs == "0" || nameOk(rhs) || numOk) &&
            (assumeNameReserved(nm) ||
             (nameOk(rhs) && assumeNameReserved(rhs))))
            throw std::runtime_error(
                "assume name '" +
                (assumeNameReserved(nm) ? nm : rhs) +
                "' is reserved and cannot be assumed as a parameter "
                "(write it as an expression, e.g. 'a > pi', if the "
                "constant is meant; nan/inf cannot be assumed against)");
        if (nameOk(nm) && numFull && !nameOk(rhs) &&
            (!std::isfinite(static_cast<double>(rhsNum)) ||
             (rhsErrno == ERANGE && rhsNum == 0.0L)))
            throw std::runtime_error(
                "assume numeric bound '" + rhs +
                "' is not a finite number in double range (nan/inf "
                "and literals overflowing or underflowing to 0 "
                "cannot be assumed against)");
        if (nameOk(nm) && rhs == "0") assumptions.emplace_back(nm, mask);
        else if (nameOk(nm) && nameOk(rhs)) relAssumptions.emplace_back(nm, kind, rhs, 0.0L);
        else if (nameOk(nm) && numOk) relAssumptions.emplace_back(nm, kind, "", rhsNum);
        else exprAssumptions.emplace_back(nm, kind, rhs);
    }
    for (const auto& [nm, mask] : assumptions)
        if (!e.assumeParam(nm, mask))
            throw std::runtime_error("contradictory assumptions for parameter " + nm);
    for (const auto& [nm, kind, rhs, c] : relAssumptions)
        if (!e.assumeRel(nm, kind, rhs, c))
            throw std::runtime_error("contradictory assumptions involving parameter " + nm);
    for (const auto& [lhs, kind, rhs] : exprAssumptions) {
        const std::size_t condsBefore = e.conds.size();
        Id l, r;
        try {
            l = Parser(e, lhs).parse();
            r = Parser(e, rhs).parse();
        } catch (const std::exception& ex) {
            throw std::runtime_error("error: invalid assume (" + lhs + " / " + rhs + "): " + ex.what());
        }
        auto hasIntNode = [&](Id root) {
            std::vector<Id> st{root};
            std::vector<char> seen(e.t.size(), 0);
            while (!st.empty()) {
                const Id i = st.back(); st.pop_back();
                if (i >= e.t.size() || seen[i]) continue;
                seen[i] = 1;
                const Node& nd = e.t[i];
                if (nd.op == Op::Int) return true;
                    // Round 1001: a non-finite constant anywhere in
                    // a compound assumption ("sin(a)>inf",
                    // "a>1/0", "a>0/0", "a+b>1e400") makes it
                    // unsatisfiable, tautological or undefined --
                    // it used to be stored silently.  Same for a
                    // parameter named nan (see assumeNameReserved).
                    if (nd.op == Op::Const && !std::isfinite(nd.v))
                        return true;
                    // A constant subtree that does not fold to a
                    // Const node ("0/0") is just as undefined.
                    if (nd.op != Op::Const && nd.op != Op::Param &&
                        !e.hasParam(i)) {
                        try {
                            if (!std::isfinite(e.evalL(i))) return true;
                        } catch (...) { return true; }
                    }
                    if (nd.op == Op::Param && nd.n >= 0 &&
                        static_cast<std::size_t>(nd.n) < e.paramNames.size() &&
                        e.paramNames[static_cast<std::size_t>(nd.n)] == "nan")
                        return true;
                if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY ||
                    nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU ||
                    nd.op == Op::Param) continue;
                st.push_back(nd.a);
                if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                    nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
                    nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min)
                    st.push_back(nd.b);
                if (nd.op == Op::Pw) { st.push_back(nd.b); st.push_back(nd.c); }
            }
            return false;
        };
        const char* op = kind == 2 ? ">" : kind == 1 ? ">=" : kind == -1 ? "<=" : kind == -2 ? "<" : "!=";
        const std::string text = lhs + op + rhs;
        if (e.t[l].hasX || e.t[r].hasX || e.hasFreeYZ(l) || e.hasFreeYZ(r) ||
            hasIntNode(l) || hasIntNode(r) || e.conds.size() != condsBefore ||
            (!e.hasParam(l) && !e.hasParam(r)))
            throw std::runtime_error("error: compound assume expects parameter expressions without x: " + text);
        if (!e.assumeExpr(l, r, kind, text))
            throw std::runtime_error("contradictory assumptions: " + text);
    }
    if (!e.assumptionsConsistent())
        throw std::runtime_error("contradictory assumptions");
    if (const std::string bad = e.assumptionViolation(); !bad.empty())
        throw std::runtime_error("violated assumption: " + bad);
}

// Parse expr on a bound Engine and enforce violated conditions, as
// the CLI does.  Returns the root id.
Id parseChecked(Engine& e, const char* expr) {
    Id root = Parser(e, expr).parse();
    if (const std::string bad = e.violatedCond(); !bad.empty())
        throw std::runtime_error("violated condition: " + bad +
                                 " (conditional result does not hold with the bound values)");
    return root;
}

bool isSymbolic(Engine& e, Id root) {
    return e.hasUnboundParam(root) || e.hasUnboundCond() || e.hasFreeYZ(root);
}

std::string joinConditions(Engine& e, Id root) {
    std::string out;
    for (const std::string& c : e.conditionsOf(root)) {
        if (!out.empty()) out += '\n';
        out += c;
    }
    return out;
}

SapyaResult* makeResult(const std::string& text, const std::string& conds,
                        const std::string& error, double value,
                        int hasValue, int symbolic) {
    SapyaResult* r = static_cast<SapyaResult*>(std::calloc(1, sizeof(SapyaResult)));
    if (!r) return nullptr;
    r->text = dupStr(text);
    r->conditions = dupStr(conds);
    r->error = dupStr(error);
    r->value = value;
    r->has_value = hasValue;
    r->is_symbolic = symbolic;
    return r;
}

}  // namespace

extern "C" {

SapyaResult* sapya_eval(const char* expr, double x,
                        const char* const* set_kv, std::size_t n_set,
                        const char* const* assume, std::size_t n_assume,
                        double tol, int precise) {
    try {
        if (!expr) throw std::runtime_error("null expression");
        checkInternalEnv();
        initThreadConfig();
        checkTolArg(tol);
        ConfigGuard guard;
        if (tol > 0) kTol = tol;
        if (precise) kPrecise = true;
        Engine e;
        applyBindings(e, set_kv, n_set, assume, n_assume);
        const Id root = parseChecked(e, expr);
        if (isSymbolic(e, root))
            return makeResult(e.toString(root), joinConditions(e, root), "", 0.0, 0, 1);
        char buf[64];
        if (kPrecise) {
            e.xvl = static_cast<long double>(x);
            const long double v = e.evalL(root);
            std::snprintf(buf, sizeof buf, "%.19Lg", v);
            return makeResult(buf, joinConditions(e, root), "",
                              static_cast<double>(v), 1, 0);
        }
        e.xv = x;
        const double v = e.eval(root);
        std::snprintf(buf, sizeof buf, "%.15g", v);
        return makeResult(buf, joinConditions(e, root), "", v, 1, 0);
    } catch (const std::exception& ex) {
        return makeResult("", "", ex.what(), 0.0, 0, 0);
    } catch (...) {
        return makeResult("", "", "unknown engine error", 0.0, 0, 0);
    }
}

int sapya_eval_many(const char* expr, const double* xs, std::size_t n,
                    double* out,
                    const char* const* set_kv, std::size_t n_set,
                    const char* const* assume, std::size_t n_assume,
                    double tol, char** error_out) {
    try {
        if (!expr) throw std::runtime_error("null expression");
        if (n > 0 && (!xs || !out)) throw std::runtime_error("null buffer");
        checkInternalEnv();
        initThreadConfig();
        checkTolArg(tol);
        ConfigGuard guard;
        if (tol > 0) kTol = tol;
        Engine e;
        applyBindings(e, set_kv, n_set, assume, n_assume);
        const Id root = parseChecked(e, expr);
        if (isSymbolic(e, root))
            throw std::runtime_error("eval_many needs a numeric expression (free parameters or free y/z present); bind parameters with set= or use eval");
        if (e.t[root].hasY || tapeUnsafe(e, root)) {
            for (std::size_t i = 0; i < n; ++i) {
                e.xv = xs[i];
                out[i] = e.eval(root);
            }
        } else {
            Tape tape(e, root);
            tape.evalMany(xs, out, n);
        }
        return 0;
    } catch (const std::exception& ex) {
        if (error_out) *error_out = dupStr(ex.what());
        return 1;
    } catch (...) {
        if (error_out) *error_out = dupStr("unknown engine error");
        return 1;
    }
}

void sapya_free_result(SapyaResult* r) {
    if (!r) return;
    std::free(r->text);
    std::free(r->conditions);
    std::free(r->error);
    std::free(r);
}

void sapya_free(void* p) { std::free(p); }

const char* sapya_version(void) { return "0.1.0"; }

}  // extern "C"
