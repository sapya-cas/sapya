/* sapya_capi.h -- C ABI for the Sapya engine (Python wrapper, round 968).
 *
 * Ownership: every SapyaResult and every char* handed out by this API is
 * heap-allocated and must be released with sapya_free_result() /
 * sapya_free() respectively (sqlite3_free style).  sapya_version()
 * returns a string literal: do not free it.
 *
 * Threading: the engine is reentrant.  Each call builds its own Engine
 * on the calling thread; configuration globals are thread_local, so
 * concurrent calls (e.g. Python threads through ctypes, which releases
 * the GIL) do not race.  No global mutex.
 *
 * Errors: C++ exceptions never cross this boundary.  sapya_eval reports
 * them in SapyaResult.error (text/conditions empty); sapya_eval_many
 * returns nonzero and, when error_out is non-null, stores a message
 * there for sapya_free().
 */
#ifndef SAPYA_CAPI_H
#define SAPYA_CAPI_H

#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct SapyaResult {
    char* text;        /* symbolic form, or the numeric value formatted
                          like the CLI (%.15g, %.19Lg when precise) */
    char* conditions;  /* conditions, one per line; "" when none */
    char* error;       /* "" on success, engine message on failure */
    double value;      /* numeric value; valid only when has_value */
    int has_value;     /* 1 when the result is a plain number */
    int is_symbolic;   /* 1 when text is a symbolic form (free
                          parameters / free y,z / unbound conditions) */
} SapyaResult;

/* Evaluate expr at x (x is ignored for symbolic results).
 * set_kv: n_set strings "name=value" binding symbolic parameters
 *         (the CLI --set), may be NULL when n_set is 0.
 * assume: n_assume strings like "a>0", "a>b", "a+b>0" (the CLI
 *         --assume), may be NULL when n_assume is 0.
 * tol:    quadrature tolerance; <= 0 keeps the default (1e-12, or
 *         CALC_TOL/CALC_DIGITS from the environment); nan/+inf are
 *         an error.  The CALC_* environment is validated like the
 *         CLI's (round 994): a malformed value is an error naming
 *         the variable, never a silent 0/default.
 * precise: nonzero selects long-double evaluation (CLI --precise).
 * Never returns NULL. */
SapyaResult* sapya_eval(const char* expr, double x,
                        const char* const* set_kv, size_t n_set,
                        const char* const* assume, size_t n_assume,
                        double tol, int precise);

/* Evaluate expr at each of xs[0..n) into out[0..n), in batch (the
 * tape's vectorised path where it applies).  The expression must be
 * numeric: free parameters, free y/z or unbound conditions are an
 * error, not a silent NaN.  Returns 0 on success. */
int sapya_eval_many(const char* expr, const double* xs, size_t n,
                    double* out,
                    const char* const* set_kv, size_t n_set,
                    const char* const* assume, size_t n_assume,
                    double tol, char** error_out);

void sapya_free_result(SapyaResult* r);
void sapya_free(void* p);
const char* sapya_version(void);

#ifdef __cplusplus
}
#endif

#endif /* SAPYA_CAPI_H */
