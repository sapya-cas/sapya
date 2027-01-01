// calc v4 — build:
//   clang++ -std=c++23 -O3 -march=native -fno-math-errno -fno-trapping-math -ffp-contract=fast -flto calc.cpp -o calc
//   g++     -std=c++23 -O3 -march=native -fno-math-errno -fno-trapping-math -ffp-contract=fast -flto calc.cpp -o calc
//   (v5-improved: see Makefile / build.sh and README.md — g++ 13.3 compiles cleanly;
//    v5 fixes (1-x)^(1/3) for x>1 with the real root, and the table comparator
//    now checks antiderivatives up to a constant on a clean interval.)
// Files: common.hpp engine.hpp symbolic.hpp parser.hpp vmath.hpp tape.hpp gen.hpp calc.cpp
// Commands:
//   ./calc "expr" [x] [N]                         evaluates (without N: chooses tree or tape; --time shows the time)
//   ./calc "solve(f,a,b)"                          root of f(x)=0 on [a,b] (a,b constants; part 1 of item 3)
//   ./calc "solve(LHS=RHS,a,b[,k])"                equation LHS=RHS on [a,b] (part 4 of item 3)
//   ./calc "lsolve2(a1,b1,c1,a2,b2,c2[,k])"        2x2 linear system, k=1 -> x, k=2 -> y (item 4, part 1)
//   ./calc "lsolve3(a1,b1,c1,d1,a2,b2,c2,d2,a3,b3,c3,d3[,k])"  3x3 linear system, k=1 -> x, k=2 -> y, k=3 -> z (item 4, part 2)
//   ./calc "lsolve4(a1,b1,c1,d1,e1,a2,b2,c2,d2,e2,a3,b3,c3,d3,e3,a4,b4,c4,d4,e4[,k])"  4x4 linear system, k=1 -> x, k=2 -> y, k=3 -> z, k=4 -> w (item 4, part 3)
//   ./calc "lsolve(n,a11,...,a1n,b1,...,an1,...,ann,bn[,k])"  generic n x n linear system, n=2..16, k=1..n (item 4, part 4)
//   ./calc "solve2(eq1,eq2[,k])"  2x2 linear system in equation syntax with x and y, k=1 -> x, k=2 -> y (item 4, part 5)
//   ./calc "det(mat(r,c, a11,...,arc))"  determinant of a square n x n matrix, n=1..64 constant; symbolic elements (x/y/z/parameter) for n<=4 return the exact determinant expression (item 5, part 1; ceiling 16->64 item 6, part 2; symbolic small matrix item 6, central refinement)
//   ./calc "logabsdet(mat(n,n,...))"/"signdet(mat(n,n,...))"  ln|det(A)| / sign of det(A) in {-1,0,1}, the slogdet pair: finite where det overflows to inf or underflows to 0 (row equilibration by exact powers of two; singular gives -inf/0); symbolic elements for n<=4: logabsdet returns ln(abs(det)) with det != 0 as a condition, signdet is a clean error (item 6, central refinement, round 885)
//   ./calc "inv(mat(r,c, a11,...,arc), i, j)"  element (i,j) of the inverse, indices 1..n, n=1..64 constant; symbolic elements for n<=4 return the exact adjugate/determinant expression with det != 0 as a condition (item 5, part 2; symbolic small matrix item 6, central refinement)
//   ./calc "trace(mat(r,c, a11,...,arc))"  trace (sum of the diagonal) of a square n x n matrix (item 5, part 2)
//   ./calc "transpose(mat(r,c, a11,...,arc), i, j)"  element (i,j) of the transpose A^T, i in 1..c, j in 1..r (item 5, part 3)
//   ./calc "mmul(mat(...), mat(...), i, j)"  element (i,j) of the product A*B, A r x m, B m x s (item 5, part 3)
//   ./calc "kron(mat(...), mat(...), i, j)"  element (i,j) of the Kronecker product A (x) B, A ra x ca, B rb x cb, product (ra*rb) x (ca*cb); symbolic elements return the exact picked product (item 6, central refinement)
//   ./calc "eig(mat(n,n,...),k[,p])"  k-th eigenvalue (descending order; p=1 Re default, p=2 Im; 2x2 with D<0 = conjugate pair; symbolic elements for n<=2 return the exact branch formula (tr+-sqrt((a-d)^2+4bc))/2, k=1 the + branch, with the discriminant sign deciding Re/Im or the declared condition D>=0, round 878) (eigenvalue front, parts 1, 3 and 4: n>=3 non-symmetric via QR)
//   ./calc "eigvec(mat(n,n,...),k,i[,p])"  i-th component of the k-th eigenvector (p=1 Re default, p=2 Im; constant elements: unit vector, phase dominant real positive, n=1 gives (1); symbolic elements for n<=2 return the exact branch vector (2b, d-a+-sqrt((a-d)^2+4bc)) matching eig, NOT unit-normalised, with |v|^2 != 0 and the discriminant sign deciding Re/Im or the declared condition D>=0, round 884) (eigenvalue front, parts 2, 3 and 4: n>=3 non-symmetric via QR)
//   ./calc "geig(mat(n,n,...),mat(n,n,...),k[,p])"  k-th generalised eigenvalue of A x = lambda B x (descending real part, tie-break descending imaginary part; p=1 Re default, p=2 Im; symmetric A with SPD B via Cholesky+Jacobi, general invertible B via B^-1 A + Francis QR; B singular is a clean error) (item 6, central refinement)
//   ./calc "geigvec(mat(n,n,...),mat(n,n,...),k,i[,p])"  i-th component of the k-th generalised eigenvector (Euclidean norm 1, dominant component real positive) (item 6, central refinement)
//   ./calc "svd(mat(r,c,...),k)"  k-th singular value (descending, k=1..min(r,c)); svdu(mat(...),k,i)/svdv(mat(...),k,j) components of the singular vectors; cond(mat(...)) sigma_max/sigma_min; rank(mat(...)); pinv(mat(...),i,j) element of the pseudoinverse (extreme row/column grading equilibrated, rounds 889/891; svd/cond report the grading) (item 6, part 3)
//   ./calc "nullity(mat(r,c,...))"/"nullspace(mat(r,c,...),k,i)"  dim ker A (= c-rank, same cutoff as rank/pinv; extreme row/column grading equilibrated by exact powers of two, round 891) / i-th component of the k-th vector of an orthonormal basis of ker A (k=1..nullity, dominant component positive; k past the nullity is a clean error) (item 6, central refinement)
//   ./calc "orth(mat(r,c,...),k,i)"  i-th component of the k-th vector of an orthonormal basis of col(A) (k=1..rank, same cutoff as rank/pinv, left singular vectors in descending sigma order, dominant component positive; k past the rank is a clean error naming it; extreme grading equilibrated, round 891) (item 6, central refinement)
//   ./calc "rref(mat(r,c,...),i,j)"  element (i,j) of the reduced row echelon form of A (Gauss-Jordan in long double with partial pivoting; a column at most max(r,c)*eps*sigma_max counts as free, the rank/nullity tolerance scale, so diag(1,1e-16) reduces to diag(1,0) while extreme grading is equilibrated first, round 891; pivot columns exact, constant elements only) (item 6, central refinement)
//   ./calc "qrq(mat(r,c,...),i,j)"/"qrr(mat(r,c,...),i,j)"  elements of the thin QR factorisation A=Q*R (Q r x m orthonormal columns, R m x c upper trapezoidal, m=min(r,c), diag(R)>=0) (item 6, part 4)
//   ./calc "chol(mat(n,n,...),i,j)"  elements of the Cholesky factor L (A = L L^T, L lower triangular, positive diagonal; asymmetric or non-positive-definite input is a clean error) (item 6, refinement)
//   ./calc "ldltl(mat(n,n,...),i,j)"/"ldltd(mat(n,n,...),i,j)"/"ldltp(mat(n,n,...),k)"  elements of the symmetric indefinite factorisation P*A*P^T=L*D*L^T (Bunch-Kaufman 1x1/2x2 pivoting, L unit lower triangular, D block diagonal 1x1/2x2 with the inertia of A, ldltp the source index of permuted row k; indefinite/singular factorise, asymmetric is a clean error) (item 6, central refinement)
//   ./calc "matnorm(mat(r,c,...)[,k])"  matrix norm: k=1 max abs column sum, k=2 spectral sigma_max (default), k=3 max abs row sum, k=4 Frobenius, k=5 nuclear sum sigma_i (item 6, refinement)
//   ./calc "lul(mat(r,c,...),i,j)"/"luu(mat(r,c,...),i,j)"/"lup(mat(r,c,...),k)"  elements of the LU factorisation P*A=L*U with partial pivoting (L r x m unit lower trapezoidal, U m x c upper trapezoidal, m=min(r,c); lup gives the source row of A in row k of P*A; singular input gives a zero diagonal in U, no error) (item 6, refinement)
//   ./calc "linsolve(mat(n,n,...),b1..bn,k)"  k-th component of the solution of A*x=b (row/column equilibration by exact powers of two + LU with partial pivoting + iterative refinement; singular A is a clean error; symbolic elements in A or b for n<=4 return the exact Cramer quotient with det(A) != 0 as a condition, round 876) (item 6, refinement)
//   ./calc "lstsq(mat(r,c,...),b1..br,k)"/"lstsqres(mat(r,c,...),b1..br)"  k-th component of the least-squares x minimising ||A*x-b|| (smallest ||x|| among minimisers, x = pinv(A)*b via the one-sided Jacobi SVD, same cutoff as pinv/rank; rank-deficient and underdetermined input still answer) / the residual norm ||b-A*x|| (item 6, central refinement)
//   ./calc "hessen(mat(n,n,...),i,j)"/"hessenq(mat(n,n,...),i,j)"  elements of the Hessenberg reduction H=Q^T*A*Q (H upper Hessenberg, Q orthogonal, A=Q*H*Q^T; under extreme grading the balanced form is returned instead: A=Q*H*Q^-1 with Q not orthogonal, H at balanced scale) (item 6, central refinement)
//   ./calc "schur(mat(n,n,...),i,j)"/"schurz(mat(n,n,...),i,j)"  elements of the real Schur decomposition A=Z*T*Z^T (T quasi-upper-triangular: a nonzero subdiagonal only inside a 2x2 block with a complex conjugate eigenvalue pair, eigenvalues read off the diagonal blocks; Z orthogonal, except under extreme grading where the balanced form A=Z*T*Z^-1 is returned with Z not orthogonal) (item 6, central refinement)
//   ./calc "expm(mat(n,n,...),i,j)"  element (i,j) of the matrix exponential exp(A) (scaling-and-squaring Taylor in complex long double, reusing the odesyslin core; defective/complex cases covered, overflow is a clean error) (item 6, refinement)
//   ./calc "sqrtm(mat(n,n,...),i,j)"  element (i,j) of the principal square root S (S*S=A, S symmetric PSD) of a symmetric positive semidefinite matrix, via Jacobi with the relative criterion (graded input stays accurate); asymmetric or indefinite input is a clean error (item 6, refinement)
//   ./calc "logm(mat(n,n,...),i,j)"  element (i,j) of the principal logarithm L (exp(L)=A, L symmetric) of a symmetric positive definite matrix, via Jacobi with the relative criterion (graded input stays accurate); asymmetric, singular or indefinite input is a clean error (item 6, refinement)
//   ./calc "powm(mat(n,n,...),p,i,j)"  element (i,j) of the principal power A^p (p finite constant; symmetric PSD for p>0, PD for p<0, p=0 gives I), via Jacobi with the relative criterion (graded input stays accurate); asymmetric, indefinite/singular or overflowing input is a clean error (item 6, refinement)
//   ./calc "sinm(mat(n,n,...),i,j)"/"cosm(mat(n,n,...),i,j)"  element (i,j) of the matrix sine sin(A)/cosine cos(A) of a symmetric matrix (any sign; sin^2+cos^2=I), via Jacobi with the relative criterion (graded input stays accurate), or of a general real matrix via the block-expm route (residual-verified; ||A||_F > 1e9 refused, phase unresolved) (item 6, refinement)
//   ./calc "sinhm(mat(n,n,...),i,j)"/"coshm(mat(n,n,...),i,j)"  element (i,j) of the matrix hyperbolic sine sinh(A)/cosine cosh(A) of a symmetric matrix (any sign; cosh^2-sinh^2=I, cosh+/-sinh=exp(+/-A)), via Jacobi with the relative criterion (graded input stays accurate), or of a general real matrix via the block-expm route (residual-verified); overflowing input is a clean error (item 6, refinement)
//   ./calc "tanm(mat(n,n,...),i,j)"/"tanhm(mat(n,n,...),i,j)"  element (i,j) of the matrix tangent tan(A)=sin(A)cos(A)^-1 / hyperbolic tangent tanh(A)=sinh(A)cosh(A)^-1 of a symmetric matrix (any sign; tanh saturates to +/-1 without overflow), via Jacobi with the relative criterion (graded input stays accurate), or of a general real matrix via sin/cos resp. sinh/cosh and the inverse; a tan eigenvalue at a pole pi/2+k*pi (or beyond 1e15), or a singular denominator, is a clean error (item 6, refinement)
//   ./calc "asinm(mat(n,n,...),i,j)"/"acosm(mat(n,n,...),i,j)"/"atanm(mat(n,n,...),i,j)"  element (i,j) of the principal matrix arcsine asin(A)/arccosine acos(A)/arctangent atan(A) of a symmetric matrix (asin/acos need the spectrum in [-1,1], atan saturates to +/-pi/2), via Jacobi with the relative criterion (graded input stays accurate), or of a general real matrix through the real iA block on asinh/atanh; an asin/acos eigenvalue outside [-1,1], or a principal value that is not a real matrix, is a clean error (item 6, refinement)
//   ./calc "asinhm(mat(n,n,...),i,j)"/"acoshm(mat(n,n,...),i,j)"/"atanhm(mat(n,n,...),i,j)"  element (i,j) of the principal matrix inverse hyperbolic sine asinh(A)/cosine acosh(A)/tangent atanh(A) of a symmetric matrix (acosh needs the spectrum >= 1, atanh in (-1,1) with poles at +-1, asinh unrestricted), via Jacobi with the relative criterion (graded input stays accurate), or of a general real matrix via log/sqrt identities (residual-verified); an eigenvalue outside the domain is a clean error (item 6, refinement)
//   ./calc "secm(mat(n,n,...),i,j)"/"cscm(mat(n,n,...),i,j)"/"cotm(mat(n,n,...),i,j)"  element (i,j) of sec(A)=cos(A)^-1 / csc(A)=sin(A)^-1 / cot(A)=cos(A)sin(A)^-1 of a symmetric matrix (poles at pi/2+k*pi for sec, k*pi for csc/cot), via Jacobi with the relative criterion (graded input stays accurate), or of a general real matrix via the inverse of cos/sin; an eigenvalue at a pole (or beyond 1e15) is a clean error (item 6, refinement)
//   ./calc "sechm(mat(n,n,...),i,j)"/"cschm(mat(n,n,...),i,j)"/"cothm(mat(n,n,...),i,j)"  element (i,j) of sech(A)=cosh(A)^-1 / csch(A)=sinh(A)^-1 / coth(A)=cosh(A)sinh(A)^-1 of a symmetric matrix (sech unrestricted, decays to 0; csch/coth pole at eigenvalue 0), via Jacobi with the relative criterion (graded input stays accurate), or of a general real matrix via the inverse of cosh/sinh; a zero eigenvalue for csch/coth is a clean error (item 6, refinement)
//   ./calc "cabs(re,im)"  modulus |re+i*im|; ./calc "carg(re,im)"  argument in (-pi,pi] (item 6, part 1)
//   ./calc "cadd/csub/cmul/cdiv(a,b,c,d[,k])"  sum/difference/product/quotient of (a+bi) and (c+di), k=1 -> re, k=2 -> im (item 6, part 1)
//   ./calc "cinv(a,b[,k])"  1/(a+bi); ./calc "cconj(a,b[,k])"  conjugate (a,-b) (item 6, part 1)
//   ./calc "cexp/clog/csqrt/csin/ccos/ctan(a,b[,k])"  elementary functions of (a+bi), k=1 -> re, k=2 -> im (item 6, part 2)
//   ./calc "csinh/ccosh/ctanh(a,b[,k])"  hyperbolic functions of (a+bi), k=1 -> re, k=2 -> im (item 6, part 3)
//   ./calc "cpow(a,b,c,d[,k])"  (a+bi)^(c+di), k=1 -> re, k=2 -> im (item 6, part 2)
//   ./calc "csolve(a,b,c[,k])"  roots of a*x^2+b*x+c=0, k=1 -> Re(root 1), k=2 -> Im(root 1), k=3 -> Re(root 2), k=4 -> Im(root 2) (item 6, part 3)
//   ./calc "groebner(f1,f2,...[,k])"  Groebner basis (lex order x>y, x>y>z with z) of the ideal <f1,f2,...> in x, y and z (2..12 generators, up to 12 atoms incl. parameters); k=0 -> no. of polynomials, k>=1 -> k-th monic polynomial, without k -> the 1st (item 11, parts 7, 9 and 11); when evaluating, y and z are 0
//   ./calc "gsolve(f1,f2,...[,s[,c]])"  solves the polynomial system f1=0, f2=0, ... in x and y (2..4 equations; with z, in x, y and z); s=0 -> no. of real solutions, s>=1 -> component c (1=x, 2=y, 3=z) of the s-th solution (order by x, then y, then z), without s -> x of the 1st (item 11, parts 8, 9 and 12)
//   ./calc "gcsolve(f1,f2,...[,s[,k]])"  ALL solutions (real and complex) of the polynomial system in x and y (2..4 equations; with z, in x, y and z); s=0 -> no. of solutions, s>=1 -> component k (1=Re x, 2=Im x, 3=Re y, 4=Im y, 5=Re z, 6=Im z) of the s-th solution (order by Re x, Im x, Re y, Im y, Re z, Im z), without s -> Re x of the 1st (item 11, parts 10 and 12)
//   ./calc "limit(f,a[,s])"  limit of f(x) as x -> a; s=-1 left, +1 right, 0 (default) two-sided; a can be inf/-inf (item 7, part 1)
//   ./calc "taylor(f,a,n,k)"  k-th coefficient of the Taylor series of f around a, 0 <= k <= n <= 32 (item 7, part 2)
//   ./calc "erfi(x)"  imaginary error function; "ei(x)"  exponential integral Ei; "li(x)"  logarithmic integral li (item 8, part 1)
//     (also: int(exp(x^2),1) = sqrt(pi)/2*erfi(x), int(exp(x)/x,1) = Ei(x), int(1/ln(x),1) = li(x))
//   ./calc "si(x)"  sine integral Si; "ci(x)"  cosine integral Ci; "dilog(x)"  dilogarithm Li2 (real part); "clausen(x)"  Clausen Cl2 (item 8, part 2)
//     (also: int(sin(x)/x,1) = Si(x), int(x*tan(x),1) and int(x*tanh(x),1) in closed form)
//   ./calc "fresnelc(x)"  Fresnel integral C; "fresnels(x)"  Fresnel integral S (item 8, part 3)
//     (also: int(sin(x^2),1) and int(cos(x^2),1) in closed form)
//   ./calc "ode(f,x0,y0,x1)"  IVP y'=f(x,y), y(x0)=y0 — returns y(x1); f in x and y, x0/y0/x1 constants (item 8, part 4)
//   ./calc "ode2(f,x0,y0,dy0,x1[,k])"  IVP y''=f(x,y,y'), y(x0)=y0, y'(x0)=dy0 — returns y(x1) (k=1) or y'(x1) (k=2); f in x, y and yp (=y') (item 8, part 5)
//   ./calc "odesys(f1,f2,x0,y0,z0,x1[,k])"  IVP of the system y'=f1(x,y,z), z'=f2(x,y,z), y(x0)=y0, z(x0)=z0 — returns y(x1) (k=1) or z(x1) (k=2); f1 and f2 in x, y and z (item 8, part 6)
//   ./calc "odesysn(n,f1..fn,x0,y01..y0n,x1[,k])"  IVP of the n x n system y_i'=f_i(x,y1..yn), y_i(x0)=y0_i, 2 <= n <= 16 — returns y_k(x1) (k=1..n); f_i in x and y1..yn (item 8, part 7)
//   ./calc "odelin(a,b,f,x0,y0,dy0,x1[,k])"  IVP y''+a*y'+b*y=f(x), y(x0)=y0, y'(x0)=dy0 — closed form (characteristic equation + undetermined coefficients; extended templates via augmented system), returns y(x1) (k=1) or y'(x1) (k=2); f polynomial (degree <= 6), P(x)*e^(m*x+d), P(x)*sin/cos(m*x+d), P(x)*sinh/cosh(m*x+d) or sum (item 8, part 8; rank 3, part 4)
//   ./calc "odesyslin(mat(n,n,...),x0,y01..y0n,x1[,k])"  homogeneous linear IVP y'=A*y, y(x0)=y0, A constant via mat(...) — closed form expm(A*(x1-x0))*y0 (scaling-and-squaring; covers complex and defective cases), returns y_k(x1) (k=1..n) (rank 3, part 1)
//   ./calc "odesyslinf(mat(n,n,...),f1..fn,x0,y01..y0n,x1[,k])"  linear IVP with forcing term y'=A*y+f(x) — closed form via augmented system (expm; covers resonance), returns y_k(x1); fi: polynomial (degree <= 6), P(x)*e^(m*x+d), P(x)*sin/cos(m*x+d), P(x)*sinh/cosh(m*x+d) or sum (rank 3, parts 2-3)
//   ./calc "dsolve(f[,x0,y0])"  general solution of y'=f(x,y) with C1 (linear A(x)*y+g(x), Bernoulli, separable g(x)*h(y) with invertible Phi (incl. cubic Phi via Cardano, quartic Phi via Ferrari, rational Phi degree <= 3), homogeneous F(y/x), exact M+N*y'=0 with integrating factor mu(x)/mu(y)/mu(z) (z in {x*y,y/x,x+y,x-y}), Riccati a(x)*y^2+b(x)*y+c(x) with a simple particular solution or linearisable via y=-u'/(a*u), affine argument F(a*x+b*y+c), weighted homogeneous x^(k-1)*F(y/x^k), inverse dx/dy=1/f linear/Bernoulli/Riccati in invertible x(y); principal real branch), or particular with y(x0)=y0 (item 4 parts 7+9+11+13+15+17+19+21+23)
//   ./calc "dsolveimp(F[,k])"  general solution of F(x,y,z)=0, z=y': explicit branches delegated to dsolve (degree <=2, k=1/2 selects +-sqrt; Clairaut; binomial/invertible term/simple root beyond degree 2) (item 4 parts 64-66)
//   ./calc "dsolve2(a,b,g[,x0,y0,dy0])"  general solution of y''+a*y'+b*y=g(x) with C1,C2 (a,b free of x, g zero/free of x/polynomial degree<=3), or particular with initial conditions (symbolic part 5)
//   ./calc "dsolve2var(A,B,C,g)"  general solution of A(x)*y''+B(x)*y'+C(x)*y=g(x) with C1,C2: C=0 reducible via p=y', constant coefficients or Euler by delegation, reduction of order with a simple homogeneous solution, gauge depression, change of variable t=phi(x), hypergeometric/Bessel/Kummer and variation of parameters with the homogeneous part closing (item 4)
//   ./calc "dsolve2nl(f)"  general solution of y''=f(x,y,z), z=y', with C1,C2: without y via p=y', autonomous via p dp/dy or weighted homogeneous via t=ln x, y=x^k u (item 4 parts 14/24)
//   ./calc "dsolve3nl(f)"  general solution of y'''=f(x,y,z,w), z=y', w=y'', with C1,C2,C3: affine, without y, without (y,z) or autonomous, reducing to lower order (item 4 part 20)
//   ./calc "dsolve4nl(f)"  general solution of y''''=f(x,y,z,w,v), z=y', w=y'', v=y''', with C1..C4: affine, without y, without (y,z), without (y,z,w) or autonomous, reducing to lower order (item 4 part 22)
//   ./calc "dsolve3var(A,B,C,D,g)" / "dsolve4var(A,B,C,D,E,g)"  general solution order 3/4 linear variable coeff.: Euler, reducible without y, CC, or reduction of order with a simple homogeneous solution (item 4 parts 16/18)
//   ./calc "dsolve3(a,b,c,g)" / "dsolve4(a,b,c,d,g)"  general solution order 3/4 linear CC, numeric coefficients, g elementary, C1..Cn (item 4 part 6)
//   ./calc --help                                 usage (this help), without evaluating anything
//   ./calc --gen [seed] [maxint] [ext]            random expression
//   ./calc --rand [count] [seed] [reps] [maxint] [ext] [check]
//   ./calc --selftest                             symbolic vs numeric
//   ./calc --vmtest                               precision (ulp) and speed of vmath vs libm
//   ./calc --table arquivo.csv                    roadmap: runs each line (Expression,Falls in,Trivial?) and checks
//   ./calc --precise "expr" [x] [N]              precise mode (item 9, part 1): evaluates in long double
//     (~19 decimal digits) with quadrature in long double (tol 1e-17), slower than the default;
//     prints a warning on stderr; no tape (evaluates the tree). E.g.: ./calc --precise "int(x^x,1)" 1
// Environment: CALC_TOL=1e-12 (quadrature)  CALC_VMATH=0 (disables vmath, uses libm)
//           CALC_PRECISE=1 (enables precise mode)
//           CALC_VEXP=1 (vmath also in exp/ln)  CALC_VSCALAR=0 (scalar sin/cos/atan/tan/tanh: libm instead of vmath)
//           CALC_CHEB=0 (no Chebyshev in the inner integrals)  CALC_WARMUP=ms (CPU warmup, default 300)
// Precision (any position on the command line): --digits=N (tol=10^-N) | --tol=X |
//           --prec=max(1e-14) | std(1e-12, default) | fast(1e-9) | turbo(1e-6)
#include <cerrno>
#include <fstream>
#include <numeric>
#include "gen.hpp"
#include "parser.hpp"
#include "tape.hpp"
#include "vmath.hpp"

namespace {

using clk = std::chrono::steady_clock;
long kWarmMs = 300;

// warms up the CPU (on the phone the frequency governor is slow to ramp up)
void warmup() {
    if (kWarmMs <= 0) return;
    const auto t0 = clk::now();
    double s = 0;
    for (long i = 0;; ++i) {
        s += std::sin(static_cast<double>(i) * 1e-3) * std::cos(static_cast<double>(i) * 7e-4);
        if ((i & 0xfff) == 0 && std::chrono::duration<double, std::milli>(clk::now() - t0).count() > static_cast<double>(kWarmMs)) break;
    }
    if (s == 12345.678) std::puts("");
}

// does the expression still have a numeric integral (quadrature)? otherwise evaluating the tree suffices
bool hasInt(const Engine& e, Id root) {
    std::vector<Id> st{root};
    std::vector<char> seen(e.t.size(), 0);
    while (!st.empty()) {
        const Id i = st.back();
        st.pop_back();
        if (seen[i]) continue;
        seen[i] = 1;
        const Node& n = e.t[i];
        switch (n.op) {
            case Op::Const: case Op::Var: case Op::VarY: case Op::VarYp: case Op::VarZ: case Op::VarU: break;
            case Op::Int: return true;
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div: case Op::Pow:
            case Op::Hypot: case Op::Atan2: case Op::Max: case Op::Min:
            case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
            case Op::CGammaInc:
                st.push_back(n.a);
                st.push_back(n.b);
                break;
            case Op::SHyp2F1:
                st.push_back(n.a);
                for (Id q : e.symHypParams[static_cast<std::size_t>(n.n)])
                    st.push_back(q);
                break;
            case Op::SBessel:
                st.push_back(n.a);
                st.push_back(e.symBesselParams[static_cast<std::size_t>(n.n)]);
                break;
            case Op::SHyp1F1:
                st.push_back(n.a);
                for (Id q : e.symHyp1Params[static_cast<std::size_t>(n.n)])
                    st.push_back(q);
                break;
            case Op::SCHyp2F1:
                st.push_back(n.a);
                st.push_back(n.b);
                for (Id q : e.symCHypParams[static_cast<std::size_t>(n.n)])
                    st.push_back(q);
                break;
            default: st.push_back(n.a); break;
        }
    }
    return false;
}

// pint node (multivariable part 3): Op::Int with n < 0 -- the tape
// quadrature varies x only, so these always evaluate on the tree.
bool hasPint(const Engine& e, Id root) {
    std::vector<Id> st{root};
    std::vector<char> seen(e.t.size(), 0);
    while (!st.empty()) {
        const Id i = st.back(); st.pop_back();
        if (seen[i]) continue;
        seen[i] = 1;
        const Node& n = e.t[i];
        if (n.op == Op::Int && n.n < 0) return true;
        if (e.dmap.find(i) != e.dmap.end()) return true;  // registered derivative node: tree eval routes through derivValue (round 1212), the tape would cancel
        if (n.op == Op::Hyp2F1 || n.op == Op::CDilog || n.op == Op::CGammaInc || n.op == Op::AppellF1 || n.op == Op::SHyp2F1 || n.op == Op::SCHyp2F1 || n.op == Op::SBessel || n.op == Op::SHyp1F1) return true;  // no tape form (rounds 486/491/494/499/594)
        if (n.op == Op::Const || n.op == Op::Var || n.op == Op::VarY || n.op == Op::VarYp ||
            n.op == Op::VarZ || n.op == Op::VarU || n.op == Op::Param) continue;
        st.push_back(n.a);
        if (n.op == Op::Add || n.op == Op::Sub || n.op == Op::Mul || n.op == Op::Div ||
            n.op == Op::Pow || n.op == Op::Hypot || n.op == Op::Atan2 || n.op == Op::Max ||
            n.op == Op::Min || n.op == Op::Hyp2F1 || n.op == Op::CDilog || n.op == Op::CGammaInc || n.op == Op::AppellF1 || n.op == Op::SCHyp2F1) st.push_back(n.b);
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
double relDiff(double a, double b) { return std::abs(a - b) / (1.0 + std::abs(b)); }

int runRand(long count, std::uint64_t seed, long reps, int maxInt, int ext, int check) {
    warmup();
    Rng r{seed};
    std::vector<double> ns;
    ns.reserve(static_cast<std::size_t>(count));
    double parseUs = 0, compUs = 0, sink = 0, worst = 0;
    std::vector<double> bns, one, treeNs;
    bns.reserve(static_cast<std::size_t>(count));
    one.reserve(static_cast<std::size_t>(count));
    long noInt = 0;
    std::vector<double> bxs(static_cast<std::size_t>(std::max<long>(reps, 16))), bout(bxs.size());
    long bad = 0, withQuad = 0;
    std::string slowest, worstEx;
    double slowNs = -1;
    for (long i = 0; i < count; ++i) {
        const std::string ex = genExpr(r, 10, maxInt, ext);
        const double x0 = 0.2 + 1.8 * r.unit();
        Engine e;
        auto t0 = clk::now();
        Id root = Parser(e, ex).parse();
        auto t1 = clk::now();
        Tape tape(e, root);
        auto t2 = clk::now();
        parseUs += std::chrono::duration<double, std::micro>(t1 - t0).count();
        compUs += std::chrono::duration<double, std::micro>(t2 - t1).count();
        if (tape.hasQuadrature()) ++withQuad;
        const double v0 = tape.eval1(x0);  // warmup + check
        if (!std::isfinite(v0)) ++bad;
        if (check) {  // reference: tree without symbolic integration
            Engine en;
            en.symbolic = false;
            Id rn = Parser(en, ex).parse();
            en.xv = x0;
            const double saveTol = kTol;
            kTol = 1e-14;  // tight reference: measures the real error, not just agreement
            const double ref = en.eval(rn);
            kTol = saveTol;
            if (std::isfinite(ref) && std::isfinite(v0)) {
                const double d = relDiff(v0, ref);
                if (d > worst) { worst = d; worstEx = ex; }
            }
        }
        auto b0 = clk::now();
        for (long k = 0; k < reps; ++k) sink += tape.eval1(x0 + 1e-9 * static_cast<double>(k));
        auto b1 = clk::now();
        double per = std::chrono::duration<double, std::nano>(b1 - b0).count() / static_cast<double>(reps);
        ns.push_back(per);
        for (std::size_t k = 0; k < bxs.size(); ++k) bxs[k] = x0 + 1e-9 * static_cast<double>(k);
        auto c0 = clk::now();
        tape.evalMany(bxs.data(), bout.data(), bxs.size());
        auto c1 = clk::now();
        bns.push_back(std::chrono::duration<double, std::nano>(c1 - c0).count() / static_cast<double>(bxs.size()));
        sink += bout[3];
        {   // single execution: parse + (direct tree if there is no integral; otherwise compile the tape + evaluate)
            const double parseI = std::chrono::duration<double, std::micro>(t1 - t0).count();
            if (!hasInt(e, root)) {
                ++noInt;
                auto d0 = clk::now();
                for (long k = 0; k < reps; ++k) {
                    e.xv = x0 + 1e-9 * static_cast<double>(k);
                    sink += e.eval(root);
                }
                auto d1 = clk::now();
                const double tns = std::chrono::duration<double, std::nano>(d1 - d0).count() / static_cast<double>(reps);
                treeNs.push_back(tns);
                one.push_back(parseI + tns * 1e-3);
            } else {
                one.push_back(parseI + std::chrono::duration<double, std::micro>(t2 - t1).count() + per * 1e-3);
            }
        }
        if (per > slowNs) { slowNs = per; slowest = ex; }
    }
    std::vector<double> sorted = ns;
    std::sort(sorted.begin(), sorted.end());
    double sum = 0;
    for (double v : ns) sum += v;
    auto pct = [&](double q) { return sorted[static_cast<std::size_t>(q * static_cast<double>(sorted.size() - 1))]; };
    std::printf("expressions: %ld | reps: %ld | maxint: %d | ext: %d | non-finite: %ld\n", count, reps, maxInt, ext, bad);
    std::printf("flags: vmath=%d vexp=%d vscalar=%d | tol=%g\n", kVmath ? 1 : 0, kVexp ? 1 : 0, kVscalar ? 1 : 0, kTol);
    std::printf("mean parse: %.1f us | mean compile: %.1f us | with remaining quadrature: %ld\n",
                parseUs / static_cast<double>(count), compUs / static_cast<double>(count), withQuad);
    std::printf("ns/eval  min %.0f | median %.0f | mean %.0f | p99 %.0f | max %.0f\n",
                sorted.front(), pct(0.5), sum / static_cast<double>(count), pct(0.99), sorted.back());
    {
        std::sort(bns.begin(), bns.end());
        double bsum = 0;
        for (double v : bns) bsum += v;
        std::printf("batch(%d) ns/eval  median %.0f | mean %.0f | p99 %.0f\n", static_cast<int>(LW),
                    bns[bns.size() / 2], bsum / static_cast<double>(count),
                    bns[static_cast<std::size_t>(0.99 * static_cast<double>(bns.size() - 1))]);
    }
    {
        std::sort(one.begin(), one.end());
        std::sort(treeNs.begin(), treeNs.end());
        double osum = 0;
        for (double v : one) osum += v;
        std::printf("single execution (parse + solve, without compiling when there is no integral): mean %.1f us | median %.1f us | p99 %.1f us\n",
                    osum / static_cast<double>(one.size()), one[one.size() / 2],
                    one[static_cast<std::size_t>(0.99 * static_cast<double>(one.size() - 1))]);
        if (!treeNs.empty())
            std::printf("  %ld of %ld without integral | direct tree ns/eval: median %.0f | mean %.0f\n", noInt, count,
                        treeNs[treeNs.size() / 2], std::accumulate(treeNs.begin(), treeNs.end(), 0.0) / static_cast<double>(treeNs.size()));
    }
    if (check) std::printf("largest relative diff. vs numeric reference: %.3g\n", worst);
    if (check && worst > 1e-13) std::printf("  worst case: %s\n", worstEx.c_str());
    std::printf("slowest (%.0f ns): %s\n(checksum %g)\n", slowNs, slowest.c_str(), sink);
    return 0;
}

// precision (ulp) and speed of vmath against libm
int vmtest() {
    warmup();
    struct T { const char* name; void (*v)(double*, const double*, int); double (*f)(double); double lo, hi; bool logu; };
    static double (*const fe)(double) = [](double x) { return std::exp(x); };
    static double (*const fl)(double) = [](double x) { return std::log(x); };
    static double (*const fs)(double) = [](double x) { return std::sin(x); };
    static double (*const fc)(double) = [](double x) { return std::cos(x); };
    static double (*const fa)(double) = [](double x) { return std::atan(x); };
    static double (*const ft)(double) = [](double x) { return std::tan(x); };
    static double (*const fh)(double) = [](double x) { return std::tanh(x); };
    const T ts[] = {
        {"exp  [-700,700]", vexp, fe, -700, 700, false}, {"exp  [-2,2]", vexp, fe, -2, 2, false},
        {"log  1e-300..1e300", vlog, fl, 1e-300, 1e300, true}, {"log  [0.5,2]", vlog, fl, 0.5, 2, false},
        {"sin  [-10,10]", vsin, fs, -10, 10, false}, {"sin  [-1e5,1e5]", vsin, fs, -1e5, 1e5, false},
        {"cos  [-10,10]", vcos, fc, -10, 10, false}, {"cos  [-1e5,1e5]", vcos, fc, -1e5, 1e5, false},
        {"atan [-3,3]", vatan, fa, -3, 3, false}, {"atan 1e-8..1e8", vatan, fa, 1e-8, 1e8, true},
        {"tan  [-20,20] scal", vtan, ft, -20, 20, false}, {"tanh [-30,30] scal", vtanh, fh, -30, 30, false}};
    constexpr int N = 1 << 18;
    std::vector<double> x(N), y(N);
    Rng g{12345};
    std::printf("%-20s %-8s %-8s %-10s %-10s | %-10s %-10s  (ns/value; scal = latency L=1)\n", "function", "ulp(16)",
                "ulp scal", "vmath(16)", "libm", "vmath scal", "libm scal");
    double sink = 0;
    for (const T& t : ts) {
        for (int i = 0; i < N; ++i) {
            const double u = g.unit();
            x[i] = t.logu ? std::exp(std::log(t.lo) + u * (std::log(t.hi) - std::log(t.lo))) : t.lo + u * (t.hi - t.lo);
        }
        for (int i = 0; i < N; i += 16) t.v(&y[i], &x[i], 16);
        double mx = 0;
        for (int i = 0; i < N; ++i) {
            const double r = t.f(x[i]);
            const double ulp = std::nextafter(std::abs(r), INFINITY) - std::abs(r);
            mx = std::max(mx, std::abs(y[i] - r) / ulp);
        }
        double mx1 = 0;  // precision of the scalar path (L=1)
        for (int i = 0; i < N; i += 5) {
            double o;
            t.v(&o, &x[i], 1);
            const double r = t.f(x[i]);
            const double ulp = std::nextafter(std::abs(r), INFINITY) - std::abs(r);
            mx1 = std::max(mx1, std::abs(o - r) / ulp);
        }
        auto t0 = clk::now();
        for (int rep = 0; rep < 10; ++rep)
            for (int i = 0; i < N; i += 16) t.v(&y[i], &x[i], 16);
        auto t1 = clk::now();
        for (int rep = 0; rep < 10; ++rep)
            for (int i = 0; i < N; ++i) y[i] = t.f(x[i]);
        sink += y[5];
        auto t2 = clk::now();
        // scalar latency: dependent chain y = f(x[i] + 0*y), as in a real expression
        double yv = 0.0;
        for (int rep = 0; rep < 4; ++rep)
            for (int i = 0; i < N; ++i) {
                const double in = x[i] + yv * 0.0;
                double out;
                t.v(&out, &in, 1);
                yv = out;
            }
        auto t3 = clk::now();
        double yl = 0.0;
        for (int rep = 0; rep < 4; ++rep)
            for (int i = 0; i < N; ++i) yl = t.f(x[i] + yl * 0.0);
        auto t4 = clk::now();
        sink += yv + yl;
        auto ns = [](auto d, double n) { return std::chrono::duration<double, std::nano>(d).count() / n; };
        std::printf("%-20s %-8.2f %-8.2f %-10.2f %-10.2f | %-10.2f %-10.2f\n", t.name, mx, mx1, ns(t1 - t0, 10.0 * N),
                    ns(t2 - t1, 10.0 * N), ns(t3 - t2, 4.0 * N), ns(t4 - t3, 4.0 * N));
    }
    if (sink == 12345.6) std::puts("");
    return 0;
}


// reads a CSV line (quoted fields may contain commas)
std::vector<std::string> csvSplit(const std::string& line) {
    std::vector<std::string> out;
    std::string cur;
    bool q = false;
    for (std::size_t i = 0; i < line.size(); ++i) {
        const char ch = line[i];
        if (q) {
            if (ch == '"') {
                if (i + 1 < line.size() && line[i + 1] == '"') { cur += '"'; ++i; }
                else q = false;
            } else cur += ch;
        } else if (ch == '"') q = true;
        else if (ch == ',') { out.push_back(cur); cur.clear(); }
        else if (ch != '\r') cur += ch;
    }
    out.push_back(cur);
    return out;
}

// "int(<inner>)" with a single argument? returns <inner> (otherwise empty string)
std::string singleArgInner(const std::string& ex) {
    if (ex.rfind("int(", 0) != 0 || ex.back() != ')') return "";
    const std::string inner = ex.substr(4, ex.size() - 5);
    int depth = 0;
    for (char ch : inner) {
        if (ch == '(') ++depth;
        else if (ch == ')') --depth;
        else if (ch == ',' && depth == 0) return "";
    }
    return inner;
}


// Decidable-subclass d(F)-f simplification (heavy pass item 1a,
// round 451): when d(int(f)) - f is a rational function of x (only
// Const/Var/Neg/Add/Sub/Mul/Div/PowI and integer-constant Pow), it
// can be normalised to a single numerator/denominator polynomial
// pair in long double and checked to be identically zero -- a
// symbolic proof for that subclass, not just numeric sampling.
// `scale` tracks the largest numerator-coefficient magnitude seen
// before cancellation, so the residual is judged relative to the
// terms that cancelled. Anything outside the subclass (trig, exp,
// ln, Floor, Int, parameters, ...) returns false: not decidable
// here, never counted as a failure.
struct RatFn {
    std::vector<long double> n, d;  // numerator / denominator polys
    long double scale = 0;
};
long double polyNorm(const std::vector<long double>& a) {
    long double m = 0;
    for (long double c : a) m = std::max(m, std::fabs(c));
    return m;
}
std::vector<long double> polyMul(const std::vector<long double>& a,
                                 const std::vector<long double>& b) {
    if (a.empty() || b.empty()) return {};
    std::vector<long double> r(a.size() + b.size() - 1, 0.0L);
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < b.size(); ++j) r[i + j] += a[i] * b[j];
    while (!r.empty() && r.back() == 0.0L) r.pop_back();
    return r;
}
std::vector<long double> polyAddSub(const std::vector<long double>& a,
                                    const std::vector<long double>& b, bool sub) {
    std::vector<long double> r(std::max(a.size(), b.size()), 0.0L);
    for (std::size_t i = 0; i < a.size(); ++i) r[i] += a[i];
    for (std::size_t i = 0; i < b.size(); ++i) r[i] += sub ? -b[i] : b[i];
    while (!r.empty() && r.back() == 0.0L) r.pop_back();
    return r;
}
bool ratExtract(const Engine& e, Id i, RatFn& out, int& budget) {
    if (--budget < 0) return false;
    const Node& nd = e.t[i];
    RatFn a, b;
    switch (nd.op) {
        case Op::Const:
            if (!std::isfinite((double)nd.v)) return false;
            out = {{nd.v}, {1.0L}, std::fabs(nd.v)};
            return true;
        case Op::Var:
            out = {{0.0L, 1.0L}, {1.0L}, 1.0L};
            return true;
        case Op::Neg:
            if (!ratExtract(e, nd.a, a, budget)) return false;
            for (long double& c : a.n) c = -c;
            out = a;
            return true;
        case Op::Add: case Op::Sub: {
            if (!ratExtract(e, nd.a, a, budget) || !ratExtract(e, nd.b, b, budget))
                return false;
            const auto t1 = polyMul(a.n, b.d), t2 = polyMul(b.n, a.d);
            out.n = polyAddSub(t1, t2, nd.op == Op::Sub);
            out.d = polyMul(a.d, b.d);
            out.scale = std::max({polyNorm(t1), polyNorm(t2),
                                  a.scale * polyNorm(b.d), b.scale * polyNorm(a.d),
                                  polyNorm(out.n)});
            break;
        }
        case Op::Mul:
            if (!ratExtract(e, nd.a, a, budget) || !ratExtract(e, nd.b, b, budget))
                return false;
            out.n = polyMul(a.n, b.n);
            out.d = polyMul(a.d, b.d);
            out.scale = std::max({a.scale * polyNorm(b.n), b.scale * polyNorm(a.n),
                                  polyNorm(out.n)});
            break;
        case Op::Div:
            if (!ratExtract(e, nd.a, a, budget) || !ratExtract(e, nd.b, b, budget))
                return false;
            if (b.n.empty()) return false;  // division by zero polynomial
            out.n = polyMul(a.n, b.d);
            out.d = polyMul(a.d, b.n);
            out.scale = std::max(a.scale * polyNorm(b.d), polyNorm(out.n));
            break;
        case Op::PowI: case Op::Pow: {
            long k;
            if (nd.op == Op::PowI) k = nd.n;
            else {
                const Node& ex = e.t[nd.b];
                if (ex.op != Op::Const || ex.v != std::floor((double)ex.v)) return false;
                k = (long)ex.v;
            }
            if (k < -32 || k > 32) return false;
            if (!ratExtract(e, nd.a, a, budget)) return false;
            if (k == 0) { out = {{1.0L}, {1.0L}, 1.0L}; return true; }
            const auto& baseN = k > 0 ? a.n : a.d;
            const auto& baseD = k > 0 ? a.d : a.n;
            if (baseD.empty()) return false;
            out.n = {1.0L}; out.d = {1.0L};
            for (long j = 0; j < std::labs(k); ++j) {
                out.n = polyMul(out.n, baseN);
                out.d = polyMul(out.d, baseD);
                if (out.n.size() > 129 || out.d.size() > 129) return false;
            }
            const long double bs = std::max({a.scale, polyNorm(a.n), polyNorm(a.d), 1.0L});
            out.scale = std::min(std::pow(bs, (long double)std::labs(k)), 1e290L);
            break;
        }
        default:
            return false;
    }
    if (out.n.size() > 129 || out.d.size() > 129 || out.d.empty()) return false;
    if (!std::isfinite((double)out.scale)) return false;
    return true;
}

// roadmap: runs each CSV line (Expression,Falls in,Trivial?). Checks (1) against numeric quadrature and
// (2) via the derivative: d(int(f)) must give back f (also holds where quadrature diverges, like 1/x)
int tableTest(const char* path) {
    std::ifstream in(path);
    if (!in) { std::fprintf(stderr, "could not open %s\n", path); return 1; }
    std::string line;
    std::getline(in, line);  // header
    int total = 0, closed = 0, quad = 0, err = 0, mismatch = 0, rawMismatch = 0, dfail = 0, expectedOpen = 0;
    long hardChecks = 0, hardSkipped = 0;
    long ratDecidable = 0, ratProven = 0;
    double ratWorst = 0;
    std::vector<std::string> ratFails;
    std::vector<std::string> hardFails;
    std::vector<std::string> pending, cleared;
    std::printf("%-34s %-12s %-14s %-9s %s\n", "expression", "table", "now", "vs num.", "d/dx");
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        const auto f = csvSplit(line);
        if (f.size() < 3) continue;
        ++total;
        std::string status;
        double worst = -1, dworst = -1, worstDef = -1;
        bool isClosed = false;
        try {
            Engine es;
            const Id rs = Parser(es, f[0]).parse();
            isClosed = !hasInt(es, rs);
            status = isClosed ? "closed form" : "quadrature";
            Engine en;
            en.symbolic = false;
            const Id rn = Parser(en, f[0]).parse();
            try {
                for (double x : {0.1, 0.2, 0.35}) {
                    es.xv = en.xv = x;
                    const double a = es.eval(rs), b = en.eval(rn);
                    if (std::isfinite(a) && std::isfinite(b)) worst = std::max(worst, relDiff(a, b));
                }
            } catch (const std::exception&) {
                // Round 933: numeric quadrature from 0 now refuses a
                // divergent endpoint (int(1/x,0,x)) instead of returning
                // a spurious constant. That is the reference being
                // invalid, not the antiderivative: mark the raw
                // comparison as mismatched (worst = 1, as the old
                // spurious constant scored) and let the d/dx and
                // [0.1,0.2] checks below clear it.
                worst = 1;
            }
            const std::string inner = singleArgInner(f[0]);
            if (isClosed && !inner.empty()) {  // d/dx of the antiderivative == integrand
                Engine ed, ei;
                const Id rd = Parser(ed, "d(" + f[0] + ")").parse();
                const Id ri = Parser(ei, inner).parse();
                for (double x : {0.15, 0.3, 0.45}) {
                    ed.xv = ei.xv = x;
                    const double a = ed.eval(rd), b = ei.eval(ri);
                    if (std::isfinite(a) && std::isfinite(b)) dworst = std::max(dworst, relDiff(a, b));
                }
                // Check up to a constant, on a clean interval [0.1,0.2]:
                // compares F(0.2)-F(0.1) with the numeric definite integral on
                // the same interval. Direct comparison against quadrature
                // from 0 to x is invalid when the integrand diverges at 0
                // (1/x, x^-2, 1/(x(x+1)), (x+1)/x) or has a pole inside
                // [0,x] (tan(2x+1), pole at x≈0.285): in those cases the
                // numeric "reference" is not an antiderivative — it returns
                // a spurious constant (e.g. ~709.71 for int(1/x)) or
                // meaningless values (~1e153 for int(x^-2)). The symbolic
                // antiderivative is right: its derivative matches (dworst ~ 0)
                // and the difference on [0.1,0.2] matches to ~1e-15.
                try {
                    Engine edef;
                    edef.symbolic = false;
                    const Id rdef = Parser(edef, "int(" + inner + ",1,0.1,0.2)").parse();
                    edef.xv = 0;
                    const double numDef = edef.eval(rdef);
                    es.xv = 0.1;
                    const double f01 = es.eval(rs);
                    es.xv = 0.2;
                    const double f02 = es.eval(rs);
                    if (std::isfinite(numDef) && std::isfinite(f01) && std::isfinite(f02))
                        worstDef = relDiff(f02 - f01, numDef);
                } catch (const std::exception&) { worstDef = -1; }
                // Hardened verification (heavy pass item 1a, round 450):
                // seeded pseudo-random points/intervals, including ranges
                // beyond pi/2 and pi, where atan/log branch jumps hide
                // from the fixed small-x checks above. Derivative checks
                // at random points in [-3.7, 6.9]; definite-difference
                // checks F(b)-F(a) vs numeric quadrature on intervals
                // crossing pi/2 / pi (both signs) plus seeded random
                // intervals. A numeric reference is trusted only when
                // the whole-interval quadrature agrees with the sum of
                // its halves and the integrand stays finite and sane at
                // 33 sample points (poles/domain gaps are skipped, not
                // counted as failures).
                {
                    std::uint64_t rng = 0x9E3779B97F4A7C15ull ^ (std::uint64_t)(total * 2654435761u);
                    auto rnd = [&]() { rng = rng * 6364136223846793005ull + 1442695040888963407ull;
                                       return (double)(rng >> 11) * (1.0 / 9007199254740992.0); };
                    for (int i = 0; i < 12; ++i) {
                        const double x = -3.7 + 10.6 * rnd();
                        ed.xv = ei.xv = x;
                        const double a = ed.eval(rd), b = ei.eval(ri);
                        if (!std::isfinite(a) || !std::isfinite(b)) { ++hardSkipped; continue; }
                        ++hardChecks;
                        if (relDiff(a, b) > 1e-9) {
                            char buf[200];
                            std::snprintf(buf, sizeof buf, "%s d/dx at x=%.6g: %.3g", f[0].c_str(), x, relDiff(a, b));
                            hardFails.push_back(buf);
                        }
                    }
                    std::vector<std::pair<double,double>> ivals{{0.7,2.2},{2.2,3.8},{3.8,5.2},{-2.2,-0.7},{-3.8,-2.2}};
                    for (int i = 0; i < 6; ++i) {
                        const double a = -4.0 + 9.5 * rnd();
                        ivals.push_back({a, a + 0.4 + 1.2 * rnd()});
                    }
                    auto numDef = [&](double a, double b, double& out) {
                        char expr[512];
                        std::snprintf(expr, sizeof expr, "int(%s,1,%.17g,%.17g)", inner.c_str(), a, b);
                        Engine e; e.symbolic = false;
                        const Id r = Parser(e, expr).parse();
                        e.xv = 0; out = e.eval(r);
                        return std::isfinite(out);
                    };
                    for (auto [a, b] : ivals) {
                        double whole = 0, h1 = 0, h2 = 0;
                        bool ok = false;
                        try { ok = numDef(a, b, whole) && numDef(a, 0.5*(a+b), h1) && numDef(0.5*(a+b), b, h2); }
                        catch (const std::exception&) { ok = false; }
                        double maxF = 0, trap = 0; bool sane = ok;
                        for (int i = 0; sane && i <= 256; ++i) {
                            ei.xv = a + (b - a) * i / 256.0;
                            const double v = ei.eval(ri);
                            if (!std::isfinite(v)) sane = false;
                            else { maxF = std::max(maxF, std::abs(v));
                                   trap += v * (i == 0 || i == 256 ? 0.5 : 1.0); }
                        }
                        trap *= (b - a) / 256.0;
                        es.xv = a; const double fa = es.eval(rs);
                        es.xv = b; const double fb = es.eval(rs);
                        if (!sane || !std::isfinite(fa) || !std::isfinite(fb) ||
                            std::abs(whole - (h1 + h2)) > 1e-9 * (1.0 + std::abs(whole)) ||
                            maxF * (b - a) > 1e4 * (1.0 + std::abs(whole)) ||
                            // a pole inside can make adaptive quadrature
                            // return consistent finite garbage (whole ==
                            // halves); a coarse trapezoid over 257 samples
                            // disagrees grossly there, so distrust it
                            std::abs(trap - whole) > 0.02 * (1.0 + std::abs(whole)) +
                                                     0.02 * maxF * (b - a) / 32.0) { ++hardSkipped; continue; }
                        ++hardChecks;
                        if (relDiff(fb - fa, whole) > 1e-8) {
                            char buf[220];
                            std::snprintf(buf, sizeof buf, "%s on [%.6g,%.6g]: F diff vs quad %.3g",
                                          f[0].c_str(), a, b, relDiff(fb - fa, whole));
                            hardFails.push_back(buf);
                        }
                    }
                }
                // Rational-subclass d(F)-f == 0 proof (round 451).
                try {
                    Engine er;
                    const Id rr = Parser(er, "d(" + f[0] + ")-(" + inner + ")").parse();
                    RatFn rf;
                    int budget = 10000;
                    if (ratExtract(er, rr, rf, budget)) {
                        ++ratDecidable;
                        const double ratio = (double)(polyNorm(rf.n) /
                            std::max(1.0L, rf.scale));
                        ratWorst = std::max(ratWorst, ratio);
                        if (ratio <= 1e-12) ++ratProven;
                        else {
                            char buf[220];
                            std::snprintf(buf, sizeof buf,
                                          "%s: d(F)-f rational residual %.3g",
                                          f[0].c_str(), ratio);
                            ratFails.push_back(buf);
                        }
                    }
                } catch (const std::exception&) {}
            }
        } catch (const std::exception& ex) {
            status = std::string("ERROR: ") + ex.what();
            ++err;
        }
        if (status.rfind("ERROR", 0) != 0) (isClosed ? closed : quad)++;
        if (worst > 1e-8) {
            ++rawMismatch;
            if (worstDef >= 0 && worstDef <= 1e-8) {
                char buf[160], db[32];
                if (dworst < 0) std::snprintf(db, sizeof db, "-"); else std::snprintf(db, sizeof db, "%.1g", dworst);
                std::snprintf(buf, sizeof buf, "%s (vs num. on [0.1,0.2]: %.1g, d/dx: %s)", f[0].c_str(), worstDef, db);
                cleared.push_back(buf);
            } else ++mismatch;
        }
        if (dworst > 1e-9) ++dfail;
        const bool nonElem = f[2].rfind("imposs", 0) == 0 || f[0] == "int(x*tan(x))" || f[0] == "int(x*tanh(x))";
        if (!isClosed) {
            if (nonElem) ++expectedOpen;
            else pending.push_back(f[0]);
        }
        char wb[32], db[32];
        if (worst < 0) std::snprintf(wb, sizeof wb, "-"); else std::snprintf(wb, sizeof wb, "%.1g", worst);
        if (dworst < 0) std::snprintf(db, sizeof db, "-"); else std::snprintf(db, sizeof db, "%.1g", dworst);
        std::printf("%-34s %-12.12s %-14.14s %-9s %s\n", f[0].c_str(), f[2].c_str(), status.c_str(), wb, db);
    }
    std::printf("\ntotal %d | closed form %d | quadrature %d | parser error %d\n", total, closed, quad, err);
    std::printf("diverge from quadrature (>1e-8): %d (raw, against integral from 0: %d) | d/dx does not match (>1e-9): %d\n", mismatch, rawMismatch, dfail);
    if (!cleared.empty()) {
        std::printf("no real divergence (%zu): the antiderivative checks out up to a constant on [0.1,0.2];\n", cleared.size());
        std::printf("  the reference quadrature starts at 0, where the integrand diverges (or has a pole in the interval):\n");
        for (const std::string& c : cleared) std::printf("    - %s\n", c.c_str());
    }
    std::printf("hardened verification (seeded points/intervals, beyond pi/2 and pi): %ld checks, %ld skipped (pole/domain), failures: %zu\n", hardChecks, hardSkipped, hardFails.size());
    for (const std::string& h : hardFails) std::printf("  hardened FAILURE: %s\n", h.c_str());
    std::printf("d(F)-f rational decidable: %ld cases, %ld proven zero (residual <= 1e-12 of the cancellation), worst residual %.3g, failures: %zu\n",
                ratDecidable, ratProven, ratWorst, ratFails.size());
    for (const std::string& h : ratFails) std::printf("  FAILURE d(F)-f: %s\n", h.c_str());
    std::printf("expected quadrature (no elementary form / special functions): %d | pending: %zu\n", expectedOpen, pending.size());
    for (const std::string& p : pending) std::printf("  pending: %s\n", p.c_str());
    return 0;
}

int selftest() {
    warmup();
    static const char* cases[] = {
        "int(x+3,5)/2", "int(x*exp(x),3)", "int(x^2*sin(2*x+1),2)", "int(cos(3*x),4,1,x)",
        "int(atan(x),2)", "int(exp(-x^2),1)", "int(1/(1+x^2),1)", "int(sqrt(2*x+1),2)",
        "int(ln(x+1),3)", "int((x+1)*(x+2)*exp(x),2)", "int(d(sin(x^2),3),3)", "int(tanh(x),2)",
        "int(erf(x),1)", "int(x*cosh(2*x),2)", "int(int(sin(x),2),3)", "int(exp(x),5)",
        "int(cbrt(x+1),2)", "int(sin(x)^2,2)", "d(x^3*sin(x),2)+int(cos(x),1,0,pi)",
        "asin(x/3)+acos(x/3)+log10(x+9)", "int(x*ln(x+1),1)",
        // branch cases (heavy pass item 1, round 430): antiderivatives
        // whose atan(tan(.)) form used to jump at pi/2 / pi; checked
        // below at points beyond both, against quadrature from 0.
        "int(sin(x)^2*cos(x)^2,1)", "int(1/(4-cos(x)^2),1)",
        "int(1/(2+sin(x)),1)", "int(1/(2+cos(x)),1)"};
    std::printf("%-40s %-9s %-11s %-11s %-11s %s\n", "expression", "path", "ns symb.", "ns num.", "rel. diff", "seed diff");
    const std::size_t ncases = sizeof(cases) / sizeof(cases[0]);
    long seedChecks = 0, seedSkipped = 0, seedFails = 0;
    double seedWorstAll = 0;
    for (std::size_t ci = 0; ci < ncases; ++ci) {
        const char* ex = cases[ci];
        Engine es, en;
        en.symbolic = false;
        Id rs = Parser(es, ex).parse(), rn = Parser(en, ex).parse();
        Tape ts(es, rs), tn(en, rn);
        double worst = 0;
        // Original cases keep the original points (gate comparability);
        // the branch cases (last 4) also check beyond pi/2 and pi.
        const bool branch = ci + 4 >= ncases;
        for (double x : {0.3, 1.1, 1.9}) worst = std::max(worst, relDiff(ts.eval1(x), tn.eval1(x)));
        if (branch)
            for (double x : {3.3, 4.2, 6.5}) worst = std::max(worst, relDiff(ts.eval1(x), tn.eval1(x)));
        // Seeded hardened points (heavy pass item 1a, round 451):
        // 16 pseudo-random x in [0.05, 2.9] for every case (inside
        // every case's domain), plus 16 more in [2.9, 7.0] for the
        // branch cases, beyond pi/2 and pi where atan/log jumps
        // hide. Kept in a separate column so the original diff
        // column stays comparable as a gate. Non-finite values on
        // either side are skipped, never counted as failures.
        double seedWorst = 0;
        {
            std::uint64_t rng = 0x9E3779B97F4A7C15ull ^ (std::uint64_t)((ci + 1) * 2654435761u);
            auto rnd = [&]() { rng = rng * 6364136223846793005ull + 1442695040888963407ull;
                               return (double)(rng >> 11) * (1.0 / 9007199254740992.0); };
            const int npts = branch ? 32 : 16;
            for (int i = 0; i < npts; ++i) {
                const double x = i < 16 ? 0.05 + 2.85 * rnd() : 2.9 + 4.1 * rnd();
                const double a = ts.eval1(x), b = tn.eval1(x);
                if (!std::isfinite(a) || !std::isfinite(b)) { ++seedSkipped; continue; }
                ++seedChecks;
                const double rd = relDiff(a, b);
                seedWorst = std::max(seedWorst, rd);
                if (rd > 1e-9) ++seedFails;
            }
            seedWorstAll = std::max(seedWorstAll, seedWorst);
        }
        auto bench = [&](Tape& tp, long n) {
            double acc = 0;
            auto b0 = clk::now();
            for (long k = 0; k < n; ++k) acc += tp.eval1(1.1 + 1e-9 * static_cast<double>(k));
            auto b1 = clk::now();
            if (acc == 12345.678) std::puts("");
            return std::chrono::duration<double, std::nano>(b1 - b0).count() / static_cast<double>(n);
        };
        std::printf("%-40s %-9s %-11.0f %-11.0f %-11.2g %.2g\n", ex, ts.hasQuadrature() ? "quad." : "symb.",
                    bench(ts, 20000), bench(tn, 2000), worst, seedWorst);
    }
    std::printf("seeded verification: %ld checks, %ld skipped (domain), failures (>1e-9): %ld, worst diff. %.3g\n",
                seedChecks, seedSkipped, seedFails, seedWorstAll);
    return 0;
}

}  // namespace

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

// Round 994: the remaining numeric CLI inputs (--tol/--digits/
// --prec, the CALC_TOL/CALC_DIGITS/CALC_WARMUP/flag environment,
// positional x and bench N, --gen/--rand arguments) were parsed
// with strtod/strtol and no end-pointer or range check, so junk
// silently read as 0 or the default ("--tol=abc", "sin(x) abc",
// "--prec=junk"), a non-positive tolerance was accepted, and
// "--rand 0"/"--rand abc" segfaulted on the empty statistics.
// Same contract as round 993: the literal is consumed in full, a
// finite literal overflowing the type or underflowing to 0 is a
// clean error, explicit inf/nan stay allowed where they are a
// meaningful value (x), and counts must be in range.
static bool parseCliDouble(const std::string& s, double& value) {
    if (s.empty()) return false;
    errno = 0;
    char* end = nullptr;
    value = std::strtod(s.c_str(), &end);
    if (end == s.c_str() || *end != '\0') return false;
    if (errno == ERANGE && (std::isinf(value) || value == 0.0))
        return false;
    return true;
}
static bool parseCliLongDouble(const std::string& s, long double& value) {
    if (s.empty()) return false;
    errno = 0;
    char* end = nullptr;
    value = std::strtold(s.c_str(), &end);
    if (end == s.c_str() || *end != '\0') return false;
    if (errno == ERANGE && (std::isinf(value) || value == 0.0L))
        return false;
    return true;
}
static bool parseCliLong(const std::string& s, long& value,
                         long lo, long hi) {
    if (s.empty()) return false;
    errno = 0;
    char* end = nullptr;
    value = std::strtol(s.c_str(), &end, 10);
    if (end == s.c_str() || *end != '\0' || errno == ERANGE)
        return false;
    return value >= lo && value <= hi;
}
static bool parseCliSeed(const std::string& s, std::uint64_t& value) {
    if (s.empty() || s[0] == '-') return false;
    errno = 0;
    char* end = nullptr;
    const unsigned long long v = std::strtoull(s.c_str(), &end, 10);
    if (end == s.c_str() || *end != '\0' || errno == ERANGE)
        return false;
    value = static_cast<std::uint64_t>(v);
    return true;
}
// A quadrature tolerance must be positive and finite; --digits=N
// means tol = 10^-N, so N >= 0 and the result must not underflow.
static bool tolFromDigits(double digits, double& tol) {
    if (!std::isfinite(digits) || digits < 0.0) return false;
    tol = std::pow(10.0, -digits);
    return tol > 0.0 && std::isfinite(tol);
}

int main(int argc, char** argv) {
    // --help (Cat's request, 09/12/2026): prints the usage and exits with code 0,
    // without evaluating anything. Accepted in any position on the command line.
    auto printHelp = [&](const char* prog) {
        std::printf("usage: %s \"expr\" [x] [N]\n", prog);
        std::printf("  evaluates the expression at x (default 0); with N, measures ns/eval (scalar and batch)\n");
        std::printf("  e.g.: %s \"int(x^2*sin(x),1)\" 1 200000\n", prog);
        std::printf("options (any position):\n");
        std::printf("  --time            shows the parse+compile time\n");
        std::printf("  --precise         precise mode: long double (~19 digits), slower, with a warning\n");
        std::printf("  --digits=N        quadrature tolerance = 10^-N\n");
        std::printf("  --tol=X           quadrature tolerance = X\n");
        std::printf("  --prec=max|std|fast|turbo   tolerance 1e-14 | 1e-12 | 1e-9 | 1e-6\n");
        std::printf("  --selftest        symbolic vs numeric (25 cases, incl. branch beyond pi)\n");
        std::printf("  --vmtest          precision (ulp) and speed of vmath vs libm\n");
        std::printf("  --table file.csv      runs the roadmap and checks each line\n");
        std::printf("  --gen [seed] [maxint] [ext]   random expression\n");
        std::printf("  --rand [count] [seed] [reps] [maxint] [ext] [check]   random battery\n");
        std::printf("  --help, -h        this help\n");
        std::printf("  --set a=2         binds the symbolic parameter a to the value 2 (also: a=2 after the expression);\n");
        std::printf("                    an unknown identifier becomes a symbolic parameter and, without a binding,\n");
        std::printf("                    the result is printed in symbolic form (e.g.: \"a*x+b\"),\n");
        std::printf("                    followed by \"conditions: ...\" when the form only holds under conditions\n");
        std::printf("                    (e.g.: solve(a*x+b,-inf,inf) -> -(b/a), conditions: a != 0);\n");
        std::printf("                    a condition violated by a bound value is a clear error, not inf/nan\n");
        std::printf("  --assume a>0      declares the sign of the parameter (a>0, a>=0, a<0, a<=0, a!=0;\n");
        std::printf("                    repeatable, intersection) or a relation (a>b, a>=b, a!=b,\n");
        std::printf("                    a>1, a<=-2.5; transitive) or the sign of a compound\n");
        std::printf("                    parameter expression (a+b>0, a*b!=0, sin(a)>0,\n");
        std::printf("                    a+b>c; without x): branch rules, conditions and simplify\n");
        std::printf("                    use what was declared (e.g.: --assume a>b\n");
        std::printf("                    simplify(abs(a-b)) -> a-b); a contradiction with another\n");
        std::printf("                    --assume or with --set is a clear error\n");
        std::printf("functions: int(f,k[,a,b]) d(f,k) pd(f,v[,v...]) grad(f,k) dirderiv(f,ux,uy[,uz]) dirderiv2(f,ux,uy[,uz]) implicit(F[,n]) hess(f,i,j) hessdet(f) hesseig(f,k) gausscurv(f) meancurv(f) princurv(f,k) surfnorm(f,k) fund1(f,k) fund2(f,k) shapeop(f,i,j) christoffel(f,k,i,j) prindir(f,k,j) normalcurv(f,u,v) geodtors(f,u,v) asympdir(f,k,j) dupin(f,theta,j) curvcenter(f,k,j) shapeindex(f) curvedness(f) surfangle(f,g) intersectdir(f,g,j) levelcurv(f) leveldir(f,j) gradnorm(f) gradangle(f) graddir(f,j) hessnorm(f) lap(f) biharmonic(f) triharmonic(f) polyharmonic(f,k) infinitylap(f) plaplacian(f,p) lapbeltrami(u,f) jacobi(u,f) mongeampere(u,f) willmore(f) casorati(f) totalcurv(f) dirichletenergy(u,f) gradbeltrami(u,f,k) divbeltrami(a,b,f) curlbeltrami(a,b,f) hessbeltrami(u,f,i,j) covderiv(a,b,f,i,j) ricci(f,i,j) scalarcurv(f) riemann(f,i,j,k,l) jac(f1..fm,i,j) jacdet(f1,f2[,f3]) jacnorm(f1,f2[,f3]) strainnorm(f1,f2[,f3]) spinnorm(f1,f2[,f3]) qcrit(f1,f2[,f3]) helicity(f1,f2,f3) enstrophy(f1,f2[,f3]) strain(f1,f2[,f3],i,j) spin(f1,f2[,f3],i,j) lapvec(f1,f2[,f3],k) advect(f1,f2[,f3],k) vortstretch(f1,f2,f3,k) lambvec(f1,f2,f3,k) curlcurl(f1,f2,f3,k) graddiv(f1,f2[,f3],k) divstrain(f1,f2[,f3],k) divspin(f1,f2[,f3],k) gradlap(f,k) biharmvec(f1,f2[,f3],k) divlap(f1,f2[,f3]) lapcurl(f1,f2,f3,k) divbiharm(f1,f2[,f3]) biharmcurl(f1,f2,f3,k) gradbiharm(f,k) divtriharm(f1,f2[,f3]) triharmvec(f1,f2[,f3],k) gradtriharm(f,k) triharmcurl(f1,f2,f3,k) lapstrain(f1,f2[,f3],i,j) lapspin(f1,f2[,f3],i,j) biharmstrain(f1,f2[,f3],i,j) biharmspin(f1,f2[,f3],i,j) triharmstrain(f1,f2[,f3],i,j) triharmspin(f1,f2[,f3],i,j) div(f1,f2[,f3]) curl(f1,f2) curl(f1,f2,f3,k) potential(F1,F2[,F3]) pint(f,v,lo,hi) int2(f,v1,lo1,hi1,v2,lo2,hi2) int3(f,v1,lo1,hi1,v2,lo2,hi2,v3,lo3,hi3) cov2(f,g1,g2,lo1,hi1,lo2,hi2) cov3(f,g1,g2,g3,lo1,hi1,lo2,hi2,lo3,hi3) polar(f,rlo,rhi,tlo,thi) cyl(f,rlo,rhi,tlo,thi,zlo,zhi) sph(f,rlo,rhi,tlo,thi,plo,phi) lint(F1,F2,px,py,lo,hi) lint(F1,F2,F3,px,py,pz,lo,hi) surf(f,px,py,pz,lo1,hi1,lo2,hi2) surf(F1,F2,F3,px,py,pz,lo1,hi1,lo2,hi2) surfarea(f,xlo,xhi,ylo,yhi) crit(f[,s[,c]]) critval(f,s) critclass(f,s) boxmin/boxmax(f,xlo,xhi,ylo,yhi[,zlo,zhi]) boxargmin/boxargmax(f,c,box...) globmin/globmax(f) globargmin/globargmax(f,c) (polynomial f with an attainment proof) lagr(f,g[,s[,c]]) lagrval(f,g,s) lagrmin/lagrmax(f,g[,box...]) lagrargmin/lagrargmax(f,g,c[,box...]) (no box: polynomial f,g with an attainment proof) (non-polynomial: add a box, crit(f,s,c,xlo,xhi,ylo,yhi[,zlo,zhi]) / lagr(f,g,s,c,xlo,xhi,ylo,yhi[,zlo,zhi]), numeric scan) mtaylor(f,ax,ay,n) mtaylor3(f,ax,ay,az,n) tangentplane(f,ax,ay[,az]) mlimit(f,ax,ay) mlimit3(f,ax,ay,az) solve(f,a,b[,k]) lsolve2/3/4 lsolve solve2 simplify(f) expand(f) factor(f[,k]) groebner(f1,f2,...[,k]) gsolve(f1,f2,...[,s[,c]]) gcsolve(f1,f2,...[,s[,k]])\n");
        std::printf("  det logabsdet signdet inv trace matsum matprod transpose mmul kron dot cross vecnorm diag eye ones zeros tril triu hadamard balance balancescale charpoly eig eigvec geig geigvec lyap dlyap sylvester svd svdu svdv cond rank pinv nullspace nullity orth rref qrq qrr chol ldltl ldltd ldltp matnorm lul luu lup linsolve lstsq lstsqres hessen hessenq schur schurz expm sqrtm logm powm sinm cosm sinhm coshm tanm tanhm asinm acosm atanm asinhm acoshm atanhm secm cscm cotm sechm cschm cothm (matrices) cabs carg cadd/csub/cmul/cdiv\n");
        std::printf("  cinv cconj cexp clog csqrt csin ccos ctan csinh ccosh ctanh cpow csolve\n");
        std::printf("  limit taylor erfi ei li si ci dilog clausen fresnelc fresnels\n");
        std::printf("  ode ode2 odesys odesysn odelin odesyslin odesyslinf dsolve dsolveimp dsolve2 dsolve2euler dsolve2var dsolve2nl dsolve3nl dsolve4nl dsolve3 dsolve4 dsolve3var dsolve4var dsolvesys2/3/4\n");
        std::printf("  normpdf/normcdf(x[,mu,sigma]) norminv(p[,mu,sigma]) binompmf/binomcdf(k,n,p) binominv(p,n,prob) poispmf/poiscdf(k,lambda) poisinv(p,lambda) exppdf/expcdf(x,lambda) expinv(p,lambda) tpdf/tcdf(x,nu) tinv(p,nu) chi2pdf/chi2cdf(x,k) chi2inv(p,k) mean/var/varp/sd/sdp/median(x1,...) corr/regresslope/regressintercept(x1,y1,...)\n");
        std::printf("  laplace(f) ilaplace(F) fourier(f[,p]) ifourier(F[,p]) ztrans(f) iztrans(F): lean transforms, x plays every role (t/s, t/w, n/z); fourier p=1 real, p=2 imag\n");
        std::printf("  heat(f,L,alpha[,N|x0,t0]) heatn(f,L,alpha[,N|x0,t0]) heatb(f,L,alpha,u0,u1[,N|x0,t0]) wave(f,g,L,c[,N|x0,t0]) laprect(f,L,H[,N|x0,y0]): lean PDE by separation of variables (series in x,y with N terms, default 50; or numeric value at the point)\n");
        std::printf("  findroot(f,x0) nsolve2(f,g,x0,y0[,k]) nsolve3(f,g,h,x0,y0,z0[,k]): general equations (damped Newton / LM from the guess, k=component); solve isolates with a 65536-point scan, rejects poles and finds even-multiplicity roots\n");
        std::printf("  seriesum(f,a[,b]) seriesconv(f,a): series (x=index; b omitted/inf=infinite: classic closed forms, alternating Euler, Euler-Maclaurin; conv 1/0, inconclusive=error)\n");
        std::printf("  gamma/lgamma/digamma/trigamma/erfc/zeta(x) beta(a,b) gammainc/gammaincu/gammap/gammaq(a,x) betainc(a,b,x) besselj/bessely/besseli/besselk(nu,x) polylog(s,z) hyp2f1(a,b,c,z) chyp2f1(ar,ai,br,bi,cr,ci,zr,zi[,k]) schyp2f1(ar,ai,br,bi,cr,ci,zr,zi[,k]) appellf1(a,b1,b2,a+1,u,v) cgammainc(a,z[,k]): numeric special functions (arguments free of x; gammainc=lower incomplete, gammap/gammaq=regularized P/Q, betainc=regularized I_x, polylog z in [-1,1])\n");
        std::printf("environment: CALC_TOL=1e-12 (quadrature) CALC_VMATH=0 (disables vmath, uses libm)\n");
        std::printf("  CALC_PRECISE=1 (enables precise mode) CALC_VEXP=1 (vmath also in exp/ln)\n");
        std::printf("  CALC_VSCALAR=0 (scalar sin/cos/atan/tan/tanh: libm instead of vmath)\n");
        std::printf("  CALC_CHEB=0 (no Chebyshev in the inner integrals) CALC_WARMUP=ms (default 300)\n");
        std::printf("  CALC_DIGITS=N (tol=10^-N) CALC_SYMBOLIC=0 (disables symbolic)\n");
        return 0;
    };
    if (argc < 2) {
        std::fprintf(stderr, "usage: %s \"expr\" [x] [N] | --gen | --rand | --selftest | --help\n", argv[0]);
        return 1;
    }
    kVscalar = true;  // straight-line scalar sin/cos/atan/tan/tanh enabled by default (CALC_VSCALAR=0 disables)
    {   // environment numbers, strict (round 994): junk is an error
        // naming the variable, not a silent 0/default.
        auto envTol = [&](const char* name, bool digits) {
            const char* s = std::getenv(name);
            if (!s) return true;
            double v = 0.0;
            if (!parseCliDouble(s, v) ||
                (digits ? !tolFromDigits(v, kTol)
                        : !(std::isfinite(v) && v > 0.0 && (kTol = v, true)))) {
                std::fprintf(stderr, "error: %s expects %s\n", name,
                             digits ? "a digit count N >= 0 (tol = 10^-N)"
                                    : "a positive finite tolerance");
                return false;
            }
            return true;
        };
        auto envFlag = [&](const char* name, bool& dst) {
            const char* s = std::getenv(name);
            if (!s) return true;
            long v = 0;
            if (!parseCliLong(s, v, -1000000L, 1000000L)) {
                std::fprintf(stderr, "error: %s expects an integer (0 or 1)\n", name);
                return false;
            }
            dst = v != 0;
            return true;
        };
        if (!envTol("CALC_TOL", false)) return 1;
        if (!envFlag("CALC_VEXP", kVexp)) return 1;
        if (!envFlag("CALC_VSCALAR", kVscalar)) return 1;
        if (!envFlag("CALC_VMATH", kVmath)) return 1;
        if (!envFlag("CALC_SYMBOLIC", kSymbolicDefault)) return 1;
        if (!envFlag("CALC_CHEB", kCheb)) return 1;
        if (const char* s = std::getenv("CALC_WARMUP")) {
            long v = 0;
            if (!parseCliLong(s, v, 0L, 3600000L)) {
                std::fprintf(stderr, "error: CALC_WARMUP expects milliseconds >= 0\n");
                return 1;
            }
            kWarmMs = v;
        }
        if (!envTol("CALC_DIGITS", true)) return 1;
        if (!envFlag("CALC_PRECISE", kPrecise)) return 1;
        if (const std::string bad = validateInternalEnv(); !bad.empty()) {
            std::fprintf(stderr, "error: %s\n", bad.c_str());
            return 1;
        }
    }
    bool showTime = false;
    std::vector<std::pair<std::string, long double>> bindings;  // --set a=2 / a=2 (symbolic parameters, part 1)
    std::vector<std::pair<std::string, int>> assumptions;  // --assume a>0 (part 24): name -> sign mask
    // --assume a>b / a>1 (part 26): lhs, kind (2 >, 1 >=, -1 <=, -2 <, 0 !=),
    // rhs name ("" = numeric constant in the last field)
    std::vector<std::tuple<std::string, int, std::string, long double>> relAssumptions;
    // --assume a+b>0 / sin(a)>0 / a+b>c (part 27): lhs text, kind, rhs text,
    // parsed with the main Parser once the Engine exists.
    std::vector<std::tuple<std::string, int, std::string>> exprAssumptions;
    {   // precision options on the command line
        int w = 1;
        for (int i = 1; i < argc; ++i) {
            const std::string a = argv[i];
            if (a == "--time") showTime = true;
            else if (a == "--help" || a == "-h") return printHelp(argv[0]);
            else if (a == "--precise") kPrecise = true;
            else if (a.rfind("--digits=", 0) == 0) {
                double v = 0.0;
                if (!parseCliDouble(a.substr(9), v) || !tolFromDigits(v, kTol)) { std::fprintf(stderr, "error: --digits expects a digit count N >= 0 (tol = 10^-N)\n"); return 1; }
            } else if (a.rfind("--tol=", 0) == 0) {
                double v = 0.0;
                if (!parseCliDouble(a.substr(6), v) || !std::isfinite(v) || v <= 0.0) { std::fprintf(stderr, "error: --tol expects a positive finite tolerance\n"); return 1; }
                kTol = v;
            }
            else if (a.rfind("--set=", 0) == 0 || a == "--set") {
                const std::string kv = a == "--set" ? (i + 1 < argc ? argv[++i] : "") : a.substr(6);
                std::string nm; long double val = 0.0L;
                if (!parseSetBinding(kv, nm, val)) { std::fprintf(stderr, "error: --set expects name=value with a numeric value (finite literal in long-double range, or explicit inf; nan cannot be bound; name not reserved)\n"); return 1; }
                bindings.emplace_back(nm, val);
            } else if (a.rfind("--assume=", 0) == 0 || a == "--assume") {
                const std::string kv = a == "--assume" ? (i + 1 < argc ? argv[++i] : "") : a.substr(9);
                // name (> | >= | < | <= | !=) (0 | name | number)
                // rhs 0: sign masks >0:1 >=0:3 <0:4 <=0:6 !=0:5 (part 24);
                // rhs name/number: relational assumption (part 26).
                std::size_t pos = std::string::npos;
                int mask = 0, kind = 0; std::size_t oplen = 0;
                // The comparison operator must sit at parenthesis
                // depth 0 (part 27: max(a,b)>0); the first <, > or !
                // inside parentheses is not it.
                pos = std::string::npos; mask = 0; kind = 0; oplen = 0;
                {
                    int depth = 0;
                    for (std::size_t j = 0; j < kv.size(); ++j) {
                        if (kv[j] == '(') ++depth;
                        else if (kv[j] == ')') --depth;
                        else if (depth == 0 &&
                                 (kv[j] == '<' || kv[j] == '>' || kv[j] == '!')) {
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
                const long double rhsNum = rhs.empty() ? 0.0L
                    : std::strtold(rhs.c_str(), &endp);
                const int rhsErrno = errno;
                const bool numFull = endp && *endp == '\0' && endp != rhs.c_str();
                const bool numOk = numFull &&
                                   std::isfinite(static_cast<double>(rhsNum));
                if (!mask || nm.empty() || rhs.empty()) {
                    std::fprintf(stderr, "error: --assume expects name>0, name>=0, name<0, name<=0, name!=0, name>name, name>number or expression>expression without x (same for >=, <, <=, !=)\n");
                    return 1;
                }
                // Round 1001: dead/non-finite assumptions were
                // silently accepted ("a>nan", "a>1e9999" becoming
                // a>inf, "a>1e-9999" becoming a>0, "x>0"/"a>pi"
                // about a dead parameter).  Reject them cleanly;
                // compound forms are checked after parsing below.
                if (nameOk(nm) && (rhs == "0" || nameOk(rhs) || numOk) &&
                    (assumeNameReserved(nm) ||
                     (nameOk(rhs) && assumeNameReserved(rhs)))) {
                    std::fprintf(stderr, "error: --assume name '%s' is reserved and cannot be assumed as a parameter (write it as an expression, e.g. 'a > pi', if the constant is meant; nan/inf cannot be assumed against)\n",
                                 assumeNameReserved(nm) ? nm.c_str() : rhs.c_str());
                    return 1;
                }
                if (nameOk(nm) && numFull && !nameOk(rhs) &&
                    (!std::isfinite(static_cast<double>(rhsNum)) ||
                     (rhsErrno == ERANGE && rhsNum == 0.0L))) {
                    std::fprintf(stderr, "error: --assume numeric bound '%s' is not a finite number in double range (nan/inf and literals overflowing or underflowing to 0 cannot be assumed against)\n", rhs.c_str());
                    return 1;
                }
                if (nameOk(nm) && rhs == "0") assumptions.emplace_back(nm, mask);
                else if (nameOk(nm) && nameOk(rhs)) relAssumptions.emplace_back(nm, kind, rhs, 0.0L);
                else if (nameOk(nm) && numOk) relAssumptions.emplace_back(nm, kind, "", rhsNum);
                else exprAssumptions.emplace_back(nm, kind, rhs);
            } else if (i > 1 && a.find('=') != std::string::npos &&
                       ((a[0] >= 'a' && a[0] <= 'z') || (a[0] >= 'A' && a[0] <= 'Z') || a[0] == '_') &&
                       a.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_", 0) == a.find('=')) {
                std::string nm; long double val = 0.0L;
                if (!parseSetBinding(a, nm, val)) { std::fprintf(stderr, "error: --set expects name=value with a numeric value (finite literal in long-double range, or explicit inf; nan cannot be bound; name not reserved)\n"); return 1; }
                bindings.emplace_back(nm, val);
            } else if (a.rfind("--prec=", 0) == 0) {
                const std::string p = a.substr(7);
                if (p == "max") kTol = 1e-14;
                else if (p == "std") kTol = 1e-12;
                else if (p == "fast") kTol = 1e-9;
                else if (p == "turbo") kTol = 1e-6;
                else { std::fprintf(stderr, "error: --prec expects max|std|fast|turbo\n"); return 1; }
            } else {
                // Round 998: an option-shaped token no branch above
                // claimed ("--precisee", bare "--tol" missing its
                // "=value", "--unknown=3") used to fall through to
                // the expression parser and print as a symbolic
                // double negation with rc 0 -- a typo silently
                // succeeding. Reject "--" + letter +
                // [A-Za-z0-9_-]* + optional "=...", except the
                // command modes handled after this scan. A real
                // double-negation expression keeps working with
                // parentheses or a non-identifier ("--(x+1)",
                // "--sin(x)", "--1", "---x"), as do single-dash
                // expressions ("-x", "-foo") and "--a+b".
                bool optShape = a.size() > 2 && a[0] == '-' && a[1] == '-' &&
                    ((a[2] >= 'a' && a[2] <= 'z') ||
                     (a[2] >= 'A' && a[2] <= 'Z'));
                if (optShape) {
                    std::size_t j = 3;
                    while (j < a.size() &&
                           ((a[j] >= 'a' && a[j] <= 'z') ||
                            (a[j] >= 'A' && a[j] <= 'Z') ||
                            (a[j] >= '0' && a[j] <= '9') ||
                            a[j] == '-' || a[j] == '_'))
                        ++j;
                    optShape = j == a.size() || a[j] == '=';
                }
                if (optShape && a != "--selftest" && a != "--vmtest" &&
                    a != "--table" && a != "--gen" && a != "--rand") {
                    std::fprintf(stderr,
                        "error: unknown option '%s' (see --help; a "
                        "double-negation expression needs parentheses, "
                        "e.g. --(x) or --sin(x))\n", a.c_str());
                    return 1;
                }
                argv[w++] = argv[i];
            }
        }
        argc = w;
        if (argc < 2) { std::fprintf(stderr, "usage: %s \"expr\" [x] [N] | --gen | --rand | --selftest | --vmtest\n", argv[0]); return 1; }
    }
    // Positional numbers, strict (round 994): junk throws naming
    // the argument instead of silently reading as 0.
    auto intArg = [&](int i, long def, long lo, long hi, const char* what) {
        if (argc <= i) return def;
        long v = 0;
        if (!parseCliLong(argv[i], v, lo, hi))
            throw std::runtime_error(std::string(what) +
                                     " expects an integer in range, got '" +
                                     argv[i] + "'");
        return v;
    };
    auto seedArg = [&](int i, std::uint64_t def) {
        if (argc <= i) return def;
        std::uint64_t v = 0;
        if (!parseCliSeed(argv[i], v))
            throw std::runtime_error(std::string("seed expects a non-negative integer, got '") +
                                     argv[i] + "'");
        return v;
    };
    try {
        // Round 998: extra arguments to the command modes were
        // silently ignored ("--selftest extra" ran the selftest,
        // "--table" alone exited 1 with no message).
        if (std::strcmp(argv[1], "--selftest") == 0) {
            if (argc != 2)
                throw std::runtime_error("--selftest takes no arguments");
            return selftest();
        }
        if (std::strcmp(argv[1], "--vmtest") == 0) {
            if (argc != 2)
                throw std::runtime_error("--vmtest takes no arguments");
            return vmtest();
        }
        if (std::strcmp(argv[1], "--table") == 0) {
            if (argc < 3)
                throw std::runtime_error("--table expects a file.csv argument");
            if (argc > 3)
                throw std::runtime_error("--table takes exactly one file.csv argument");
            return tableTest(argv[2]);
        }
        if (std::strcmp(argv[1], "--gen") == 0) {
            if (argc > 5) throw std::runtime_error("--gen takes at most [seed] [maxint] [ext]");
            Rng r{seedArg(2, 1)};
            std::puts(genExpr(r, 10, static_cast<int>(intArg(3, 2, -1000000L, 1000000L, "maxint")),
                              static_cast<int>(intArg(4, 1, -1000000L, 1000000L, "ext"))).c_str());
            return 0;
        }
        if (std::strcmp(argv[1], "--rand") == 0) {
            if (argc > 8) throw std::runtime_error("--rand takes at most [count] [seed] [reps] [maxint] [ext] [check]");
            return runRand(intArg(2, 1000, 1L, 100000000L, "count"), seedArg(3, 1),
                           intArg(4, 200, 1L, 100000000L, "reps"),
                           static_cast<int>(intArg(5, 2, -1000000L, 1000000L, "maxint")),
                           static_cast<int>(intArg(6, 1, -1000000L, 1000000L, "ext")),
                           static_cast<int>(intArg(7, 1, -1000000L, 1000000L, "check")));
        }
        if (argc > 4)
            throw std::runtime_error("too many arguments: usage is \"expr\" [x] [N]");

        if (kPrecise)  // precise mode (item 9, part 1): warning to the user, as Cat asked
            std::fprintf(stderr, "warning: precise mode - evaluation in long double (~19 decimal digits), slower than the default; use it when you need absolute precision.\n");
        Engine e;
        for (const auto& [nm, val] : bindings) e.bindParam(nm, val);
        for (const auto& [nm, mask] : assumptions)
            if (!e.assumeParam(nm, mask))
                throw std::runtime_error("contradictory assumptions for parameter " + nm);
        for (const auto& [nm, kind, rhs, c] : relAssumptions)
            if (!e.assumeRel(nm, kind, rhs, c))
                throw std::runtime_error("contradictory assumptions involving parameter " + nm);
        for (const auto& [lhs, kind, rhs] : exprAssumptions) {
            // Composite assumption (part 27): parse both sides as
            // plain parameter expressions -- no x/y/z, no int node,
            // no side-effect conditions (solve/int/...), and at
            // least one parameter (2>1 declares nothing).
            const std::size_t condsBefore = e.conds.size();
            Id l, r;
            try {
                l = Parser(e, lhs).parse();
                r = Parser(e, rhs).parse();
            } catch (const std::exception& ex) {
                throw std::runtime_error("error: invalid --assume (" + lhs +
                                         " / " + rhs + "): " + ex.what());
            }
            auto hasInt = [&](Id root) {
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
                    if (nd.op == Op::Const || nd.op == Op::Var ||
                        nd.op == Op::VarY || nd.op == Op::VarYp ||
                        nd.op == Op::VarZ || nd.op == Op::VarU ||
                        nd.op == Op::Param) continue;
                    st.push_back(nd.a);
                    if (nd.op == Op::Add || nd.op == Op::Sub ||
                        nd.op == Op::Mul || nd.op == Op::Div ||
                        nd.op == Op::Pow || nd.op == Op::Hypot ||
                        nd.op == Op::Atan2 || nd.op == Op::Max ||
                        nd.op == Op::Min) st.push_back(nd.b);
                    if (nd.op == Op::Pw) { st.push_back(nd.b); st.push_back(nd.c); }
                }
                return false;
            };
            const char* op = kind == 2 ? ">" : kind == 1 ? ">="
                             : kind == -1 ? "<=" : kind == -2 ? "<" : "!=";
            const std::string text = lhs + op + rhs;
            if (e.t[l].hasX || e.t[r].hasX || e.hasFreeYZ(l) ||
                e.hasFreeYZ(r) || hasInt(l) || hasInt(r) ||
                e.conds.size() != condsBefore ||
                (!e.hasParam(l) && !e.hasParam(r)))
                throw std::runtime_error(
                    "error: compound --assume expects parameter expressions without x: " + text);
            if (!e.assumeExpr(l, r, kind, text))
                throw std::runtime_error("contradictory assumptions: " + text);
        }
        if (!e.assumptionsConsistent())
            throw std::runtime_error("contradictory assumptions");
        if (const std::string bad = e.assumptionViolation(); !bad.empty())
            throw std::runtime_error("violated assumption: " + bad);
        // In precise mode x is read as long double below, so the
        // double read must not reject a finite long-double literal.
        double x0 = 0.0;
        long double x0L = 0.0L;
        if (argc > 2 && kPrecise && !parseCliLongDouble(argv[2], x0L))
            throw std::runtime_error(std::string("x expects a number, got '") + argv[2] + "'");
        if (argc > 2 && !kPrecise && !parseCliDouble(argv[2], x0))
            throw std::runtime_error(std::string("x expects a number, got '") + argv[2] + "'");
        const long bench = intArg(3, 0, 0L, 1000000000L, "N");
        auto t0 = clk::now();
        Id root = Parser(e, argv[1]).parse();
        auto t1 = clk::now();
        // Conditional results (symbolic part 6): an explicit condition
        // (solve/lsolve/dsolve2) that bound values violate is a clear
        // error, not a silent inf/NaN or a root outside its interval.
        if (const std::string bad = e.violatedCond(); !bad.empty())
            throw std::runtime_error("violated condition: " + bad +
                                     " (conditional result does not hold with the bound values)");
        // Free y/z also prints symbolically (multivariable part 1):
        // the CLI only supplies x, so evaluating at a silent y = z = 0
        // would hide the expression pd/grad/simplify/factor returned.
        // With a bench count N the numeric path below is kept (timing
        // at y = z = 0, as before).
        if (e.hasUnboundParam(root) || e.hasUnboundCond() ||
            (bench == 0 && e.hasFreeYZ(root))) {  // symbolic result: print expression + conditions, not NaN
            std::printf("%s\n", e.toString(root).c_str());
            const std::vector<std::string> conds = e.conditionsOf(root);
            if (!conds.empty()) {
                std::printf("conditions: ");
                for (std::size_t i = 0; i < conds.size(); ++i)
                    std::printf("%s%s", i ? ", " : "", conds[i].c_str());
                std::printf("\n");
            }
            if (showTime) std::printf("[symbolic] parse+solve: %.1f us\n", std::chrono::duration<double, std::micro>(clk::now() - t0).count());
            return 0;
        }
        if (kPrecise) {  // precise mode: tree in long double, no tape (the tape is double)
            e.xvl = x0L;
            const long double v = e.evalL(root);
            std::printf("%.19Lg\n", v);
            if (showTime) std::printf("[precise] parse+solve: %.1f us\n", std::chrono::duration<double, std::micro>(clk::now() - t0).count());
            if (bench > 0) {
                long double acc = 0;
                auto b0 = clk::now();
                for (long i = 0; i < bench; ++i) { e.xvl = x0L + 1e-9L * static_cast<long double>(i); acc += e.evalL(root); }
                auto b1 = clk::now();
                if (acc == 12345.678L) std::puts("");
                std::printf("precise: scalar: %.1f ns/eval\n",
                            std::chrono::duration<double, std::nano>(b1 - b0).count() / static_cast<double>(bench));
            }
            return 0;
        }
        if (((bench == 0 || e.t[root].hasY) && !hasInt(e, root)) || hasPint(e, root)) {  // standalone computation without an integral: evaluates the tree, without compiling
            // (the tape does not know y: VarY would fall into the compiler's default branch
            // and evaluate wrongly — expressions with y/z, such as those
            // returned by groebner, always evaluate the tree, with y = z = 0)
            e.xv = x0;
            const double v = e.eval(root);
            auto t3 = clk::now();
            std::printf("%.15g\n", v);
            if (showTime) std::printf("[direct tree] parse+solve: %.1f us\n", std::chrono::duration<double, std::micro>(t3 - t0).count());
            if (bench > 0) {  // measures the scalar on the tree (no batch: the tape does not evaluate y)
                double acc = 0;
                auto b0 = clk::now();
                for (long i = 0; i < bench; ++i) { e.xv = x0 + 1e-9 * static_cast<double>(i); acc += e.eval(root); }
                auto b1 = clk::now();
                if (acc == 12345.678) std::puts("");
                std::printf("tree: scalar: %.1f ns/eval\n",
                            std::chrono::duration<double, std::nano>(b1 - b0).count() / static_cast<double>(bench));
            }
            return 0;
        }
        Tape tape(e, root);
        auto t2 = clk::now();
        std::printf("%.15g\n", tape.eval1(x0));
        if (showTime) std::printf("[tape] parse+compile+solve: %.1f us\n", std::chrono::duration<double, std::micro>(clk::now() - t0).count());
        if (bench > 0) {
            double acc = 0;
            auto b0 = clk::now();
            for (long i = 0; i < bench; ++i) acc += tape.eval1(x0 + 1e-9 * static_cast<double>(i));
            auto b1 = clk::now();
            std::vector<double> xs(static_cast<std::size_t>(bench)), out(static_cast<std::size_t>(bench));
            for (long i = 0; i < bench; ++i) xs[static_cast<std::size_t>(i)] = x0 + 1e-9 * static_cast<double>(i);
            auto c0 = clk::now();
            tape.evalMany(xs.data(), out.data(), xs.size());
            auto c1 = clk::now();
            for (double v : out) acc += v;
            std::printf("parse: %.1f us | compile: %.1f us | scalar: %.1f ns/eval | batch(16): %.1f ns/eval (sum=%g)\n",
                        std::chrono::duration<double, std::micro>(t1 - t0).count(),
                        std::chrono::duration<double, std::micro>(t2 - t1).count(),
                        std::chrono::duration<double, std::nano>(b1 - b0).count() / static_cast<double>(bench),
                        std::chrono::duration<double, std::nano>(c1 - c0).count() / static_cast<double>(bench), acc);
        }
    } catch (const std::exception& ex) {
        std::fprintf(stderr, "error: %s\n", ex.what());
        return 1;
    }
}
