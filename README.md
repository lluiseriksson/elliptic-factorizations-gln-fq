# Limiting Distribution, Uniform All-Genus Asymptotics, and Supercharacter Obstructions for Two-Factor Regular Elliptic Factorizations in GL_n(F_q)

Author: Lluis Eriksson
License: MIT

Complete unconditional resolution of all three open questions of J. B. Lewis and A. H. Morales, *GL_n(F_q)-analogues of factorization problems in the symmetric group*, European J. Combin. 58 (2016), 75-95 (arXiv:1511.00711v2, doi:10.1016/j.ejc.2016.05.004).

## Main Results

- **Theorem 1.1 (Separated exact expansion).** For every prime power `q >= 2` and every integer `n >= 2` (and also `n = 1` when `q >= 3`, assuming `c != I`), `a_{r,s}(q) / |GL_n(F_q)|` admits a separated `(t', u')` expansion with no `tu` cross-term in the summation exponent. For `n = 1, q >= 3`, directly `a_{0,0}(q) = q - 3` and `a_{0,1}(q) = a_{1,0}(q) = 1`.
- **Theorem 1.2 (Question 2: limiting law, exact moments, sharp rate).** `(R_n, S_n)` converges in total variation to i.i.d. copies `(R_inf, S_inf)` of `p_q(r) = q^{-r^2} phi_inf(q) / phi_r(q)^2`. Gives the general finite-`n` mixed `q`-moment formula (including boundary terms) and stabilized Galois-number moments `G_q(m) G_q(k)`, exact covariance `Cov(q^{R_n}, q^{S_n}) = -(q - 1) / (q^n - q)` (`n >= 2`), exact signed `q^{-n}` correction measure, sharp total variation rate `lim q^n d_TV((R_n, S_n), (R_inf, S_inf)) = 2 phi_inf(q)^2 / (q - 1)`, co-genus law `R_inf + S_inf`, and all ordinary moments. (The marginal law `p_q` and marginal Galois moments are due to Fulman and Stanton, *Ann. Comb.* 20 (2016), 755-773; the genus-0 formula is due to Huang, Lewis, and Reiner, *J. Lond. Math. Soc.* (2) 95 (2017), 223-247.)
- **Theorem 1.3 (Question 1: uniform all-genus asymptotics).** Explicit non-asymptotic pointwise bound for `a_{r,s}(q)` across all `n >= 2`, `0 <= r, s <= n - 1`, `g = n - r - s >= 0`, uniform all-genus asymptotic formula for `N_{n,g}(q)` across all `0 <= g <= n` with relative error `O_q(q^{-(n+g)/2})`, and exact Jacobi theta limits `theta_3(0, q^{-2})` (`n - g` even) and `theta_2(0, q^{-2})` (`n - g` odd) whenever `n - g -> inf` (including `g = alpha * n` along integers `n` with `alpha * n` integral, for `alpha in (0, 1)`).
- **Theorem 1.4 (Question 3: supercharacter obstructions).** The partition of `GL_n(F_q)` by fixed-space dimension (retaining nonempty blocks) forms the superclasses of a supercharacter theory if and only if `n = 1` or `(n, q) = (2, 2)`.

## Verification Layers

1. **Exact zero-float script (`scripts/verify_zero_float.py`):** AST purity `(0, 0, 0)`, 5 symbolic `sympy` identities, brute-force `GL_2(F_2)`, `GL_2(F_3)`, `GL_3(F_2)` checks, 401 exact `(q, n, r, s)` comparisons, 122 genus-0 checks, global boundary definition `B_{n,q}(r, s)`, 1716 `c_n(t, u)` checks (308 with `u = 0`, 1408 with `u >= 1`, 1144 with `t, u >= 1`, plus `c_1(0, 0) = 1`), `n = 1` counts (`q in {3, 4, 5, 7}`), exact covariance, Galois numbers, 324 general finite-`n` mixed `q`-moment checks, and Theorem 1.4 obstruction checks. Reproducible via `--check`.
2. **High-precision check (`scripts/hp_check.py`):** 50-digit `mpmath` verification saved at 22 significant digits in `hp_results.json`, checking all constants, tables (including exact `Theta_2(k)`), and explicit Theorem 1.3 bounds across all 1056 admissible tuples (`q in {2, 3, 4, 5}`, `2 <= n <= 10`, `0 <= r, s <= n - 1`, `r + s <= n`). Reproducible via `--check`.
3. **Tests (`tests/test_suite.py`):** 29 tests passing under `pytest -v -W error`.
4. **TeX parity (`scripts/check_tex_parity.py`):** Parses table cells directly from `paper/main.tex` (all 3 tables, including 7-column Table 3) and verifies exact rounded match against 22-digit `hp_results.json` (10 d.p. values, 8 d.p. relative errors), counts, zero dashes, author hygiene, and no hardcoded commit SHAs.
5. **Pure-`Init` Lean 4.36.0 (`lean/EllipticFactorizations.lean`):** 44 theorems covering exact integer polynomial identities, monotonicity/exponent inequalities, and finite-case arithmetic checks (`warningAsError = true`, `leanchecker --fresh`, zero `Classical.choice`, zero `sorry`, zero `native_decide`, all axioms contained in `{propext, Quot.sound}`). Real limits, dominated convergence, and Euler's infinite product identity are invoked/proved analytically in `paper/main.tex`, not in Lean.
6. **Checksums (`SHA256SUMS`):** LF-normalized SHA-256 checksums for repository files.

## Reproducing

```bash
python3 scripts/verify_zero_float.py --check
python3 scripts/hp_check.py --check
pytest -v -W error tests/test_suite.py
python3 scripts/check_tex_parity.py
sha256sum -c SHA256SUMS
cd lean && lake build && lake env leanchecker --fresh EllipticFactorizations
```
