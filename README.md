# Limiting Distribution, Uniform All-Genus Asymptotics, and Supercharacter Obstructions for Two-Factor Regular Elliptic Factorizations in GL_n(F_q)

Author: Lluis Eriksson
License: MIT

Complete unconditional resolution of all three open questions of J. B. Lewis and A. H. Morales, *GL_n(F_q)-analogues of factorization problems in the symmetric group*, European J. Combin. 58 (2016), 75-95 (arXiv:1511.00711v2, doi:10.1016/j.ejc.2016.05.004).

## Main Results

- **Theorem 1.1 (Separated exact expansion).** For every prime power `q >= 2` and every integer `n >= 2` (and also `n = 1` when `q >= 3`, where regular elliptic elements exist), `a_{r,s}(q) / |GL_n(F_q)|` admits a separated `(t', u')` expansion with no `tu` cross-term in the summation exponent.
- **Theorem 1.2 (Question 2: limiting law, exact moments, sharp rate).** `(R_n, S_n)` converges in total variation to i.i.d. copies `(R_inf, S_inf)` of `p_q(r) = q^{-r^2} phi_inf(q) / phi_r(q)^2`. Gives all exact finite-`n` `q`-moments in terms of Galois numbers `G_q(m)`, exact covariance `Cov(q^{R_n}, q^{S_n}) = -(q - 1) / (q^n - q)` (`n >= 2`), exact signed `q^{-n}` correction measure, sharp total variation rate `lim q^n d_TV((R_n, S_n), (R_inf, S_inf)) = 2 phi_inf(q)^2 / (q - 1)`, co-genus law `R_inf + S_inf`, and all ordinary moments.
- **Theorem 1.3 (Question 1: uniform all-genus asymptotics).** Explicit non-asymptotic pointwise bound for `a_{r,s}(q)` across all `n >= 2`, `0 <= r, s <= n - 1`, `g = n - r - s >= 0`, uniform all-genus asymptotic formula for `N_{n,g}(q)` across all `0 <= g <= n` with relative error `O_q(q^{-(n+g)/2})`, and exact Jacobi theta limits `theta_3(0, q^{-2})` (`n - g` even) and `theta_2(0, q^{-2})` (`n - g` odd) whenever `n - g -> inf` (including `g = alpha * n` for `alpha in (0, 1)`).
- **Theorem 1.4 (Question 3: supercharacter obstructions).** The partition of `GL_n(F_q)` by fixed-space dimension forms the superclasses of a supercharacter theory if and only if `n = 1` or `(n, q) = (2, 2)`.

## Verification Layers

1. **Exact zero-float script (`scripts/verify_zero_float.py`):** AST purity `(0, 0, 0)`, 5 symbolic `sympy` identities, brute-force `GL_2(F_2)`, `GL_2(F_3)`, `GL_3(F_2)` checks, 401 exact `(q, n, r, s)` comparisons, 122 genus-0 checks, 1716 `c_n(t, u)` checks, exact covariance and Galois numbers, and Theorem 1.4 obstruction checks. Reproducible via `--check`.
2. **High-precision check (`scripts/hp_check.py`):** 50-digit `mpmath` verification of all constants, tables, and explicit Theorem 1.3 bounds. Reproducible via `--check`.
3. **Tests (`tests/test_suite.py`):** 26 tests passing under `pytest -v -W error`.
4. **TeX parity (`scripts/check_tex_parity.py`):** Parses table cells directly from `paper/main.tex` and verifies exact match against `summary.json` and `hp_results.json`, zero dashes, author hygiene, and no hardcoded commit SHAs.
5. **Pure-`Init` Lean 4.36.0 (`lean/EllipticFactorizations.lean`):** 44 theorems covering exact integer polynomial identities, monotonicity/exponent inequalities, and finite-case arithmetic checks (`warningAsError = true`, `leanchecker --fresh`, zero `Classical.choice`, zero `sorry`, zero `native_decide`, all axioms contained in `{propext, Quot.sound}`). Real limits, dominated convergence, and Euler's infinite product identity are proved analytically in `paper/main.tex`, not in Lean.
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
