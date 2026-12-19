#!/usr/bin/env python3
"""Exact zero-float verifier for:
  Limiting Distribution, Uniform All-Genus Asymptotics, and Supercharacter
  Obstructions for Two-Factor Regular Elliptic Factorizations in GL_n(F_q).

Uses only exact integers, fractions.Fraction, and symbolic sympy.
Writes deterministic JSON summary (zero floats) to summary.json.
"""

from __future__ import annotations

import ast
import hashlib
import itertools
import json
import pathlib
import sys
from fractions import Fraction

import sympy as sp


def ast_audit(path: pathlib.Path) -> tuple[int, int, int]:
    """Return (float_calls, float_literals, banned_imports)."""
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    float_calls = 0
    float_lits = 0
    banned_imps = 0
    banned = {"math", "cmath", "numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    banned_imps += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned:
                banned_imps += 1
    return (float_calls, float_lits, banned_imps)


# ---------------------------------------------------------------------------
# Exact q-calculus over Q
# ---------------------------------------------------------------------------

def qfact_int(m: int, q: int) -> int:
    res = 1
    for k in range(1, m + 1):
        res *= (q ** k - 1) // (q - 1)
    return res


def qpoch_int(a: int, q: int, m: int) -> int:
    res = 1
    for k in range(m):
        res *= 1 - a * (q ** k)
    return res


def qbin_int(n: int, k: int, q: int) -> int:
    if k < 0 or k > n:
        return 0
    return qfact_int(n, q) // (qfact_int(k, q) * qfact_int(n - k, q))


def phi_frac(m: int, q: int) -> Fraction:
    res = Fraction(1, 1)
    for k in range(1, m + 1):
        res *= Fraction(q ** k - 1, q ** k)
    return res


def gl_order(n: int, q: int) -> int:
    res = 1
    for i in range(n):
        res *= q ** n - q ** i
    return res


def galois_number(m: int, q: int) -> int:
    return sum(qbin_int(m, t, q) for t in range(m + 1))


def cn_exact(n: int, q: int, t: int, u: int) -> Fraction:
    if t == 0 or u == 0:
        return Fraction(1, 1)
    num = phi_frac(n - t - 1, q) * phi_frac(n - u - 1, q)
    den = phi_frac(n - 1, q) * phi_frac(n - t - u, q)
    fac = Fraction(q ** n - q ** t - q ** u + 1, q ** n)
    return (num / den) * fac


def wr_coeff(r: int, t: int, q: int) -> Fraction:
    if r < 0 or r > t:
        return Fraction(0, 1)
    tp = t - r
    sign = -1 if (tp % 2 == 1) else 1
    exp = r * r + r * tp + (tp * (tp + 1)) // 2
    return Fraction(sign, q ** exp) / (phi_frac(r, q) * phi_frac(tp, q))


def lm_theorem_1_2_prob(n: int, q: int, r: int, s: int) -> Fraction:
    """Direct evaluation of Lewis-Morales Theorem 1.2 (eq. (2)) coefficient [x^r y^s]."""
    def cx_direct(rr: int, tt: int) -> Fraction:
        if rr < 0 or rr > tt:
            return Fraction(0, 1)
        num = ((-1) ** rr) * qbin_int(tt, rr, q)
        exp = (rr * (rr + 1)) // 2 - rr * tt
        den = qpoch_int(q, q, tt)
        if exp >= 0:
            return Fraction(num * (q ** exp), den)
        return Fraction(num, den * (q ** (-exp)))

    tot = Fraction(0, 1)
    if s == 0:
        tot += cx_direct(r, n)
    if r == 0:
        tot += cx_direct(s, n)
    fn1 = qfact_int(n - 1, q)
    for t in range(r, n):
        for u in range(s, min(n, n - t + 1)):
            ft = qfact_int(n - t - 1, q)
            fu = qfact_int(n - u - 1, q)
            ftu = qfact_int(n - t - u, q)
            exp = t * u - t - u
            num = ft * fu * (q ** n - q ** t - q ** u + 1)
            den = fn1 * ftu * (q - 1)
            if exp >= 0:
                c = Fraction(num * (q ** exp), den)
            else:
                c = Fraction(num, den * (q ** (-exp)))
            tot += c * cx_direct(r, t) * cx_direct(s, u)
    return tot


def theorem1_prob(n: int, q: int, r: int, s: int) -> Fraction:
    """Our Theorem 1 separated (t', u') expansion."""
    g = n - r - s
    if g < 0 or r < 0 or s < 0:
        return Fraction(0, 1)
    tot = Fraction(0, 1)
    if s == 0:
        tot += wr_coeff(r, n, q)
    if r == 0:
        tot += wr_coeff(s, n, q)
    for tp in range(g + 1):
        t = r + tp
        if t >= n:
            break
        wt = wr_coeff(r, t, q)
        for up in range(g - tp + 1):
            u = s + up
            if u >= n:
                break
            tot += cn_exact(n, q, t, u) * wt * wr_coeff(s, u, q)
    return tot


# ---------------------------------------------------------------------------
# Exact brute-force GL_n(F_p) matrix routines
# ---------------------------------------------------------------------------

def mat_mul_mod(A: tuple, B: tuple, p: int) -> tuple:
    n = len(A)
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(n)) % p for j in range(n))
        for i in range(n)
    )


def mat_inv_mod(A: tuple, p: int):
    n = len(A)
    M = [list(A[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for row in range(col, n):
            if M[row][col] != 0:
                piv = row
                break
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        inv = pow(M[col][col], p - 2, p)
        M[col] = [(v * inv) % p for v in M[col]]
        for row in range(n):
            if row != col and M[row][col] != 0:
                f = M[row][col]
                M[row] = [(M[row][j] - f * M[col][j]) % p for j in range(2 * n)]
    return tuple(tuple(M[i][n:]) for i in range(n))


def mat_rank_mod(M: tuple, p: int) -> int:
    n = len(M)
    A = [list(r) for r in M]
    rk = 0
    for col in range(n):
        piv = None
        for row in range(rk, n):
            if A[row][col] != 0:
                piv = row
                break
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][col], p - 2, p)
        A[rk] = [(v * inv) % p for v in A[rk]]
        for row in range(n):
            if row != rk and A[row][col] != 0:
                f = A[row][col]
                A[row] = [(A[row][j] - f * A[rk][j]) % p for j in range(n)]
        rk += 1
    return rk


def fix_dim_mod(M: tuple, p: int) -> int:
    n = len(M)
    shifted = tuple(
        tuple((M[i][j] - (1 if i == j else 0)) % p for j in range(n))
        for i in range(n)
    )
    return n - mat_rank_mod(shifted, p)


def brute_factorizations(n: int, p: int, c: tuple) -> dict[tuple[int, int], int]:
    counts: dict[tuple[int, int], int] = {}
    for flat in itertools.product(range(p), repeat=n * n):
        u = tuple(flat[i * n : (i + 1) * n] for i in range(n))
        uinv = mat_inv_mod(u, p)
        if uinv is None:
            continue
        v = mat_mul_mod(uinv, c, p)
        key = (fix_dim_mod(u, p), fix_dim_mod(v, p))
        counts[key] = counts.get(key, 0) + 1
    return counts


def count_rk1_factorizations(n: int, p: int, h: tuple) -> int:
    """Count all (u, v) in GL_n(F_p)^2 with rk(u-I)=rk(v-I)=1 and u*v=h."""
    vecs = []
    for i in range(n):
        for tail in itertools.product(range(p), repeat=n - 1 - i):
            vecs.append((0,) * i + (1,) + tail)
    covecs = list(itertools.product(range(p), repeat=n))
    cnt = 0
    for a in vecs:
        for al in covecs:
            if not any(al):
                continue
            if (1 + sum(a[i] * al[i] for i in range(n))) % p == 0:
                continue
            u = tuple(
                tuple(((1 if i == j else 0) + a[i] * al[j]) % p for j in range(n))
                for i in range(n)
            )
            ui = mat_inv_mod(u, p)
            assert ui is not None
            v = mat_mul_mod(ui, h, p)
            if fix_dim_mod(v, p) == n - 1:
                cnt += 1
    return cnt


def verify_j3_param(p: int) -> int:
    J = ((1, 1, 0), (0, 1, 1), (0, 0, 1))
    lines = [(1, 0)] + [(x, 1) for x in range(p)]
    seen = set()
    for a1, a2 in lines:
        for b1, b2 in lines:
            det_a = (a1 * b2 - a2 * b1) % p
            if det_a == 0:
                continue
            denom = (det_a - a2 * b2) % p
            if denom == 0:
                continue
            inv_den = pow(denom, p - 2, p)
            inv_det = pow(det_a, p - 2, p)
            alpha2 = (b2 * inv_den) % p
            beta2 = (-a2 * inv_det) % p
            ab = (alpha2 * b2) % p
            alpha3 = (-(b1 + ab * a1) * inv_det) % p
            beta3 = (a1 * inv_det) % p
            assert (1 + a2 * alpha2) % p != 0
            assert (1 + b2 * beta2) % p != 0
            av = (a1, a2, 0)
            bv = (b1, b2, 0)
            al = (0, alpha2, alpha3)
            be = (0, beta2, beta3)
            u = tuple(tuple(((1 if i == j else 0) + av[i] * al[j]) % p for j in range(3)) for i in range(3))
            v = tuple(tuple(((1 if i == j else 0) + bv[i] * be[j]) % p for j in range(3)) for i in range(3))
            assert mat_mul_mod(u, v, p) == J
            seen.add((u, v))
    assert len(seen) == p * p
    return len(seen)


def main() -> None:
    # 0. Self AST audit
    audit = ast_audit(pathlib.Path(__file__).resolve())
    assert audit == (0, 0, 0), f"AST audit failed: {audit}"

    # 1. Symbolic polynomial identities (sympy)
    q_s, Q_s, T_s, U_s, V_s, n_s, t_s, u_s, r_s, tp_s = sp.symbols(
        "q Q T U V n t u r tp"
    )
    b2 = lambda x: x * (x - 1) / 2
    assert sp.expand(
        t_s * u_s - t_s - u_s + n_s + b2(n_s - t_s) + b2(n_s - u_s)
        - b2(n_s) - b2(n_s - t_s - u_s + 1)
    ) == 0
    assert sp.expand(
        b2(r_s + 1) - r_s * (r_s + tp_s) + r_s * tp_s - b2(r_s + tp_s + 1)
        - (-r_s ** 2 - r_s * tp_s - b2(tp_s + 1))
    ) == 0
    assert sp.expand(
        -r_s ** 2 - r_s * (n_s - r_s) - b2(n_s - r_s + 1)
        + b2(n_s + 1) + b2(r_s)
    ) == 0
    assert sp.expand(
        (Q_s - q_s * V_s) * (Q_s - T_s - V_s + 1)
        - (Q_s - T_s * V_s) * (Q_s - T_s - q_s * V_s + 1)
        - V_s * (T_s - 1) * (Q_s - T_s - q_s * V_s + q_s)
    ) == 0
    assert sp.expand(
        -U_s * (T_s - q_s) + (q_s * T_s - q_s) - (q_s - 1) * (T_s + U_s - 1)
        + (T_s - 1) * (U_s - 1)
    ) == 0
    symbolic_identities_ok = 5

    # 2. Exhaustive brute-force verification of Theorem 1.2 & Theorem 1
    brute_cases = [
        (2, 2, ((0, 1), (1, 1))),
        (2, 3, ((0, 2), (1, 0))),
        (3, 2, ((0, 0, 1), (1, 0, 0), (0, 1, 1))),
    ]
    brute_summary = []
    for n, p, c in brute_cases:
        counts = brute_factorizations(n, p, c)
        G = gl_order(n, p)
        assert sum(counts.values()) == G
        for r in range(n + 1):
            for s in range(n + 1 - r):
                obs = Fraction(counts.get((r, s), 0), G)
                lm = lm_theorem_1_2_prob(n, p, r, s)
                t1 = theorem1_prob(n, p, r, s)
                assert obs == lm == t1, f"mismatch {(n,p,r,s)}: {obs}, {lm}, {t1}"
        brute_summary.append({"n": n, "q": p, "gl_order": G, "verified_pairs": (n + 1) * (n + 2) // 2})

    # 3. Exact agreement of Theorem 1 vs Lewis-Morales Theorem 1.2 + sum=1 + genus-0
    t1_pairs = 0
    genus0_checks = 0
    for q in [2, 3, 4, 5]:
        max_n = 7 if q <= 3 else 6
        for n in range(2 if q == 2 else 1, max_n + 1):
            total = Fraction(0, 1)
            G = gl_order(n, q)
            for r in range(n + 1):
                for s in range(n + 1 - r):
                    v1 = theorem1_prob(n, q, r, s)
                    v2 = lm_theorem_1_2_prob(n, q, r, s)
                    assert v1 == v2, f"Thm1 != LM at {(q,n,r,s)}"
                    assert v1 >= 0
                    total += v1
                    t1_pairs += 1
                    if r + s == n and r >= 1 and s >= 1:
                        a = v1 * G
                        assert a.denominator == 1
                        assert a.numerator == (q ** n - 1) * (q ** (2 * r * s - n))
                        genus0_checks += 1
                    elif (r == 0 and s == n) or (r == n and s == 0):
                        assert v1 * G == 1
                        genus0_checks += 1
            assert total == 1, f"Prob sum != 1 at {(q, n)}: {total}"

    # 4. Exact c_n(t, u) monotonicity and upper bound over Q (explicit split counts)
    for q in [2, 3, 4, 5]:
        assert cn_exact(1, q, 0, 0) == 1
    cn_checks = 0
    cn_u_eq_0 = 0
    cn_u_ge_1 = 0
    cn_tu_ge_1 = 0
    for q in [2, 3, 4, 5]:
        for n in range(2, 13):
            for t in range(n):
                for u in range(min(n, n - t + 1)):
                    c = cn_exact(n, q, t, u)
                    assert 0 < c <= 1
                    if u == 0:
                        assert c == 1
                        cn_u_eq_0 += 1
                    else:
                        if t >= 1:
                            assert c < cn_exact(n, q, t, u - 1)
                        else:
                            assert c == cn_exact(n, q, t, u - 1) == 1
                        cn_u_ge_1 += 1
                    if t >= 1 and u >= 1:
                        bound = Fraction(q * (q ** t - 1) * (q ** u - 1), ((q - 1) ** 2) * (q ** n))
                        assert 1 - c <= bound
                        cn_tu_ge_1 += 1
                    cn_checks += 1

    # 5. Exact q-moments and covariance over Q
    cov_table = []
    for q in [2, 3, 4, 5]:
        for n in range(2, 6):
            er = Fraction(0, 1)
            ers = Fraction(0, 1)
            for r in range(n + 1):
                for s in range(n + 1 - r):
                    pv = theorem1_prob(n, q, r, s)
                    er += pv * (q ** r)
                    ers += pv * (q ** (r + s))
            assert er == 2
            cov = ers - 4
            assert cov == Fraction(-(q - 1), q ** n - q)
            cov_table.append({"q": q, "n": n, "E_qR": str(er), "E_qRS": str(ers), "Cov": str(cov)})

    galois_checks = {}
    for q in [2, 3]:
        gs = [galois_number(m, q) for m in range(5)]
        for m in range(4):
            n = max(m, 1)
            em = sum(
                theorem1_prob(n, q, r, s) * (q ** (m * r))
                for r in range(n + 1)
                for s in range(n + 1 - r)
            )
            assert em == gs[m], f"E[q^{m}R] mismatch at q={q}, n={n}: {em} != {gs[m]}"
        galois_checks[str(q)] = gs

    # 6. Exact Theorem 4 (Question 3) supercharacter obstruction checks
    # GL_2(F_p)
    gl2_q3 = {}
    for p in [2, 3, 5]:
        G = [
            (a, b, c, d)
            for a in range(p)
            for b in range(p)
            for c in range(p)
            for d in range(p)
            if (a * d - b * c) % p != 0
        ]
        K = {0: set(), 1: set(), 2: set()}
        for g in G:
            K[fix_dim_mod(((g[0], g[1]), (g[2], g[3])), p)].add(g)
        cnt = {}
        K1 = list(K[1])
        for u in K1:
            for v in K1:
                h = (
                    (u[0] * v[0] + u[1] * v[2]) % p,
                    (u[0] * v[1] + u[1] * v[3]) % p,
                    (u[2] * v[0] + u[3] * v[2]) % p,
                    (u[2] * v[1] + u[3] * v[3]) % p,
                )
                cnt[h] = cnt.get(h, 0) + 1
        vals0 = sorted({cnt.get(h, 0) for h in K[0]})
        if p == 2:
            assert vals0 == [3]
        else:
            assert p * (p + 1) in vals0
            assert p * p - 1 in vals0
        gl2_q3[str(p)] = {
            "K_sizes": [len(K[0]), len(K[1]), len(K[2])],
            "z1sq_on_K0": vals0,
        }

    # GL_n(F_p) for (n, p) in [(3, 2), (3, 3), (3, 5), (4, 2)]
    gln_q3 = {}
    test_gln = [
        (3, 2, ((0, 1, 0), (1, 1, 0), (0, 0, 1)), ((1, 1, 0), (0, 1, 1), (0, 0, 1))),
        (3, 3, ((0, 2, 0), (1, 0, 0), (0, 0, 1)), ((1, 1, 0), (0, 1, 1), (0, 0, 1))),
        (3, 5, ((0, 2, 0), (1, 0, 0), (0, 0, 1)), ((1, 1, 0), (0, 1, 1), (0, 0, 1))),
        (4, 2, ((0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)),
               ((1, 1, 0, 0), (0, 1, 1, 0), (0, 0, 1, 0), (0, 0, 0, 1))),
    ]
    for n, p, h1, h2 in test_gln:
        c1 = count_rk1_factorizations(n, p, h1)
        c2 = count_rk1_factorizations(n, p, h2)
        assert c1 == p * p - 1
        assert c2 == p * p
        gln_q3[f"GL{n}_F{p}"] = {"c2_plus_I": c1, "J3_plus_I": c2}

    j3_param = {str(p): verify_j3_param(p) for p in [2, 3, 5, 7]}

    # 7. Exact table of N_{n, g}(q) for q=2, n=2..6, all g=0..n
    small_counts = {}
    for q in [2, 3]:
        rows = {}
        for n in range(2, 7):
            G = gl_order(n, q)
            row = []
            for g in range(n + 1):
                k = n - g
                val = sum(theorem1_prob(n, q, r, k - r) for r in range(k + 1)) * G
                assert val.denominator == 1
                row.append(val.numerator)
            assert sum(row) == G
            rows[str(n)] = row
        small_counts[str(q)] = rows

    # 8. Exact n=1 (q >= 3) counts: a_{0,0}(q) = q - 3, a_{0,1}(q) = a_{1,0}(q) = 1
    n1_checks = {}
    for q in [3, 4, 5, 7]:
        G = gl_order(1, q)
        a00 = theorem1_prob(1, q, 0, 0) * G
        a01 = theorem1_prob(1, q, 0, 1) * G
        a10 = theorem1_prob(1, q, 1, 0) * G
        assert a00 == q - 3 and a01 == 1 and a10 == 1
        assert a00.denominator == 1
        n1_checks[str(q)] = {"a00": int(a00), "a01": int(a01), "a10": int(a10)}

    # 9. General finite-n mixed q-moment formula (including boundary terms)
    general_qmom_count = 0
    for q in [2, 3]:
        n_range = range(2, 6) if q == 2 else range(1, 6)
        for n in n_range:
            probs = {
                (r, s): theorem1_prob(n, q, r, s)
                for r in range(n + 1)
                for s in range(n + 1 - r)
            }
            for m in range(6):
                for k in range(6):
                    lhs = sum(pv * (q ** (m * r + k * s)) for (r, s), pv in probs.items())
                    rhs = Fraction(qbin_int(m, n, q) + qbin_int(k, n, q), 1)
                    for t in range(n):
                        for u in range(min(n, n - t + 1)):
                            rhs += cn_exact(n, q, t, u) * qbin_int(m, t, q) * qbin_int(k, u, q)
                    assert lhs == rhs, f"gen qmom fail {(q, n, m, k)}: {lhs} != {rhs}"
                    general_qmom_count += 1

    # 10. Representative mixed q-moments at n=5
    qmom_checks = []
    for q in [2, 3]:
        for (m, k) in [(1, 1), (2, 1), (2, 2)]:
            n = 5
            emk = sum(
                theorem1_prob(n, q, r, s) * (q ** (m * r + k * s))
                for r in range(n + 1)
                for s in range(n + 1 - r)
            )
            qmom_checks.append({"q": q, "n": n, "m": m, "k": k, "val": str(emk)})

    summary = {
        "ast_audit": list(audit),
        "symbolic_identities_verified": symbolic_identities_ok,
        "brute_force_gln": brute_summary,
        "theorem1_vs_lm_pairs": t1_pairs,
        "genus0_checks": genus0_checks,
        "cn_monotonicity_and_bound_checks": cn_checks,
        "cn_u_eq_0": cn_u_eq_0,
        "cn_u_ge_1": cn_u_ge_1,
        "cn_tu_ge_1": cn_tu_ge_1,
        "n1_checks": n1_checks,
        "general_qmom_checks": general_qmom_count,
        "cov_table": cov_table,
        "galois_numbers": galois_checks,
        "qmom_checks": qmom_checks,
        "superchar_gl2": gl2_q3,
        "superchar_gln": gln_q3,
        "j3_param_counts": j3_param,
        "small_N_ng": small_counts,
    }

    out_path = pathlib.Path(__file__).resolve().parent.parent / "summary.json"
    out_text = json.dumps(summary, indent=2, sort_keys=True) + "\n"
    if "--check" in sys.argv:
        existing = out_path.read_text(encoding="utf-8")
        assert existing == out_text, "summary.json drift detected!"
        print("verify_zero_float.py --check OK")
    else:
        out_path.write_text(out_text, encoding="utf-8")
        sha = hashlib.sha256(out_text.encode("utf-8")).hexdigest()
        print(f"AST={audit} | pairs={t1_pairs} | genus0={genus0_checks} | cn={cn_checks} | SUMMARY_SHA256={sha}")


if __name__ == "__main__":
    main()
