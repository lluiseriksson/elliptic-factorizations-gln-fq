#!/usr/bin/env python3
"""50-digit high-precision mpmath verification for Theorems 2 and 3.
Writes hp_results.json for cross-checking against paper/main.tex tables.
"""

from __future__ import annotations

import json
import pathlib
import sys
from fractions import Fraction

import mpmath as mp

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import verify_zero_float as vzf

mp.mp.dps = 50


def phi_inf_mp(q: int) -> mp.mpf:
    z = mp.mpf(1) / q
    s = mp.mpf(1)
    k = 1
    while True:
        t1 = z ** ((k * (3 * k - 1)) // 2)
        t2 = z ** ((k * (3 * k + 1)) // 2)
        sgn = -1 if (k % 2 == 1) else 1
        s += sgn * (t1 + t2)
        if t1 < mp.mpf("1e-55"):
            break
        k += 1
    return s


def phi_m_mp(m: int, q: int) -> mp.mpf:
    z = mp.mpf(1) / q
    r = mp.mpf(1)
    for k in range(1, m + 1):
        r *= 1 - z ** k
    return r


def p_inf_mp(r: int, q: int, phi_inf: mp.mpf) -> mp.mpf:
    pr = phi_m_mp(r, q)
    return phi_inf * (mp.mpf(q) ** (-(r * r))) / (pr * pr)


def frac_to_mp(f: Fraction) -> mp.mpf:
    return mp.mpf(f.numerator) / mp.mpf(f.denominator)


def theta3_mp(q: int) -> mp.mpf:
    return 1 + 2 * sum(mp.mpf(q) ** (-2 * m * m) for m in range(1, 20))


def theta2_mp(q: int) -> mp.mpf:
    return 2 * sum(mp.mpf(q) ** (-2 * ((m + mp.mpf("0.5")) ** 2)) for m in range(20))


def main() -> None:
    results = {"dps": 50, "by_q": {}}

    for q in [2, 3, 4, 5]:
        pi = phi_inf_mp(q)
        # 1. Durfee/Cauchy sum check: sum_{r>=0} p_q(r) == 1
        probs = [p_inf_mp(r, q, pi) for r in range(15)]
        s_probs = sum(probs)
        assert abs(s_probs - 1) < mp.mpf("1e-45"), f"sum fail q={q}: {s_probs}"

        # 2. First four moments of R_inf and R_inf + S_inf
        mu = sum(r * probs[r] for r in range(15))
        m2 = sum((r ** 2) * probs[r] for r in range(15))
        var = m2 - mu * mu

        # 3. Sharp TV constants
        tv_const = 2 * pi * pi / (q - 1)
        D_vals = []
        for r in range(25):
            a = (mp.mpf(q) ** (1 - r)) * p_inf_mp(r - 1, q, pi) if r >= 1 else mp.mpf(0)
            b = (mp.mpf(q) ** (-r)) * p_inf_mp(r, q, pi)
            D_vals.append(a - b)
        genus_tv_const = (mp.mpf(1) / (2 * (q - 1))) * sum(
            abs(sum(D_vals[r] * D_vals[k - r] for r in range(k + 1)))
            for k in range(25)
        )

        # 4. Jacobi theta constants
        th3 = theta3_mp(q)
        th2 = theta2_mp(q)

        # 5. Explicit Theorem 3 bound constant C_q
        S0 = sum(mp.mpf(q) ** (-(j * (j - 1)) // 2) for j in range(40))
        K1 = (S0 ** 2 / pi ** 4) * (
            mp.mpf(q) / ((q - 1) * pi ** 2)
            + mp.mpf(q) / ((q - 1) * pi)
            + mp.mpf(2) / (q - 1)
            + 3
        )
        K2 = S0 ** 2 / pi ** 4
        K3 = 1 / pi ** 4
        Cq = K1 + K2 + K3

        # 6. Verify explicit bound |a_{r,s}/T - 1| <= C_q * q^{-g-min(r,s)} on grid (r+s<=n, g>=0)
        max_ratio_err = mp.mpf(0)
        thm3_grid_count = 0
        for n in range(2, 11):
            G = vzf.gl_order(n, q)
            for r in range(n):
                for s in range(min(n, n - r + 1)):
                    g = n - r - s
                    assert g >= 0
                    thm3_grid_count += 1
                    a = frac_to_mp(vzf.theorem1_prob(n, q, r, s)) * G
                    T = (
                        (mp.mpf(q) ** (n * n - r * r - s * s))
                        * (pi ** 4)
                        / (phi_m_mp(r, q) ** 2 * phi_m_mp(s, q) ** 2 * phi_m_mp(g, q))
                    )
                    err = abs(a / T - 1)
                    scaled = err * (mp.mpf(q) ** (g + min(r, s)))
                    assert scaled <= Cq, f"Thm 3 bound failed {(q, n, r, s)}: {scaled} > {Cq}"
                    if scaled > max_ratio_err:
                        max_ratio_err = scaled

        # 7. Exact q^n d_TV((R_n, S_n), (R_inf, S_inf)) convergence table (n=4,6,8,10,12 for q<=4, up to 10 for q=5)
        tv_rows = []
        ns = [4, 6, 8, 10, 12] if q <= 4 else [4, 6, 8, 10]
        for n in ns:
            tv = mp.mpf(0)
            mass_n = mp.mpf(0)
            for r in range(n + 1):
                for s in range(n + 1 - r):
                    pn = frac_to_mp(vzf.theorem1_prob(n, q, r, s))
                    pinf = p_inf_mp(r, q, pi) * p_inf_mp(s, q, pi)
                    tv += abs(pn - pinf)
                    mass_n += pinf
            tv = mp.mpf("0.5") * (tv + max(mp.mpf(0), 1 - mass_n))
            tv_rows.append({
                "n": n,
                "d_tv": mp.nstr(tv, 22),
                "qn_d_tv": mp.nstr(tv * (mp.mpf(q) ** n), 22),
            })

        # 8. Check N_{n,g}(q) / (q^{(n+g)^2/2} / |GL_g(q)|) vs th3 / th2
        genus_rows = []
        for (n, g) in [(8, 0), (10, 0), (12, 0), (9, 0), (11, 0), (10, 5), (12, 6), (12, 4), (11, 5)]:
            if q == 5 and n > 10:
                continue
            G = vzf.gl_order(n, q)
            k = n - g
            N_ng = sum(frac_to_mp(vzf.theorem1_prob(n, q, r, k - r)) for r in range(k + 1)) * G
            denom = (mp.mpf(q) ** (mp.mpf((n + g) ** 2) / 2)) / mp.mpf(vzf.gl_order(g, q))
            rat = N_ng / denom
            target = th3 if (k % 2 == 0) else th2
            theta_k = (pi ** 4) * sum(
                (mp.mpf(q) ** (mp.mpf(-((2 * r - k) ** 2)) / 2))
                / (phi_m_mp(r, q) ** 2 * phi_m_mp(k - r, q) ** 2)
                for r in range(k + 1)
            )
            genus_rows.append({
                "n": n, "g": g, "k": k,
                "ratio": mp.nstr(rat, 22),
                "theta_k": mp.nstr(theta_k, 22),
                "target": mp.nstr(target, 22),
                "rel_err": mp.nstr(abs(rat / target - 1), 22),
            })

        results["by_q"][str(q)] = {
            "phi_inf": mp.nstr(pi, 22),
            "p_0_to_4": [mp.nstr(probs[r], 12) for r in range(5)],
            "mu": mp.nstr(mu, 22),
            "var": mp.nstr(var, 22),
            "tv_const": mp.nstr(tv_const, 22),
            "genus_tv_const": mp.nstr(genus_tv_const, 22),
            "theta3": mp.nstr(th3, 22),
            "theta2": mp.nstr(th2, 22),
            "S0": mp.nstr(S0, 12),
            "Cq": mp.nstr(Cq, 10),
            "max_scaled_thm3_err": mp.nstr(max_ratio_err, 10),
            "tv_rows": tv_rows,
            "thm3_grid_count": thm3_grid_count,
            "genus_rows": genus_rows,
        }

    out_path = pathlib.Path(__file__).resolve().parent.parent / "hp_results.json"
    out_text = json.dumps(results, indent=2, sort_keys=True) + "\n"
    if "--check" in sys.argv:
        assert out_path.read_text(encoding="utf-8") == out_text, "hp_results.json drift!"
        print("hp_check.py --check OK")
    else:
        out_path.write_text(out_text, encoding="utf-8")
        print("hp_check.py OK (50-dps mpmath, all assertions passed)")
        for q in ["2", "3", "4", "5"]:
            d = results["by_q"][q]
            print(f"  q={q}: phi_inf={d['phi_inf']} | mu={d['mu']} | var={d['var']} | tv_c={d['tv_const']} | gtv_c={d['genus_tv_const']} | Cq={d['Cq']}")


if __name__ == "__main__":
    main()
