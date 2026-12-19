"""pytest -W error suite verifying all exact and high-precision claims."""

from __future__ import annotations

import json
import pathlib
import sys
from fractions import Fraction

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import verify_zero_float as vzf


def test_ast_purity() -> None:
    assert vzf.ast_audit(ROOT / "scripts" / "verify_zero_float.py") == (0, 0, 0)


def test_summary_json_reproducible_and_float_free() -> None:
    data = json.loads((ROOT / "summary.json").read_text(encoding="utf-8"))

    def assert_no_float(obj) -> None:
        assert not isinstance(obj, float), f"found float: {obj}"
        if isinstance(obj, dict):
            for v in obj.values():
                assert_no_float(v)
        elif isinstance(obj, list):
            for v in obj:
                assert_no_float(v)

    assert_no_float(data)
    assert data["ast_audit"] == [0, 0, 0]
    assert data["symbolic_identities_verified"] == 5
    assert data["theorem1_vs_lm_pairs"] == 401
    assert data["genus0_checks"] == 122
    assert data["cn_monotonicity_and_bound_checks"] == 1716


@pytest.mark.parametrize("q,n", [(2, 2), (2, 3), (2, 5), (3, 1), (3, 2), (3, 4), (4, 3), (5, 2)])
def test_theorem1_matches_lm_and_sums_to_one(q: int, n: int) -> None:
    total = Fraction(0, 1)
    for r in range(n + 1):
        for s in range(n + 1 - r):
            v1 = vzf.theorem1_prob(n, q, r, s)
            v2 = vzf.lm_theorem_1_2_prob(n, q, r, s)
            assert v1 == v2
            assert v1 >= 0
            total += v1
    assert total == 1


@pytest.mark.parametrize("q,n,r", [(2, 2, 1), (2, 4, 2), (2, 6, 3), (3, 3, 1), (3, 5, 2), (4, 4, 2)])
def test_genus0_exact_formula(q: int, n: int, r: int) -> None:
    s = n - r
    G = vzf.gl_order(n, q)
    a = vzf.theorem1_prob(n, q, r, s) * G
    assert a.denominator == 1
    assert a.numerator == (q ** n - 1) * (q ** (2 * r * s - n))


def test_gl1_f2_no_regular_elliptic() -> None:
    # Sanity check documenting the explicit domain hypothesis: n >= 2, or n = 1 and q >= 3.
    assert vzf.theorem1_prob(1, 2, 0, 0) == Fraction(-1, 1)
    assert vzf.theorem1_prob(1, 3, 0, 0) == Fraction(0, 1)
    assert vzf.theorem1_prob(1, 3, 0, 1) == Fraction(1, 2)
    assert vzf.theorem1_prob(1, 3, 1, 0) == Fraction(1, 2)


@pytest.mark.parametrize("q,n", [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)])
def test_exact_covariance_formula(q: int, n: int) -> None:
    er = sum(
        vzf.theorem1_prob(n, q, r, s) * (q ** r)
        for r in range(n + 1)
        for s in range(n + 1 - r)
    )
    ers = sum(
        vzf.theorem1_prob(n, q, r, s) * (q ** (r + s))
        for r in range(n + 1)
        for s in range(n + 1 - r)
    )
    assert er == 2
    assert ers - 4 == Fraction(-(q - 1), q ** n - q)


def test_cn_monotonicity_and_bound() -> None:
    for q in [2, 3, 4]:
        for n in range(2, 10):
            for t in range(1, n):
                for u in range(1, min(n, n - t + 1)):
                    c = vzf.cn_exact(n, q, t, u)
                    assert 0 < c <= vzf.cn_exact(n, q, t, u - 1) <= 1
                    bd = Fraction(q * (q ** t - 1) * (q ** u - 1), ((q - 1) ** 2) * (q ** n))
                    assert 1 - c <= bd


def test_superchar_obstructions() -> None:
    data = json.loads((ROOT / "summary.json").read_text(encoding="utf-8"))
    assert data["superchar_gl2"]["2"]["z1sq_on_K0"] == [3]
    assert 12 in data["superchar_gl2"]["3"]["z1sq_on_K0"]
    assert 8 in data["superchar_gl2"]["3"]["z1sq_on_K0"]
    assert 30 in data["superchar_gl2"]["5"]["z1sq_on_K0"]
    assert 24 in data["superchar_gl2"]["5"]["z1sq_on_K0"]
    for key, p in [("GL3_F2", 2), ("GL3_F3", 3), ("GL3_F5", 5), ("GL4_F2", 2)]:
        assert data["superchar_gln"][key]["c2_plus_I"] == p * p - 1
        assert data["superchar_gln"][key]["J3_plus_I"] == p * p
    for p in [2, 3, 5, 7]:
        assert data["j3_param_counts"][str(p)] == p * p


def test_hp_results_present_and_consistent() -> None:
    hp = json.loads((ROOT / "hp_results.json").read_text(encoding="utf-8"))
    assert hp["dps"] == 50
    for q in ["2", "3", "4", "5"]:
        d = hp["by_q"][q]
        assert float(d["max_scaled_thm3_err"]) <= float(d["Cq"])
        assert float(d["tv_const"]) > 0
        assert float(d["theta3"]) > 1
        assert float(d["theta2"]) > 0


def test_n1_exact_counts() -> None:
    data = json.loads((ROOT / "summary.json").read_text(encoding="utf-8"))
    for q in [3, 4, 5, 7]:
        rec = data["n1_checks"][str(q)]
        assert rec == {"a00": q - 3, "a01": 1, "a10": 1}
        assert vzf.cn_exact(1, q, 0, 0) == 1


def test_cn_split_counts_and_general_qmom() -> None:
    data = json.loads((ROOT / "summary.json").read_text(encoding="utf-8"))
    assert data["cn_u_eq_0"] == 308
    assert data["cn_u_ge_1"] == 1408
    assert data["cn_tu_ge_1"] == 1144
    assert data["cn_u_eq_0"] + data["cn_u_ge_1"] == data["cn_monotonicity_and_bound_checks"] == 1716
    assert data["general_qmom_checks"] == 324


def test_thm3_grid_count_and_boundary_extension() -> None:
    hp = json.loads((ROOT / "hp_results.json").read_text(encoding="utf-8"))
    assert sum(hp["by_q"][q]["thm3_grid_count"] for q in ["2", "3", "4", "5"]) == 1056
    # Global boundary term B_{n,q}(r,s) = 1_{s=0} w_r(n) + 1_{r=0} w_s(n) vanishes for r+s > n
    assert vzf.wr_coeff(5, 3, 2) == 0
    assert vzf.wr_coeff(4, 3, 3) == 0
