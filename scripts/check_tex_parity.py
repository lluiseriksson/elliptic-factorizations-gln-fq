#!/usr/bin/env python3
"""Parse real LaTeX table cells from paper/main.tex and verify parity with
summary.json and hp_results.json, plus formatting and hygiene checks.
"""

from __future__ import annotations

import json
import pathlib
import re
from decimal import Decimal

ROOT = pathlib.Path(__file__).resolve().parent.parent


def extract_table_rows(tex: str, label: str) -> list[list[str]]:
    idx = tex.find(f"\\label{{{label}}}")
    assert idx != -1, f"Table label {label} not found"
    end = tex.find("\\end{tabular}", idx)
    block = tex[idx:end]
    m = re.search(r"\\midrule(.*?)\\bottomrule", block, re.S)
    assert m is not None, f"Table {label} missing midrule/bottomrule"
    rows = []
    for raw in m.group(1).split("\\\\"):
        line = raw.strip()
        if not line or line.startswith("\\midrule"):
            continue
        cells = [c.strip().strip("$") for c in line.split("&")]
        rows.append(cells)
    return rows


def abs_eq(tex_val: str, json_val: str, abs_tol: Decimal) -> bool:
    return abs(Decimal(tex_val) - Decimal(json_val)) <= abs_tol


def main() -> None:
    tex_path = ROOT / "paper" / "main.tex"
    tex = tex_path.read_text(encoding="utf-8")
    summary = json.loads((ROOT / "summary.json").read_text(encoding="utf-8"))
    hp = json.loads((ROOT / "hp_results.json").read_text(encoding="utf-8"))

    # Hygiene checks
    assert tex.count("\\documentclass") == 1, "Expected single \\documentclass"
    assert "\u2014" not in tex, "Em-dash found in main.tex"
    assert "\u2013" not in tex, "En-dash found in main.tex"
    assert "--" not in tex.replace("--fresh", "").replace("--check", ""), "Double-dash found in main.tex"
    assert "\\author{Lluis Eriksson}" in tex, "Author must be Lluis Eriksson (no tilde)"
    assert "Llu\u00eds" not in tex, "Tilde found in author name"
    assert re.search(r"\b[0-9a-f]{40}\b", tex) is None, "Hardcoded commit SHA found"
    assert "a_{0,0}(q) = 0" not in tex, "Stale n=1 count a_{0,0}(q) = 0 found"
    assert "c_n(1, 0, 0)" not in tex, "Typo c_n(1, 0, 0) found"
    assert "10 significant digits" not in tex, "Stale 10 significant digits wording found"
    assert "Gelfand" not in tex, "Unsupported Gelfand attribution found"

    tol_10dp = Decimal("5.01e-11")
    tol_8dp = Decimal("5.01e-9")

    # Check Table 1: tab:constants (10 d.p.)
    t1 = extract_table_rows(tex, "tab:constants")
    assert len(t1) == 4
    for row in t1:
        assert len(row) == 7
        q = row[0]
        d = hp["by_q"][q]
        assert abs_eq(row[1], d["phi_inf"], tol_10dp), f"tab:constants phi_inf q={q}: {row[1]} vs {d['phi_inf']}"
        assert abs_eq(row[2], d["mu"], tol_10dp), f"tab:constants mu q={q}: {row[2]} vs {d['mu']}"
        assert abs_eq(row[3], d["var"], tol_10dp), f"tab:constants var q={q}: {row[3]} vs {d['var']}"
        assert abs_eq(row[4], d["tv_const"], tol_10dp), f"tab:constants tv_const q={q}: {row[4]} vs {d['tv_const']}"
        assert abs_eq(row[5], d["theta3"], tol_10dp), f"tab:constants theta3 q={q}: {row[5]} vs {d['theta3']}"
        assert abs_eq(row[6], d["theta2"], tol_10dp), f"tab:constants theta2 q={q}: {row[6]} vs {d['theta2']}"

    # Check Table 2: tab:tv (10 d.p.)
    m2 = re.search(
        r"\\label\{tab:tv\}.*?\\midrule(.*?)\\midrule(.*?)\\bottomrule",
        tex,
        re.S,
    )
    assert m2 is not None
    tv_rows = [
        [c.strip().strip("$") for c in raw.strip().split("&")]
        for raw in m2.group(1).split("\\\\")
        if raw.strip()
    ]
    assert len(tv_rows) == 5
    for i, row in enumerate(tv_rows):
        n_str = row[0]
        for j, q in enumerate(["2", "3", "4"], start=1):
            rec = hp["by_q"][q]["tv_rows"][i]
            assert str(rec["n"]) == n_str
            assert abs_eq(row[j], rec["qn_d_tv"], tol_10dp), f"tab:tv n={n_str} q={q}: {row[j]} vs {rec['qn_d_tv']}"
    lim_row = [c.strip().strip("$") for c in m2.group(2).strip().rstrip("\\").split("&")]
    for j, q in enumerate(["2", "3", "4"], start=1):
        assert abs_eq(lim_row[j], hp["by_q"][q]["tv_const"], tol_10dp), f"tab:tv limit q={q}"

    # Check Table 3: tab:theta (7 columns: n, g, k, ratio, theta_k, target, rel_err)
    t3 = extract_table_rows(tex, "tab:theta")
    q2_g = hp["by_q"]["2"]["genus_rows"]
    assert len(t3) == len(q2_g)
    for row, rec in zip(t3, q2_g):
        assert len(row) == 7, f"tab:theta expected 7 cols, got {len(row)}: {row}"
        assert int(row[0]) == rec["n"]
        assert int(row[1]) == rec["g"]
        assert int(row[2]) == rec["k"]
        assert abs_eq(row[3], rec["ratio"], tol_10dp), f"tab:theta ratio {rec}: {row[3]} vs {rec['ratio']}"
        assert abs_eq(row[4], rec["theta_k"], tol_10dp), f"tab:theta theta_k {rec}: {row[4]} vs {rec['theta_k']}"
        assert abs_eq(row[5], rec["target"], tol_10dp), f"tab:theta target {rec}: {row[5]} vs {rec['target']}"
        assert abs_eq(row[6], rec["rel_err"], tol_8dp), f"tab:theta rel_err {rec}: {row[6]} vs {rec['rel_err']}"

    # Check key counts mentioned in Appendix A match summary.json and hp_results.json
    assert f"across {summary['theorem1_vs_lm_pairs']} $(q, n, r, s)$ tuples" in tex
    assert f"{summary['genus0_checks']} genus-$0$ checks" in tex
    assert f"{summary['cn_monotonicity_and_bound_checks']} total coefficient checks" in tex
    assert f"{summary['cn_u_eq_0']} tuples with $u = 0$" in tex
    assert f"{summary['cn_u_ge_1']} tuples with $u \\ge 1$" in tex
    assert f"{summary['cn_tu_ge_1']} tuples with $t, u \\ge 1$" in tex
    assert f"across {summary['general_qmom_checks']} $(q, n, m, k)$ tuples" in tex
    total_grid = sum(hp["by_q"][q]["thm3_grid_count"] for q in hp["by_q"])
    assert total_grid == 1056
    assert f"all {total_grid} admissible tuples" in tex
    assert "executes 29 tests with zero warnings" in tex
    assert "c_1(0, 0) = 1" in tex

    print(
        f"check_tex_parity.py OK (3 tables @ 10/8 d.p., hygiene, zero dashes, "
        f"counts {summary['cn_monotonicity_and_bound_checks']}/{summary['cn_u_eq_0']}/"
        f"{summary['cn_u_ge_1']}/{summary['cn_tu_ge_1']}/{summary['general_qmom_checks']}/{total_grid}, 29 tests)"
    )


if __name__ == "__main__":
    main()
