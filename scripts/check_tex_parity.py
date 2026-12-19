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


def approx_eq(tex_val: str, json_val: str, rel_tol: Decimal = Decimal("1e-8")) -> bool:
    a = Decimal(tex_val)
    b = Decimal(json_val)
    if b == 0:
        return a == 0
    return abs(a - b) <= rel_tol * abs(b)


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
    # No hardcoded git commit SHAs (40 hex chars)
    assert re.search(r"\b[0-9a-f]{40}\b", tex) is None, "Hardcoded commit SHA found"

    # Check Table 1: tab:constants
    t1 = extract_table_rows(tex, "tab:constants")
    assert len(t1) == 4
    for row in t1:
        q = row[0]
        d = hp["by_q"][q]
        assert approx_eq(row[1], d["phi_inf"], Decimal("1e-9")), f"tab:constants phi_inf q={q}"
        assert approx_eq(row[2], d["mu"], Decimal("1e-9")), f"tab:constants mu q={q}"
        assert approx_eq(row[3], d["var"], Decimal("1e-9")), f"tab:constants var q={q}"
        assert approx_eq(row[4], d["tv_const"], Decimal("1e-9")), f"tab:constants tv_const q={q}"
        assert approx_eq(row[5], d["theta3"], Decimal("1e-9")), f"tab:constants theta3 q={q}"
        assert approx_eq(row[6], d["theta2"], Decimal("1e-9")), f"tab:constants theta2 q={q}"

    # Check Table 2: tab:tv
    t2 = extract_table_rows(tex, "tab:tv")
    data_rows = [r for r in t2 if r[0] != "Limit"]
    # Also handle Limit row after second midrule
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
            assert approx_eq(row[j], rec["qn_d_tv"], Decimal("1e-8")), f"tab:tv n={n_str} q={q}: {row[j]} vs {rec['qn_d_tv']}"
    lim_row = [c.strip().strip("$") for c in m2.group(2).strip().rstrip("\\").split("&")]
    for j, q in enumerate(["2", "3", "4"], start=1):
        assert approx_eq(lim_row[j], hp["by_q"][q]["tv_const"], Decimal("1e-9"))

    # Check Table 3: tab:theta (q=2)
    t3 = extract_table_rows(tex, "tab:theta")
    q2_g = hp["by_q"]["2"]["genus_rows"]
    assert len(t3) == len(q2_g)
    for row, rec in zip(t3, q2_g):
        assert int(row[0]) == rec["n"]
        assert int(row[1]) == rec["g"]
        assert int(row[2]) == rec["k"]
        assert approx_eq(row[3], rec["ratio"], Decimal("1e-8")), f"tab:theta ratio {rec}: {row[3]} vs {rec['ratio']}"
        assert approx_eq(row[4], rec["target"], Decimal("1e-9")), f"tab:theta target {rec}"
        assert approx_eq(row[5], rec["rel_err"], Decimal("1e-5")), f"tab:theta rel_err {rec}: {row[5]} vs {rec['rel_err']}"

    # Check key counts mentioned in Appendix A match summary.json
    assert f"across {summary['theorem1_vs_lm_pairs']} $(q, n, r, s)$ tuples" in tex
    assert f"{summary['genus0_checks']} genus-$0$ checks" in tex
    assert f"{summary['cn_monotonicity_and_bound_checks']} exact checks" in tex

    print("check_tex_parity.py OK (all 3 tables, hygiene, zero dashes, counts verified)")


if __name__ == "__main__":
    main()
