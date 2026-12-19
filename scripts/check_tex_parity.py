"""Verify verbatim parity between paper/main.tex tables, Lean AuditAxioms output,
and exact verification outputs.

Parses ACTUAL LaTeX table cells in paper/main.tex (no hardcoded mirrors).
Checks:
1. No em-dash, en-dash, or double-hyphen in paper/main.tex.
2. Author name is 'Lluis Eriksson' (no tilde).
3. Table `tab:lean` matches every line of lean/audit_axioms.log verbatim.
4. Table `tab:p7` matches verify_zero_float.verify_p7_transitions() row-for-row.
5. No hardcoded 40-hex commit SHA in paper/main.tex.
6. Exactly one \\documentclass in paper/main.tex.
"""

from __future__ import annotations

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "paper" / "main.tex"
AUDIT_LOG = ROOT / "lean" / "audit_axioms.log"

sys.path.insert(0, str(ROOT / "scripts"))
import verify_zero_float as vzf  # noqa: E402


def parse_tabular_rows(tex: str, label: str) -> list[list[str]]:
    pat = re.compile(
        r"\\label\{" + re.escape(label) + r"\}.*?\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule",
        re.S,
    )
    m = pat.search(tex)
    assert m is not None, f"Could not find table with label {label}"
    body = m.group(1)
    rows: list[list[str]] = []
    for raw_line in body.splitlines():
        line = raw_line.strip()
        if not line or not line.endswith(r"\\"):
            continue
        cells = [c.strip() for c in line[:-2].split("&")]
        rows.append(cells)
    return rows


def clean_tex(s: str) -> str:
    s = s.replace(r"\texttt{", "").replace("}", "")
    s = s.replace(r"\_", "_")
    return s.strip()


def parse_audit_log(text: str) -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    pat1 = re.compile(r"^'([^']+)' depends on axioms: (\[[^\]]+\])$")
    pat2 = re.compile(r"^'([^']+)' (does not depend on any axioms)$")
    for line in text.splitlines():
        s = line.strip()
        m1 = pat1.match(s)
        if m1:
            out.append((m1.group(1), m1.group(2)))
            continue
        m2 = pat2.match(s)
        if m2:
            out.append((m2.group(1), m2.group(2)))
    return out


def main() -> None:
    tex = TEX.read_text(encoding="utf-8")
    assert tex.count(r"\documentclass") == 1, "Expected exactly one \\documentclass"
    assert "Lluis Eriksson" in tex
    assert "Lluís" not in tex
    assert "—" not in tex, "Found em-dash"
    assert "–" not in tex, "Found en-dash"
    # Check for '--' outside Lean CLI flag '--fresh'
    stripped_cli = tex.replace("--fresh", "")
    assert "--" not in stripped_cli, "Found '--' in paper/main.tex"
    assert not re.search(r"\b[0-9a-f]{40}\b", tex), "Found hardcoded 40-hex commit SHA"

    # Check Lean table verbatim parity
    audit_entries = parse_audit_log(AUDIT_LOG.read_text(encoding="utf-8"))
    lean_rows = parse_tabular_rows(tex, "tab:lean")
    tex_lean = [(clean_tex(r[0]), clean_tex(r[1])) for r in lean_rows]
    assert len(audit_entries) == 24, f"Expected 24 audit entries, got {len(audit_entries)}"
    assert tex_lean == audit_entries, f"Lean table mismatch!\n{tex_lean}\nvs\n{audit_entries}"

    # Check P_7 table row-for-row parity
    p7_rows = parse_tabular_rows(tex, "tab:p7")
    p7_computed = vzf.verify_p7_transitions()
    assert len(p7_rows) == len(p7_computed), (len(p7_rows), len(p7_computed))
    for row, (kv, nverts, nfacets, fsizes) in zip(p7_rows, p7_computed):
        assert int(row[0]) == kv, (row, kv)
        assert int(row[1]) == nverts, (row, nverts)
        assert int(row[2]) == nfacets, (row, nfacets)
        hist_str = row[3].strip().strip("$").replace(" ", "")
        exp_str = "[" + ",".join(str(x) for x in fsizes) + "]"
        assert hist_str == exp_str, (hist_str, exp_str)

    print(f"TEX_PARITY_OK lean_rows={len(tex_lean)} p7_rows={len(p7_rows)}")


if __name__ == "__main__":
    main()
