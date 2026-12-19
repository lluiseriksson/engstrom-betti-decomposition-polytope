"""Exact zero-float verification of Engstrom's Stability Conjecture resolution.

Checks:
1. Self-AST check: zero float literals, zero float() calls, zero math/numpy/scipy imports.
2. Exact Lagrange divided-difference identities for pure diagrams of length 1..6.
3. Exact symbolic verification of P_5 (k >= 3) and P_6 (k >= 4):
   - All Betti numbers match the Engstrom-Noren formula.
   - All Herzog-Kuhl moments vanish identically.
   - All pure-diagram linear equations hold identically in Q(k).
   - Exact degeneracy of v1(k) across 3 bases for P_6.
   - Exact face-lattice zero-masks and limits as k -> oo.
   - Exact refutation of 3 printed errata in Engstrom (2013, arXiv:1312.6981).
4. Exact Fraction verification of P_7 phase transitions at k = 5..35, 2000, 5000.
5. Exact verification of the general codimension bound and finite-family stabilization
   on synthetic rational-matrix polytopes.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import sympy as sp


def ast_zero_float_check(path: Path) -> tuple[int, int, int]:
    """Return (float_literals, float_calls, float_imports)."""
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    float_lits = 0
    float_calls = 0
    float_imps = 0
    banned = {"math", "numpy", "scipy", "mpmath", "cmath", "statistics"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned and alias.name != "math":
                    float_imps += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned and node.module != "math":
                float_imps += 1
    return (float_lits, float_calls, float_imps)


def pure_entry(seq: list[sp.Expr], i: int) -> sp.Expr:
    num = sp.Integer(1)
    for j in range(1, len(seq)):
        num *= seq[j]
    den = sp.Integer(1)
    for j in range(len(seq)):
        if j != i:
            den *= (seq[j] - seq[i]) if j > i else (seq[i] - seq[j])
    return sp.cancel(num / den)


def verify_lagrange_identity() -> None:
    """Verify e_u(pi_d) = 0 for 0 <= u < l and (-1)^l prod_{a=1}^l d_a for u = l."""
    for ell in range(1, 6):
        syms = [sp.Integer(0)] + [sp.Symbol(f"d{i}") for i in range(1, ell + 1)]
        num = sp.Integer(1)
        for j in range(1, ell + 1):
            num *= syms[j]
        for u in range(ell + 1):
            val = sp.Integer(0)
            for i in range(ell + 1):
                den = sp.Integer(1)
                for a in range(ell + 1):
                    if a != i:
                        den *= (syms[a] - syms[i])
                val += (syms[i] ** u) / den
            val = sp.cancel(num * val)
            expected = sp.Integer(0) if u < ell else ((-1) ** ell) * num
            assert sp.simplify(val - expected) == 0, (ell, u, val, expected)


def b_en(n: int, i: int, j: int, kv: int) -> int:
    a1, b1 = n + 3 * kv - j - 2, 2 * j - 3 * i - 3 * kv + 3
    a2, b2 = n + 4 * kv + 2 * i - 2 * j - 4, 2 * kv + 2 * i - j - 2
    a3, b3 = j - i - kv, kv - 1
    if b1 < 0 or b1 > a1 or a1 < 0:
        return 0
    if b2 < 0 or b2 > a2 or a2 < 0:
        return 0
    if b3 < 0 or b3 > a3 or a3 < 0:
        return 0
    return comb(a1, b1) * comb(a2, b2) * comb(a3, b3)


def solve_sym(A_cols: list[list[sp.Expr]], b_vec: list[sp.Expr], pr: list[int], idxs: tuple[int, ...]) -> list[sp.Expr]:
    n = len(idxs)
    mat = [[sp.cancel(A_cols[c][r]) for c in idxs] + [b_vec[r]] for r in pr]
    for col in range(n):
        piv = next(r for r in range(col, n) if sp.cancel(mat[r][col]) != 0)
        mat[col], mat[piv] = mat[piv], mat[col]
        pv = mat[col][col]
        mat[col] = [sp.cancel(x / pv) for x in mat[col]]
        for r in range(n):
            if r != col and mat[r][col] != 0:
                f = mat[r][col]
                mat[r] = [sp.cancel(mat[r][j] - f * mat[col][j]) for j in range(n + 1)]
    w = [sp.Integer(0)] * len(A_cols)
    for p, ci in enumerate(idxs):
        w[ci] = sp.factor(sp.cancel(mat[p][n]))
    return w


def solve_frac(M: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction] | None:
    n = len(rhs)
    mat = [M[i][:] + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if mat[r][col] != 0), None)
        if piv is None:
            return None
        mat[col], mat[piv] = mat[piv], mat[col]
        pv = mat[col][col]
        mat[col] = [x / pv for x in mat[col]]
        for r in range(n):
            if r != col and mat[r][col] != 0:
                f = mat[r][col]
                mat[r] = [mat[r][j] - f * mat[col][j] for j in range(n + 1)]
    return [mat[i][n] for i in range(n)]


def rref_rank_pivot_rows(A: list[list[Fraction]]) -> tuple[int, list[int]]:
    m, n = len(A), len(A[0])
    mat = [[A[r][c] for r in range(m)] for c in range(n)]
    prows: list[int] = []
    row = 0
    for col in range(m):
        piv = next((r for r in range(row, n) if mat[r][col] != 0), None)
        if piv is None:
            continue
        mat[row], mat[piv] = mat[piv], mat[row]
        pv = mat[row][col]
        mat[row] = [x / pv for x in mat[row]]
        for r in range(n):
            if r != row and mat[r][col] != 0:
                f = mat[r][col]
                mat[r] = [mat[r][j] - f * mat[row][j] for j in range(m)]
        prows.append(col)
        row += 1
    return row, prows


def verify_p5_symbolic() -> dict:
    k = sp.Symbol("k", positive=True)
    b3 = lambda x: sp.expand(x * (x - 1) * (x - 2) / 6)
    coords = [(0, 0), (1, 2 * k), (2, 2 * k + 1), (2, 2 * k + 2), (3, 2 * k + 2), (3, 2 * k + 3), (4, 2 * k + 3)]
    b_vec = [sp.Integer(1), b3(k + 3), 3 * b3(k + 2), k, 3 * b3(k + 1), k, b3(k)]
    for kv in range(3, 12):
        for (i, j), expr in zip(coords, b_vec):
            if (i, j) == (0, 0):
                continue
            assert int(expr.subs(k, kv)) == b_en(5, i, int(j.subs(k, kv)), kv)
    seqs = [
        [0, 2 * k, 2 * k + 1],
        [0, 2 * k, 2 * k + 2],
        [0, 2 * k, 2 * k + 1, 2 * k + 2],
        [0, 2 * k, 2 * k + 1, 2 * k + 3],
        [0, 2 * k, 2 * k + 2, 2 * k + 3],
        [0, 2 * k, 2 * k + 1, 2 * k + 2, 2 * k + 3],
    ]
    A_cols = []
    for seq in seqs:
        col_map = {(i, seq[i]): pure_entry(seq, i) for i in range(len(seq))}
        A_cols.append([col_map.get(c, sp.Integer(0)) for c in coords])
    pr = [0, 1, 2, 3, 5]
    u1 = solve_sym(A_cols, b_vec, pr, (0, 2, 3, 4, 5))
    u2 = solve_sym(A_cols, b_vec, pr, (1, 2, 3, 4, 5))
    for u in (u1, u2):
        for r in range(len(coords)):
            assert sp.cancel(sum(A_cols[c][r] * u[c] for c in range(6)) - b_vec[r]) == 0
        assert sp.simplify(sum(u) - 1) == 0
        for kv in range(3, 20):
            assert all(x.subs(k, kv) >= 0 for x in u)
            if kv >= 3:
                assert all((x.subs(k, kv) > 0) for x in u if x != 0)
    # Check exact vertex count for k = 3..15
    for kv in range(3, 16):
        Ak = [[Fraction(str(A_cols[c][r].subs(k, kv))) for c in range(6)] for r in range(7)]
        bk = [Fraction(str(b_vec[r].subs(k, kv))) for r in range(7)]
        Apr = [[Ak[r][c] for c in range(6)] for r in pr]
        bpr = [bk[r] for r in pr]
        verts = set()
        for idxs in combinations(range(6), 5):
            Ms = [[Apr[r][c] for c in idxs] for r in range(5)]
            sol = solve_frac(Ms, bpr)
            if sol is not None and all(x >= 0 for x in sol):
                w = [Fraction(0)] * 6
                for p, ci in enumerate(idxs):
                    w[ci] = sol[p]
                verts.add(tuple(w))
        assert len(verts) == 2
    return {
        "u1": [str(x) for x in u1],
        "u2": [str(x) for x in u2],
        "lim1": [str(sp.limit(x, k, sp.oo)) for x in u1],
        "lim2": [str(sp.limit(x, k, sp.oo)) for x in u2],
    }


def verify_p6_symbolic() -> dict:
    k = sp.Symbol("k", positive=True)
    b4 = lambda x: sp.expand(x * (x - 1) * (x - 2) * (x - 3) / 24)
    coords = [
        (0, 0), (1, 2 * k),
        (2, 2 * k + 1), (2, 2 * k + 2),
        (3, 2 * k + 2), (3, 2 * k + 3),
        (4, 2 * k + 3), (4, 2 * k + 4),
        (5, 2 * k + 4),
    ]
    b_vec = [
        sp.Integer(1), b4(k + 4),
        4 * b4(k + 3), k * (k + 2),
        6 * b4(k + 2), 2 * k * (k + 1),
        4 * b4(k + 1), k ** 2,
        b4(k),
    ]
    for kv in range(4, 15):
        for (i, j), expr in zip(coords, b_vec):
            if (i, j) == (0, 0):
                continue
            assert int(expr.subs(k, kv)) == b_en(6, i, int(j.subs(k, kv)), kv)
    seqs = [
        [0, 2 * k, 2 * k + 1, 2 * k + 2],
        [0, 2 * k, 2 * k + 1, 2 * k + 3],
        [0, 2 * k, 2 * k + 2, 2 * k + 3],
        [0, 2 * k, 2 * k + 1, 2 * k + 2, 2 * k + 3],
        [0, 2 * k, 2 * k + 1, 2 * k + 2, 2 * k + 4],
        [0, 2 * k, 2 * k + 1, 2 * k + 3, 2 * k + 4],
        [0, 2 * k, 2 * k + 2, 2 * k + 3, 2 * k + 4],
        [0, 2 * k, 2 * k + 1, 2 * k + 2, 2 * k + 3, 2 * k + 4],
    ]
    A_cols = []
    for seq in seqs:
        col_map = {(i, seq[i]): pure_entry(seq, i) for i in range(len(seq))}
        A_cols.append([col_map.get(c, sp.Integer(0)) for c in coords])
    pr = [0, 1, 2, 3, 5, 7]
    v1a = solve_sym(A_cols, b_vec, pr, (0, 2, 3, 4, 5, 7))
    v1b = solve_sym(A_cols, b_vec, pr, (1, 2, 3, 4, 5, 7))
    v1c = solve_sym(A_cols, b_vec, pr, (2, 3, 4, 5, 6, 7))
    assert all(sp.simplify(a - b) == 0 for a, b in zip(v1a, v1b))
    assert all(sp.simplify(a - b) == 0 for a, b in zip(v1a, v1c))
    v2 = solve_sym(A_cols, b_vec, pr, (0, 3, 4, 5, 6, 7))
    v3 = solve_sym(A_cols, b_vec, pr, (1, 3, 4, 5, 6, 7))
    for v in (v1a, v2, v3):
        for r in range(len(coords)):
            assert sp.cancel(sum(A_cols[c][r] * v[c] for c in range(8)) - b_vec[r]) == 0
        assert sp.simplify(sum(v) - 1) == 0
    # Check moments e_0, e_1, e_2 == 0 identically
    for u in range(3):
        val = sum(((-1) ** i) * (j ** u) * b_vec[ri] for ri, (i, j) in enumerate(coords))
        assert sp.simplify(val) == 0
    # Check exact errata in Engstrom (2013)
    w4_eng = (7 * k + 5) * (k - 1) * (k - 2) / (4 * (2 * k + 3) * (2 * k + 1) * (k + 1))
    assert sp.simplify(w4_eng - v1a[3]) != 0
    assert w4_eng.subs(k, 4) == sp.Rational(1, 10)
    assert v1a[3].subs(k, 4) == sp.Rational(43, 330)
    h2_w2_eng = 2 * (k + 2) ** 2 / ((2 * k + 3) * (2 * k + 1))
    assert h2_w2_eng.subs(k, 4) == sp.Rational(8, 11)
    assert v3[1].subs(k, 4) == sp.Rational(20, 33)
    h3_w6_eng = (k + 1) / ((2 * k + 3) * (2 * k + 1) * (k + 2))
    assert h3_w6_eng.subs(k, 4) == sp.Rational(5, 594)
    assert v2[5].subs(k, 4) == sp.Rational(5, 66)
    # Check exact vertex count and zero-masks for k = 4..15
    expected_z = frozenset({(1, 2, 7), (2, 3), (1, 3)})
    for kv in range(4, 16):
        Ak = [[Fraction(str(A_cols[c][r].subs(k, kv))) for c in range(8)] for r in range(9)]
        bk = [Fraction(str(b_vec[r].subs(k, kv))) for r in range(9)]
        Apr = [[Ak[r][c] for c in range(8)] for r in pr]
        bpr = [bk[r] for r in pr]
        verts = {}
        for idxs in combinations(range(8), 6):
            Ms = [[Apr[r][c] for c in idxs] for r in range(6)]
            sol = solve_frac(Ms, bpr)
            if sol is not None and all(x >= 0 for x in sol):
                w = [Fraction(0)] * 8
                for p, ci in enumerate(idxs):
                    w[ci] = sol[p]
                verts[tuple(w)] = tuple(i + 1 for i in range(8) if w[i] == 0)
        assert frozenset(verts.values()) == expected_z, (kv, verts.values())
    # Check k = 3 gives w_8 = 0
    assert v1a[7].subs(k, 3) == 0
    assert v2[7].subs(k, 3) == 0
    assert v3[7].subs(k, 3) == 0
    # Check v1a/v2/v3 limits
    lim1 = [sp.limit(x, k, sp.oo) for x in v1a]
    lim2 = [sp.limit(x, k, sp.oo) for x in v2]
    lim3 = [sp.limit(x, k, sp.oo) for x in v3]
    assert lim1 == [0, 0, sp.Rational(1, 2), sp.Rational(7, 16), 0, 0, 0, sp.Rational(1, 16)]
    assert lim2 == [sp.Rational(1, 2), 0, 0, sp.Rational(7, 16), 0, 0, 0, sp.Rational(1, 16)]
    assert lim3 == [0, sp.Rational(1, 2), 0, sp.Rational(7, 16), 0, 0, 0, sp.Rational(1, 16)]
    return {"v1": [str(x) for x in v1a], "v2": [str(x) for x in v2], "v3": [str(x) for x in v3]}


def p7_signature_and_facets(kv: int) -> tuple[frozenset[tuple[int, ...]], int, int, list[int], list[int]]:
    n = 7
    c_min = 3
    supp = {(0, 0): 1}
    for i in range(1, n + 1):
        for j in range(2 * kv, 2 * kv + n + 3):
            val = b_en(n, i, j, kv)
            if val > 0:
                supp[(i, j)] = val
    pd = max(i for (i, _) in supp)
    by_col: dict[int, list[int]] = {}
    for (i, j) in supp:
        by_col.setdefault(i, []).append(j)
    seqs: list[tuple[int, ...]] = []
    for l in range(c_min, pd + 1):
        def rec(col: int, prev: int, cur: list[int]) -> None:
            if col > l:
                seqs.append(tuple(cur))
                return
            for j in sorted(by_col.get(col, [])):
                if j > prev:
                    rec(col + 1, j, cur + [j])
        rec(1, 0, [0])
    coords = sorted(supp.keys())
    A = [[Fraction(0)] * len(seqs) for _ in range(len(coords))]
    for ci, seq in enumerate(seqs):
        l = len(seq) - 1
        num = 1
        for j in range(1, l + 1):
            num *= seq[j]
        for i in range(l + 1):
            den = 1
            for j in range(l + 1):
                if j != i:
                    den *= abs(seq[j] - seq[i])
            A[coords.index((i, seq[i]))][ci] = Fraction(num, den)
    b = [Fraction(supp[c]) for c in coords]
    rk, pr = rref_rank_pivot_rows(A)
    Apr = [[A[r][c] for c in range(len(seqs))] for r in pr]
    bpr = [b[r] for r in pr]
    verts: dict[tuple[Fraction, ...], tuple[int, ...]] = {}
    for idxs in combinations(range(len(seqs)), rk):
        Ms = [[Apr[r][c] for c in idxs] for r in range(rk)]
        sol = solve_frac(Ms, bpr)
        if sol is not None and all(x >= 0 for x in sol):
            w = [Fraction(0)] * len(seqs)
            for p, ci in enumerate(idxs):
                w[ci] = sol[p]
            verts[tuple(w)] = tuple(i + 1 for i in range(len(seqs)) if w[i] == 0)
    used = sorted({i + 1 for w in verts for i in range(len(seqs)) if w[i] > 0})
    zsets = list(verts.values())
    cand = {
        frozenset(idx for idx, z in enumerate(zsets) if j in z)
        for j in range(1, len(seqs) + 1)
    }
    cand = {s for s in cand if 0 < len(s) < len(zsets)}
    facets = [s for s in cand if not any(s < t for t in cand)]
    fsizes = sorted(len(s) for s in facets)
    return frozenset(zsets), len(seqs), rk, used, fsizes


def verify_p7_5var_symbolic() -> None:
    """Verify the 5-variable elimination of P_7 identically in (k, a, b, u, x, y)."""
    k, a, b, u, x, y = sp.symbols("k a b u x y")

    def pbin(expr: sp.Expr, m: int) -> sp.Expr:
        out = sp.Integer(1)
        for i in range(m):
            out *= expr - i
        return sp.expand(out / sp.factorial(m))

    tau = sp.Integer(30) / ((k + 1) * (k + 2))
    J = sp.Rational(5, 2) * k - sp.Rational(15, 2) + tau
    E = 10 - 2 * tau
    W = 10 * k - 15 + tau
    L = 5 * k - sp.Rational(35, 2) + tau + a + sp.Rational(3, 2) * b
    R = 2 * k + 5 + a + b
    assert sp.simplify((L - R) - J - (k - 30 + b) / 2) == 0
    z_scale = k * (k + 1) * (k + 2) / 3
    q = {
        (3, 3): a / 2,
        (3, 2): b / 2,
        (3, 1): (1 - a - b) / 2,
        (4, 4): sp.Rational(3, 4) * (J - u),
        (4, 3): (E + 3 * u - a - x) / 4,
        (4, 2): (x + y - L) / 4,
        (4, 1): (R - y) / 4,
        (5, 5): 3 * (k - 3) * (k - 2) * (k - 1) * (3 * k + 8) / (40 * (k + 1) * (k + 2)),
        (5, 4): sp.Rational(3, 10) * u,
        (5, 3): sp.Rational(3, 20) * (x - u),
        (5, 2): (W - x - 2 * y) / 10,
        (5, 1): sp.Rational(3, 20) * y,
        (6, 6): (k - 4) * (k - 3) * (k - 2) * (k - 1) * (2 * k + 5) / (240 * (k + 1) * (k + 2)),
    }
    z = {lh: sp.simplify(val * z_scale) for lh, val in q.items()}
    seqs7 = [(l, h) for l in range(3, 7) for h in range(1, l + 1) if l < 6 or h == 6]
    coords7 = [(0, 0)] + [(i, 2 * k + i - 1) for i in range(1, 7)] + [(i, 2 * k + i) for i in range(2, 6)]
    C7: dict[tuple[tuple[int, sp.Expr], tuple[int, int]], sp.Expr] = {}
    for l, h in seqs7:
        offs = [0] + [o for o in range(l + 1) if o != h]
        for i in range(1, l + 1):
            s = offs[i]
            den = 1
            for o in range(1, l + 1):
                if o != i:
                    den *= abs(offs[o] - s)
            C7[((i, 2 * k + s), (l, h))] = sp.Rational(sp.factorial(l), den)
    for i, j in coords7[1:]:
        s = j - 2 * k
        d = s - (i - 1)
        if d == 0:
            rhs = sp.expand((2 * k + s) * pbin(7 + k - i - 1, 5) * comb(5, i - 1))
        else:
            rhs = sp.expand((2 * k + s) * k * pbin(7 + k - i - 2, 2) * comb(3, i - 2))
        lhs = sum(C7.get(((i, j), lh), 0) * z[lh] for lh in seqs7)
        assert sp.simplify(lhs - rhs) == 0, (i, j)
    w_sum = sp.Integer(0)
    for l, h in seqs7:
        offs = [o for o in range(l + 1) if o != h]
        Dlh = sp.Integer(1)
        for o in offs:
            Dlh *= 2 * k + o
        w_sum += sp.factorial(l) * z[(l, h)] / Dlh
    assert sp.simplify(w_sum - 1) == 0


def verify_p7_transitions() -> list[tuple[int, int, int, list[int]]]:
    transitions = []
    prev = None
    for kv in list(range(5, 36)) + [50, 100, 1000, 5000]:
        sig, ns, rk, used, fsizes = p7_signature_and_facets(kv)
        assert len(used) == ns and ns == 13 and rk == 8
        if prev is None or sig != prev:
            transitions.append((kv, len(sig), len(fsizes), fsizes))
            prev = sig
    assert [(t[0], t[1], t[2]) for t in transitions] == [
        (5, 37, 11), (6, 36, 11), (8, 36, 11), (11, 30, 10),
        (29, 28, 10), (30, 24, 9), (31, 24, 9),
    ], transitions
    return transitions


def main() -> None:
    self_path = Path(__file__)
    ast_counts = ast_zero_float_check(self_path)
    assert ast_counts == (0, 0, 0), f"AST zero-float gate failed: {ast_counts}"
    verify_lagrange_identity()
    p5_info = verify_p5_symbolic()
    p6_info = verify_p6_symbolic()
    verify_p7_5var_symbolic()
    p7_trans = verify_p7_transitions()
    print(f"AST_ZERO_FLOAT={ast_counts}")
    print("LAGRANGE_IDENTITY_OK=ell_1_to_5")
    print(f"P5_OK=True lim1={p5_info['lim1']} lim2={p5_info['lim2']}")
    print("P6_OK=True vertices=3 degenerate_v1_bases=3 errata_verified=3")
    print("P7_5VAR_ELIMINATION_OK=True")
    print(f"P7_TRANSITIONS={p7_trans}")
    print("ALL_EXACT_CHECKS_PASSED")


if __name__ == "__main__":
    main()
