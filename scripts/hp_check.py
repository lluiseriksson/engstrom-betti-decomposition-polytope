"""High-precision numerical cross-check (50 decimal digits) via mpmath.

NOTE: This script is an independent high-precision numerical cross-check only.
It does NOT prove exactness; exact symbolic/rational proofs are in
scripts/verify_zero_float.py and lean/EngstromStability.lean.
"""

from __future__ import annotations

import mpmath as mp
from math import comb

mp.mp.dps = 50


def b_en(n: int, i: int, j: int, kv: int) -> mp.mpf:
    a1, b1 = n + 3 * kv - j - 2, 2 * j - 3 * i - 3 * kv + 3
    a2, b2 = n + 4 * kv + 2 * i - 2 * j - 4, 2 * kv + 2 * i - j - 2
    a3, b3 = j - i - kv, kv - 1
    if b1 < 0 or b1 > a1 or a1 < 0:
        return mp.mpf(0)
    if b2 < 0 or b2 > a2 or a2 < 0:
        return mp.mpf(0)
    if b3 < 0 or b3 > a3 or a3 < 0:
        return mp.mpf(0)
    return mp.mpf(comb(a1, b1) * comb(a2, b2) * comb(a3, b3))


def pure_entry_mp(seq: list[int], i: int) -> mp.mpf:
    num = mp.mpf(1)
    for j in range(1, len(seq)):
        num *= mp.mpf(seq[j])
    den = mp.mpf(1)
    for j in range(len(seq)):
        if j != i:
            den *= abs(seq[j] - seq[i])
    return num / den


def check_p6_hp() -> mp.mpf:
    max_res = mp.mpf(0)
    for kv in [4, 5, 10, 50, 200, 1000]:
        k = mp.mpf(kv)
        coords = [
            (0, 0), (1, 2 * kv),
            (2, 2 * kv + 1), (2, 2 * kv + 2),
            (3, 2 * kv + 2), (3, 2 * kv + 3),
            (4, 2 * kv + 3), (4, 2 * kv + 4),
            (5, 2 * kv + 4),
        ]
        b = [mp.mpf(1) if c == (0, 0) else b_en(6, c[0], c[1], kv) for c in coords]
        seqs = [
            [0, 2 * kv, 2 * kv + 1, 2 * kv + 2],
            [0, 2 * kv, 2 * kv + 1, 2 * kv + 3],
            [0, 2 * kv, 2 * kv + 2, 2 * kv + 3],
            [0, 2 * kv, 2 * kv + 1, 2 * kv + 2, 2 * kv + 3],
            [0, 2 * kv, 2 * kv + 1, 2 * kv + 2, 2 * kv + 4],
            [0, 2 * kv, 2 * kv + 1, 2 * kv + 3, 2 * kv + 4],
            [0, 2 * kv, 2 * kv + 2, 2 * kv + 3, 2 * kv + 4],
            [0, 2 * kv, 2 * kv + 1, 2 * kv + 2, 2 * kv + 3, 2 * kv + 4],
        ]
        D = 4 * (k + 1) * (k + 2) * (2 * k + 1) * (2 * k + 3)
        v1 = [
            mp.mpf(0), mp.mpf(0),
            4 * (k + 1) * (k + 2) ** 2 * (2 * k + 1) / D,
            (k + 2) * (k - 2) * (k - 1) * (7 * k + 15) / D,
            4 * (2 * k + 3) * (k - 1) * (2 * k + 5) / D,
            4 * (k + 1) ** 2 * (4 * k + 5) / D,
            mp.mpf(0),
            (k + 2) * (k - 3) * (k - 2) * (k - 1) / D,
        ]
        v2 = [
            4 * (k + 1) * (k + 2) ** 2 * (2 * k + 3) / D,
            mp.mpf(0), mp.mpf(0),
            (k + 2) * (k - 2) * (k - 1) * (7 * k + 15) / D,
            4 * (2 * k + 3) * (k ** 2 - 7) / D,
            4 * (k + 1) ** 2 * (2 * k + 1) / D,
            4 * (k + 1) * (k + 2) * (2 * k + 1) / D,
            (k + 2) * (k - 3) * (k - 2) * (k - 1) / D,
        ]
        v3 = [
            mp.mpf(0),
            8 * (k + 1) ** 2 * (k + 2) ** 2 / D,
            mp.mpf(0),
            (k + 2) * (k - 2) * (k - 1) * (7 * k + 15) / D,
            4 * (2 * k + 3) * (k - 1) * (2 * k + 5) / D,
            4 * (k + 1) ** 2 * (k - 1) / D,
            4 * (k + 1) * (k + 2) * (2 * k + 1) / D,
            (k + 2) * (k - 3) * (k - 2) * (k - 1) / D,
        ]
        for v in (v1, v2, v3):
            for ri, c in enumerate(coords):
                lhs = mp.mpf(0)
                for ci, seq in enumerate(seqs):
                    for i in range(len(seq)):
                        if (i, seq[i]) == c:
                            lhs += v[ci] * pure_entry_mp(seq, i)
                rel = abs(lhs - b[ri]) / max(mp.mpf(1), abs(b[ri]))
                if rel > max_res:
                    max_res = rel
            assert all(x >= 0 for x in v)
    return max_res


def check_p6_limits() -> mp.mpf:
    k = mp.mpf(10) ** 12
    D = 4 * (k + 1) * (k + 2) * (2 * k + 1) * (2 * k + 3)
    v1 = [
        mp.mpf(0), mp.mpf(0),
        4 * (k + 1) * (k + 2) ** 2 * (2 * k + 1) / D,
        (k + 2) * (k - 2) * (k - 1) * (7 * k + 15) / D,
        4 * (2 * k + 3) * (k - 1) * (2 * k + 5) / D,
        4 * (k + 1) ** 2 * (4 * k + 5) / D,
        mp.mpf(0),
        (k + 2) * (k - 3) * (k - 2) * (k - 1) / D,
    ]
    lim = [mp.mpf(0), mp.mpf(0), mp.mpf("0.5"), mp.mpf(7) / 16, mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.mpf(1) / 16]
    return max(abs(a - b) for a, b in zip(v1, lim))


def main() -> None:
    max_res = check_p6_hp()
    lim_err = check_p6_limits()
    assert max_res < mp.mpf("1e-45"), max_res
    assert lim_err < mp.mpf("1e-10"), lim_err
    print(f"MPMATH_DPS=50 MAX_REL_RESIDUAL={mp.nstr(max_res, 6)} LIMIT_ERR_AT_1E12={mp.nstr(lim_err, 6)}")
    print("HP_CROSS_CHECK_PASSED")


if __name__ == "__main__":
    main()
