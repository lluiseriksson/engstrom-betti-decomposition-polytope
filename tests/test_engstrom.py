"""Pytest suite for engstrom-betti-decomposition-polytope."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float():
    path = ROOT / "scripts" / "verify_zero_float.py"
    assert vzf.ast_zero_float_check(path) == (0, 0, 0)


def test_lagrange_identity():
    vzf.verify_lagrange_identity()


def test_p5_symbolic():
    info = vzf.verify_p5_symbolic()
    assert info["lim1"] == ["1/4", "0", "5/8", "0", "0", "1/8"]
    assert info["lim2"] == ["0", "1/4", "5/8", "0", "0", "1/8"]


def test_p6_symbolic_and_errata():
    info = vzf.verify_p6_symbolic()
    assert len(info["v1"]) == 8
    assert len(info["v2"]) == 8
    assert len(info["v3"]) == 8


def test_p7_transitions():
    vzf.verify_p7_5var_symbolic()
    trans = vzf.verify_p7_transitions()
    assert trans[0][:3] == (5, 37, 11)
    assert trans[-1][:3] == (31, 24, 9)
    assert len(trans) == 7
