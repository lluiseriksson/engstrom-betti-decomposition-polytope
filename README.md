# Engstrom Betti Decomposition Polytope Stability

Companion repository for:
**Eventual Stabilization of Boij-Soderberg Decomposition Polytopes for Powers of Equigenerated Ideals: Resolution of Engstrom's Conjecture**
by **Lluis Eriksson** (December 19, 2026).

Resolves Conjecture 1 of Alexander Engstrom, *Decompositions of Betti diagrams of powers of monomial ideals: A stability conjecture* (arXiv:1312.6981, 2013; Springer INdAM Ser. 12, 2015), in full generality for every nonzero homogeneous ideal equigenerated in degree $r \ge 1$ over any field $K$.

## Verification Layers

1. **Paper (`paper/main.tex`, `paper/main.pdf`)**: Self-contained analytical proof, worked examples ($P_5$, $P_6$ with three errata in Engstrom 2013, and $P_7$ delayed multi-regime stabilization), and honest verification scope table.
2. **Exact zero-float script (`scripts/verify_zero_float.py`)**: Self-checked AST `(0, 0, 0)` floating-point gate; exact SymPy and `Fraction` verification of Lagrange divided differences ($\ell = 1,\ldots,5$), $P_5$, $P_6$ (plus errata and degeneracy), and $P_7$ ($k \in \{5,\ldots,35\} \cup \{50, 100, 1000, 5000\}$).
3. **High-precision cross-check (`scripts/hp_check.py`)**: 50-digit `mpmath` numerical cross-check (does not prove exactness).
4. **Unit tests (`tests/test_engstrom.py`)**: Run with `pytest -W error`.
5. **Pure-`Init` Lean 4.36.0 (`lean/EngstromStability.lean`, `lean/AuditAxioms.lean`)**: 24 audited declarations with `warningAsError = true`, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`, all axioms within `{propext, Classical.choice, Quot.sound}`, verified by `lake env leanchecker --fresh EngstromStability`.
6. **Parity & checksums (`scripts/check_tex_parity.py`, `SHA256SUMS`)**: Verbatim check of LaTeX tables against `lean/audit_axioms.log` and `verify_zero_float.py`, plus LF-normalized SHA-256 verification.

## License

MIT License (see `LICENSE`).
