# Lean proofs: exact conductivity bounds for two-phase composites

This folder proves in Lean 4, with Lean's mathematical library, the analytic and algebraic content of the paper's five theorems on two-phase composites: the spectral-moment bound and its sharpness with the best-approximation error proved here (Theorem 1), the Schwarz–Pick–Blaschke bound and the exact absolute and multiplicative calibration diameters over pairs of real Schur functions, the planar Hashin–Shtrikman recovery and the strict gain of volume-fraction adaptation (Theorem 2 and 2C), the Hashin–Shtrikman bounds from two spectral moments and the nested-laminate closed form (Theorem 3), the alternating Lagrange weights and the explicit parameter checks (Theorem 4), and the planar unit-circle phase and chord diameters over pairs of real Schur functions, the small-loss expansion of the diameter factor `D_pl`, and the inverse-loss bound for the phase (Theorem 5). Every theorem is proved from Lean's standard axioms, with its hypotheses stated in full. The steps that turn random media into spectral measures and Schur functions rest on stochastic homogenization and are not formalized here.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 35 distinct declarations across 35 mapped rows (8 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
