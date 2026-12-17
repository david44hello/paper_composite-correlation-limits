# Spatial Correlations Cannot Pin Down a Composite's Conductivity or Tell Whether It Percolates

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Spatial Correlations Cannot Pin Down a Composite's Conductivity or Tell Whether It Percolates*.

## Summary

Predicting effective conductivity or optical response of a two-phase composite from spatial correlations `S_1, …, S_K` and `r` calibrations is a central inverse problem of homogenization physics. Across five main results for binary conductors in `ℝ^d` (`d ≥ 2`) of conductivities `1` and `κ > 1`, we prove that sharp analytic limits are approached with exact finite-scale matching by stationary, ergodic, finite-range composites (directional in `d ≥ 2`, isotropic in `d = 2` and for `S_2`/percolation in all `d ≥ 2`). Without calibration, directional uncertainty equals `(κ − 1)q^K` (`q = (√κ − 1)/(√κ + 1)`) with full paired spectral closure; with `r` calibrations, directional and planar-isotropic errors obey exact Blaschke laws, where deterministic sequential adaptation gives zero relative-error gain yet volume-fraction adaptation strictly beats fixed design for bandwise absolute error. Complete pair statistics `S_2(r)` leave the entire Hashin–Shtrikman interval open; fixed `K`-matched geometries can either percolate or insulate; and low-loss planar optics near `κ = −1` requires `Ω(Q)` orders versus `Θ(√κ)` in DC transport.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/composite_correlation_limits_v1.pdf` | Frozen `v1` manuscript PDF (28 pages) |
| `paper/composite_correlation_limits.tex` | Public LaTeX source for `v1` |
| `paper/figures/` | Five vector figure PDFs |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`CompositeCorrelation`, `35` mapped declarations across `14` `.lean` files, `0` custom axioms, net `0` unproved cited inputs) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`35` mapped declarations, `0` custom axioms, net `0` unproved cited inputs; stochastic homogenization, H-convergence, and continuum percolation reductions kept in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, the bounds, identities, and extremal examples to which the proofs reduce random two-phase media: the spectral-moment bound of Theorem 1 and its sharpness together with the best-approximation error it uses; the Schwarz–Pick–Blaschke bound (8), the exact absolute and multiplicative diameters of Theorem 2 over pairs of real Schur functions with their extremal pairs, the planar Hashin–Shtrikman recovery and peaks, and the strict inequality (11) of Theorem 2C; the Hashin–Shtrikman bounds of Theorem 3 from two spectral moments, identity (14), and the nested-laminate formula; the alternating Lagrange weights of Theorem 4, weight ratios, and parameter checks (15); and the unit-modulus law, phase and chord diameters, expansion (18), and inverse-loss bound for the phase of Theorem 5. The reduction from random media to spectral measures and Schur functions (stochastic homogenization, H-convergence, and continuum percolation) remains outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
