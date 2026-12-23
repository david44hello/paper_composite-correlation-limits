# Spatial Correlations Cannot Pin Down a Composite's Conductivity or Tell Whether It Percolates

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/NPHCG.PRXVX  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25551206  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25324715  
**Preprint (Hexagon):** https://hexagonmath.org/2612.04549

This repository contains the manuscript, its LaTeX source, and the Lean 4 formalization (`lean/`, `comparator/`).

## Summary

Predicting effective conductivity or optical response of a two-phase composite from spatial correlations `S_1, …, S_K` and `r` calibrations is a central inverse problem of homogenization physics. Across five main results for binary conductors in `ℝ^d` (`d ≥ 2`) of conductivities `1` and `κ > 1`, we prove that sharp analytic limits are approached with exact finite-scale matching by stationary, ergodic, finite-range composites (directional in `d ≥ 2`, isotropic in `d = 2` and for `S_2`/percolation in all `d ≥ 2`). Without calibration, directional uncertainty equals `(κ − 1)q^K` (`q = (√κ − 1)/(√κ + 1)`) with full paired spectral closure; with `r` calibrations, directional and planar-isotropic errors obey exact Blaschke laws, where deterministic sequential adaptation gives zero relative-error gain yet volume-fraction adaptation strictly beats fixed design for bandwise absolute error. Complete pair statistics `S_2(r)` leave the entire Hashin–Shtrikman interval open; fixed `K`-matched geometries can either percolate or insulate; and low-loss planar optics near `κ = −1` requires `Ω(Q)` orders versus `Θ(√κ)` in DC transport.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/composite_correlation_limits_v2.pdf` | Manuscript PDF (`v2`, 28 pages) |
| `paper/composite_correlation_limits_v2.tex` | LaTeX source (`v2`) |
| `paper/figures/` | Five vector figure PDFs |
| `lean/` | Lean 4 formalization, statement by statement in `lean/CLAIM_MAP.tsv` |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_composite-correlation-limits/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 35 checked statements (on spectral measures on [0, 1] and real Schur functions, to which the paper reduces the media: the bound of Theorem 1 and its sharpness, each also as a deduction from facts of Kraus, Vassilevski, and Zikatanov, 2012, that are proved here too, the exact diameters of Theorem 2 with its planar Hashin–Shtrikman part and Equations 8 and 11, the bounds of Theorem 3 from two moments, the algebraic identity in Equation 14, and the closed form of the laminate recursion, the weights and selected parameter checks of Theorem 4, and the phase law, the diameters, Equation 18, and the loss bound for the phase of Theorem 5) are proved unconditionally using only Lean's three standard axioms. Theorems 1–5 for random media, Lemmas 2.1 and 2.2, the media that attain the bounds, the adaptive designs, and percolation are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:12:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
