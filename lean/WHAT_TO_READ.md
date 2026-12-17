# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), the analytic and algebraic content of the paper's five theorems, for the objects to which the paper reduces composite media: probability measures on `[0, 1]` (the spectral measures of display (1)) and real Schur functions (the representation of display (6)). The steps that turn random two-phase media into these objects, and back, rest on stochastic homogenization, H-convergence, stationary random fields and continuum percolation; they are not formalized here.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim, or what is outside the formalization. The definitions are in [CompositeCorrelation/Defs/Basic.lean](CompositeCorrelation/Defs/Basic.lean) and the statements in [CompositeCorrelation/Paper/Statements.lean](CompositeCorrelation/Paper/Statements.lean). Each summary below inherits every hypothesis of its Lean theorem; the statements are the exact claims. Here `q = (√κ − 1)/(√κ + 1)`, `s = ⌈K/p⌉`, `aᵢ = q(cᵢ)^p`, and `b_a(t) = t^s ∏ᵢ (t − aᵢ)/(1 − aᵢ t)` is the Blaschke product.

## Proved

Theorem 1 (spectral form).

- `thm1_upper_unconditional`: two probability measures on `[0, 1]` with equal moments of orders `1, …, K` give `|∫ F_κ dμ₁ − ∫ F_κ dμ₂| ≤ (κ − 1) q^K`, where `F_κ(p) = 1/(1 − (1 − κ⁻¹) p)`.
- `thm1_sharp_unconditional`: two such measures attain `(κ − 1) q^K`.
- `kvz12_error_bound`, `kvz12_equioscillation`: the best uniform approximation of `F_κ` on `[0, 1]` by polynomials of degree `K` has error at most `(κ − 1) q^K / 2`, with `K + 2` points of alternation at that value ([KVZ12, Theorem 2.1]). Both are proved here, so the two rows above assume nothing beyond their stated hypotheses. `thm1_upper_spectral` and `thm1_sharp_spectral` are the same bounds with these two facts as hypotheses.

Theorem 2 (pairs of real Schur functions).

- `schwarzPick_blaschke` (display (8)): two real Schur functions that agree to order `s` at `0` and coincide at distinct nodes `a₁, …, a_r ∈ (0, 1)` satisfy, at every real `t ∈ (−1, 1)` and with `D = |b_a(t)|`, `|f(t) − g(t)| (1 + D²) ≤ 2D (1 − f(t) g(t))` and `|f(t) − g(t)| ≤ 2D`.
- `thm2_abs_upper`, `thm2_abs_sharp`: for `p ∈ {1, 2}`, distinct calibration contrasts `cᵢ > 1` and `κ > 1`, the conductivities `X(κ) = √κ (1 + q h(q^p))/(1 − q h(q^p))` of two real Schur functions with matched data satisfy `|X₁(κ) − X₂(κ)| ≤ (κ − 1) D`, `D = |b_a(q^p)|`, and one pair attains it.
- `thm2_mult_upper`, `thm2_mult_sharp`: `X₁(κ)/X₂(κ) ≤ ((1 + qD)/(1 − qD))²`, attained.
- `thm2_minimax_relative`: at that ratio the harmonic mean has relative error `2qD/(1 + q²D²)` against both values, and no predictor does better against the pair.
- `thm2_parity`: for `p = 2`, `r = 0`, the diameter factor is `q^K` for even `K` and `q^(K+1)` for odd `K`.
- `thm2_hs2d_endpoints`, `thm2_hs2d_gap_peak`, `thm2_hs2d_ratio_peak`: the functions `(α ± t)/(1 ± α t)`, `α = 2φ − 1`, give the planar Hashin–Shtrikman bounds; their gap is at most `(κ − 1) q²`, attained at `φ = √κ/(√κ + 1)`; their ratio is at most `((1 + q³)/(1 − q³))²`, attained at `φ = 1/2`.
- `thm2C_strict` (display (11)): for `p ∈ {1, 2}`, `s ≥ 1` and `T = I = [A, B]` with `0 < A < B < 1`, `max_α min_a max_t F(a, t) P(α, t) < min_a max_t F(a, t)`.
- `qOf_facts`: `0 < q < 1` and `4 q √κ / (1 − q²) = κ − 1`.

Theorem 3.

- `thm3_hs_bounds`: a probability measure `μ` on `[0, 1]` with `∫ p dμ = φ` and `∫ p² dμ = φ − φ(1 − φ)/d` satisfies `L_HS(φ, κ) ≤ ∫ F_κ dμ ≤ U_HS(φ, κ)`.
- `thm3_s2_match` (display (14)), `thm3_laminate` (the nested-slab recursion ends at `b + f/((a − b)⁻¹ + (1 − f) wᵢ / b)`), `thm3_laminate_HS` (uniform weights give `L_HS` and `U_HS`).

Theorem 4.

- `thm4_lagrange_kill`: for `K + 2` distinct nodes, the weights `∏_{j ≠ i} (mᵢ − m_j)⁻¹` annihilate every polynomial of degree `≤ K`.
- `thm4_laws`: for increasing nodes, the signed weights alternate, and their positive and negative parts have equal mass and equal moments of orders `1, …, K`.
- `thm4_tail`: for `m₀ = 0`, `mᵢ = L^(i−1)` and `L ≥ 4`, `|wᵢ|/|w₀| < 2 (L − 1)^(−(i−1))` for `i ≥ 2`, with sum at most `4/L`.
- `thm4_parameters` (display (15)): the explicit parameter checks of the proof.

Theorem 5.

- `thm5_q_circle`: `q(e^{iθ}) = i tan(θ/4)` for `θ ∈ (0, π)`.
- `thm5_unit_modulus`: for a real Schur function, `|X(e^{iθ})| = 1` and `arg X(e^{iθ}) = θ/2 + 2 arctan(η h(−η²)) ∈ [0, θ]`, `η = tan(θ/4)`.
- `thm5_Dpl_eq` (display (16)), `thm5_Dpl_bounds`: `|b_a(−η²)| = D_pl` and `η^(2s + 2r) ≤ D_pl ≤ η^(2s)`.
- `thm5_phase_upper`, `thm5_phase_sharp`: the phase diameter `4 arctan(η D_pl)` and the chord diameter `4 η D_pl/(1 + η² D_pl²)`, both attained.
- `thm5_slope` (display (18)): `(1 − aᵢ)/(1 + aᵢ) = 2√cᵢ/(cᵢ + 1)` and `D_pl = 1 − δ(s + ∑ᵢ (1 − aᵢ)/(1 + aᵢ)) + O(δ²)` as `δ ↓ 0`.
- `thm5_inverse_loss`: for each `γ ∈ (0, 1)` there is `C > 0` such that a phase diameter at most `π(1 − γ)` forces `s + r ≥ C/δ`.
- `thm5_node_monotone`: `a ↦ (η² + a)/(1 + a η²)` is strictly increasing on `[0, 1]`.

## Taken as given

No row assumes a cited theorem, a computer check or an outside fact that is not proved here. `thm1_upper_spectral` and `thm1_sharp_spectral` take the best-approximation error and its equioscillation from [KVZ12, Theorem 2.1] as hypotheses; both facts are proved here (`kvz12_error_bound`, `kvz12_equioscillation`), and `thm1_upper_unconditional` and `thm1_sharp_unconditional` combine them. `thm3_hs_bounds` takes the first two moments of the spectral measure as hypotheses; the paper obtains the second moment from statistical isotropy, which is not formalized. Every Lean theorem is proved from Lean's three standard axioms with its hypotheses stated in full.

## Not formalized

Lemma 2.1 (moments) and Lemma 2.2 (local-to-effective H-convergence); the reduction of media to spectral measures and to real Schur functions (displays (1), (5) and (6)); Theorem 1(2) and 1(3); Theorem 2(3) and the realization of calibrated pairs by finite-range media; Theorem 2B; the Corollary for `d ≥ 3`; the realization of the twins in Theorem 3; the percolation and conductivity laws of Theorem 4; the adversary argument of Theorem 5(3). Each is named in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Where Lean takes another route

- Theorems 2 and 5 are stated for pairs of real Schur functions: holomorphic on the open unit disk, with values in the closed disk and `h(z̄) = conj(h(z))`. Agreement to order `s` means equal derivatives of orders `0, …, s − 1` at `0`; a calibration is equality of the conductivities `X(cᵢ)`. The sharpness rows exhibit one extremal pair.
- Theorem 1 is stated for probability measures on `[0, 1]` with matched moments.
- Display (8) is proved by removing the zeros one at a time (the Schwarz lemma and removable singularities) and optimizing a common disk automorphism, not through `atanh`; its first inequality is the `atanh` bound in multiplied-out form.
- The best-approximation facts of [KVZ12] are proved from an explicit polynomial whose error is `−((κ − 1)/2) (−q)^K cos(Kθ + ψ)`.
- The Hashin–Shtrikman bounds of Theorem 3 are proved with quadratic lower and upper bounds for `F_κ` on `[0, 1]` (with squared remainders), integrated against the two moments, instead of Jensen's inequality.
- `thm2C_strict` proves the strict inequality (11); its exactness clause for `s = 1` rests on the realization by media and is not formalized.
- `thm4_tail` bounds the ratios to `|w₀|`.

## How the release was checked

The release commit was checked by:

1. the command of [README.md](README.md), from an empty build folder: it builds every proof, checks the hashes of the frozen statement files, scans the sources and compares Lean's `#print axioms` report for every theorem with [AUDIT.md](AUDIT.md);
2. `lake comparator` on [../comparator](../comparator), in standard and `--paranoid` mode, with NanoDa 0.4.32 as its external kernel (the setting is in [../comparator/README.md](../comparator/README.md));
3. an independent re-check of the kernel export of every safe library declaration by lean4lean, con-leche, con-ron, NanoDa 0.4.32 and leanchecker-paranoid. Compiler helpers marked `unsafe` or `partial` are excluded by both the replay and the export; no proof depends on them.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
