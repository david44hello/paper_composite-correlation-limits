-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CompositeCorrelation.Defs.Basic
public import CompositeCorrelation.Proofs.KVZ12
public import CompositeCorrelation.Proofs.Thm2Thm3Algebra
public import CompositeCorrelation.Proofs.Thm5Asymptotics
public import CompositeCorrelation.Proofs.Spectral
public import CompositeCorrelation.Proofs.Thm4Certificates
public import CompositeCorrelation.Proofs.Thm5Phase
public import CompositeCorrelation.Proofs.Thm2Diameters
public import CompositeCorrelation.Proofs.Thm5Algebra
public import CompositeCorrelation.Proofs.Thm2C
public import CompositeCorrelation.Proofs.Blaschke
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Paper statements for "Composite Media Hit Exact Conductivity Limits, Yet Finite Local Patterns
Still Miss Percolation"

One declaration per formalized claim, named by the theorem, part or display of the paper.

The paper's theorems are statements about stationary ergodic random two-phase media on `ℝ^d`: their
homogenized conductivity, their spatial correlation functions `S₁, …, S_K`, H-convergence, Poisson
dead-leaves mosaics and continuum percolation. The parts of the paper that rest on stochastic
homogenization, H-convergence, stationary random fields on `ℝ^d` and continuum percolation are not
formalized here: Lemma 2.1 (moments), Lemma 2.2 (local-to-effective H-convergence), the reduction of media
to spectral measures and to real Schur functions (displays (1) and (6)), the physical realization steps
of Theorems 1–5, the adaptive-design adversary arguments of Theorems 2B and 5(3), and the
probabilistic parts of Theorem 4.

The declarations below are the analytic and algebraic content of the five theorems, stated for
the objects the paper reduces them to: probability measures on `[0, 1]` (the spectral measures of
display (1)) and real Schur functions (the representation of display (6)):
* Theorem 1(1): the spectral upper bound (given the cited Chebyshev error [KVZ12, Theorem 2.1]) and
  its sharpness (given the equioscillation of the best approximation);
* Theorem 2: the Schwarz–Pick–Blaschke bound (display (8)), the exact absolute and multiplicative
  diameters over pairs of real Schur functions with their extremal pairs, the minimax relative error,
  the even/odd parity, the planar Hashin–Shtrikman endpoints and peaks (part 2), and Theorem 2C;
* Theorem 3: the Hashin–Shtrikman bounds from the first two spectral moments, the identity
  (display (14)) and the nested-laminate closed form with its Hashin–Shtrikman specializations;
* Theorem 4: the alternating Lagrange weights, the two moment-matched laws, and the explicit
  parameter certificates;
* Theorem 5: the unit-circle coordinate, the unit-modulus phase law, the exact phase and chord
  diameters over pairs of real Schur functions, the bounds and small-loss expansion of `D_pl`, and
  the inverse-loss lower bound `s + r = Ω(1/δ)`.
-/

@[expose] public section

namespace CompositeCorrelation

open MeasureTheory Complex Filter Topology

noncomputable section

/-! ## Theorem 1 -/

/-- Theorem 1(1), upper bound, spectral form: two probability measures on `[0, 1]` with the same
moments of orders `1, …, K` give `|∫ F_κ dμ₁ - ∫ F_κ dμ₂| ≤ (κ - 1) q^K`. The hypothesis `hKVZ` is the
cited Chebyshev error of the best uniform approximation of `u ↦ 1/u` on `[κ⁻¹, 1]` by polynomials of
degree `K` [KVZ12, Theorem 2.1], written in the variable `p` of display (1). -/
theorem thm1_upper_spectral (K : ℕ) (κ : ℝ) (hκ : 1 < κ)
    (hKVZ : ∃ P : Polynomial ℝ, P.natDegree ≤ K ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1, |Fκ κ p - P.eval p| ≤ (κ - 1) / 2 * qOf κ ^ K)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : μ₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hμ₂ : μ₂ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ j : ℕ, 1 ≤ j → j ≤ K → ∫ p, p ^ j ∂μ₁ = ∫ p, p ^ j ∂μ₂) :
    |∫ p, Fκ κ p ∂μ₁ - ∫ p, Fκ κ p ∂μ₂| ≤ (κ - 1) * qOf κ ^ K :=
  thm1_upper_spectral_proved K κ hκ hKVZ μ₁ μ₂ hμ₁ hμ₂ hmom

/-- Theorem 1(1), sharpness, spectral form: given `K + 2` points `x₀ < ⋯ < x_{K+1}` of `[0, 1]` and
a polynomial `P` of degree `≤ K` whose error `F_κ - P` alternates in sign with modulus
`(κ - 1) q^K / 2` at these points (the equioscillation of the best approximation, [KVZ12]), there are
two probability measures on `[0, 1]` with equal moments of orders `1, …, K` and
`∫ F_κ dμ₊ - ∫ F_κ dμ₋ = (κ - 1) q^K`. -/
theorem thm1_sharp_spectral (K : ℕ) (κ : ℝ) (hκ : 1 < κ) (x : Fin (K + 2) → ℝ)
    (hx : StrictMono x) (hx0 : 0 ≤ x 0) (hx1 : x (Fin.last (K + 1)) ≤ 1)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ K) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ i : Fin (K + 2), Fκ κ (x i) - P.eval (x i) = σ * (-1) ^ (i : ℕ) * ((κ - 1) / 2 * qOf κ ^ K)) :
    ∃ μp μm : Measure ℝ, IsProbabilityMeasure μp ∧ IsProbabilityMeasure μm ∧
      μp (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧ μm (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ K → ∫ p, p ^ j ∂μp = ∫ p, p ^ j ∂μm) ∧
      ∫ p, Fκ κ p ∂μp - ∫ p, Fκ κ p ∂μm = (κ - 1) * qOf κ ^ K :=
  thm1_sharp_spectral_proved K κ hκ x hx hx0 hx1 P hP σ hσ halt

/-- The best-approximation error of [KVZ12, Theorem 2.1], upper half, proved here: some polynomial of
degree `≤ K` approximates `F_κ` on `[0, 1]` within `(κ - 1) q^K / 2`. -/
theorem kvz12_error_bound (K : ℕ) (κ : ℝ) (hκ : 1 < κ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ K ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1, |Fκ κ p - P.eval p| ≤ (κ - 1) / 2 * qOf κ ^ K :=
  kvz12_error_bound_proved K κ hκ

/-- The equioscillation of the best approximation at the value of [KVZ12, Theorem 2.1], proved
here: a polynomial `P` of degree `≤ K` and `K + 2` points of `[0, 1]` at which `F_κ - P` alternates in
sign with modulus `(κ - 1) q^K / 2`. -/
theorem kvz12_equioscillation (K : ℕ) (κ : ℝ) (hκ : 1 < κ) :
    ∃ (x : Fin (K + 2) → ℝ) (P : Polynomial ℝ) (σ : ℝ), StrictMono x ∧ 0 ≤ x 0 ∧
      x (Fin.last (K + 1)) ≤ 1 ∧ P.natDegree ≤ K ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ i : Fin (K + 2), Fκ κ (x i) - P.eval (x i) =
        σ * (-1) ^ (i : ℕ) * ((κ - 1) / 2 * qOf κ ^ K) :=
  kvz12_equioscillation_proved K κ hκ

/-- Theorem 1(1), upper bound, spectral form, with no cited input. -/
theorem thm1_upper_unconditional (K : ℕ) (κ : ℝ) (hκ : 1 < κ)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : μ₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hμ₂ : μ₂ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ j : ℕ, 1 ≤ j → j ≤ K → ∫ p, p ^ j ∂μ₁ = ∫ p, p ^ j ∂μ₂) :
    |∫ p, Fκ κ p ∂μ₁ - ∫ p, Fκ κ p ∂μ₂| ≤ (κ - 1) * qOf κ ^ K :=
  thm1_upper_spectral K κ hκ (kvz12_error_bound K κ hκ) μ₁ μ₂ hμ₁ hμ₂ hmom

/-- Theorem 1(1), sharpness, spectral form, with no cited input. -/
theorem thm1_sharp_unconditional (K : ℕ) (κ : ℝ) (hκ : 1 < κ) :
    ∃ μp μm : Measure ℝ, IsProbabilityMeasure μp ∧ IsProbabilityMeasure μm ∧
      μp (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧ μm (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ K → ∫ p, p ^ j ∂μp = ∫ p, p ^ j ∂μm) ∧
      ∫ p, Fκ κ p ∂μp - ∫ p, Fκ κ p ∂μm = (κ - 1) * qOf κ ^ K := by
  obtain ⟨x, P, σ, hx, hx0, hx1, hP, hσ, halt⟩ := kvz12_equioscillation K κ hκ
  exact thm1_sharp_spectral K κ hκ x hx hx0 hx1 P hP σ hσ halt

/-! ## Theorem 2 -/

/-- `q(κ) ∈ (0, 1)` and `4 q √κ / (1 - q²) = κ - 1` for `κ > 1` (proof of Theorem 2(1)). -/
theorem qOf_facts (κ : ℝ) (hκ : 1 < κ) :
    0 < qOf κ ∧ qOf κ < 1 ∧ 4 * qOf κ * Real.sqrt κ / (1 - qOf κ ^ 2) = κ - 1 :=
  qOf_facts_proved κ hκ

/-- Display (8), the Schwarz–Pick–Blaschke bound: two real Schur functions that agree to order
`s` at `0` and coincide at distinct nodes `a₁, …, a_r ∈ (0, 1)` satisfy, at every real
`t ∈ (-1, 1)` and with `D = |b_a(t)|`, `|f(t) - g(t)| (1 + D²) ≤ 2 D (1 - f(t) g(t))` (equivalently
`|atanh f(t) - atanh g(t)| ≤ 2 atanh D`) and `|f(t) - g(t)| ≤ 2 D`. -/
theorem schwarzPick_blaschke (s : ℕ) {r : ℕ} (a : Fin r → ℝ) (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective a) (f g : ℂ → ℂ) (hf : IsRealSchur f) (hg : IsRealSchur g)
    (hfg : AgreeToOrder s f g) (hnodes : ∀ i, f (a i) = g (a i))
    (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    |(f t).re - (g t).re| * (1 + ‖blaschke s a t‖ ^ 2) ≤
        2 * ‖blaschke s a t‖ * (1 - (f t).re * (g t).re) ∧
      |(f t).re - (g t).re| ≤ 2 * ‖blaschke s a t‖ :=
  schwarzPick_blaschke_proved s a ha hinj f g hf hg hfg hnodes t ht

/-- Theorem 2(1), absolute diameter, upper bound: for `p ∈ {1, 2}`, `K ≥ 1`, distinct calibration
contrasts `cᵢ > 1` and test contrast `κ > 1`, two real Schur functions agreeing to order
`s = ⌈K/p⌉` at `0` (equal `S₁, …, S_K`) with equal conductivities at every `cᵢ` satisfy
`|X₁(κ) - X₂(κ)| ≤ (κ - 1) D`, `D = |b_a(q^p)|`, `aᵢ = q(cᵢ)^p`. -/
theorem thm2_abs_upper (p : ℕ) (hp : p = 1 ∨ p = 2) (K : ℕ) (hK : 1 ≤ K) {r : ℕ} (c : Fin r → ℝ)
    (hc : ∀ i, 1 < c i) (hcinj : Function.Injective c) (κ : ℝ) (hκ : 1 < κ)
    (h₁ h₂ : ℂ → ℂ) (hh₁ : IsRealSchur h₁) (hh₂ : IsRealSchur h₂)
    (hagree : AgreeToOrder (sOf K p) h₁ h₂) (hcal : ∀ i, Xof p (c i) h₁ = Xof p (c i) h₂) :
    |Xof p κ h₁ - Xof p κ h₂| ≤
      (κ - 1) * ‖blaschke (sOf K p) (fun i => qOf (c i) ^ p) ((qOf κ : ℂ) ^ p)‖ :=
  thm2_abs_upper_proved p hp K hK c hc hcinj κ hκ h₁ h₂ hh₁ hh₂ hagree hcal

/-- Theorem 2(1), absolute diameter, sharpness: the extremal pair
`h± = (q ± b_a)/(1 ± q b_a)` is a pair of real Schur functions agreeing to order `s` at `0`, with
equal conductivities at every `cᵢ`, and `|X₁(κ) - X₂(κ)| = (κ - 1) D`. -/
theorem thm2_abs_sharp (p : ℕ) (hp : p = 1 ∨ p = 2) (K : ℕ) (hK : 1 ≤ K) {r : ℕ} (c : Fin r → ℝ)
    (hc : ∀ i, 1 < c i) (hcinj : Function.Injective c) (κ : ℝ) (hκ : 1 < κ) :
    ∃ h₁ h₂ : ℂ → ℂ, IsRealSchur h₁ ∧ IsRealSchur h₂ ∧ AgreeToOrder (sOf K p) h₁ h₂ ∧
      (∀ i, Xof p (c i) h₁ = Xof p (c i) h₂) ∧
      |Xof p κ h₁ - Xof p κ h₂| =
        (κ - 1) * ‖blaschke (sOf K p) (fun i => qOf (c i) ^ p) ((qOf κ : ℂ) ^ p)‖ :=
  thm2_abs_sharp_proved p hp K hK c hc hcinj κ hκ

/-- Theorem 2(1), multiplicative diameter, upper bound: `X₁(κ)/X₂(κ) ≤ ((1 + qD)/(1 - qD))²`. -/
theorem thm2_mult_upper (p : ℕ) (hp : p = 1 ∨ p = 2) (K : ℕ) (hK : 1 ≤ K) {r : ℕ} (c : Fin r → ℝ)
    (hc : ∀ i, 1 < c i) (hcinj : Function.Injective c) (κ : ℝ) (hκ : 1 < κ)
    (h₁ h₂ : ℂ → ℂ) (hh₁ : IsRealSchur h₁) (hh₂ : IsRealSchur h₂)
    (hagree : AgreeToOrder (sOf K p) h₁ h₂) (hcal : ∀ i, Xof p (c i) h₁ = Xof p (c i) h₂) :
    Xof p κ h₁ / Xof p κ h₂ ≤
      ((1 + qOf κ * ‖blaschke (sOf K p) (fun i => qOf (c i) ^ p) ((qOf κ : ℂ) ^ p)‖) /
        (1 - qOf κ * ‖blaschke (sOf K p) (fun i => qOf (c i) ^ p) ((qOf κ : ℂ) ^ p)‖)) ^ 2 :=
  thm2_mult_upper_proved p hp K hK c hc hcinj κ hκ h₁ h₂ hh₁ hh₂ hagree hcal

/-- Theorem 2(1), multiplicative diameter, sharpness: the pair `h± = ± b_a` attains
`X₁(κ)/X₂(κ) = ((1 + qD)/(1 - qD))²`. -/
theorem thm2_mult_sharp (p : ℕ) (hp : p = 1 ∨ p = 2) (K : ℕ) (hK : 1 ≤ K) {r : ℕ} (c : Fin r → ℝ)
    (hc : ∀ i, 1 < c i) (hcinj : Function.Injective c) (κ : ℝ) (hκ : 1 < κ) :
    ∃ h₁ h₂ : ℂ → ℂ, IsRealSchur h₁ ∧ IsRealSchur h₂ ∧ AgreeToOrder (sOf K p) h₁ h₂ ∧
      (∀ i, Xof p (c i) h₁ = Xof p (c i) h₂) ∧
      Xof p κ h₁ / Xof p κ h₂ =
        ((1 + qOf κ * ‖blaschke (sOf K p) (fun i => qOf (c i) ^ p) ((qOf κ : ℂ) ^ p)‖) /
          (1 - qOf κ * ‖blaschke (sOf K p) (fun i => qOf (c i) ^ p) ((qOf κ : ℂ) ^ p)‖)) ^ 2 :=
  thm2_mult_sharp_proved p hp K hK c hc hcinj κ hκ

/-- Theorem 2(1), minimax relative error: if `X₂ = X₁ ((1 + qD)/(1 - qD))²` then the harmonic mean
`X̂ = 2 X₁ X₂/(X₁ + X₂)` has relative error `2qD/(1 + q²D²)` against both, and no predictor `x`
does better against the pair. -/
theorem thm2_minimax_relative (q D X₁ : ℝ) (hq : 0 < q) (hD : 0 ≤ D) (hqD : q * D < 1)
    (hX₁ : 0 < X₁) :
    let X₂ := X₁ * ((1 + q * D) / (1 - q * D)) ^ 2
    let Xh := 2 * X₁ * X₂ / (X₁ + X₂)
    |Xh / X₁ - 1| = 2 * q * D / (1 + q ^ 2 * D ^ 2) ∧
      |Xh / X₂ - 1| = 2 * q * D / (1 + q ^ 2 * D ^ 2) ∧
      ∀ x : ℝ, 2 * q * D / (1 + q ^ 2 * D ^ 2) ≤ max |x / X₁ - 1| |x / X₂ - 1| :=
  thm2_minimax_relative_proved q D X₁ hq hD hqD hX₁

/-- Theorem 2(2), even/odd parity: for `p = 2`, `r = 0` the diameter `(κ - 1) q^(2⌈K/2⌉)` equals the
directional `(κ - 1) q^K` for even `K` and `(κ - 1) q^(K+1)` for odd `K`. -/
theorem thm2_parity (K : ℕ) (κ : ℝ) (hκ : 1 < κ) :
    ‖blaschke (sOf K 2) (Fin.elim0 : Fin 0 → ℝ) ((qOf κ : ℂ) ^ 2)‖ =
      if Even K then qOf κ ^ K else qOf κ ^ (K + 1) :=
  thm2_parity_proved K κ hκ

/-- Theorem 2(2), planar Hashin–Shtrikman recovery: for `φ ∈ (0, 1)` and `α = 2φ - 1`, the
functions `h± (t) = (α ± t)/(1 ± α t)` are real Schur functions with `h±(0) = α`, and their planar
conductivities are the two-dimensional Hashin–Shtrikman bounds. -/
theorem thm2_hs2d_endpoints (φ κ : ℝ) (hφ : φ ∈ Set.Ioo (0 : ℝ) 1) (hκ : 1 < κ) :
    let α : ℂ := 2 * φ - 1
    IsRealSchur (fun z => (α + z) / (1 + α * z)) ∧ IsRealSchur (fun z => (α - z) / (1 - α * z)) ∧
      Xof 2 κ (fun z => (α + z) / (1 + α * z)) = upperHS 2 φ κ ∧
      Xof 2 κ (fun z => (α - z) / (1 - α * z)) = lowerHS 2 φ κ :=
  thm2_hs2d_endpoints_proved φ κ hφ hκ

/-- Theorem 2(2): the planar Hashin–Shtrikman gap peaks at `(κ - 1) q²`, attained at
`φ* = √κ/(√κ + 1)`. -/
theorem thm2_hs2d_gap_peak (κ : ℝ) (hκ : 1 < κ) :
    (∀ φ ∈ Set.Ioo (0 : ℝ) 1, upperHS 2 φ κ - lowerHS 2 φ κ ≤ (κ - 1) * qOf κ ^ 2) ∧
      upperHS 2 (Real.sqrt κ / (Real.sqrt κ + 1)) κ - lowerHS 2 (Real.sqrt κ / (Real.sqrt κ + 1)) κ =
        (κ - 1) * qOf κ ^ 2 :=
  thm2_hs2d_gap_peak_proved κ hκ

/-- Theorem 2(2): the planar Hashin–Shtrikman ratio peaks at `((1 + q³)/(1 - q³))²`, at `φ = 1/2`. -/
theorem thm2_hs2d_ratio_peak (κ : ℝ) (hκ : 1 < κ) :
    (∀ φ ∈ Set.Ioo (0 : ℝ) 1,
        upperHS 2 φ κ / lowerHS 2 φ κ ≤ ((1 + qOf κ ^ 3) / (1 - qOf κ ^ 3)) ^ 2) ∧
      upperHS 2 (1 / 2) κ / lowerHS 2 (1 / 2) κ = ((1 + qOf κ ^ 3) / (1 - qOf κ ^ 3)) ^ 2 :=
  thm2_hs2d_ratio_peak_proved κ hκ

/-- Theorem 2C, display (11): with `T = I = [A, B] ⊂ (0, 1)`, choosing the calibration node from the
volume fraction strictly beats the best precommitted node:
`max_α min_a max_t F(a, t) P(α, t) < min_a max_t F(a, t)`. -/
theorem thm2C_strict (p : ℕ) (hp : p = 1 ∨ p = 2) (s : ℕ) (hs : 1 ≤ s)
    (A B : ℝ) (hA : 0 < A) (hAB : A < B) (hB : B < 1) :
    (⨆ α : Set.Icc (-1 : ℝ) 1, ⨅ a : Set.Icc A B, ⨆ t : Set.Icc A B,
        Fabs p s a t * Pfac p α t) <
      ⨅ a : Set.Icc A B, ⨆ t : Set.Icc A B, Fabs p s a t :=
  thm2C_strict_proved p hp s hs A B hA hAB hB

/-! ## Theorem 3 -/

/-- Theorem 3, Hashin–Shtrikman bounds from two moments: a probability measure `μ` on `[0, 1]` with
`∫ p dμ = φ` and `∫ p² dμ = φ - φ(1 - φ)/d` satisfies `L_HS(φ, κ) ≤ ∫ F_κ dμ ≤ U_HS(φ, κ)`. -/
theorem thm3_hs_bounds (d : ℕ) (hd : 2 ≤ d) (φ κ : ℝ) (hφ : φ ∈ Set.Ioo (0 : ℝ) 1) (hκ : 1 < κ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hm₁ : ∫ p, p ∂μ = φ) (hm₂ : ∫ p, p ^ 2 ∂μ = φ - φ * (1 - φ) / d) :
    lowerHS d φ κ ≤ ∫ p, Fκ κ p ∂μ ∧ ∫ p, Fκ κ p ∂μ ≤ upperHS d φ κ :=
  thm3_hs_bounds_proved d hd φ κ hφ hκ μ hμ hm₁ hm₂

/-- Theorem 3, display (14): the two-point probabilities of the lower and upper ensembles agree,
`1 - 2(1 - φ) + (1 - φ)(1 - φ W) = φ (1 - (1 - φ) W)`. -/
theorem thm3_s2_match (φ W : ℝ) :
    1 - 2 * (1 - φ) + (1 - φ) * (1 - φ * W) = φ * (1 - (1 - φ) * W) :=
  thm3_s2_match_proved φ W

/-- Theorem 3, nested-slab laminate: starting from `A₀ = a`, averaging at level `j` harmonically
along axis `i` and arithmetically along the other axes, with weights `r_j = p_j / p_{j-1}`,
`p_j = 1 - (1 - f) W_j`, ends at `A_d = b + f/((a - b)⁻¹ + (1 - f) wᵢ / b)`. -/
theorem thm3_laminate (d : ℕ) (a b f : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hf : f ∈ Set.Ioo (0 : ℝ) 1) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hsum : ∑ j ∈ Finset.Icc 1 d, w j = 1) (i : ℕ) (hi : i ∈ Finset.Icc 1 d) (A : ℕ → ℝ)
    (hA0 : A 0 = a)
    (hstep : ∀ j ∈ Finset.Icc 1 d,
      A j = if j = i then
          ((1 - (1 - f) * ∑ m ∈ Finset.Icc 1 j, w m) /
              (1 - (1 - f) * ∑ m ∈ Finset.Icc 1 (j - 1), w m) / A (j - 1) +
            (1 - (1 - (1 - f) * ∑ m ∈ Finset.Icc 1 j, w m) /
              (1 - (1 - f) * ∑ m ∈ Finset.Icc 1 (j - 1), w m)) / b)⁻¹
        else
          (1 - (1 - f) * ∑ m ∈ Finset.Icc 1 j, w m) /
              (1 - (1 - f) * ∑ m ∈ Finset.Icc 1 (j - 1), w m) * A (j - 1) +
            (1 - (1 - (1 - f) * ∑ m ∈ Finset.Icc 1 j, w m) /
              (1 - (1 - f) * ∑ m ∈ Finset.Icc 1 (j - 1), w m)) * b) :
    A d = b + f / ((a - b)⁻¹ + (1 - f) * w i / b) :=
  thm3_laminate_proved d a b f ha hb hab hf w hw hsum i hi A hA0 hstep

/-- Theorem 3, uniform weights: the laminate limit `b + f/((a - b)⁻¹ + (1 - f)/(d b))` is
`L_HS(φ, κ)` for `(a, b, f) = (κ, 1, φ)` and `U_HS(φ, κ)` for `(a, b, f) = (1, κ, 1 - φ)`. -/
theorem thm3_laminate_HS (d : ℕ) (hd : 1 ≤ d) (φ κ : ℝ) (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    (hκ : 1 < κ) :
    1 + φ / ((κ - 1)⁻¹ + (1 - φ) * (1 / d) / 1) = lowerHS d φ κ ∧
      κ + (1 - φ) / ((1 - κ)⁻¹ + (1 - (1 - φ)) * (1 / d) / κ) = upperHS d φ κ :=
  thm3_laminate_HS_proved d hd φ κ hφ hκ

/-! ## Theorem 4 -/

/-- Theorem 4, Lagrange weights: for `K + 2` distinct nodes `m₀, …, m_{K+1}`, the weights
`wᵢ = ∏_{j ≠ i} (mᵢ - m_j)⁻¹` kill every polynomial of degree `≤ K`. -/
theorem thm4_lagrange_kill (K : ℕ) (m : Fin (K + 2) → ℝ) (hm : Function.Injective m)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ K) :
    ∑ i, (∏ j ∈ Finset.univ.erase i, (m i - m j))⁻¹ * P.eval (m i) = 0 :=
  thm4_lagrange_kill_proved K m hm P hP

/-- Theorem 4, the two laws: for increasing nodes `m₀ < m₁ < ⋯ < m_{K+1}`, the weights
`wᵢ = (-1)^(K+1) ∏_{j ≠ i} (mᵢ - m_j)⁻¹` alternate in sign with `w₀ > 0`; the positive part (even `i`)
and the negative part (odd `i`) have equal mass and equal moments of orders `1, …, K`. -/
theorem thm4_laws (K : ℕ) (m : Fin (K + 2) → ℝ) (hm : StrictMono m) :
    let w : Fin (K + 2) → ℝ := fun i => (-1) ^ (K + 1) * (∏ j ∈ Finset.univ.erase i, (m i - m j))⁻¹
    (∀ i : Fin (K + 2), Even (i : ℕ) → 0 < w i) ∧ (∀ i : Fin (K + 2), Odd (i : ℕ) → w i < 0) ∧
      ∀ e : ℕ, e ≤ K →
        ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => Even (i : ℕ)), w i * m i ^ e =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => Odd (i : ℕ)), (-w i) * m i ^ e :=
  thm4_laws_proved K m hm

/-- Theorem 4, the plus law is mostly `0`: for nodes `m₀ = 0`, `mᵢ = L^(i-1)` (`1 ≤ i ≤ K + 1`) and
`L ≥ 4`, `|wᵢ|/w₀ < 2 (L - 1)^(-(i-1))` for `i ≥ 2`, and `∑_{i ≥ 2} |wᵢ|/w₀ ≤ 4/L`. -/
theorem thm4_tail (K : ℕ) (L : ℝ) (hL : 4 ≤ L) :
    let m : Fin (K + 2) → ℝ := fun i => if (i : ℕ) = 0 then 0 else L ^ ((i : ℕ) - 1)
    let w : Fin (K + 2) → ℝ := fun i => (∏ j ∈ Finset.univ.erase i, (m i - m j))⁻¹
    (∀ i : Fin (K + 2), 2 ≤ (i : ℕ) → |w i| / |w 0| < 2 * ((L - 1) ^ ((i : ℕ) - 1))⁻¹) ∧
      ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => 2 ≤ (i : ℕ)), |w i| / |w 0| ≤ 4 / L :=
  thm4_tail_proved K L hL

/-- Theorem 4, display (15) and the parameter checks of its proof, for `d ≥ 2`, `K ≥ 1`,
`φ ∈ (0, 1)`: with `λ = (2d)^(d+1)`, `L = 16 λ 24^d`, `N = L^K`, `w = (1 - φ)/(4 λ d 2^(2d-1) N)`,
`a = φ/(4d)`, `h = a w/10`: the empty-cube base `(3^d - 1) e^(-2d) < 1/4`; the active-center ratio
`λ (4/L) 24^d = 1/4`; the shells are disjoint, `w < 1/(4N)`; `h < min(a/3, w/4, 1/4)`; the
core fraction `((1 - a)/(1 + a))^d ≥ 1 - 2 d a`; the pre-mask bound
`exp(-(1 - φ)/4) ≥ 1 - (1 - φ)/4 > φ`; and the linking distance `6 + 4h < 7`. -/
theorem thm4_parameters (d K : ℕ) (hd : 2 ≤ d) (hK : 1 ≤ K) (φ : ℝ) (hφ : φ ∈ Set.Ioo (0 : ℝ) 1) :
    let lam : ℝ := (2 * d) ^ (d + 1)
    let L : ℝ := 16 * lam * 24 ^ d
    let N : ℝ := L ^ K
    let w : ℝ := (1 - φ) / (4 * lam * d * 2 ^ (2 * d - 1) * N)
    let a : ℝ := φ / (4 * d)
    let h : ℝ := a * w / 10
    (3 ^ d - 1) * Real.exp (-(2 * d)) < 1 / 4 ∧ lam * (4 / L) * 24 ^ d = 1 / 4 ∧
      w < 1 / (4 * N) ∧ h < min (a / 3) (min (w / 4) (1 / 4)) ∧
      1 - 2 * d * a ≤ ((1 - a) / (1 + a)) ^ d ∧
      1 - (1 - φ) / 4 ≤ Real.exp (-(1 - φ) / 4) ∧ φ < 1 - (1 - φ) / 4 ∧ 6 + 4 * h < 7 :=
  thm4_parameters_proved d K hd hK φ hφ

/-! ## Theorem 5 -/

/-- Theorem 5, the unit-circle coordinate: for `θ ∈ (0, π)`, `q(e^{iθ}) = i tan(θ/4)` with the
principal square root, and `tan(θ/4) ∈ (0, 1)`. -/
theorem thm5_q_circle (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (Complex.exp (θ * I) ^ (1 / 2 : ℂ) - 1) / (Complex.exp (θ * I) ^ (1 / 2 : ℂ) + 1) =
        I * Real.tan (θ / 4) ∧
      0 < Real.tan (θ / 4) ∧ Real.tan (θ / 4) < 1 :=
  thm5_q_circle_proved θ hθ

/-- Theorem 5(1), unit-modulus law: for a real Schur function `h` and `θ ∈ (0, π)`,
`|X(e^{iθ})| = 1` and `arg X(e^{iθ}) = θ/2 + 2 arctan(η h(-η²)) ∈ [0, θ]`, `η = tan(θ/4)`. -/
theorem thm5_unit_modulus (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) (h : ℂ → ℂ) (hh : IsRealSchur h) :
    ‖Xpl θ h‖ = 1 ∧
      Complex.arg (Xpl θ h) =
        θ / 2 + 2 * Real.arctan (Real.tan (θ / 4) * (h (-(Real.tan (θ / 4) : ℂ) ^ 2)).re) ∧
      0 ≤ Complex.arg (Xpl θ h) ∧ Complex.arg (Xpl θ h) ≤ θ :=
  thm5_unit_modulus_proved θ hθ h hh

/-- Display (16): for nodes `aᵢ ∈ (0, 1)` and `η ∈ (0, 1)`, `|b_a(-η²)| = D_pl`. -/
theorem thm5_Dpl_eq (s : ℕ) {r : ℕ} (a : Fin r → ℝ) (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) (η : ℝ)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ‖blaschke s a (-(η : ℂ) ^ 2)‖ = Dpl s a η :=
  thm5_Dpl_eq_proved s a ha η hη

/-- Theorem 5(1), exact phase and chord diameters, upper bounds: two real Schur functions agreeing
to order `s = ⌈K/2⌉` at `0`, with equal DC conductivities at distinct `cᵢ > 1`, satisfy
`|arg X₁(e^{iθ}) - arg X₂(e^{iθ})| ≤ 4 arctan(η D_pl)` and
`|X₁(e^{iθ}) - X₂(e^{iθ})| ≤ 4 η D_pl/(1 + η² D_pl²)`, with `aᵢ = q(cᵢ)²`. -/
theorem thm5_phase_upper (K : ℕ) (hK : 1 ≤ K) {r : ℕ} (c : Fin r → ℝ) (hc : ∀ i, 1 < c i)
    (hcinj : Function.Injective c) (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (h₁ h₂ : ℂ → ℂ) (hh₁ : IsRealSchur h₁) (hh₂ : IsRealSchur h₂)
    (hagree : AgreeToOrder (sOf K 2) h₁ h₂) (hcal : ∀ i, Xof 2 (c i) h₁ = Xof 2 (c i) h₂) :
    |Complex.arg (Xpl θ h₁) - Complex.arg (Xpl θ h₂)| ≤
        4 * Real.arctan (Real.tan (θ / 4) *
          Dpl (sOf K 2) (fun i => qOf (c i) ^ 2) (Real.tan (θ / 4))) ∧
      ‖Xpl θ h₁ - Xpl θ h₂‖ ≤
        4 * Real.tan (θ / 4) * Dpl (sOf K 2) (fun i => qOf (c i) ^ 2) (Real.tan (θ / 4)) /
          (1 + Real.tan (θ / 4) ^ 2 *
            Dpl (sOf K 2) (fun i => qOf (c i) ^ 2) (Real.tan (θ / 4)) ^ 2) :=
  thm5_phase_upper_proved K hK c hc hcinj θ hθ h₁ h₂ hh₁ hh₂ hagree hcal

/-- Theorem 5(1), sharpness: the pair `h± = ± b_a` attains both diameters. -/
theorem thm5_phase_sharp (K : ℕ) (hK : 1 ≤ K) {r : ℕ} (c : Fin r → ℝ) (hc : ∀ i, 1 < c i)
    (hcinj : Function.Injective c) (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ∃ h₁ h₂ : ℂ → ℂ, IsRealSchur h₁ ∧ IsRealSchur h₂ ∧ AgreeToOrder (sOf K 2) h₁ h₂ ∧
      (∀ i, Xof 2 (c i) h₁ = Xof 2 (c i) h₂) ∧
      |Complex.arg (Xpl θ h₁) - Complex.arg (Xpl θ h₂)| =
        4 * Real.arctan (Real.tan (θ / 4) *
          Dpl (sOf K 2) (fun i => qOf (c i) ^ 2) (Real.tan (θ / 4))) ∧
      ‖Xpl θ h₁ - Xpl θ h₂‖ =
        4 * Real.tan (θ / 4) * Dpl (sOf K 2) (fun i => qOf (c i) ^ 2) (Real.tan (θ / 4)) /
          (1 + Real.tan (θ / 4) ^ 2 *
            Dpl (sOf K 2) (fun i => qOf (c i) ^ 2) (Real.tan (θ / 4)) ^ 2) :=
  thm5_phase_sharp_proved K hK c hc hcinj θ hθ

/-- Theorem 5(2), bounds: `η^(2s + 2r) ≤ D_pl ≤ η^(2s)` for nodes `aᵢ ∈ (0, 1)` and `η ∈ (0, 1)`. -/
theorem thm5_Dpl_bounds (s : ℕ) {r : ℕ} (a : Fin r → ℝ) (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    η ^ (2 * s + 2 * r) ≤ Dpl s a η ∧ Dpl s a η ≤ η ^ (2 * s) :=
  thm5_Dpl_bounds_proved s a ha η hη

/-- Theorem 5(2), display (18): `(1 - a)/(1 + a) = 2√c/(c + 1)` for `a = q(c)²`, and, as `δ ↓ 0`,
`D_pl = 1 - δ (s + ∑ᵢ (1 - aᵢ)/(1 + aᵢ)) + O(δ²)` with `η = tan((π - δ)/4)`. -/
theorem thm5_slope (s : ℕ) {r : ℕ} (c : Fin r → ℝ) (hc : ∀ i, 1 < c i) :
    (∀ i, (1 - qOf (c i) ^ 2) / (1 + qOf (c i) ^ 2) = 2 * Real.sqrt (c i) / (c i + 1)) ∧
      (fun δ : ℝ => Dpl s (fun i => qOf (c i) ^ 2) (Real.tan ((Real.pi - δ) / 4)) -
          (1 - δ * (s + ∑ i, (1 - qOf (c i) ^ 2) / (1 + qOf (c i) ^ 2)))) =O[𝓝[>] 0]
        (fun δ : ℝ => δ ^ 2) :=
  thm5_slope_proved s c hc

/-- Theorem 5(2), inverse-loss scaling: for every share `γ ∈ (0, 1)` there is `C > 0` such that, for
every loss angle `δ ∈ (0, π)`, every `s ≥ 1` and nodes `aᵢ ∈ (0, 1)`, a phase diameter
`4 arctan(η D_pl) ≤ π (1 - γ)` forces `s + r ≥ C/δ`. -/
theorem thm5_inverse_loss (γ : ℝ) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Set.Ioo 0 Real.pi, ∀ s : ℕ, 1 ≤ s → ∀ r : ℕ, ∀ a : Fin r → ℝ,
      (∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) →
      4 * Real.arctan (Real.tan ((Real.pi - δ) / 4) *
          Dpl s a (Real.tan ((Real.pi - δ) / 4))) ≤ Real.pi * (1 - γ) →
      C / δ ≤ (s + r : ℝ) :=
  thm5_inverse_loss_proved γ hγ

/-- Theorem 5(3): `a ↦ (η² + a)/(1 + a η²)` is strictly increasing on `[0, 1]` for `η ∈ (0, 1)`. -/
theorem thm5_node_monotone (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun a : ℝ => (η ^ 2 + a) / (1 + a * η ^ 2)) (Set.Icc 0 1) :=
  thm5_node_monotone_proved η hη

end

end CompositeCorrelation
