-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Definitions for the composite-correlation statements

The named objects that the statements use.

* `qOf κ`: the contrast coordinate `q(κ) = (√κ - 1)/(√κ + 1)`.
* `blaschke s a z`: the Blaschke product `b_a(z) = z^s ∏ᵢ (z - aᵢ)/(1 - aᵢ z)` with real nodes `aᵢ`.
* `IsRealSchur h`: `h` is holomorphic on the open unit disk `𝔻`, maps `𝔻` into the closed unit disk,
  and is real-symmetric, `h(z̄) = conj (h z)`.
* `AgreeToOrder s f g`: `f` and `g` have the same first `s` Taylor coefficients at `0`
  (equal derivatives of orders `0, …, s-1` at `0`).
* `Xof p κ h`: the conductivity `X(κ) = √κ (1 + q h(q^p))/(1 - q h(q^p))` of the representation
  `X(κ) = √κ (1 + q h(q^p))/(1 - q h(q^p))` with `q = q(κ)`.
* `Fκ κ p = 1/(1 - (1 - κ⁻¹) p)`: the spectral kernel of the Stieltjes representation.
* `lowerHS d φ κ`, `upperHS d φ κ`: the `d`-dimensional Hashin–Shtrikman bounds.
* `Dpl s a η`: `η^(2s) ∏ᵢ (η² + aᵢ)/(1 + aᵢ η²)`, the planar unit-circle diameter factor.
* `Fabs p s a t`, `Pfac p α t`: the bandwise absolute-error profile `F(a,t)` and the fixed-volume
  fraction factor `P(α,t)` in the coordinate `t = q^p`.
-/

@[expose] public section

namespace CompositeCorrelation

open Complex

noncomputable section

/-- The contrast coordinate `q(κ) = (√κ - 1)/(√κ + 1)` for a real contrast `κ > 0`. -/
def qOf (κ : ℝ) : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)

/-- The Blaschke product `b_a(z) = z^s ∏ᵢ (z - aᵢ)/(1 - aᵢ z)` with real nodes `a : Fin r → ℝ`. -/
def blaschke (s : ℕ) {r : ℕ} (a : Fin r → ℝ) (z : ℂ) : ℂ :=
  z ^ s * ∏ i, (z - (a i : ℂ)) / (1 - (a i : ℂ) * z)

/-- A real Schur function: holomorphic on the open unit disk, with values in the closed unit disk,
and real-symmetric, `h (conj z) = conj (h z)`. -/
structure IsRealSchur (h : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1)
  norm_le_one : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖h z‖ ≤ 1
  conj_symm : ∀ z ∈ Metric.ball (0 : ℂ) 1, h ((starRingEnd ℂ) z) = (starRingEnd ℂ) (h z)

/-- `f` and `g` share their first `s` Taylor coefficients at `0`: the derivatives of orders
`0, 1, …, s - 1` at `0` coincide. -/
def AgreeToOrder (s : ℕ) (f g : ℂ → ℂ) : Prop :=
  ∀ k < s, iteratedDeriv k f 0 = iteratedDeriv k g 0

/-- `s = ⌈K/p⌉`, the number of Taylor coefficients of `h` fixed by `S₁, …, S_K`. -/
def sOf (K p : ℕ) : ℕ := (K + p - 1) / p

/-- The planar response on the unit circle `κ = e^{iθ}` attached to a real Schur function `h`:
`X(e^{iθ}) = e^{iθ/2} (1 + iη h(-η²))/(1 - iη h(-η²))` with `η = tan(θ/4)`. -/
def Xpl (θ : ℝ) (h : ℂ → ℂ) : ℂ :=
  Complex.exp ((θ / 2 : ℝ) * I) *
    ((1 + I * (Real.tan (θ / 4) : ℂ) * ((h (-(Real.tan (θ / 4) : ℂ) ^ 2)).re : ℂ)) /
      (1 - I * (Real.tan (θ / 4) : ℂ) * ((h (-(Real.tan (θ / 4) : ℂ) ^ 2)).re : ℂ)))

/-- The conductivity `X(κ) = √κ (1 + q h(q^p))/(1 - q h(q^p))` attached to a real Schur function
`h`, with `q = q(κ)`. For a real Schur function `h (q^p)` is real; `Xof` uses its real part. -/
def Xof (p : ℕ) (κ : ℝ) (h : ℂ → ℂ) : ℝ :=
  Real.sqrt κ * (1 + qOf κ * (h ((qOf κ : ℂ) ^ p)).re) / (1 - qOf κ * (h ((qOf κ : ℂ) ^ p)).re)

/-- The spectral kernel `F_κ(p) = 1/(1 - (1 - κ⁻¹) p)`. -/
def Fκ (κ p : ℝ) : ℝ := 1 / (1 - (1 - κ⁻¹) * p)

/-- The `d`-dimensional Hashin–Shtrikman lower bound
`L_HS(φ, κ) = 1 + φ / ((κ - 1)⁻¹ + (1 - φ)/d)`. -/
def lowerHS (d : ℕ) (φ κ : ℝ) : ℝ := 1 + φ / ((κ - 1)⁻¹ + (1 - φ) / d)

/-- The `d`-dimensional Hashin–Shtrikman upper bound
`U_HS(φ, κ) = κ - (1 - φ) / ((κ - 1)⁻¹ - φ/(d κ))`. -/
def upperHS (d : ℕ) (φ κ : ℝ) : ℝ := κ - (1 - φ) / ((κ - 1)⁻¹ - φ / (d * κ))

/-- The planar unit-circle diameter factor `D_pl = η^(2s) ∏ᵢ (η² + aᵢ)/(1 + aᵢ η²)`. -/
def Dpl (s : ℕ) {r : ℕ} (a : Fin r → ℝ) (η : ℝ) : ℝ :=
  η ^ (2 * s) * ∏ i, (η ^ 2 + a i) / (1 + a i * η ^ 2)

/-- `q(t) = t^(1/p)`, the contrast coordinate as a function of `t = q^p`. -/
def qOfT (p : ℕ) (t : ℝ) : ℝ := t ^ ((1 : ℝ) / p)

/-- `κ(t) = ((1 + q)/(1 - q))²` with `q = t^(1/p)`. -/
def κOfT (p : ℕ) (t : ℝ) : ℝ := ((1 + qOfT p t) / (1 - qOfT p t)) ^ 2

/-- The bandwise absolute-error profile `F(a, t) = (κ(t) - 1)/2 · t^s · |(t - a)/(1 - a t)|`. -/
def Fabs (p s : ℕ) (a t : ℝ) : ℝ :=
  (κOfT p t - 1) / 2 * t ^ s * |(t - a) / (1 - a * t)|

/-- `w(α, t) = (α - q)/(1 - q α)` with `q = t^(1/p)`. -/
def wOf (p : ℕ) (α t : ℝ) : ℝ := (α - qOfT p t) / (1 - qOfT p t * α)

/-- The fixed-volume-fraction factor `P(α, t) = (1 - w²)/(1 - w² t²)`. -/
def Pfac (p : ℕ) (α t : ℝ) : ℝ := (1 - wOf p α t ^ 2) / (1 - wOf p α t ^ 2 * t ^ 2)

end

end CompositeCorrelation
