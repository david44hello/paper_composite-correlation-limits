-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CompositeCorrelation.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 5: algebra on the unit circle

* `thm5_q_circle_proved`: `q(e^{iθ}) = i tan(θ/4)` with the principal square root, `θ ∈ (0, π)`.
* `thm5_unit_modulus_proved`: `|X(e^{iθ})| = 1`, `arg X(e^{iθ}) = θ/2 + 2 arctan(η h(-η²)) ∈ [0, θ]`.
* `thm5_Dpl_eq_proved`: `|b_a(-η²)| = D_pl`.
* `thm5_Dpl_bounds_proved`: `η^(2s + 2r) ≤ D_pl ≤ η^(2s)`.
* `thm5_node_monotone_proved`: `a ↦ (η² + a)/(1 + a η²)` is strictly increasing on `[0, 1]`.

The two circle identities rest on `w = cos ψ + i sin ψ` with `cos² ψ + sin² ψ = 1`:
`w² - 1 = 2 i sin ψ · w`, `w² + 1 = 2 cos ψ · w`, and `(1 + i tan φ)/(1 - i tan φ) = w²` for
`w = e^{iφ}`.
-/

@[expose] public section

namespace CompositeCorrelation

open Complex

noncomputable section

namespace Thm5Algebra

/-- The unit-circle point `cos ψ + i sin ψ` squared is `exp(2iψ)`. -/
theorem exp_two_mul_eq_sq (ψ : ℝ) :
    Complex.exp (((2 * ψ : ℝ) : ℂ) * I) = ((Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * I) ^ 2 := by
  rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, sq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Cayley transform on the real line: `(1 + i t)/(1 - i t) = exp(2 i arctan t)`. -/
theorem cayley_eq_exp (t : ℝ) :
    (1 + I * (t : ℂ)) / (1 - I * (t : ℂ)) = Complex.exp (((2 * Real.arctan t : ℝ) : ℂ) * I) := by
  set φ := Real.arctan t with hφ
  have hc : 0 < Real.cos φ := Real.cos_arctan_pos t
  have hcC : (Real.cos φ : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have ht : t = Real.sin φ / Real.cos φ := by
    rw [← Real.tan_eq_sin_div_cos, hφ, Real.tan_arctan]
  have hcs : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    rw [add_comm]
    exact_mod_cast Real.sin_sq_add_cos_sq φ
  set c : ℂ := (Real.cos φ : ℂ) with hcdef
  set s : ℂ := (Real.sin φ : ℂ) with hsdef
  have htC : (t : ℂ) = s / c := by rw [ht, Complex.ofReal_div]
  have hnum : 1 + I * (t : ℂ) = (c + s * I) / c := by
    rw [htC]; field_simp
  have hden : 1 - I * (t : ℂ) = (c - s * I) / c := by
    rw [htC]; field_simp
  have hcsI : c - s * I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [hcdef, hsdef] at hre
    exact hc.ne' hre
  rw [hnum, hden, div_div_div_cancel_right₀ hcC, exp_two_mul_eq_sq, div_eq_iff hcsI]
  linear_combination (-(c + s * I)) * hcs + ((c + s * I) * s ^ 2) * Complex.I_sq

/-- `|h(-η²)| ≤ 1` on the real part, for a real Schur `h` and `η ∈ (0, 1)`. -/
theorem abs_re_le_one {h : ℂ → ℂ} (hh : IsRealSchur h) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    |(h (-(η : ℂ) ^ 2)).re| ≤ 1 := by
  have hz : (-(η : ℂ) ^ 2) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hη0]
    nlinarith
  exact (Complex.abs_re_le_norm _).trans (hh.norm_le_one _ hz)

/-- For `aᵢ ∈ (0, 1)` and `η ∈ (0, 1)`: `η² ≤ (η² + a)/(1 + a η²) ≤ 1`. -/
theorem node_factor_bounds {η a : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    η ^ 2 ≤ (η ^ 2 + a) / (1 + a * η ^ 2) ∧ (η ^ 2 + a) / (1 + a * η ^ 2) ≤ 1 := by
  have hden : 0 < 1 + a * η ^ 2 := by nlinarith [mul_nonneg ha0.le (sq_nonneg η)]
  have hη2 : η ^ 2 ≤ 1 := by nlinarith
  have hη4 : η ^ 2 * η ^ 2 ≤ 1 := by nlinarith
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_left hη4 ha0.le]
  · rw [div_le_one hden]
    nlinarith [mul_nonneg (sub_nonneg.2 ha1.le) (sub_nonneg.2 hη2)]

end Thm5Algebra

open Thm5Algebra

theorem thm5_q_circle_proved (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (Complex.exp (θ * I) ^ (1 / 2 : ℂ) - 1) / (Complex.exp (θ * I) ^ (1 / 2 : ℂ) + 1) =
        I * Real.tan (θ / 4) ∧
      0 < Real.tan (θ / 4) ∧ Real.tan (θ / 4) < 1 := by
  obtain ⟨hθ0, hθπ⟩ := hθ
  have hpi := Real.pi_pos
  have hsqrt : Complex.exp (θ * I) ^ (1 / 2 : ℂ) =
      ((Real.cos (θ / 4) : ℂ) + (Real.sin (θ / 4) : ℂ) * I) ^ 2 := by
    have him : (θ * I : ℂ).im = θ := by simp
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith), ← exp_two_mul_eq_sq]
    congr 1
    push_cast
    ring
  have hc : 0 < Real.cos (θ / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcC : (Real.cos (θ / 4) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcs : (Real.cos (θ / 4) : ℂ) ^ 2 + (Real.sin (θ / 4) : ℂ) ^ 2 = 1 := by
    rw [add_comm]
    exact_mod_cast Real.sin_sq_add_cos_sq (θ / 4)
  set c : ℂ := (Real.cos (θ / 4) : ℂ) with hcdef
  set s : ℂ := (Real.sin (θ / 4) : ℂ) with hsdef
  have hw : c + s * I ≠ 0 := by
    rw [hcdef, hsdef, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    exact Complex.exp_ne_zero _
  have hnum : (c + s * I) ^ 2 - 1 = 2 * s * I * (c + s * I) := by
    linear_combination hcs - s ^ 2 * Complex.I_sq
  have hden : (c + s * I) ^ 2 + 1 = 2 * c * (c + s * I) := by
    linear_combination -hcs + s ^ 2 * Complex.I_sq
  refine ⟨?_, ?_, ?_⟩
  · rw [hsqrt, hnum, hden, Real.tan_eq_sin_div_cos, Complex.ofReal_div, ← hcdef, ← hsdef]
    field_simp
  · exact Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  · rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)

theorem thm5_unit_modulus_proved (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) (h : ℂ → ℂ)
    (hh : IsRealSchur h) :
    ‖Xpl θ h‖ = 1 ∧
      Complex.arg (Xpl θ h) =
        θ / 2 + 2 * Real.arctan (Real.tan (θ / 4) * (h (-(Real.tan (θ / 4) : ℂ) ^ 2)).re) ∧
      0 ≤ Complex.arg (Xpl θ h) ∧ Complex.arg (Xpl θ h) ≤ θ := by
  obtain ⟨hθ0, hθπ⟩ := hθ
  have hpi := Real.pi_pos
  set η := Real.tan (θ / 4) with hηdef
  set y := (h (-(η : ℂ) ^ 2)).re with hydef
  have hη0 : 0 < η := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hη1 : η < 1 := by
    rw [hηdef, ← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  have hy := abs_le.mp (abs_re_le_one hh hη0 hη1)
  have harctanη : Real.arctan η = θ / 4 := Real.arctan_tan (by linarith) (by linarith)
  have hup : Real.arctan (η * y) ≤ θ / 4 := by
    rw [← harctanη]
    exact Real.arctan_strictMono.monotone (by nlinarith [hy.2])
  have hlo : -(θ / 4) ≤ Real.arctan (η * y) := by
    rw [← harctanη, ← Real.arctan_neg]
    exact Real.arctan_strictMono.monotone (by nlinarith [hy.1])
  have hX : Xpl θ h = Complex.exp (((θ / 2 + 2 * Real.arctan (η * y) : ℝ) : ℂ) * I) := by
    have hkey : (1 + I * (η : ℂ) * (y : ℂ)) / (1 - I * (η : ℂ) * (y : ℂ)) =
        Complex.exp (((2 * Real.arctan (η * y) : ℝ) : ℂ) * I) := by
      rw [mul_assoc, ← Complex.ofReal_mul]
      exact cayley_eq_exp _
    rw [Xpl, ← hηdef, ← hydef, hkey, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have harg : Complex.arg (Xpl θ h) = θ / 2 + 2 * Real.arctan (η * y) := by
    rw [hX, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
  refine ⟨?_, harg, ?_, ?_⟩
  · rw [hX]
    exact Complex.norm_exp_ofReal_mul_I _
  · rw [harg]; linarith
  · rw [harg]; linarith

theorem thm5_Dpl_eq_proved (s : ℕ) {r : ℕ} (a : Fin r → ℝ) (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ‖blaschke s a (-(η : ℂ) ^ 2)‖ = Dpl s a η := by
  unfold blaschke Dpl
  rw [norm_mul, norm_prod, norm_pow, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hη.1, ← pow_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨ha0, _⟩ := ha i
  have hden : 0 < 1 + a i * η ^ 2 := by nlinarith [mul_nonneg ha0.le (sq_nonneg η)]
  have hnum : 0 < η ^ 2 + a i := by nlinarith [sq_nonneg η]
  have hval : (-(η : ℂ) ^ 2 - (a i : ℂ)) / (1 - (a i : ℂ) * -(η : ℂ) ^ 2) =
      (((-((η ^ 2 + a i) / (1 + a i * η ^ 2))) : ℝ) : ℂ) := by
    have hdenC : (1 + (a i : ℂ) * (η : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden.ne'
    push_cast
    field_simp
    ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hnum hden)]

theorem thm5_Dpl_bounds_proved (s : ℕ) {r : ℕ} (a : Fin r → ℝ)
    (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    η ^ (2 * s + 2 * r) ≤ Dpl s a η ∧ Dpl s a η ≤ η ^ (2 * s) := by
  have hfac : ∀ i, η ^ 2 ≤ (η ^ 2 + a i) / (1 + a i * η ^ 2) ∧
      (η ^ 2 + a i) / (1 + a i * η ^ 2) ≤ 1 := fun i =>
    node_factor_bounds hη.1 hη.2 (ha i).1 (ha i).2
  have hpow : 0 ≤ η ^ (2 * s) := pow_nonneg hη.1.le _
  unfold Dpl
  constructor
  · rw [pow_add]
    apply mul_le_mul_of_nonneg_left _ hpow
    calc η ^ (2 * r) = ∏ _i : Fin r, η ^ 2 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ ≤ ∏ i, (η ^ 2 + a i) / (1 + a i * η ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => sq_nonneg η) (fun i _ => (hfac i).1)
  · calc η ^ (2 * s) * ∏ i, (η ^ 2 + a i) / (1 + a i * η ^ 2) ≤ η ^ (2 * s) * 1 :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_one₀ (fun i _ => (sq_nonneg η).trans (hfac i).1) (fun i _ => (hfac i).2))
            hpow
      _ = η ^ (2 * s) := mul_one _

theorem thm5_node_monotone_proved (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun a : ℝ => (η ^ 2 + a) / (1 + a * η ^ 2)) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  obtain ⟨hη0, hη1⟩ := hη
  have hx0 : 0 < 1 + x * η ^ 2 := by nlinarith [mul_nonneg hx.1 (sq_nonneg η)]
  have hy0 : 0 < 1 + y * η ^ 2 := by nlinarith [mul_nonneg hy.1 (sq_nonneg η)]
  have hη2 : η ^ 2 < 1 := by nlinarith
  have hη4 : η ^ 2 * η ^ 2 < 1 := by nlinarith [sq_nonneg η]
  show (η ^ 2 + x) / (1 + x * η ^ 2) < (η ^ 2 + y) / (1 + y * η ^ 2)
  rw [div_lt_div_iff₀ hx0 hy0]
  nlinarith [mul_pos (sub_pos.2 hxy) (sub_pos.2 hη4)]

end

end CompositeCorrelation
