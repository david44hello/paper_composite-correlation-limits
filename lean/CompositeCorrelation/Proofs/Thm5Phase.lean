-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CompositeCorrelation.Proofs.Thm2Diameters
public import CompositeCorrelation.Proofs.Thm5Algebra
import Mathlib.Tactic.Linarith

/-!
# Phase and chord diameters of unit-circle responses

The ordinary Blaschke gap already suffices. If `|x-y| ≤ 2z` with
`0 ≤ z < 1`, then `-xy ≤ (x-y)²/4 ≤ z²`. Thus the arctangent addition
formula stays on its principal branch and gives the sharp estimate at
`x = z`, `y = -z`.
-/

open Set Complex
noncomputable section
namespace CompositeCorrelation
namespace Phase

private theorem arctan_side {x y z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) (h : |x-y| ≤ 2*z) :
    Real.arctan x - Real.arctan y ≤ 2 * Real.arctan z := by
  have hs : (x - y) ^ 2 ≤ (2 * z) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg zero_le_two hz.1)).mpr h
  have hb : x * -y ≤ z ^ 2 := by nlinarith only [hs, sq_nonneg (x + y)]
  have hz' : z ^ 2 < 1 := by simpa using (sq_lt_sq₀ hz.1 zero_le_one).mpr hz.2
  have ht := hb.trans_lt hz'
  rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add ht,
    Real.two_mul_arctan (by linarith [hz.1]) hz.2, Real.arctan_le_arctan_iff]
  apply div_le_div₀ (mul_nonneg zero_le_two hz.1) _ (sub_pos.mpr hz') (sub_le_sub_left hb 1)
  simpa [sub_eq_add_neg] using (le_abs_self _).trans h

private theorem arctan_gap {x y z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) (h : |x-y| ≤ 2*z) :
    |2 * Real.arctan x - 2 * Real.arctan y| ≤ 4 * Real.arctan z := by
  have h₁ := arctan_side hz h
  have h₂ := arctan_side (x := y) (y := x) hz (by rwa [abs_sub_comm])
  rw [abs_le]
  constructor <;> linarith

private theorem chord_eq {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ = 2 * Real.sin (|arg x - arg y| / 2) := by
  have hex : Complex.exp (arg x * I) = x := by simpa [hx] using norm_mul_exp_arg_mul_I x
  have hey : Complex.exp (arg y * I) = y := by simpa [hy] using norm_mul_exp_arg_mul_I y
  have hn : y ≠ 0 := norm_ne_zero_iff.mp (by simp [hy])
  have he : Complex.exp (I * ↑(arg x - arg y)) - 1 = (x - y) / y := by
    rw [mul_comm, ofReal_sub, sub_mul, Complex.exp_sub, hex, hey, sub_div, div_self hn]
  have hpi : |(arg x - arg y) / 2| ≤ Real.pi := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    linarith [Complex.abs_arg_sub_arg_lt x y]
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (arg x - arg y)
  rwa [he, norm_div, hy, div_one, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi hpi, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h

private theorem chord_formula (η D : ℝ) :
    2 * Real.sin (4 * Real.arctan (η * D) / 2) =
      4 * η * D / (1 + η ^ 2 * D ^ 2) := by
  rw [show 4 * Real.arctan (η * D) / 2 = 2 * Real.arctan (η * D) by ring,
    Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, ← mul_div_assoc 2 (η * D), div_mul_div_comm,
    Real.mul_self_sqrt (by positivity), mul_pow, ← mul_div_assoc]
  ring

private theorem chord_bound {x y : ℂ} {η D : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : |arg x - arg y| ≤ 4 * Real.arctan (η * D)) (hz : η * D < 1) :
    ‖x - y‖ ≤ 4 * η * D / (1 + η ^ 2 * D ^ 2) := by
  have hu := Real.arctan_strictMono hz
  rw [Real.arctan_one] at hu
  rw [chord_eq hx hy, ← chord_formula]
  exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos, abs_nonneg (arg x - arg y)]) (by linarith) (by linarith)) zero_le_two

private theorem negsq {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) : |-(η ^ 2)| < 1 := by
  rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
  simpa using (sq_lt_sq₀ hη.1.le zero_le_one).mpr hη.2

private theorem eta_Dpl {r : ℕ} (s : ℕ) (a : Fin r → ℝ)
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    η * Dpl s a η ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨hl,hu⟩ := thm5_Dpl_bounds_proved s a ha η hη
  have hle := hu.trans (pow_le_one₀ hη.1.le hη.2.le)
  exact ⟨mul_nonneg hη.1.le ((pow_nonneg hη.1.le _).trans hl),
    (mul_le_of_le_one_right hη.1.le hle).trans_lt hη.2⟩

end Phase

open Phase Diameter

/-- Theorem 5, simultaneous phase and chord upper bounds. -/
public theorem thm5_phase_upper_proved (K : ℕ) (_hK : 1 ≤ K) {r : ℕ} (c : Fin r → ℝ) (hc : ∀ i, 1 < c i)
    (hcinj : Function.Injective c) (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (h₁ h₂ : ℂ → ℂ) (hh₁ : IsRealSchur h₁) (hh₂ : IsRealSchur h₂)
    (hagree : AgreeToOrder (sOf K 2) h₁ h₂) (hcal : ∀ i, Xof 2 (c i) h₁ = Xof 2 (c i) h₂) :
    |Complex.arg (Xpl θ h₁) - Complex.arg (Xpl θ h₂)| ≤
        4 * Real.arctan (Real.tan (θ / 4) *
          Dpl (sOf K 2) (fun i => qOf (c i) ^ 2) (Real.tan (θ / 4))) ∧
      ‖Xpl θ h₁ - Xpl θ h₂‖ ≤
        4 * Real.tan (θ / 4) * Dpl (sOf K 2) (fun i => qOf (c i) ^ 2) (Real.tan (θ / 4)) /
          (1 + Real.tan (θ / 4) ^ 2 *
            Dpl (sOf K 2) (fun i => qOf (c i) ^ 2) (Real.tan (θ / 4)) ^ 2) := by
  let η := Real.tan (θ / 4)
  have hη : η ∈ Ioo (0 : ℝ) 1 := (thm5_q_circle_proved θ hθ).2
  let a := fun i => qOf (c i) ^ 2
  have ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1 := fun i => coord zero_lt_two (hc i)
  have hnodes (i : Fin r) := (calibration_iff zero_lt_two (hc i) hh₁ hh₂).mp (hcal i)
  have hgap := schur_gap (sOf K 2) a ha (nodes_inj zero_lt_two hc hcinj)
    hh₁ hh₂ hagree hnodes _ (negsq hη)
  rw [ofReal_neg, ofReal_pow, thm5_Dpl_eq_proved _ a ha η hη] at hgap
  have hbound := eta_Dpl (sOf K 2) a ha hη
  obtain ⟨hu₁,harg₁,_⟩ := thm5_unit_modulus_proved θ hθ h₁ hh₁
  obtain ⟨hu₂,harg₂,_⟩ := thm5_unit_modulus_proved θ hθ h₂ hh₂
  have hphase : |arg (Xpl θ h₁) - arg (Xpl θ h₂)| ≤
      4 * Real.arctan (η * Dpl (sOf K 2) a η) := by
    rw [harg₁, harg₂, add_sub_add_left_eq_sub]
    apply arctan_gap hbound
    rw [← mul_sub, abs_mul, abs_of_pos hη.1, mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hgap hη.1.le
  exact ⟨hphase, chord_bound hu₁ hu₂ hphase hbound.2⟩

/-- Theorem 5, a single pair attains both the phase and the chord bounds. -/
public theorem thm5_phase_sharp_proved (K : ℕ) (_hK : 1 ≤ K) {r : ℕ} (c : Fin r → ℝ) (hc : ∀ i, 1 < c i)
    (_hcinj : Function.Injective c) (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ∃ h₁ h₂ : ℂ → ℂ, IsRealSchur h₁ ∧ IsRealSchur h₂ ∧ AgreeToOrder (sOf K 2) h₁ h₂ ∧
      (∀ i, Xof 2 (c i) h₁ = Xof 2 (c i) h₂) ∧
      |Complex.arg (Xpl θ h₁) - Complex.arg (Xpl θ h₂)| =
        4 * Real.arctan (Real.tan (θ / 4) *
          Dpl (sOf K 2) (fun i => qOf (c i) ^ 2) (Real.tan (θ / 4))) ∧
      ‖Xpl θ h₁ - Xpl θ h₂‖ =
        4 * Real.tan (θ / 4) * Dpl (sOf K 2) (fun i => qOf (c i) ^ 2) (Real.tan (θ / 4)) /
          (1 + Real.tan (θ / 4) ^ 2 *
            Dpl (sOf K 2) (fun i => qOf (c i) ^ 2) (Real.tan (θ / 4)) ^ 2) := by
  let η := Real.tan (θ / 4)
  have hη : η ∈ Ioo (0 : ℝ) 1 := (thm5_q_circle_proved θ hθ).2
  let a := fun i => qOf (c i) ^ 2
  have ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1 := fun i => coord zero_lt_two (hc i)
  obtain ⟨f,g,hf,hg,hfg,hnode,he₁,he₂⟩ := extremizers (sOf K 2) a ha (negsq hη)
  rw [ofReal_neg, ofReal_pow, thm5_Dpl_eq_proved _ a ha η hη] at he₁ he₂
  obtain ⟨hu₁,harg₁,_⟩ := thm5_unit_modulus_proved θ hθ f hf
  obtain ⟨hu₂,harg₂,_⟩ := thm5_unit_modulus_proved θ hθ g hg
  have hbase : 0 ≤ Real.arctan (η * Dpl (sOf K 2) a η) := by
    rw [← Real.arctan_zero, Real.arctan_le_arctan_iff]
    exact (eta_Dpl (sOf K 2) a ha hη).1
  have hphase : |arg (Xpl θ f) - arg (Xpl θ g)| =
      4 * Real.arctan (η * Dpl (sOf K 2) a η) := by
    rw [harg₁, harg₂, add_sub_add_left_eq_sub]
    change |2 * Real.arctan (η * (f (-(η : ℂ) ^ 2)).re) -
      2 * Real.arctan (η * (g (-(η : ℂ) ^ 2)).re)| = _
    rw [he₁, he₂, mul_neg, Real.arctan_neg, abs_of_nonneg (by linarith)]
    ring
  refine ⟨f,g,hf,hg,hfg,fun i => (calibration_iff zero_lt_two (hc i) hf hg).mpr (hnode i),
    hphase, ?_⟩
  rw [chord_eq hu₁ hu₂, hphase]
  exact chord_formula _ _

end CompositeCorrelation
