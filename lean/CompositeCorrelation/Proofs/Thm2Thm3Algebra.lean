-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CompositeCorrelation.Defs.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Algebraic parts of Theorems 2 and 3

Proofs of the elementary algebraic statements: the facts about `q(κ)`, the minimax relative error,
the even/odd parity, the planar Hashin–Shtrikman endpoints and peaks, the two-point match and the
nested-laminate closed form.
-/

@[expose] public section

namespace CompositeCorrelation

noncomputable section

/-! ## Helpers on `q(κ)` -/

/-- Every `κ > 1` is `s²` for some `s > 1`. -/
lemma alg23_exists_sq_of_one_lt (κ : ℝ) (hκ : 1 < κ) : ∃ s : ℝ, 1 < s ∧ κ = s ^ 2 := by
  refine ⟨Real.sqrt κ, ?_, (Real.sq_sqrt (by linarith)).symm⟩
  have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hκ
  rwa [Real.sqrt_one] at this

lemma alg23_sqrt_sq_of_one_lt (s : ℝ) (hs : 1 < s) : Real.sqrt (s ^ 2) = s := Real.sqrt_sq (by linarith)

lemma alg23_qOf_sq (s : ℝ) (hs : 1 < s) : qOf (s ^ 2) = (s - 1) / (s + 1) := by
  simp only [qOf, alg23_sqrt_sq_of_one_lt s hs]

theorem qOf_facts_proved (κ : ℝ) (hκ : 1 < κ) :
    0 < qOf κ ∧ qOf κ < 1 ∧ 4 * qOf κ * Real.sqrt κ / (1 - qOf κ ^ 2) = κ - 1 := by
  obtain ⟨s, hs, rfl⟩ := alg23_exists_sq_of_one_lt κ hκ
  rw [alg23_qOf_sq s hs, alg23_sqrt_sq_of_one_lt s hs]
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  refine ⟨div_pos (by linarith) hs1, (div_lt_one hs1).2 (by linarith), ?_⟩
  have h2 : 1 - ((s - 1) / (s + 1)) ^ 2 = 4 * s / (s + 1) ^ 2 := by
    field_simp
    ring
  have h3 : 4 * s / (s + 1) ^ 2 ≠ 0 := by positivity
  rw [h2, div_eq_iff h3]
  field_simp
  ring

/-! ## Minimax relative error -/

theorem thm2_minimax_relative_proved (q D X₁ : ℝ) (hq : 0 < q) (hD : 0 ≤ D) (hqD : q * D < 1)
    (hX₁ : 0 < X₁) :
    let X₂ := X₁ * ((1 + q * D) / (1 - q * D)) ^ 2
    let Xh := 2 * X₁ * X₂ / (X₁ + X₂)
    |Xh / X₁ - 1| = 2 * q * D / (1 + q ^ 2 * D ^ 2) ∧
      |Xh / X₂ - 1| = 2 * q * D / (1 + q ^ 2 * D ^ 2) ∧
      ∀ x : ℝ, 2 * q * D / (1 + q ^ 2 * D ^ 2) ≤ max |x / X₁ - 1| |x / X₂ - 1| := by
  intro X₂ Xh
  have h1 : 0 < 1 - q * D := by linarith
  have h1' : 1 - q * D ≠ 0 := h1.ne'
  have hR : 0 < ((1 + q * D) / (1 - q * D)) ^ 2 := by
    have : 0 < 1 + q * D := by nlinarith [mul_nonneg hq.le hD]
    positivity
  have hX₂ : 0 < X₂ := mul_pos hX₁ hR
  have hsum : X₁ + X₂ ≠ 0 := by linarith
  have hX₁' : X₁ ≠ 0 := hX₁.ne'
  have hX₂' : X₂ ≠ 0 := hX₂.ne'
  have hden : 0 < 1 + q ^ 2 * D ^ 2 := by positivity
  have hX₂def : X₂ = X₁ * ((1 + q * D) / (1 - q * D)) ^ 2 := rfl
  have hXhdef : Xh = 2 * X₁ * X₂ / (X₁ + X₂) := rfl
  have e1 : Xh / X₁ - 1 = 2 * q * D / (1 + q ^ 2 * D ^ 2) := by
    rw [hXhdef, hX₂def]
    field_simp
    ring
  have e2 : Xh / X₂ - 1 = -(2 * q * D / (1 + q ^ 2 * D ^ 2)) := by
    rw [hXhdef, hX₂def]
    field_simp
    ring
  have hE : 0 ≤ 2 * q * D / (1 + q ^ 2 * D ^ 2) := by positivity
  refine ⟨by rw [e1, abs_of_nonneg hE], by rw [e2, abs_neg, abs_of_nonneg hE], ?_⟩
  intro x
  rcases le_total Xh x with hx | hx
  · have : Xh / X₁ - 1 ≤ x / X₁ - 1 := by
      have := div_le_div_of_nonneg_right hx hX₁.le
      linarith
    calc 2 * q * D / (1 + q ^ 2 * D ^ 2) = Xh / X₁ - 1 := e1.symm
      _ ≤ x / X₁ - 1 := this
      _ ≤ |x / X₁ - 1| := le_abs_self _
      _ ≤ _ := le_max_left _ _
  · have : x / X₂ - 1 ≤ Xh / X₂ - 1 := by
      have := div_le_div_of_nonneg_right hx hX₂.le
      linarith
    calc 2 * q * D / (1 + q ^ 2 * D ^ 2) = -(Xh / X₂ - 1) := by rw [e2, neg_neg]
      _ ≤ -(x / X₂ - 1) := neg_le_neg this
      _ ≤ |x / X₂ - 1| := neg_le_abs _
      _ ≤ _ := le_max_right _ _

/-! ## Even/odd parity -/

theorem thm2_parity_proved (K : ℕ) (κ : ℝ) (hκ : 1 < κ) :
    ‖blaschke (sOf K 2) (Fin.elim0 : Fin 0 → ℝ) ((qOf κ : ℂ) ^ 2)‖ =
      if Even K then qOf κ ^ K else qOf κ ^ (K + 1) := by
  have hq : 0 < qOf κ := (qOf_facts_proved κ hκ).1
  simp only [blaschke, Fin.prod_univ_zero, mul_one, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hq]
  rw [← pow_mul]
  unfold sOf
  split_ifs with hK
  · obtain ⟨m, rfl⟩ := hK
    congr 1
    omega
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hK
    congr 1
    omega

/-! ## Planar Hashin–Shtrikman bounds -/

/-- Closed form of the planar upper Hashin–Shtrikman bound. -/
lemma alg23_upperHS_two (φ κ : ℝ) (hκ : 1 < κ) (hφ : φ < 1) :
    upperHS 2 φ κ = κ * (2 + φ * (κ - 1)) / (2 * κ - φ * (κ - 1)) := by
  have h1 : κ - 1 ≠ 0 := by linarith
  have hk : κ ≠ 0 := by linarith
  have hA : 2 * κ - φ * (κ - 1) ≠ 0 := by nlinarith [mul_pos (sub_pos.2 hφ) (sub_pos.2 hκ)]
  have e : (κ - 1)⁻¹ - φ / (2 * κ) = (2 * κ - φ * (κ - 1)) / (2 * κ * (κ - 1)) := by
    field_simp
  simp only [upperHS, Nat.cast_ofNat]
  rw [e, div_div_eq_mul_div, eq_div_iff hA, sub_mul, div_mul_cancel₀ _ hA]
  ring

/-- Closed form of the planar lower Hashin–Shtrikman bound. -/
lemma alg23_lowerHS_two (φ κ : ℝ) (hκ : 1 < κ) (hφ : φ < 1) :
    lowerHS 2 φ κ = (2 + (1 + φ) * (κ - 1)) / (2 + (1 - φ) * (κ - 1)) := by
  have h1 : κ - 1 ≠ 0 := by linarith
  have hB : 2 + (1 - φ) * (κ - 1) ≠ 0 := by nlinarith [mul_pos (sub_pos.2 hφ) (sub_pos.2 hκ)]
  have e : (κ - 1)⁻¹ + (1 - φ) / 2 = (2 + (1 - φ) * (κ - 1)) / (2 * (κ - 1)) := by
    field_simp
  simp only [lowerHS, Nat.cast_ofNat]
  rw [e]
  field_simp
  ring

/-- The Möbius map `z ↦ (a + c z)/(1 + a c z)`, `|a| < 1`, `c = ±1`, is a real Schur function. -/
lemma alg23_mobius_isRealSchur (a c : ℝ) (ha : |a| < 1) (hc : c = 1 ∨ c = -1) :
    IsRealSchur (fun z : ℂ => ((a : ℂ) + (c : ℂ) * z) / (1 + (a : ℂ) * (c : ℂ) * z)) := by
  have ha2 : a ^ 2 < 1 := by
    have := sq_abs a
    nlinarith [abs_nonneg a]
  have hz2 : ∀ z ∈ Metric.ball (0 : ℂ) 1, z.re ^ 2 + z.im ^ 2 < 1 := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have key : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Complex.normSq ((a : ℂ) + (c : ℂ) * z) ≤ Complex.normSq (1 + (a : ℂ) * (c : ℂ) * z) := by
    intro z hz
    have hzz := hz2 z hz
    rcases hc with rfl | rfl <;>
    ( simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      nlinarith [mul_nonneg (sub_nonneg.2 ha2.le) (sub_nonneg.2 hzz.le)] )
  have hden : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + (a : ℂ) * (c : ℂ) * z) ≠ 0 := by
    intro z hz h
    have hz' : ‖z‖ < 1 := by simpa using hz
    have hc1 : |c| = 1 := by rcases hc with rfl | rfl <;> simp
    have h2 : (a : ℂ) * (c : ℂ) * z = -1 := by linear_combination h
    have h3 := congrArg norm h2
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hc1, norm_neg, norm_one, mul_one] at h3
    have : |a| * ‖z‖ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hz'.le (abs_nonneg a)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) (hden z hz)
  · intro z hz
    rw [norm_div, div_le_one (norm_pos_iff.2 (hden z hz)), Complex.norm_def, Complex.norm_def]
    exact Real.sqrt_le_sqrt (key z hz)
  · intro z _
    simp [map_div₀, Complex.conj_ofReal]

/-- `h(q²)` for the Möbius map, as a real number. -/
lemma alg23_mobius_re (β c x : ℝ) :
    (((β : ℂ) + (c : ℂ) * (x : ℂ) ^ 2) / (1 + (β : ℂ) * (c : ℂ) * (x : ℂ) ^ 2)).re =
      (β + c * x ^ 2) / (1 + β * c * x ^ 2) := by
  rw [show ((β : ℂ) + (c : ℂ) * (x : ℂ) ^ 2) / (1 + (β : ℂ) * (c : ℂ) * (x : ℂ) ^ 2) =
      (((β + c * x ^ 2) / (1 + β * c * x ^ 2) : ℝ) : ℂ) by push_cast; ring]
  exact Complex.ofReal_re _

lemma alg23_Xof_mobius (κ β c : ℝ) :
    Xof 2 κ (fun z : ℂ => ((β : ℂ) + (c : ℂ) * z) / (1 + (β : ℂ) * (c : ℂ) * z)) =
      Real.sqrt κ * (1 + qOf κ * ((β + c * qOf κ ^ 2) / (1 + β * c * qOf κ ^ 2))) /
        (1 - qOf κ * ((β + c * qOf κ ^ 2) / (1 + β * c * qOf κ ^ 2))) := by
  simp only [Xof]
  rw [alg23_mobius_re]

/-- Clearing the inner fraction: `s (1 + q N/M)/(1 - q N/M) = s (M + q N)/(M - q N)`. -/
lemma alg23_ratio_clear (s q N M : ℝ) (hM : M ≠ 0) :
    s * (1 + q * (N / M)) / (1 - q * (N / M)) = s * (M + q * N) / (M - q * N) := by
  have e1 : 1 + q * (N / M) = (M + q * N) / M := by
    field_simp
  have e2 : 1 - q * (N / M) = (M - q * N) / M := by
    field_simp
  rw [e1, e2, mul_div_assoc, div_div_div_cancel_right₀ hM, ← mul_div_assoc]

theorem thm2_hs2d_endpoints_proved (φ κ : ℝ) (hφ : φ ∈ Set.Ioo (0 : ℝ) 1) (hκ : 1 < κ) :
    let α : ℂ := 2 * φ - 1
    IsRealSchur (fun z => (α + z) / (1 + α * z)) ∧ IsRealSchur (fun z => (α - z) / (1 - α * z)) ∧
      Xof 2 κ (fun z => (α + z) / (1 + α * z)) = upperHS 2 φ κ ∧
      Xof 2 κ (fun z => (α - z) / (1 - α * z)) = lowerHS 2 φ κ := by
  intro α
  obtain ⟨hφ0, hφ1⟩ := hφ
  have hβ : |2 * φ - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hfp : (fun z : ℂ => (α + z) / (1 + α * z)) =
      fun z : ℂ => (((2 * φ - 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * z) /
        (1 + ((2 * φ - 1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * z) := by
    funext z
    simp only [α]
    push_cast
    ring
  have hfm : (fun z : ℂ => (α - z) / (1 - α * z)) =
      fun z : ℂ => (((2 * φ - 1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * z) /
        (1 + ((2 * φ - 1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) * z) := by
    funext z
    simp only [α]
    push_cast
    ring
  rw [hfp, hfm, alg23_Xof_mobius, alg23_Xof_mobius]
  refine ⟨alg23_mobius_isRealSchur _ _ hβ (Or.inl rfl), alg23_mobius_isRealSchur _ _ hβ (Or.inr rfl), ?_, ?_⟩
  all_goals
    obtain ⟨s, hs, rfl⟩ := alg23_exists_sq_of_one_lt κ hκ
    rw [alg23_sqrt_sq_of_one_lt s hs]
    have hq := (qOf_facts_proved (s ^ 2) hκ)
    have hqd := alg23_qOf_sq s hs
    set q := qOf (s ^ 2) with hqdef
    obtain ⟨hq0, hq1, -⟩ := hq
  · -- upper
    rw [alg23_upperHS_two φ (s ^ 2) hκ hφ1]
    have hM : 1 + (2 * φ - 1) * 1 * q ^ 2 ≠ 0 := by nlinarith [sq_nonneg q, mul_pos hq0 hq0]
    rw [alg23_ratio_clear _ _ _ _ hM]
    have hD : 1 + (2 * φ - 1) * 1 * q ^ 2 - q * (2 * φ - 1 + 1 * q ^ 2) ≠ 0 := by
      have : 1 + (2 * φ - 1) * 1 * q ^ 2 - q * (2 * φ - 1 + 1 * q ^ 2) =
          (1 - q) * (1 + q ^ 2 + 2 * q * (1 - φ)) := by ring
      rw [this]
      have : 0 < (1 - q) * (1 + q ^ 2 + 2 * q * (1 - φ)) := by
        apply mul_pos (by linarith)
        nlinarith [sq_nonneg q]
      exact this.ne'
    have hA : 2 * s ^ 2 - φ * (s ^ 2 - 1) ≠ 0 := by nlinarith
    rw [div_eq_div_iff hD hA, hqd]
    have : s + 1 ≠ 0 := by linarith
    field_simp
    ring
  · -- lower
    rw [alg23_lowerHS_two φ (s ^ 2) hκ hφ1]
    have hM : 1 + (2 * φ - 1) * -1 * q ^ 2 ≠ 0 := by nlinarith [sq_nonneg q, mul_pos hq0 hq0]
    rw [alg23_ratio_clear _ _ _ _ hM]
    have hD : 1 + (2 * φ - 1) * -1 * q ^ 2 - q * (2 * φ - 1 + -1 * q ^ 2) ≠ 0 := by
      have : 1 + (2 * φ - 1) * -1 * q ^ 2 - q * (2 * φ - 1 + -1 * q ^ 2) =
          (1 + q) * ((1 - q) ^ 2 + 2 * q * (1 - φ)) := by ring
      rw [this]
      have : 0 < (1 + q) * ((1 - q) ^ 2 + 2 * q * (1 - φ)) := by
        apply mul_pos (by linarith)
        nlinarith [sq_nonneg (1 - q)]
      exact this.ne'
    have hB : 2 + (1 - φ) * (s ^ 2 - 1) ≠ 0 := by nlinarith
    rw [div_eq_div_iff hD hB, hqd]
    have : s + 1 ≠ 0 := by linarith
    field_simp
    ring

/-- Positivity of the denominators `A = 2s² - φ(s² - 1)`, `B = 2 + (1 - φ)(s² - 1)`,
`C = 2 + (1 + φ)(s² - 1)`. -/
lemma alg23_hs2d_denoms_pos (s φ : ℝ) (hs : 1 < s) (hφ0 : 0 ≤ φ) (hφ : φ < 1) :
    0 < 2 * s ^ 2 - φ * (s ^ 2 - 1) ∧ 0 < 2 + (1 - φ) * (s ^ 2 - 1) ∧
      0 < 2 + (1 + φ) * (s ^ 2 - 1) := by
  have hs2 : 0 < s ^ 2 - 1 := by nlinarith
  have h1 := mul_pos (sub_pos.2 hφ) hs2
  have h2 := mul_nonneg hφ0 hs2.le
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The planar Hashin–Shtrikman gap identity, cleared of denominators. -/
lemma alg23_hs2d_gap_key (s φ : ℝ) :
    (s ^ 2 - 1) * (s - 1) ^ 2 * ((2 * s ^ 2 - φ * (s ^ 2 - 1)) * (2 + (1 - φ) * (s ^ 2 - 1))) -
      (s ^ 2 * (2 + φ * (s ^ 2 - 1)) * (2 + (1 - φ) * (s ^ 2 - 1)) -
        (2 * s ^ 2 - φ * (s ^ 2 - 1)) * (2 + (1 + φ) * (s ^ 2 - 1))) * (s + 1) ^ 2 =
      2 * (s - 1) ^ 3 * (s ^ 2 + 1) * (φ * s + φ - s) ^ 2 * (s + 1) := by
  ring

theorem thm2_hs2d_gap_peak_proved (κ : ℝ) (hκ : 1 < κ) :
    (∀ φ ∈ Set.Ioo (0 : ℝ) 1, upperHS 2 φ κ - lowerHS 2 φ κ ≤ (κ - 1) * qOf κ ^ 2) ∧
      upperHS 2 (Real.sqrt κ / (Real.sqrt κ + 1)) κ - lowerHS 2 (Real.sqrt κ / (Real.sqrt κ + 1)) κ =
        (κ - 1) * qOf κ ^ 2 := by
  obtain ⟨s, hs, rfl⟩ := alg23_exists_sq_of_one_lt κ hκ
  rw [alg23_sqrt_sq_of_one_lt s hs, alg23_qOf_sq s hs]
  have hs1 : 0 < s + 1 := by linarith
  constructor
  · rintro φ ⟨hφ0, hφ1⟩
    obtain ⟨hA, hB, -⟩ := alg23_hs2d_denoms_pos s φ hs hφ0.le hφ1
    rw [alg23_upperHS_two φ _ hκ hφ1, alg23_lowerHS_two φ _ hκ hφ1, div_sub_div _ _ hA.ne' hB.ne', div_pow,
      ← mul_div_assoc, div_le_div_iff₀ (mul_pos hA hB) (by positivity)]
    have hnn : 0 ≤ 2 * (s - 1) ^ 3 * (s ^ 2 + 1) * (φ * s + φ - s) ^ 2 * (s + 1) := by
      have : 0 ≤ s - 1 := by linarith
      positivity
    nlinarith [alg23_hs2d_gap_key s φ]
  · have hφ0 : 0 ≤ s / (s + 1) := by positivity
    have hφ1 : s / (s + 1) < 1 := (div_lt_one hs1).2 (by linarith)
    obtain ⟨hA, hB, -⟩ := alg23_hs2d_denoms_pos s _ hs hφ0 hφ1
    rw [alg23_upperHS_two _ _ hκ hφ1, alg23_lowerHS_two _ _ hκ hφ1, div_sub_div _ _ hA.ne' hB.ne', div_pow,
      ← mul_div_assoc, div_eq_div_iff (mul_pos hA hB).ne' (by positivity)]
    have hk := alg23_hs2d_gap_key s (s / (s + 1))
    have hz : s / (s + 1) * s + s / (s + 1) - s = 0 := by
      field_simp
      ring
    have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hz, h00, mul_zero, zero_mul] at hk
    linarith

/-- `(1 + q³)/(1 - q³)` in the variable `s = √κ`. -/
lemma alg23_cube_ratio (s : ℝ) (hs : 1 < s) :
    (1 + ((s - 1) / (s + 1)) ^ 3) / (1 - ((s - 1) / (s + 1)) ^ 3) = (s ^ 3 + 3 * s) / (3 * s ^ 2 + 1) := by
  have h1 : s + 1 ≠ 0 := by linarith
  have hq0 : 0 < (s - 1) / (s + 1) := div_pos (by linarith) (by linarith)
  have hq1 : (s - 1) / (s + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hd : 1 - ((s - 1) / (s + 1)) ^ 3 ≠ 0 := by
    have : ((s - 1) / (s + 1)) ^ 3 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
    linarith
  have h3 : 3 * s ^ 2 + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hd h3]
  field_simp
  ring

/-- The planar Hashin–Shtrikman ratio identity, cleared of denominators. -/
lemma alg23_hs2d_ratio_key (s φ : ℝ) :
    (s ^ 3 + 3 * s) ^ 2 * ((2 * s ^ 2 - φ * (s ^ 2 - 1)) * (2 + (1 + φ) * (s ^ 2 - 1))) -
      s ^ 2 * (2 + φ * (s ^ 2 - 1)) * (2 + (1 - φ) * (s ^ 2 - 1)) * (3 * s ^ 2 + 1) ^ 2 =
      2 * s ^ 2 * (2 * φ - 1) ^ 2 * (s - 1) ^ 3 * (s + 1) ^ 3 * (s ^ 2 + 1) := by
  ring

theorem thm2_hs2d_ratio_peak_proved (κ : ℝ) (hκ : 1 < κ) :
    (∀ φ ∈ Set.Ioo (0 : ℝ) 1,
        upperHS 2 φ κ / lowerHS 2 φ κ ≤ ((1 + qOf κ ^ 3) / (1 - qOf κ ^ 3)) ^ 2) ∧
      upperHS 2 (1 / 2) κ / lowerHS 2 (1 / 2) κ = ((1 + qOf κ ^ 3) / (1 - qOf κ ^ 3)) ^ 2 := by
  obtain ⟨s, hs, rfl⟩ := alg23_exists_sq_of_one_lt κ hκ
  rw [alg23_qOf_sq s hs, alg23_cube_ratio s hs]
  have hs3 : 0 < 3 * s ^ 2 + 1 := by positivity
  constructor
  · rintro φ ⟨hφ0, hφ1⟩
    obtain ⟨hA, -, hC⟩ := alg23_hs2d_denoms_pos s φ hs hφ0.le hφ1
    rw [alg23_upperHS_two φ _ hκ hφ1, alg23_lowerHS_two φ _ hκ hφ1, div_div_div_eq, div_pow,
      div_le_div_iff₀ (mul_pos hA hC) (by positivity)]
    have hnn : 0 ≤ 2 * s ^ 2 * (2 * φ - 1) ^ 2 * (s - 1) ^ 3 * (s + 1) ^ 3 * (s ^ 2 + 1) := by
      have : 0 ≤ s - 1 := by linarith
      have : 0 < s + 1 := by linarith
      positivity
    nlinarith [alg23_hs2d_ratio_key s φ]
  · obtain ⟨hA, -, hC⟩ := alg23_hs2d_denoms_pos s (1 / 2) hs (by norm_num) (by norm_num)
    rw [alg23_upperHS_two _ _ hκ (by norm_num), alg23_lowerHS_two _ _ hκ (by norm_num), div_div_div_eq,
      div_pow, div_eq_div_iff (mul_pos hA hC).ne' (by positivity)]
    have hk := alg23_hs2d_ratio_key s (1 / 2)
    have hz : (2 * (1 / 2 : ℝ) - 1) = 0 := by norm_num
    have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hz, h00] at hk
    simp only [mul_zero, zero_mul] at hk
    linarith

/-! ## Theorem 3 -/

theorem thm3_s2_match_proved (φ W : ℝ) :
    1 - 2 * (1 - φ) + (1 - φ) * (1 - φ * W) = φ * (1 - (1 - φ) * W) := by
  ring

/-- One arithmetic laminate step preserves `P/(A - b)`. -/
lemma alg23_laminate_step_arith (Pp Pn B b A' : ℝ) (hPn : 0 < Pn) (hPnp : Pn ≤ Pp) (hB : 0 < B)
    (hb : 0 < b) (hBb : B ≠ b) (hA' : A' = Pn / Pp * B + (1 - Pn / Pp) * b) :
    0 < A' ∧ A' ≠ b ∧ Pn / (A' - b) = Pp / (B - b) := by
  have hPp : 0 < Pp := lt_of_lt_of_le hPn hPnp
  have hr0 : 0 < Pn / Pp := div_pos hPn hPp
  have hr1 : Pn / Pp ≤ 1 := (div_le_one hPp).2 hPnp
  have hsub : A' - b = Pn / Pp * (B - b) := by rw [hA']; ring
  have hBb' : B - b ≠ 0 := sub_ne_zero.2 hBb
  refine ⟨?_, ?_, ?_⟩
  · rw [hA']
    have : 0 ≤ (1 - Pn / Pp) * b := mul_nonneg (by linarith) hb.le
    have : 0 < Pn / Pp * B := mul_pos hr0 hB
    linarith
  · intro h
    have : A' - b = 0 := by rw [h]; ring
    rw [hsub] at this
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hr0.ne' h0
    · exact hBb' h0
  · rw [hsub]
    have : Pp ≠ 0 := hPp.ne'
    have : Pn ≠ 0 := hPn.ne'
    field_simp

/-- One harmonic laminate step adds `(P_{j-1} - P_j)/b` to `P/(A - b)`. -/
lemma alg23_laminate_step_harm (Pp Pn B b A' : ℝ) (hPn : 0 < Pn) (hPnp : Pn ≤ Pp) (hB : 0 < B)
    (hb : 0 < b) (hBb : B ≠ b) (hA' : A' = (Pn / Pp / B + (1 - Pn / Pp) / b)⁻¹) :
    0 < A' ∧ A' ≠ b ∧ Pn / (A' - b) = Pp / (B - b) + (Pp - Pn) / b := by
  have hPp : 0 < Pp := lt_of_lt_of_le hPn hPnp
  have hE : 0 < Pn * b + (Pp - Pn) * B := by
    have : 0 ≤ (Pp - Pn) * B := mul_nonneg (by linarith) hB.le
    have : 0 < Pn * b := mul_pos hPn hb
    linarith
  have hBb' : B - b ≠ 0 := sub_ne_zero.2 hBb
  have hPp' : Pp ≠ 0 := hPp.ne'
  have hB' : B ≠ 0 := hB.ne'
  have hb' : b ≠ 0 := hb.ne'
  have hE' : Pn * b + (Pp - Pn) * B ≠ 0 := hE.ne'
  have hinv : Pn / Pp / B + (1 - Pn / Pp) / b = (Pn * b + (Pp - Pn) * B) / (Pp * B * b) := by
    field_simp
  have hA'' : A' = Pp * B * b / (Pn * b + (Pp - Pn) * B) := by rw [hA', hinv, inv_div]
  have hsub : A' - b = Pn * b * (B - b) / (Pn * b + (Pp - Pn) * B) := by
    rw [hA'']
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hA'']
    have : 0 < Pp * B * b := by positivity
    positivity
  · intro h
    have : A' - b = 0 := by rw [h]; ring
    rw [hsub] at this
    have : Pn * b * (B - b) / (Pn * b + (Pp - Pn) * B) ≠ 0 := by
      apply div_ne_zero _ hE'
      exact mul_ne_zero (mul_ne_zero hPn.ne' hb') hBb'
    contradiction
  · rw [hsub]
    have : Pn ≠ 0 := hPn.ne'
    field_simp
    ring

theorem thm3_laminate_proved (d : ℕ) (a b f : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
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
    A d = b + f / ((a - b)⁻¹ + (1 - f) * w i / b) := by
  obtain ⟨hf0, hf1⟩ := hf
  have hi' : 1 ≤ i ∧ i ≤ d := Finset.mem_Icc.1 hi
  have hSle : ∀ n ≤ d, ∑ m ∈ Finset.Icc 1 n, w m ≤ 1 := by
    intro n hn
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hn)
      (fun j _ _ => hw j)
  have hP : ∀ n ≤ d, f ≤ 1 - (1 - f) * ∑ m ∈ Finset.Icc 1 n, w m := by
    intro n hn
    have := hSle n hn
    nlinarith [mul_nonneg (sub_nonneg.2 hf1.le) (sub_nonneg.2 this)]
  have hSs : ∀ n, ∑ m ∈ Finset.Icc 1 (n + 1), w m = ∑ m ∈ Finset.Icc 1 n, w m + w (n + 1) :=
    fun n => Finset.sum_Icc_succ_top (by omega) w
  have inv : ∀ n ≤ d, 0 < A n ∧ A n ≠ b ∧
      (1 - (1 - f) * ∑ m ∈ Finset.Icc 1 n, w m) / (A n - b) =
        (a - b)⁻¹ + (if i ≤ n then (1 - f) * w i / b else 0) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hi0 : ¬ i ≤ 0 := by omega
      have hI : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by norm_num)
      rw [hI, Finset.sum_empty, ite_eq_right hi0, hA0]
      refine ⟨ha, hab, ?_⟩
      ring
    | succ n ih =>
      intro hn
      obtain ⟨hpos, hne, heq⟩ := ih (by omega)
      have hst := hstep (n + 1) (Finset.mem_Icc.2 ⟨by omega, hn⟩)
      simp only [Nat.add_sub_cancel] at hst
      have hPn : 0 < 1 - (1 - f) * ∑ m ∈ Finset.Icc 1 (n + 1), w m :=
        lt_of_lt_of_le hf0 (hP (n + 1) hn)
      have hPnp : 1 - (1 - f) * ∑ m ∈ Finset.Icc 1 (n + 1), w m ≤
          1 - (1 - f) * ∑ m ∈ Finset.Icc 1 n, w m := by
        rw [hSs n]
        nlinarith [mul_nonneg (sub_nonneg.2 hf1.le) (hw (n + 1))]
      have hdiff : (1 - (1 - f) * ∑ m ∈ Finset.Icc 1 n, w m) -
          (1 - (1 - f) * ∑ m ∈ Finset.Icc 1 (n + 1), w m) = (1 - f) * w (n + 1) := by
        rw [hSs n]
        ring
      by_cases hni : n + 1 = i
      · rw [ite_eq_left hni] at hst
        obtain ⟨h1, h2, h3⟩ := alg23_laminate_step_harm _ _ _ _ _ hPn hPnp hpos hb hne hst
        refine ⟨h1, h2, ?_⟩
        rw [h3, heq, hdiff, hni]
        have : ¬ i ≤ n := by omega
        rw [ite_eq_right this, ite_eq_left le_rfl]
        ring
      · rw [ite_eq_right hni] at hst
        obtain ⟨h1, h2, h3⟩ := alg23_laminate_step_arith _ _ _ _ _ hPn hPnp hpos hb hne hst
        refine ⟨h1, h2, ?_⟩
        rw [h3, heq]
        by_cases hin : i ≤ n
        · rw [ite_eq_left hin, ite_eq_left (show i ≤ n + 1 by omega)]
        · rw [ite_eq_right hin, ite_eq_right (show ¬ i ≤ n + 1 by omega)]
  obtain ⟨_, hne, heq⟩ := inv d le_rfl
  rw [hsum, ite_eq_left hi'.2] at heq
  have hfd : 1 - (1 - f) * 1 = f := by ring
  rw [hfd] at heq
  have hAb : A d - b ≠ 0 := sub_ne_zero.2 hne
  rw [← heq, div_div_cancel₀ hf0.ne']
  ring

set_option linter.unusedVariables false in
theorem thm3_laminate_HS_proved (d : ℕ) (hd : 1 ≤ d) (φ κ : ℝ) (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    (hκ : 1 < κ) :
    1 + φ / ((κ - 1)⁻¹ + (1 - φ) * (1 / d) / 1) = lowerHS d φ κ ∧
      κ + (1 - φ) / ((1 - κ)⁻¹ + (1 - (1 - φ)) * (1 / d) / κ) = upperHS d φ κ := by
  constructor
  · simp only [lowerHS, div_one, mul_one_div]
  · have e : (1 - κ)⁻¹ + (1 - (1 - φ)) * (1 / (d : ℝ)) / κ = -((κ - 1)⁻¹ - φ / (d * κ)) := by
      rw [show (1 : ℝ) - κ = -(κ - 1) by ring, inv_neg]
      ring
    rw [e, div_neg, upperHS]
    ring

end

end CompositeCorrelation
