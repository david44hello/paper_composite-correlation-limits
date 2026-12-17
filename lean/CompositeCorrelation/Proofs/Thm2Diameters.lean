-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CompositeCorrelation.Proofs.Blaschke
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Absolute and multiplicative diameters of the real Schur response
-/

open Complex Set
noncomputable section
namespace CompositeCorrelation
namespace Diameter

variable {f g : ℂ → ℂ} {p s r : ℕ} {κ t : ℝ}

private theorem sqrt_gt (hκ : 1 < κ) : 1 < Real.sqrt κ := by
  simpa using Real.sqrt_lt_sqrt zero_le_one hκ

public theorem q_bounds (hκ : 1 < κ) : qOf κ ∈ Ioo (0 : ℝ) 1 := by
  have h := sqrt_gt hκ
  have hd : 0 < Real.sqrt κ + 1 := by linarith
  exact ⟨div_pos (sub_pos.mpr h) hd, (div_lt_iff₀ hd).mpr (by linarith)⟩

private theorem q_abs (hκ : 1 < κ) : |qOf κ| < 1 := by
  rw [abs_of_pos (q_bounds hκ).1]
  exact (q_bounds hκ).2

public theorem coord (hp : 0 < p) (hκ : 1 < κ) :
    qOf κ ^ p ∈ Ioo (0 : ℝ) 1 :=
  ⟨pow_pos (q_bounds hκ).1 _, pow_lt_one₀ (q_bounds hκ).1.le (q_bounds hκ).2 hp.ne'⟩

private theorem coord_abs (hp : 0 < p) (hκ : 1 < κ) : |qOf κ ^ p| < 1 := by
  rw [abs_of_pos (coord hp hκ).1]
  exact (coord hp hκ).2

public theorem nodes_inj (hp : 0 < p) {c : Fin r → ℝ}
    (hc : ∀ i, 1 < c i) (hinj : Function.Injective c) :
    Function.Injective (fun i => qOf (c i) ^ p) := by
  have hmono : StrictMonoOn (fun x => qOf x ^ p) (Ioi (1 : ℝ)) := by
    intro x hx y hy hxy
    have hx' : 0 < x := zero_lt_one.trans hx
    have hy' : 0 < y := zero_lt_one.trans hy
    apply pow_lt_pow_left₀ _ (q_bounds hx).1.le hp.ne'
    unfold qOf
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [Real.sqrt_lt_sqrt hx'.le hxy]
  exact fun i j he => hinj (hmono.injOn (hc i) (hc j) he)

public theorem calibration_iff (hp : 0 < p) (hκ : 1 < κ)
    (hf : IsRealSchur f) (hg : IsRealSchur g) :
    Xof p κ f = Xof p κ g ↔ f (↑(qOf κ ^ p) : ℂ) = g (↑(qOf κ ^ p) : ℂ) := by
  have hq := q_abs hκ
  have ht := coord_abs hp hκ
  rw [Xof, Xof, ← ofReal_pow]
  constructor
  · intro he
    have hd := real_step_pos hq (hf.abs_re ht)
    have he' := real_step_pos hq (hg.abs_re ht)
    rw [div_eq_div_iff hd.ne' he'.ne'] at he
    have hpos : 0 < 2 * Real.sqrt κ * qOf κ :=
      mul_pos (mul_pos zero_lt_two (zero_lt_one.trans (sqrt_gt hκ))) (q_bounds hκ).1
    have hreal : (f (↑(qOf κ ^ p) : ℂ)).re = (g (↑(qOf κ ^ p) : ℂ)).re := by
      apply mul_left_cancel₀ hpos.ne'
      linarith only [he]
    exact (hf.real_at ht).symm.trans ((congrArg Complex.ofReal hreal).trans (hg.real_at ht))
  · intro h
    rw [h]

/-- Choose the order of the two Blaschke extremizers at the requested target.
No strict sign assumption is needed, including when the target is a node. -/
public theorem extremizers (s : ℕ) (a : Fin r → ℝ) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : |t| < 1) :
    ∃ f g : ℂ → ℂ, IsRealSchur f ∧ IsRealSchur g ∧ AgreeToOrder s f g ∧
      (∀ i, f (a i) = g (a i)) ∧
      (f t).re = ‖blaschke s a t‖ ∧ (g t).re = -‖blaschke s a t‖ := by
  have hb := schur_blaschke s a ha
  have he : ‖blaschke s a t‖ = |(blaschke s a t).re| := by
    calc ‖blaschke s a t‖ = ‖((blaschke s a t).re : ℂ)‖ := congrArg norm (hb.real_at ht).symm
         _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hfg := blaschke_agree_neg s a ha
  rcases le_total 0 (blaschke s a t).re with h | h
  · rw [he, abs_of_nonneg h]
    exact ⟨_, _, hb, hb.neg, hfg, fun i => by simp [blaschke_node], rfl, by simp⟩
  · rw [he, abs_of_nonpos h]
    exact ⟨_, _, hb.neg, hb, fun i hi => (hfg i hi).symm,
      fun i => by simp [blaschke_node], by simp, by simp⟩

private theorem response_affine {x : ℝ} (hκ : 1 < κ) (hx : |x| ≤ 1) :
    Real.sqrt κ * (1 + qOf κ * x) / (1 - qOf κ * x) =
      (κ + 1) / 2 + (κ - 1) / 2 * ((x - qOf κ) / (1 - qOf κ * x)) := by
  have hd := real_step_pos (q_abs hκ) hx
  have hden : 0 < Real.sqrt κ + 1 := by positivity
  have hq : qOf κ * (Real.sqrt κ + 1) = Real.sqrt κ - 1 := div_mul_cancel₀ _ hden.ne'
  have hk := Real.sq_sqrt (zero_lt_one.trans hκ).le
  rw [← mul_div_assoc, add_div' _ _ _ hd.ne', div_left_inj' hd.ne']
  linear_combination (1 + x) * (1 - qOf κ) / 2 * hk +
    ((1 + x) * Real.sqrt κ - 1 + x) / 2 * hq

private theorem response_gap (hp : 0 < p) (hκ : 1 < κ)
    (hf : IsRealSchur f) (hg : IsRealSchur g) :
    |Xof p κ f - Xof p κ g| = (κ - 1) / 2 *
      |(diskStep (qOf κ) (f (↑(qOf κ ^ p) : ℂ))).re -
        (diskStep (qOf κ) (g (↑(qOf κ ^ p) : ℂ))).re| := by
  have ht := coord_abs hp hκ
  rw [Xof, Xof, ← ofReal_pow, response_affine hκ (hf.abs_re ht),
    response_affine hκ (hg.abs_re ht), hf.shift_re _ ht, hg.shift_re _ ht,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (half_pos (sub_pos.mpr hκ))]

private theorem unshift {q x : ℝ} (hq : |q| < 1) (hx : |x| ≤ 1) :
    ((x - -q) / (1 - -q * x) - q) / (1 - q * ((x - -q) / (1 - -q * x))) = x := by
  have hn : |-q| < 1 := by rwa [abs_neg]
  have hd := real_step_pos hn hx
  have hy : |(x - -q) / (1 - -q * x)| ≤ 1 := by
    have h := diskStep_le (z := ↑x) hn (by simpa [Complex.norm_real, Real.norm_eq_abs])
    simpa only [diskStep, ← ofReal_mul, ← ofReal_sub, ← ofReal_one, ← ofReal_div,
      Complex.norm_real, Real.norm_eq_abs] using h
  rw [div_eq_iff (real_step_pos hq hy).ne']
  linear_combination div_mul_cancel₀ (x - -q) hd.ne'

end Diameter

namespace Diameter

/-- Combine the Euclidean and invariant gaps with weights `1-q²` and `q²`.
This gives the multiplicative estimate without differentiating a log ratio. -/
private theorem ratio_bound {x y q u D : ℝ} (hu : 0 < u) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hD : |D| ≤ 1)
    (hinv : |x - y| * (1 + D ^ 2) ≤ 2 * D * (1 - x * y))
    (hgap : |x - y| ≤ 2 * D) :
    (u * (1 + q * x) / (1 - q * x)) / (u * (1 + q * y) / (1 - q * y)) ≤
      ((1 + q * D) / (1 - q * D)) ^ 2 := by
  have hq' : |q| < 1 := by rw [abs_of_pos hq.1]; exact hq.2
  have hx' := real_step_pos hq' hx
  have hqp := hq.1
  have hyplus : 0 < 1 + q * y := by
    simpa using real_step_pos hq' (x := -y) (by rwa [abs_neg])
  have hd := real_step_pos hq' hD
  have h₁ := (le_abs_self _).trans hgap
  have h₂ := (mul_le_mul_of_nonneg_right (le_abs_self (x - y))
    (by positivity : 0 ≤ 1 + D ^ 2)).trans hinv
  have hm : (x - y) * (1 + q ^ 2 * D ^ 2) ≤ 2 * D * (1 - q ^ 2 * x * y) := by
    have h3 : 0 ≤ 1 - q ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one q).mpr hq'.le)
    linear_combination (1 - q ^ 2) * h₁ + q ^ 2 * h₂
  rw [div_div_div_eq, div_pow,
    div_le_div_iff₀ (mul_pos hx' (mul_pos hu hyplus)) (pow_pos hd 2)]
  linear_combination (2 * u * q) * hm

private theorem ratio_exact {q u D : ℝ} (hu : 0 < u) (hq : |q| < 1) (hD : |D| ≤ 1) :
    (u * (1 + q * D) / (1 - q * D)) / (u * (1 + q * -D) / (1 - q * -D)) =
      ((1 + q * D) / (1 - q * D)) ^ 2 := by
  have hd := real_step_pos hq hD
  have hplus : 0 < 1 + q * D := by
    simpa using real_step_pos hq (x := -D) (by rwa [abs_neg])
  rw [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp

end Diameter

open Diameter

/-- Theorem 2, absolute diameter bound from the common shift at the target coordinate. -/
public theorem thm2_abs_upper_proved (p : ℕ) (hp : p = 1 ∨ p = 2) (K : ℕ) (_hK : 1 ≤ K) {r : ℕ} (c : Fin r → ℝ)
    (hc : ∀ i, 1 < c i) (hcinj : Function.Injective c) (κ : ℝ) (hκ : 1 < κ)
    (h₁ h₂ : ℂ → ℂ) (hh₁ : IsRealSchur h₁) (hh₂ : IsRealSchur h₂)
    (hagree : AgreeToOrder (sOf K p) h₁ h₂) (hcal : ∀ i, Xof p (c i) h₁ = Xof p (c i) h₂) :
    |Xof p κ h₁ - Xof p κ h₂| ≤
      (κ - 1) * ‖blaschke (sOf K p) (fun i => qOf (c i) ^ p) ((qOf κ : ℂ) ^ p)‖ := by
  have hp' : 0 < p := by omega
  have ht := coord_abs hp' hκ
  have hq := q_abs hκ
  have hnodes (i : Fin r) := (calibration_iff hp' (hc i) hh₁ hh₂).mp (hcal i)
  have hgap := schur_gap (sOf K p) (fun i => qOf (c i) ^ p)
    (fun i => coord hp' (hc i)) (nodes_inj hp' hc hcinj)
    (hh₁.shift hq) (hh₂.shift hq) (hagree.shift hh₁ hh₂ hq)
    (fun i => by rw [hnodes i]) _ ht
  rw [response_gap hp' hκ hh₁ hh₂, ← ofReal_pow]
  exact (mul_le_mul_of_nonneg_left hgap (half_pos (sub_pos.mpr hκ)).le).trans_eq (by ring)

/-- Theorem 2, multiplicative diameter bound. -/
public theorem thm2_mult_upper_proved (p : ℕ) (hp : p = 1 ∨ p = 2) (K : ℕ) (_hK : 1 ≤ K) {r : ℕ} (c : Fin r → ℝ)
    (hc : ∀ i, 1 < c i) (hcinj : Function.Injective c) (κ : ℝ) (hκ : 1 < κ)
    (h₁ h₂ : ℂ → ℂ) (hh₁ : IsRealSchur h₁) (hh₂ : IsRealSchur h₂)
    (hagree : AgreeToOrder (sOf K p) h₁ h₂) (hcal : ∀ i, Xof p (c i) h₁ = Xof p (c i) h₂) :
    Xof p κ h₁ / Xof p κ h₂ ≤
      ((1 + qOf κ * ‖blaschke (sOf K p) (fun i => qOf (c i) ^ p) ((qOf κ : ℂ) ^ p)‖) /
        (1 - qOf κ * ‖blaschke (sOf K p) (fun i => qOf (c i) ^ p) ((qOf κ : ℂ) ^ p)‖)) ^ 2 := by
  have hp' : 0 < p := by omega
  have ht := coord_abs hp' hκ
  let a := fun i => qOf (c i) ^ p
  have ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1 := fun i => coord hp' (hc i)
  have hnodes (i : Fin r) := (calibration_iff hp' (hc i) hh₁ hh₂).mp (hcal i)
  obtain ⟨hinv,hgap⟩ := schwarzPick_blaschke_proved (sOf K p) a ha (nodes_inj hp' hc hcinj)
    h₁ h₂ hh₁ hh₂ hagree hnodes _ (abs_lt.mp ht)
  have hD := (schur_blaschke (sOf K p) a ha).norm_le_one _
    (mem_ball_zero_iff.mpr (show ‖(↑(qOf κ ^ p) : ℂ)‖ < 1 by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using ht))
  rw [Xof, Xof, ← ofReal_pow]
  exact ratio_bound (zero_lt_one.trans (sqrt_gt hκ)) (q_bounds hκ)
    (hh₁.abs_re ht) (hh₂.abs_re ht) (by rwa [abs_of_nonneg (norm_nonneg _)]) hinv hgap

/-- Theorem 2, the shifted Blaschke pair attains the absolute bound. -/
public theorem thm2_abs_sharp_proved (p : ℕ) (hp : p = 1 ∨ p = 2) (K : ℕ) (_hK : 1 ≤ K) {r : ℕ} (c : Fin r → ℝ)
    (hc : ∀ i, 1 < c i) (_hcinj : Function.Injective c) (κ : ℝ) (hκ : 1 < κ) :
    ∃ h₁ h₂ : ℂ → ℂ, IsRealSchur h₁ ∧ IsRealSchur h₂ ∧ AgreeToOrder (sOf K p) h₁ h₂ ∧
      (∀ i, Xof p (c i) h₁ = Xof p (c i) h₂) ∧
      |Xof p κ h₁ - Xof p κ h₂| =
        (κ - 1) * ‖blaschke (sOf K p) (fun i => qOf (c i) ^ p) ((qOf κ : ℂ) ^ p)‖ := by
  have hp' : 0 < p := by omega
  have ht := coord_abs hp' hκ
  have hq := q_abs hκ
  have hn : |-qOf κ| < 1 := by rwa [abs_neg]
  obtain ⟨f,g,hf,hg,hfg,hnode,he₁,he₂⟩ := extremizers (sOf K p) (fun i => qOf (c i) ^ p)
    (fun i => coord hp' (hc i)) ht
  refine ⟨_, _, hf.shift hn, hg.shift hn, hfg.shift hf hg hn, ?_, ?_⟩
  · intro i
    apply (calibration_iff hp' (hc i) (hf.shift hn) (hg.shift hn)).mpr
    rw [hnode i]
  · rw [response_gap hp' hκ (hf.shift hn) (hg.shift hn), ← ofReal_pow,
      (hf.shift hn).shift_re _ ht, (hg.shift hn).shift_re _ ht,
      hf.shift_re _ ht, hg.shift_re _ ht, unshift hq (hf.abs_re ht),
      unshift hq (hg.abs_re ht), he₁, he₂, sub_neg_eq_add, abs_of_nonneg (by positivity)]
    ring

/-- Theorem 2, the opposite Blaschke products attain the multiplicative bound. -/
public theorem thm2_mult_sharp_proved (p : ℕ) (hp : p = 1 ∨ p = 2) (K : ℕ) (_hK : 1 ≤ K) {r : ℕ} (c : Fin r → ℝ)
    (hc : ∀ i, 1 < c i) (_hcinj : Function.Injective c) (κ : ℝ) (hκ : 1 < κ) :
    ∃ h₁ h₂ : ℂ → ℂ, IsRealSchur h₁ ∧ IsRealSchur h₂ ∧ AgreeToOrder (sOf K p) h₁ h₂ ∧
      (∀ i, Xof p (c i) h₁ = Xof p (c i) h₂) ∧
      Xof p κ h₁ / Xof p κ h₂ =
        ((1 + qOf κ * ‖blaschke (sOf K p) (fun i => qOf (c i) ^ p) ((qOf κ : ℂ) ^ p)‖) /
          (1 - qOf κ * ‖blaschke (sOf K p) (fun i => qOf (c i) ^ p) ((qOf κ : ℂ) ^ p)‖)) ^ 2 := by
  have hp' : 0 < p := by omega
  have ht := coord_abs hp' hκ
  obtain ⟨f,g,hf,hg,hfg,hnode,he₁,he₂⟩ := extremizers (sOf K p) (fun i => qOf (c i) ^ p)
    (fun i => coord hp' (hc i)) ht
  refine ⟨f,g,hf,hg,hfg,fun i => (calibration_iff hp' (hc i) hf hg).mpr (hnode i), ?_⟩
  rw [Xof, Xof, ← ofReal_pow, he₁, he₂]
  exact ratio_exact (zero_lt_one.trans (sqrt_gt hκ)) (q_abs hκ) (he₁ ▸ hf.abs_re ht)

end CompositeCorrelation
