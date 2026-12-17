-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CompositeCorrelation.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Uniform reciprocal approximation and alternation

In the spectral variable `p`, write `θ = arccos (1 - 2p)` and
`ψ = arccos ((κ(1-p)-p)/(κ(1-p)+p))`. Both angles increase from
zero to π. Starting from the constant midpoint, add successive pairs of
Chebyshev modes. The exact residual is
`-(κ-1)/2 · (-q)^K · cos(Kθ + ψ)`.
This supplies both the upper bound and the alternating witnesses of
Kraus, Vassilevski and Zikatanov, Theorem 2.1, in the spectral variable.
-/

open Real Set Polynomial
noncomputable section
namespace CompositeCorrelation
namespace Reciprocal

private def den (κ p : ℝ) := κ * (1 - p) + p
private def angle (p : ℝ) := arccos (1 - 2 * p)
private def cosine (κ p : ℝ) := (κ * (1 - p) - p) / den κ p
private def offset (κ p : ℝ) := arccos (cosine κ p)
private def phase (n : ℕ) (κ p : ℝ) := (n : ℝ) * angle p + offset κ p

variable {κ p : ℝ}

private theorem pos_den (hκ : 1 < κ) (hp : p ∈ Icc (0 : ℝ) 1) : 0 < den κ p := by
  unfold den
  nlinarith [mul_nonneg (sub_nonneg.mpr hκ.le) (sub_nonneg.mpr hp.2)]

private theorem cosine_mem (hκ : 1 < κ) (hp : p ∈ Icc (0 : ℝ) 1) :
    cosine κ p ∈ Icc (-1 : ℝ) 1 := by
  have hd := pos_den hκ hp
  have hm := mul_nonneg (zero_lt_one.trans hκ).le (sub_nonneg.mpr hp.2)
  rw [cosine, mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
  unfold den
  constructor <;> linarith [hp.1]

private theorem angle_cos (hp : p ∈ Icc (0 : ℝ) 1) : cos (angle p) = 1 - 2 * p := by
  exact cos_arccos (by linarith [hp.2]) (by linarith [hp.1])

private theorem offset_cos (hκ : 1 < κ) (hp : p ∈ Icc (0 : ℝ) 1) :
    cos (offset κ p) = cosine κ p :=
  cos_arccos (cosine_mem hκ hp).1 (cosine_mem hκ hp).2

private theorem offset_sin (hκ : 1 < κ) (hp : p ∈ Icc (0 : ℝ) 1) :
    sin (offset κ p) = √κ * sin (angle p) / den κ p := by
  have hd := pos_den hκ hp
  have hs (x : ℝ) : 0 ≤ sin (arccos x) :=
    sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  apply (sq_eq_sq₀ (hs _) (div_nonneg (mul_nonneg (sqrt_nonneg _) (hs _)) hd.le)).mp
  change sin (offset κ p) ^ 2 = (√κ * sin (angle p) / den κ p) ^ 2
  rw [div_pow, mul_pow, Real.sq_sqrt (zero_lt_one.trans hκ).le, Real.sin_sq, Real.sin_sq,
    offset_cos hκ hp, angle_cos hp, cosine, div_pow]
  field_simp
  unfold den
  ring

private theorem phase_mono (n : ℕ) (hκ : 1 < κ) :
    StrictMonoOn (phase n κ) (Icc (0 : ℝ) 1) := by
  intro p hp q hq hpq
  have hθ : angle p ≤ angle q := arccos_le_arccos (by linarith)
  have hm : cosine κ q < cosine κ p := by
    rw [cosine, cosine, div_lt_div_iff₀ (pos_den hκ hq) (pos_den hκ hp)]
    unfold den
    nlinarith only [mul_pos (zero_lt_one.trans hκ) (sub_pos.mpr hpq)]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg _))
    (arccos_lt_arccos (cosine_mem hκ hq).1 hm (cosine_mem hκ hp).2)

private theorem phase_cont (n : ℕ) (hκ : 1 < κ) :
    ContinuousOn (phase n κ) (Icc (0 : ℝ) 1) := by
  have h : ContinuousOn (cosine κ) (Icc (0 : ℝ) 1) :=
    (show Continuous fun p : ℝ => κ * (1 - p) - p by fun_prop).continuousOn.div
      (show Continuous (den κ) by unfold den; fun_prop).continuousOn
      (fun _ hp => (pos_den hκ hp).ne')
  have ha : Continuous angle := by unfold angle; fun_prop
  exact (continuousOn_const.mul ha.continuousOn).add (continuous_arccos.comp_continuousOn h)

/-- Every successive multiple of π has its own strictly ordered preimage. -/
private theorem phase_nodes (n : ℕ) (hκ : 1 < κ) :
    ∃ x : Fin (n + 2) → ℝ, StrictMono x ∧ (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
      ∀ i, phase n κ (x i) = (i.val : ℝ) * π := by
  have h₀ : phase n κ 0 = 0 := by
    simp [phase, angle, offset, cosine, den, (zero_lt_one.trans hκ).ne']
  have h₁ : phase n κ 1 = ((n : ℝ) + 1) * π := by
    norm_num [phase, angle, offset, cosine, den]
    ring
  have hex (i : Fin (n+2)) : ∃ u ∈ Icc (0 : ℝ) 1, phase n κ u = (i.val : ℝ) * π := by
    apply intermediate_value_Icc zero_le_one (phase_cont n hκ)
    rw [h₀, h₁]
    have hb : i.val ≤ n + 1 := by omega
    exact ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hb) pi_pos.le⟩
  choose x hx he using hex
  refine ⟨x, ?_, hx, he⟩
  intro i j hij
  apply (phase_mono n hκ).lt_iff_lt (hx i) (hx j) |>.mp
  rw [he, he]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast (show i.val < j.val from hij)) pi_pos

private theorem step_cos (hκ : 1 < κ) (hp : p ∈ Icc (0 : ℝ) 1) :
    cos (offset κ p) + qOf κ * cos (angle p + offset κ p) = cos (angle p) + qOf κ := by
  have hd := pos_den hκ hp
  have hr : 0 < √κ + 1 := by positivity
  have hs : sin (angle p) * (√κ * sin (angle p) / den κ p) =
      √κ * (1 - (1 - 2 * p) ^ 2) / den κ p := by
    rw [← angle_cos hp, ← Real.sin_sq]
    ring
  rw [cos_add, offset_cos hκ hp, offset_sin hκ hp, hs, angle_cos hp, cosine, qOf]
  field_simp
  unfold den
  generalize hroot : √κ = r
  have hsq : r ^ 2 = κ := hroot ▸ Real.sq_sqrt (zero_lt_one.trans hκ).le
  rw [← hsq]
  ring

private theorem step_sin (hκ : 1 < κ) (hp : p ∈ Icc (0 : ℝ) 1) :
    sin (offset κ p) + qOf κ * sin (angle p + offset κ p) = sin (angle p) := by
  have hd := pos_den hκ hp
  have hr : 0 < √κ + 1 := by positivity
  rw [sin_add, offset_cos hκ hp, offset_sin hκ hp, angle_cos hp, cosine, qOf]
  field_simp
  unfold den
  generalize hroot : √κ = r
  have hsq : r ^ 2 = κ := hroot ▸ Real.sq_sqrt (zero_lt_one.trans hκ).le
  rw [← hsq]
  ring

/-- Two consecutive residual cosines combine to give a polynomial
increment of the next degree, with no rational denominator remaining. -/
private theorem phase_step (n : ℕ) (hκ : 1 < κ) (hp : p ∈ Icc (0 : ℝ) 1) :
    cos (phase n κ p) + qOf κ * cos (phase (n + 1) κ p) =
    cos (((n + 1 : ℕ) : ℝ) * angle p) + qOf κ * cos ((n : ℝ) * angle p) := by
  have he : ((n + 1 : ℕ) : ℝ) * angle p = (n : ℝ) * angle p + angle p := by
    push_cast
    ring
  rw [phase, phase, he, add_assoc, cos_add ((n : ℝ) * angle p) (offset κ p),
      cos_add ((n : ℝ) * angle p) (angle p + offset κ p),
      cos_add ((n : ℝ) * angle p) (angle p)]
  linear_combination cos ((n : ℝ) * angle p) * step_cos hκ hp -
    sin ((n : ℝ) * angle p) * step_sin hκ hp

private theorem initial (hκ : 1 < κ) (hp : p ∈ Icc (0 : ℝ) 1) :
    Fκ κ p - (κ + 1) / 2 = -((κ - 1) / 2) * cos (offset κ p) := by
  have hd := pos_den hκ hp
  have hk := zero_lt_one.trans hκ
  have hf : Fκ κ p = κ / den κ p := by
    have he : 1 - (1 - κ⁻¹) * p = den κ p / κ := by
      unfold den
      field_simp
      ring
    rw [Fκ, he, div_div_eq_mul_div, one_mul]
  rw [hf, offset_cos hκ hp, cosine]
  field_simp
  unfold den
  ring

private def mode (n : ℕ) : Polynomial ℝ :=
  (Chebyshev.T ℝ (n : ℤ)).comp (1 - C 2 * X)

private theorem mode_degree (n : ℕ) : (mode n).natDegree ≤ n := by
  have ht : (1 - C (2 : ℝ) * X).natDegree ≤ 1 := by
    exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  unfold mode
  apply natDegree_comp_le.trans
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left n ht).trans (by simp)

private theorem mode_eval (n : ℕ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (mode n).eval p = cos ((n : ℝ) * angle p) := by
  rw [mode, eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X, ← angle_cos hp,
    Chebyshev.T_real_cos, Int.cast_natCast]

/-- The same polynomial provides the uniform estimate and all the contacts. -/
private theorem residual (n : ℕ) (hκ : 1 < κ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧
      ∀ p ∈ Icc (0 : ℝ) 1, Fκ κ p - P.eval p =
        -((κ - 1) / 2) * (-qOf κ) ^ n * cos (phase n κ p) := by
  induction n with
  | zero =>
    refine ⟨C ((κ + 1) / 2), by simp, fun p hp => ?_⟩
    simpa [phase] using initial hκ hp
  | succ n ih =>
    obtain ⟨P, hP, hr⟩ := ih
    let W := mode (n + 1) + C (qOf κ) * mode n
    have hw : W.natDegree ≤ n + 1 :=
      (natDegree_add_le _ _).trans (max_le (mode_degree _)
        ((natDegree_C_mul_le _ _).trans ((mode_degree n).trans (Nat.le_succ n))))
    refine ⟨P + C (-((κ - 1) / 2) * (-qOf κ) ^ n) * W, ?_, ?_⟩
    · exact (natDegree_add_le _ _).trans (max_le (hP.trans (Nat.le_succ n))
        ((natDegree_C_mul_le _ _).trans hw))
    · intro p hp
      rw [eval_add, eval_mul, eval_C, ← sub_sub, hr p hp]
      unfold W
      rw [eval_add, eval_mul, eval_C, mode_eval _ hp, mode_eval _ hp,
        ← phase_step n hκ hp, pow_succ]
      ring

end Reciprocal

open Reciprocal

/-- Uniform approximation on the spectral interval for every natural degree. -/
public theorem kvz12_error_bound_proved (K : ℕ) (κ : ℝ) (hκ : 1 < κ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ K ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1, |Fκ κ p - P.eval p| ≤ (κ - 1) / 2 * qOf κ ^ K := by
  obtain ⟨P,hP,hr⟩ := residual K hκ
  refine ⟨P,hP,fun p hp => ?_⟩
  have hq : 0 < qOf κ := by
    have hs : 1 < √κ := by simpa using Real.sqrt_lt_sqrt zero_le_one hκ
    exact div_pos (sub_pos.mpr hs) (by positivity)
  have hA := half_pos (sub_pos.mpr hκ)
  rw [hr p hp, abs_mul, abs_mul, abs_neg, abs_of_pos hA, abs_pow, abs_neg, abs_of_pos hq]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

/-- Ordered alternating contacts, with sign determined by parity. -/
public theorem kvz12_equioscillation_proved (K : ℕ) (κ : ℝ) (hκ : 1 < κ) :
    ∃ (x : Fin (K + 2) → ℝ) (P : Polynomial ℝ) (σ : ℝ), StrictMono x ∧ 0 ≤ x 0 ∧
      x (Fin.last (K + 1)) ≤ 1 ∧ P.natDegree ≤ K ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ i : Fin (K + 2), Fκ κ (x i) - P.eval (x i) =
        σ * (-1) ^ (i : ℕ) * ((κ - 1) / 2 * qOf κ ^ K) := by
  obtain ⟨P,hP,hr⟩ := residual K hκ
  obtain ⟨x,hx,hmem,he⟩ := phase_nodes K hκ
  refine ⟨x,P,(-1) ^ (K + 1),hx,(hmem 0).1,(hmem _).2,hP,neg_one_pow_eq_or ℝ _,fun i => ?_⟩
  rw [hr _ (hmem i), he i, Real.cos_nat_mul_pi, neg_eq_neg_one_mul (qOf κ),
    mul_pow, pow_succ]
  ring

end CompositeCorrelation
