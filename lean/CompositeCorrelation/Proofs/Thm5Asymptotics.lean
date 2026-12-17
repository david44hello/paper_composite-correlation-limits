-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CompositeCorrelation.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Asymptotics.Ring

/-!
# Theorem 5(2): slope at `δ ↓ 0` and the inverse-loss scaling

Key identity: with `η = tan((π - δ)/4)` and `σ = sin(δ/2)`,
`η² = (1 - σ)/(1 + σ)` and `(η² + a)/(1 + a η²) = (1 - k σ)/(1 + k σ)` with `k = (1 - a)/(1 + a)`.
Each such factor is `1 - k δ + O(δ²)`, and these expansions multiply.
The inverse-loss bound uses `D_pl ≥ η^(2s+2r)`, `η² ≥ 1 - δ` and Bernoulli's inequality.
-/

@[expose] public section
namespace CompositeCorrelation

open Complex Filter Topology Asymptotics

noncomputable section

namespace Thm5Asym

/-- `tan((π - δ)/4)² = (1 - sin(δ/2))/(1 + sin(δ/2))`. -/
theorem tan_sq_eq (δ : ℝ) :
    Real.tan ((Real.pi - δ) / 4) ^ 2 = (1 - Real.sin (δ / 2)) / (1 + Real.sin (δ / 2)) := by
  have hc : Real.cos ((Real.pi - δ) / 4) ^ 2 = (1 + Real.sin (δ / 2)) / 2 := by
    rw [Real.cos_sq]
    have h2 : 2 * ((Real.pi - δ) / 4) = Real.pi / 2 - δ / 2 := by ring
    rw [h2, Real.cos_pi_div_two_sub]
    ring
  have hs : Real.sin ((Real.pi - δ) / 4) ^ 2 = (1 - Real.sin (δ / 2)) / 2 := by
    rw [Real.sin_sq, hc]
    ring
  rw [Real.tan_eq_sin_div_cos, div_pow, hs, hc, div_div_div_cancel_right₀ two_ne_zero]

/-- The node factor in the `σ = sin(δ/2)` coordinate. -/
theorem factor_eq (a σ : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    ((1 - σ) / (1 + σ) + a) / (1 + a * ((1 - σ) / (1 + σ))) =
      (1 - (1 - a) / (1 + a) * σ) / (1 + (1 - a) / (1 + a) * σ) := by
  have h1 : (1 + σ) ≠ 0 := by positivity
  have h2 : (1 + a) ≠ 0 := by positivity
  have hx : 0 ≤ (1 - σ) / (1 + σ) := div_nonneg (by linarith) (by positivity)
  have hk : 0 ≤ (1 - a) / (1 + a) := div_nonneg (by linarith) (by positivity)
  have hD1 : (1 + a * ((1 - σ) / (1 + σ))) ≠ 0 := by positivity
  have hD2 : (1 + (1 - a) / (1 + a) * σ) ≠ 0 := by positivity
  rw [div_eq_div_iff hD1 hD2]
  field_simp
  ring

/-- `(1 - kσ)/(1 + kσ) = 1 - k δ + O(δ²)` with `σ = sin(δ/2)`, for `k ∈ [0, 1]`. -/
theorem factor_isBigO (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    (fun δ : ℝ => (1 - k * Real.sin (δ / 2)) / (1 + k * Real.sin (δ / 2)) - (1 + (-k) * δ))
      =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ => δ ^ 2) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
  obtain ⟨h0, h1⟩ := hδ
  have hσ0 : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.two_le_pi])
  have hσle : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (by linarith)
  have hσge : δ / 2 - (δ / 2) ^ 3 / 6 < Real.sin (δ / 2) := Real.sin_gt_sub_cube (by linarith)
  set σ := Real.sin (δ / 2) with hσ
  have hpos : 0 < 1 + k * σ := by positivity
  have key : (1 - k * σ) / (1 + k * σ) - (1 + (-k) * δ) =
      k * (δ - 2 * σ) + 2 * k ^ 2 * σ ^ 2 / (1 + k * σ) := by
    field_simp
    ring
  have e1 : 0 ≤ δ - 2 * σ := by linarith
  have e2 : δ - 2 * σ ≤ δ ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg δ) (by linarith : (0 : ℝ) ≤ 24 - δ)]
  have e2' : k * (δ - 2 * σ) ≤ δ ^ 2 := le_trans (mul_le_of_le_one_left e1 hk1) e2
  have e3 : 2 * k ^ 2 * σ ^ 2 / (1 + k * σ) ≤ δ ^ 2 := by
    rw [div_le_iff₀ hpos]
    have hk2 : k ^ 2 ≤ 1 := by nlinarith
    have hσ2 : σ ^ 2 ≤ δ ^ 2 / 4 := by nlinarith
    have t1 : 2 * k ^ 2 * σ ^ 2 ≤ 2 * σ ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg σ) (by linarith : (0 : ℝ) ≤ 1 - k ^ 2)]
    have t2 : δ ^ 2 ≤ δ ^ 2 * (1 + k * σ) := by
      nlinarith [mul_nonneg (sq_nonneg δ) (mul_nonneg hk0 hσ0)]
    linarith
  have e4 : 0 ≤ 2 * k ^ 2 * σ ^ 2 / (1 + k * σ) := by positivity
  have e5 : 0 ≤ k * (δ - 2 * σ) := mul_nonneg hk0 e1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, key, abs_of_nonneg (by positivity : (0 : ℝ) ≤ δ ^ 2),
    abs_of_nonneg (by linarith)]
  linarith

/-- `f δ = 1 + α δ + O(δ²)` as `δ ↓ 0`. -/
def Good (f : ℝ → ℝ) (α : ℝ) : Prop :=
  (fun δ : ℝ => f δ - (1 + α * δ)) =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ => δ ^ 2)

theorem lin_bdd (α : ℝ) : (fun δ : ℝ => 1 + α * δ) =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
  have : Tendsto (fun δ : ℝ => 1 + α * δ) (𝓝 (0 : ℝ)) (𝓝 (1 + α * 0)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
  exact (this.mono_left nhdsWithin_le_nhds).isBigO_one ℝ

theorem good_bdd {f : ℝ → ℝ} {α : ℝ} (h : Good f α) :
    f =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
  have h1 : (fun δ : ℝ => f δ - (1 + α * δ)) =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    have h' : (fun δ : ℝ => f δ - (1 + α * δ)) =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ => δ ^ 2) := h
    have ht : Tendsto (fun δ : ℝ => δ ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).tendsto 0
    exact h'.trans ((ht.mono_left nhdsWithin_le_nhds).isBigO_one ℝ)
  exact (h1.add (lin_bdd α)).congr_left (fun δ => by ring)

theorem good_congr {f g : ℝ → ℝ} {α β : ℝ} (hfg : ∀ δ, f δ = g δ) (hαβ : α = β)
    (h : Good f α) : Good g β := by
  subst hαβ
  unfold Good at *
  exact h.congr_left (fun δ => by rw [hfg])

theorem good_congr' {f g : ℝ → ℝ} {α : ℝ} (hfg : f =ᶠ[𝓝[>] (0 : ℝ)] g) (h : Good f α) :
    Good g α := by
  unfold Good at *
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [hfg] with δ hδ
  rw [hδ]

theorem good_one : Good (fun _ => (1 : ℝ)) 0 := by
  unfold Good
  exact (isBigO_zero _ _).congr_left (fun δ => by ring)

theorem good_mul {f g : ℝ → ℝ} {α β : ℝ} (hf : Good f α) (hg : Good g β) :
    Good (fun δ => f δ * g δ) (α + β) := by
  have t1 : (fun δ : ℝ => (f δ - (1 + α * δ)) * g δ) =O[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ => δ ^ 2) :=
    (IsBigO.mul hf (good_bdd hg)).congr_right (fun δ => mul_one _)
  have t2 : (fun δ : ℝ => (1 + α * δ) * (g δ - (1 + β * δ))) =O[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ => δ ^ 2) :=
    (IsBigO.mul (lin_bdd α) hg).congr_right (fun δ => one_mul _)
  have t3 : (fun δ : ℝ => α * β * δ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun δ : ℝ => δ ^ 2) :=
    isBigO_const_mul_self (α * β) (fun δ : ℝ => δ ^ 2) _
  unfold Good
  exact ((t1.add t2).add t3).congr_left (fun δ => by ring)

theorem good_pow {f : ℝ → ℝ} {α : ℝ} (hf : Good f α) (n : ℕ) :
    Good (fun δ => f δ ^ n) ((n : ℝ) * α) := by
  induction n with
  | zero => exact good_congr (fun δ => by simp) (by simp) good_one
  | succ n ih =>
    exact good_congr (fun δ => by rw [pow_succ]) (by push_cast; ring) (good_mul ih hf)

theorem good_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (α : ι → ℝ)
    (h : ∀ i ∈ S, Good (f i) (α i)) :
    Good (fun δ => ∏ i ∈ S, f i δ) (∑ i ∈ S, α i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact good_congr (fun δ => by simp) (by simp) good_one
  | insert j S hj ih =>
    have hS := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hjg := h j (Finset.mem_insert_self j S)
    refine good_congr (fun δ => ?_) ?_ (good_mul hjg hS)
    · rw [Finset.prod_insert hj]
    · rw [Finset.sum_insert hj]

/-- `η² = 1 - δ + O(δ²)`. -/
theorem good_eta : Good (fun δ => Real.tan ((Real.pi - δ) / 4) ^ 2) (-1) := by
  have h := factor_isBigO 1 zero_le_one le_rfl
  refine good_congr (f := fun δ => (1 - 1 * Real.sin (δ / 2)) / (1 + 1 * Real.sin (δ / 2)))
    (fun δ => by rw [tan_sq_eq]; ring_nf) rfl ?_
  unfold Good
  exact h

/-- `(η² + a)/(1 + a η²) = 1 - δ (1 - a)/(1 + a) + O(δ²)` for `a ∈ [0, 1]`. -/
theorem good_factor (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Good (fun δ => (Real.tan ((Real.pi - δ) / 4) ^ 2 + a) /
      (1 + a * Real.tan ((Real.pi - δ) / 4) ^ 2)) (-((1 - a) / (1 + a))) := by
  have hk0 : 0 ≤ (1 - a) / (1 + a) := div_nonneg (by linarith) (by positivity)
  have hk1 : (1 - a) / (1 + a) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h := factor_isBigO ((1 - a) / (1 + a)) hk0 hk1
  refine good_congr' (f := fun δ => (1 - (1 - a) / (1 + a) * Real.sin (δ / 2)) /
    (1 + (1 - a) / (1 + a) * Real.sin (δ / 2))) ?_ h
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
  obtain ⟨h0, h1⟩ := hδ
  have hσ0 : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.two_le_pi])
  have hσ1 : Real.sin (δ / 2) ≤ 1 := Real.sin_le_one _
  rw [tan_sq_eq, factor_eq a _ ha0 ha1 hσ0 hσ1]

/-- The expansion of `D_pl` for nodes in `[0, 1]`. -/
theorem good_Dpl (s : ℕ) {r : ℕ} (a : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    Good (fun δ => Dpl s a (Real.tan ((Real.pi - δ) / 4)))
      ((s : ℝ) * (-1) + ∑ i, (-((1 - a i) / (1 + a i)))) := by
  have h1 := good_pow good_eta s
  have h2 := good_prod Finset.univ
    (fun i δ => (Real.tan ((Real.pi - δ) / 4) ^ 2 + a i) /
      (1 + a i * Real.tan ((Real.pi - δ) / 4) ^ 2))
    (fun i => -((1 - a i) / (1 + a i))) (fun i _ => good_factor (a i) (ha i).1 (ha i).2)
  refine good_congr (fun δ => ?_) rfl (good_mul h1 h2)
  simp only [Dpl, pow_mul]

theorem qOf_sq_mem (c : ℝ) : 0 ≤ qOf c ^ 2 ∧ qOf c ^ 2 ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have hs := Real.sqrt_nonneg c
  rw [qOf, div_pow, div_le_one (by positivity)]
  nlinarith

theorem slope_identity (c : ℝ) (hc : 1 < c) :
    (1 - qOf c ^ 2) / (1 + qOf c ^ 2) = 2 * Real.sqrt c / (c + 1) := by
  have hu0 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hu2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt (by linarith)
  rw [qOf]
  set u := Real.sqrt c with hu
  rw [← hu2]
  have hd : u + 1 ≠ 0 := by positivity
  have hA : 1 + ((u - 1) / (u + 1)) ^ 2 ≠ 0 := by positivity
  have hB : u ^ 2 + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hA hB]
  field_simp
  ring

/-- `-log`-free form of the inverse-loss facts about `η = tan((π - δ)/4)` on `(0, π)`. -/
theorem eta_facts (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 Real.pi) :
    0 < Real.tan ((Real.pi - δ) / 4) ∧ Real.tan ((Real.pi - δ) / 4) < 1 ∧
      1 - δ ≤ Real.tan ((Real.pi - δ) / 4) ^ 2 := by
  obtain ⟨h0, hπ⟩ := hδ
  have hpos : 0 < Real.tan ((Real.pi - δ) / 4) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hσ0 : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hσle : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (by linarith)
  have hsq := tan_sq_eq δ
  have hlt1 : Real.tan ((Real.pi - δ) / 4) ^ 2 < 1 := by
    rw [hsq, div_lt_one (by linarith)]
    linarith
  refine ⟨hpos, ?_, ?_⟩
  · nlinarith
  · rw [hsq, le_div_iff₀ (by linarith)]
    nlinarith [mul_pos h0 hσ0]

/-- `η^(2s + 2r) ≤ D_pl` for nodes in `(0, 1)` and `η ∈ (0, 1)`. -/
theorem Dpl_lower (s : ℕ) {r : ℕ} (a : Fin r → ℝ) (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) :
    η ^ (2 * s + 2 * r) ≤ Dpl s a η := by
  unfold Dpl
  have h4 : η ^ 4 ≤ 1 := pow_le_one₀ hη0.le hη1.le
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      η ^ 2 ≤ (η ^ 2 + a i) / (1 + a i * η ^ 2) := by
    intro i _
    obtain ⟨ha0, ha1⟩ := ha i
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 ha0.le]
  have hprod : ∏ _i : Fin r, η ^ 2 ≤ ∏ i, (η ^ 2 + a i) / (1 + a i * η ^ 2) :=
    Finset.prod_le_prod₀ (fun i _ => by positivity) hfac
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  rw [pow_add, pow_mul η 2 r]
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

end Thm5Asym

open Thm5Asym in
/-- Theorem 5(2), display (18). -/
theorem thm5_slope_proved (s : ℕ) {r : ℕ} (c : Fin r → ℝ) (hc : ∀ i, 1 < c i) :
    (∀ i, (1 - qOf (c i) ^ 2) / (1 + qOf (c i) ^ 2) = 2 * Real.sqrt (c i) / (c i + 1)) ∧
      (fun δ : ℝ => Dpl s (fun i => qOf (c i) ^ 2) (Real.tan ((Real.pi - δ) / 4)) -
          (1 - δ * (s + ∑ i, (1 - qOf (c i) ^ 2) / (1 + qOf (c i) ^ 2)))) =O[𝓝[>] 0]
        (fun δ : ℝ => δ ^ 2) := by
  refine ⟨fun i => slope_identity (c i) (hc i), ?_⟩
  have h := good_Dpl s (fun i => qOf (c i) ^ 2) (fun i => qOf_sq_mem (c i))
  unfold Good at h
  refine h.congr_left (fun δ => ?_)
  simp only [Finset.sum_neg_distrib]
  ring

open Thm5Asym in
/-- Theorem 5(2), inverse-loss scaling. -/
theorem thm5_inverse_loss_proved (γ : ℝ) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Set.Ioo 0 Real.pi, ∀ s : ℕ, 1 ≤ s → ∀ r : ℕ, ∀ a : Fin r → ℝ,
      (∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) →
      4 * Real.arctan (Real.tan ((Real.pi - δ) / 4) *
          Dpl s a (Real.tan ((Real.pi - δ) / 4))) ≤ Real.pi * (1 - γ) →
      C / δ ≤ (s + r : ℝ) := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  have hpi := Real.pi_pos
  have hθ0 : 0 < Real.pi * (1 - γ) / 4 := by
    have : 0 < 1 - γ := by linarith
    positivity
  have hθ1 : Real.pi * (1 - γ) / 4 < Real.pi / 4 := by nlinarith
  have hτ1 : Real.tan (Real.pi * (1 - γ) / 4) < 1 := by
    have := Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ1
    rwa [Real.tan_pi_div_four] at this
  refine ⟨(1 - Real.tan (Real.pi * (1 - γ) / 4)) / 2, by linarith, ?_⟩
  intro δ hδ s hs r a ha hphase
  have hδ0 : 0 < δ := hδ.1
  obtain ⟨hη0, hη1, hηsq⟩ := eta_facts δ hδ
  set τ := Real.tan (Real.pi * (1 - γ) / 4) with hτ
  set η := Real.tan ((Real.pi - δ) / 4) with hη
  have hED : η * Dpl s a η ≤ τ := by
    have h1 : Real.arctan (η * Dpl s a η) ≤ Real.pi * (1 - γ) / 4 := by linarith
    rw [← Real.arctan_tan (x := Real.pi * (1 - γ) / 4) (by linarith) (by linarith)] at h1
    exact Real.arctan_le_arctan_iff.mp h1
  have hlow : η ^ (4 * (s + r)) ≤ η * Dpl s a η := by
    have hD := Dpl_lower s a ha η hη0 hη1
    calc η ^ (4 * (s + r)) ≤ η ^ (2 * s + 2 * r + 1) :=
          pow_le_pow_of_le_one hη0.le hη1.le (by omega)
      _ = η * η ^ (2 * s + 2 * r) := by ring
      _ ≤ η * Dpl s a η := mul_le_mul_of_nonneg_left hD hη0.le
  have hbern : 1 - 2 * ((s : ℝ) + r) * δ ≤ η ^ (4 * (s + r)) := by
    have hb := one_add_mul_le_pow (a := η ^ 2 - 1) (by nlinarith [sq_nonneg η]) (2 * (s + r))
    have e : (1 + (η ^ 2 - 1)) ^ (2 * (s + r)) = η ^ (4 * (s + r)) := by
      rw [show (1 : ℝ) + (η ^ 2 - 1) = η ^ 2 by ring, ← pow_mul]
      congr 1
      ring
    rw [e] at hb
    push_cast at hb
    have hM : (0 : ℝ) ≤ 2 * ((s : ℝ) + r) := by positivity
    have := mul_le_mul_of_nonneg_left (show -δ ≤ η ^ 2 - 1 by linarith) hM
    linarith
  rw [div_le_iff₀ hδ0]
  nlinarith

end
end CompositeCorrelation
