-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CompositeCorrelation.Defs.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Spectral parts of Theorems 1 and 3

* `thm1_upper_spectral_proved`: equal moments of orders `1, …, K` kill every polynomial of degree
  `≤ K`, so the gap between the two integrals of `F_κ` is at most twice the uniform error.
* `thm1_sharp_spectral_proved`: the Lagrange weights `wᵢ = (-1)^(K+1)/∏_{j ≠ i} (xᵢ - x_j)` kill
  polynomials of degree `≤ K` and alternate in sign; their positive and negative parts, normalized,
  are two discrete probability laws on the nodes attaining the bound.
* `thm3_hs_bounds_proved`: the tangent-line bound `1/z ≥ 2/z₀ - z/z₀²` gives quadratic minorants and
  majorants of `F_κ` on `[0, 1]`, whose integrals are the Hashin–Shtrikman bounds.
-/

@[expose] public section

namespace CompositeCorrelation

open MeasureTheory

noncomputable section

namespace Spectral

/-! ### Measures concentrated on `[0, 1]` -/

theorem ae_mem_Icc {μ : Measure ℝ} (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 :=
  mem_ae_iff.mpr hμ

/-- A probability measure concentrated on `[0, 1]` integrates every function continuous there. -/
theorem integrable_of_continuousOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Integrable f μ := by
  have h := hf.integrableOn_compact (μ := μ) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc hμ)] at h

theorem denom_pos {κ p : ℝ} (hκ : 1 < κ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - (1 - κ⁻¹) * p := by
  have h1 : 0 < κ⁻¹ := inv_pos.mpr (by linarith)
  have h2 : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ
  nlinarith [mul_nonneg (sub_nonneg.mpr h2.le) (sub_nonneg.mpr hp.2)]

theorem continuousOn_Fκ {κ : ℝ} (hκ : 1 < κ) : ContinuousOn (Fκ κ) (Set.Icc 0 1) := by
  show ContinuousOn (fun p => 1 / (1 - (1 - κ⁻¹) * p)) (Set.Icc 0 1)
  exact continuousOn_const.div (by fun_prop) (fun p hp => (denom_pos hκ hp).ne')

theorem Fκ_eq {κ p : ℝ} (hκ : 0 < κ) : Fκ κ p = κ / (κ - (κ - 1) * p) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have h : 1 - (1 - κ⁻¹) * p = (κ - (κ - 1) * p) / κ := by
    field_simp
  rw [Fκ, h, one_div_div]

/-- Equal moments of orders `1, …, K` give equal integrals of every polynomial of degree `≤ K`. -/
theorem integral_poly_eq {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : μ₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hμ₂ : μ₂ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (K : ℕ)
    (hmom : ∀ j : ℕ, 1 ≤ j → j ≤ K → ∫ p, p ^ j ∂μ₁ = ∫ p, p ^ j ∂μ₂)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ K) :
    ∫ p, P.eval p ∂μ₁ = ∫ p, P.eval p ∂μ₂ := by
  have hint : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
      ∀ j, Integrable (fun p : ℝ => P.coeff j * p ^ j) μ := fun μ _ hμ j =>
    integrable_of_continuousOn hμ (by fun_prop)
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun j _ => hint μ₁ hμ₁ j),
    integral_finsetSum _ (fun j _ => hint μ₂ hμ₂ j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_const_mul, integral_const_mul]
  congr 1
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  · exact hmom j hj0 (by have := Finset.mem_range.mp hj; omega)

/-- Integral of a quadratic against a probability measure concentrated on `[0, 1]`. -/
theorem integral_quadratic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (f : ℝ → ℝ) (a b c : ℝ)
    (hf : ∀ p, f p = a + b * p + c * p ^ 2) :
    ∫ p, f p ∂μ = a + b * ∫ p, p ∂μ + c * ∫ p, p ^ 2 ∂μ := by
  have h1 : Integrable (fun p : ℝ => p) μ := integrable_of_continuousOn hμ (by fun_prop)
  have h2 : Integrable (fun p : ℝ => p ^ 2) μ := integrable_of_continuousOn hμ (by fun_prop)
  simp_rw [hf]
  have hab : Integrable (fun p : ℝ => a + b * p) μ := (integrable_const a).add (h1.const_mul b)
  have hc : Integrable (fun p : ℝ => c * p ^ 2) μ := h2.const_mul c
  have hb : Integrable (fun p : ℝ => b * p) μ := h1.const_mul b
  rw [integral_add hab hc, integral_add (integrable_const a) hb, integral_const_mul,
    integral_const_mul]
  simp

/-! ### Theorem 1, upper bound -/

theorem _root_.CompositeCorrelation.thm1_upper_spectral_proved (K : ℕ) (κ : ℝ) (hκ : 1 < κ)
    (hKVZ : ∃ P : Polynomial ℝ, P.natDegree ≤ K ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1, |Fκ κ p - P.eval p| ≤ (κ - 1) / 2 * qOf κ ^ K)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : μ₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hμ₂ : μ₂ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ j : ℕ, 1 ≤ j → j ≤ K → ∫ p, p ^ j ∂μ₁ = ∫ p, p ^ j ∂μ₂) :
    |∫ p, Fκ κ p ∂μ₁ - ∫ p, Fκ κ p ∂μ₂| ≤ (κ - 1) * qOf κ ^ K := by
  obtain ⟨P, hP, hbd⟩ := hKVZ
  have hPeq := integral_poly_eq hμ₁ hμ₂ K hmom P hP
  have key : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
      |∫ p, Fκ κ p ∂μ - ∫ p, P.eval p ∂μ| ≤ (κ - 1) / 2 * qOf κ ^ K := by
    intro μ _ hμ
    have hF : Integrable (fun p => Fκ κ p) μ := integrable_of_continuousOn hμ (continuousOn_Fκ hκ)
    have hPi : Integrable (fun p => P.eval p) μ :=
      integrable_of_continuousOn hμ P.continuous.continuousOn
    rw [← integral_sub hF hPi]
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun p => Fκ κ p - P.eval p)
      (C := (κ - 1) / 2 * qOf κ ^ K) (by
        filter_upwards [ae_mem_Icc hμ] with p hp
        simpa [Real.norm_eq_abs] using hbd p hp)
    simpa [Real.norm_eq_abs] using h
  have h1 := key μ₁ hμ₁
  have h2 := key μ₂ hμ₂
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Theorem 1, sharpness -/

/-- `(-1)^n (-1)^n = 1`. -/
theorem neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow]; norm_num

/-- Sign pattern of `∏_{j ≠ i} (xᵢ - x_j)` for increasing nodes: it has the sign `(-1)^(K+1-i)`. -/
theorem prod_sign (K : ℕ) (x : Fin (K + 2) → ℝ) (hx : StrictMono x) (i : Fin (K + 2)) :
    0 < (-1) ^ (K + 1) * (-1) ^ (i : ℕ) * ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (fun j => j < i)]
  have hlt : 0 < ∏ j ∈ (Finset.univ.erase i).filter (fun j => j < i), (x i - x j) :=
    Finset.prod_pos fun j hj => sub_pos.mpr (hx (Finset.mem_filter.mp hj).2)
  have hset : (Finset.univ.erase i).filter (fun j => ¬ j < i) = Finset.Ioi i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ioi,
      not_lt]
    exact ⟨fun h => lt_of_le_of_ne h.2 (Ne.symm h.1), fun h => ⟨ne_of_gt h, h.le⟩⟩
  have hneg : ∏ j ∈ Finset.Ioi i, (x i - x j) = ∏ j ∈ Finset.Ioi i, -(x j - x i) :=
    Finset.prod_congr rfl fun j _ => (neg_sub _ _).symm
  have hgt : 0 < ∏ j ∈ Finset.Ioi i, (x j - x i) :=
    Finset.prod_pos fun j hj => sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))
  rw [hset, hneg, Finset.prod_neg, Fin.card_Ioi]
  have hpow : (-1 : ℝ) ^ (K + 1) * (-1) ^ (i : ℕ) * (-1) ^ (K + 2 - 1 - (i : ℕ)) = 1 := by
    rw [← pow_add, ← pow_add]
    have hi := i.isLt
    have : K + 1 + (i : ℕ) + (K + 2 - 1 - (i : ℕ)) = 2 * (K + 1) := by omega
    rw [this, pow_mul]; norm_num
  have hre : (-1 : ℝ) ^ (K + 1) * (-1) ^ (i : ℕ) *
      ((∏ j ∈ (Finset.univ.erase i).filter (fun j => j < i), (x i - x j)) *
        ((-1) ^ (K + 2 - 1 - (i : ℕ)) * ∏ j ∈ Finset.Ioi i, (x j - x i))) =
      ((-1 : ℝ) ^ (K + 1) * (-1) ^ (i : ℕ) * (-1) ^ (K + 2 - 1 - (i : ℕ))) *
        ((∏ j ∈ (Finset.univ.erase i).filter (fun j => j < i), (x i - x j)) *
          ∏ j ∈ Finset.Ioi i, (x j - x i)) := by ring
  rw [hre, hpow, one_mul]
  exact mul_pos hlt hgt

/-- The Lagrange weights `1/∏_{j ≠ i}(xᵢ - x_j)` of `K + 2` distinct nodes kill every polynomial
of degree `≤ K`. -/
theorem lagrange_kill (K : ℕ) (x : Fin (K + 2) → ℝ) (hx : Function.Injective x)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ K) :
    ∑ i, P.eval (x i) / ∏ j ∈ Finset.univ.erase i, (x i - x j) = 0 := by
  classical
  have hdeg : P.degree < (Finset.univ : Finset (Fin (K + 2))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_of_natDegree_le hP).trans_lt
      (by exact_mod_cast (by omega : K < K + 2))
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := x) (fun a _ b _ hab => hx hab) hdeg
  rw [← h, Finset.card_univ, Fintype.card_fin]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- The finite discrete measure `∑ᵢ cᵢ δ_{yᵢ}`. -/
def wsum {ι : Type*} (s : Finset ι) (c y : ι → ℝ) : Measure ℝ :=
  ∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (y i)

theorem integral_wsum {ι : Type*} (s : Finset ι) (c y : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (g : ℝ → ℝ) : ∫ t, g t ∂(wsum s c y) = ∑ i ∈ s, c i * g (y i) := by
  unfold wsum
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc i hi), smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem wsum_apply {ι : Type*} (s : Finset ι) (c y : ι → ℝ) (S : Set ℝ) :
    wsum s c y S = ∑ i ∈ s, ENNReal.ofReal (c i) * Measure.dirac (y i) S := by
  rw [wsum, Measure.finsetSum_apply]
  simp

theorem wsum_isProbability {ι : Type*} (s : Finset ι) (c y : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (h1 : ∑ i ∈ s, c i = 1) : IsProbabilityMeasure (wsum s c y) := by
  constructor
  rw [wsum_apply]
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hc, h1, ENNReal.ofReal_one]

theorem wsum_compl {ι : Type*} (s : Finset ι) (c y : ι → ℝ)
    (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1) : wsum s c y (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [wsum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hnot : y i ∉ (Set.Icc (0 : ℝ) 1)ᶜ := fun h => h (hy i hi)
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem hnot, mul_zero]

set_option linter.unusedVariables false in
theorem _root_.CompositeCorrelation.thm1_sharp_spectral_proved (K : ℕ) (κ : ℝ) (hκ : 1 < κ) (x : Fin (K + 2) → ℝ)
    (hx : StrictMono x) (hx0 : 0 ≤ x 0) (hx1 : x (Fin.last (K + 1)) ≤ 1)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ K) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ i : Fin (K + 2), Fκ κ (x i) - P.eval (x i) = σ * (-1) ^ (i : ℕ) * ((κ - 1) / 2 * qOf κ ^ K)) :
    ∃ μp μm : Measure ℝ, IsProbabilityMeasure μp ∧ IsProbabilityMeasure μm ∧
      μp (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧ μm (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ K → ∫ p, p ^ j ∂μp = ∫ p, p ^ j ∂μm) ∧
      ∫ p, Fκ κ p ∂μp - ∫ p, Fκ κ p ∂μm = (κ - 1) * qOf κ ^ K := by
  classical
  set E := (κ - 1) / 2 * qOf κ ^ K with hE
  have hxI : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨hx0.trans (hx.monotone (Fin.zero_le i)), (hx.monotone (Fin.le_last i)).trans hx1⟩
  -- the Lagrange denominators, the signed weights `v` and their moduli `a`
  set D : Fin (K + 2) → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, (x i - x j) with hD
  set v : Fin (K + 2) → ℝ := fun i => (-1) ^ (K + 1) * (D i)⁻¹ with hv
  set a : Fin (K + 2) → ℝ := fun i => (-1) ^ (i : ℕ) * v i with ha
  have hsign : ∀ i : Fin (K + 2), 0 < (-1) ^ (K + 1) * (-1) ^ (i : ℕ) * D i := prod_sign K x hx
  have hDne : ∀ i, D i ≠ 0 := fun i h => by
    have := hsign i
    rw [h, mul_zero] at this
    exact lt_irrefl 0 this
  have ha_pos : ∀ i, 0 < a i := by
    intro i
    have hai : a i = ((-1) ^ (K + 1) * (-1) ^ (i : ℕ) * D i) * ((D i)⁻¹ * (D i)⁻¹) := by
      simp only [ha, hv]
      field_simp [hDne i]
    rw [hai]
    exact mul_pos (hsign i) (mul_self_pos.mpr (inv_ne_zero (hDne i)))
  have hva : ∀ i, v i = (-1) ^ (i : ℕ) * a i := fun i => by
    simp only [ha]
    rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
  have hkill : ∀ Q : Polynomial ℝ, Q.natDegree ≤ K → ∑ i, v i * Q.eval (x i) = 0 := by
    intro Q hQ
    have h := lagrange_kill K x hx.injective Q hQ
    calc ∑ i, v i * Q.eval (x i)
        = (-1) ^ (K + 1) * ∑ i, Q.eval (x i) / D i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hv]
          ring
      _ = 0 := by rw [h, mul_zero]
  -- even/odd split of a signed sum
  set M := ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => Even (i : ℕ)), a i with hM
  set M' := ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => ¬ Even (i : ℕ)), a i with hM'
  have hsplit : ∀ g : ℝ → ℝ, ∑ i, v i * g (x i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => Even (i : ℕ)), a i * g (x i) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => ¬ Even (i : ℕ)), a i * g (x i) := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (K + 2) => Even (i : ℕ)),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [hva, (Finset.mem_filter.mp hi).2.neg_one_pow, one_mul]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [hva, (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2).neg_one_pow]
      ring
  have hMM : M = M' := by
    have h0 := hkill 1 (by simp)
    have h1 := hsplit (fun _ => 1)
    simp only [Polynomial.eval_one, mul_one] at h0 h1
    rw [h0] at h1
    rw [hM, hM']
    linarith
  have hMpos : 0 < M :=
    Finset.sum_pos (fun i _ => ha_pos i) ⟨0, by simp⟩
  have hMne : M ≠ 0 := hMpos.ne'
  -- the two probability laws
  set μE := wsum (Finset.univ.filter (fun i : Fin (K + 2) => Even (i : ℕ))) (fun i => a i / M) x
  set μO := wsum (Finset.univ.filter (fun i : Fin (K + 2) => ¬ Even (i : ℕ))) (fun i => a i / M) x
  have hcE : ∀ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => Even (i : ℕ)), 0 ≤ a i / M :=
    fun i _ => (div_pos (ha_pos i) hMpos).le
  have hcO : ∀ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => ¬ Even (i : ℕ)), 0 ≤ a i / M :=
    fun i _ => (div_pos (ha_pos i) hMpos).le
  have hPE : IsProbabilityMeasure μE := wsum_isProbability _ _ _ hcE (by
    rw [← Finset.sum_div, ← hM, div_self hMne])
  have hPO : IsProbabilityMeasure μO := wsum_isProbability _ _ _ hcO (by
    rw [← Finset.sum_div, ← hM', ← hMM, div_self hMne])
  have hSE : μE (Set.Icc (0 : ℝ) 1)ᶜ = 0 := wsum_compl _ _ _ fun i _ => hxI i
  have hSO : μO (Set.Icc (0 : ℝ) 1)ᶜ = 0 := wsum_compl _ _ _ fun i _ => hxI i
  have hdiff : ∀ g : ℝ → ℝ, ∫ t, g t ∂μE - ∫ t, g t ∂μO = M⁻¹ * ∑ i, v i * g (x i) := by
    intro g
    rw [integral_wsum _ _ _ hcE, integral_wsum _ _ _ hcO, hsplit, mul_sub, Finset.mul_sum,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring
  have hmomE : ∀ j : ℕ, 1 ≤ j → j ≤ K → ∫ p, p ^ j ∂μE = ∫ p, p ^ j ∂μO := by
    intro j _ hjK
    have h := hdiff (fun t => t ^ j)
    have hk := hkill (Polynomial.X ^ j) (by rw [Polynomial.natDegree_X_pow]; exact hjK)
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hk
    rw [hk, mul_zero] at h
    linarith
  have hF : ∫ p, Fκ κ p ∂μE - ∫ p, Fκ κ p ∂μO = σ * ((κ - 1) * qOf κ ^ K) := by
    have h := hdiff (fun t => Fκ κ t)
    have hk := hkill P hP
    have hsum : ∑ i, v i * Fκ κ (x i) = σ * E * (M + M') := by
      have hrw : ∀ i, v i * Fκ κ (x i) = v i * P.eval (x i) + σ * E * a i := by
        intro i
        have hi := halt i
        rw [hva]
        have h2 := neg_one_pow_mul_self (i : ℕ)
        linear_combination ((-1) ^ (i : ℕ) * a i) * hi + (σ * E * a i) * h2
      rw [Finset.sum_congr rfl fun i _ => hrw i, Finset.sum_add_distrib, hk, zero_add,
        ← Finset.mul_sum, hM, hM', Finset.sum_filter_add_sum_filter_not]
    rw [h, hsum, ← hMM]
    field_simp
    ring
  rcases hσ with rfl | rfl
  · refine ⟨μE, μO, hPE, hPO, hSE, hSO, hmomE, ?_⟩
    rw [hF, one_mul]
  · refine ⟨μO, μE, hPO, hPE, hSO, hSE, fun j hj hjK => (hmomE j hj hjK).symm, ?_⟩
    linarith [hF]

/-! ### Theorem 3 -/

theorem _root_.CompositeCorrelation.thm3_hs_bounds_proved (d : ℕ) (hd : 2 ≤ d) (φ κ : ℝ) (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    (hκ : 1 < κ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hm₁ : ∫ p, p ∂μ = φ) (hm₂ : ∫ p, p ^ 2 ∂μ = φ - φ * (1 - φ) / d) :
    lowerHS d φ κ ≤ ∫ p, Fκ κ p ∂μ ∧ ∫ p, Fκ κ p ∂μ ≤ upperHS d φ κ := by
  obtain ⟨φ0, φ1⟩ := hφ
  set D : ℝ := (d : ℝ) with hDdef
  have hD : 2 ≤ D := by rw [hDdef]; exact_mod_cast hd
  have hD0 : D ≠ 0 := by positivity
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ - 1 ≠ 0 := by linarith
  have hFi : Integrable (fun p => Fκ κ p) μ := integrable_of_continuousOn hμ (continuousOn_Fκ hκ)
  -- `F_κ(p) = κ / z`, `z = κ - (κ - 1) p ≥ 1` on `[0, 1]`
  have hz : ∀ p ∈ Set.Icc (0 : ℝ) 1, 1 ≤ κ - (κ - 1) * p := fun p hp => by
    nlinarith [hp.2]
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = D + (κ - 1) * (1 - φ) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = D * κ - (κ - 1) * φ := ⟨_, rfl⟩
  have hWpos : 0 < W := by rw [hW]; nlinarith
  have hVpos : 0 < V := by rw [hV]; nlinarith
  constructor
  · -- lower bound: quadratic minorant
    set bL := (κ - 1) * (2 * D / W - κ * D ^ 2 / W ^ 2) with hbL
    set cL := (κ - 1) ^ 2 * D ^ 2 / W ^ 2 with hcL
    have hpt : ∀ p ∈ Set.Icc (0 : ℝ) 1, 1 + bL * p + cL * p ^ 2 ≤ Fκ κ p := by
      intro p hp
      have hzp := hz p hp
      have hz0 : κ - (κ - 1) * p ≠ 0 := by linarith
      rw [Fκ_eq hκ0, ← sub_nonneg]
      have hrepr : κ / (κ - (κ - 1) * p) - (1 + bL * p + cL * p ^ 2) =
          (κ - 1) * p * (W - D * (κ - (κ - 1) * p)) ^ 2 /
            ((κ - (κ - 1) * p) * W ^ 2) := by
        rw [hbL, hcL]
        field_simp
        ring
      rw [hrepr]
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (by linarith) hp.1) (sq_nonneg _)
      · exact mul_nonneg (by linarith) (sq_nonneg _)
    have hQ := integral_quadratic hμ (fun p => 1 + bL * p + cL * p ^ 2) 1 bL cL (fun p => rfl)
    have hmono : ∫ p, (1 + bL * p + cL * p ^ 2) ∂μ ≤ ∫ p, Fκ κ p ∂μ := by
      apply integral_mono_ae _ hFi
      · filter_upwards [ae_mem_Icc hμ] with p hp
        exact hpt p hp
      · exact integrable_of_continuousOn hμ (by fun_prop)
    have hval : lowerHS d φ κ = 1 + bL * φ + cL * (φ - φ * (1 - φ) / D) := by
      have hden : (κ - 1)⁻¹ + (1 - φ) / D = W / ((κ - 1) * D) := by
        rw [hW]
        field_simp
      rw [lowerHS, ← hDdef, hden, hbL, hcL]
      field_simp
      rw [hW]
      ring
    rw [hval]
    rw [hQ, hm₁, hm₂] at hmono
    exact hmono
  · -- upper bound: quadratic majorant
    set A := 2 * D / V with hA
    set B := D ^ 2 / V ^ 2 with hB
    set aU := κ - κ * (κ - 1) * (A - κ * B) with haU
    set bU := -(κ * (κ - 1) * ((2 * κ - 1) * B - A)) with hbU
    set cU := κ * (κ - 1) ^ 2 * B with hcU
    have hpt : ∀ p ∈ Set.Icc (0 : ℝ) 1, Fκ κ p ≤ aU + bU * p + cU * p ^ 2 := by
      intro p hp
      have hzp := hz p hp
      have hz0 : κ - (κ - 1) * p ≠ 0 := by linarith
      rw [Fκ_eq hκ0, ← sub_nonneg]
      have hrepr : aU + bU * p + cU * p ^ 2 - κ / (κ - (κ - 1) * p) =
          κ * (κ - 1) * (1 - p) * (V - D * (κ - (κ - 1) * p)) ^ 2 /
            ((κ - (κ - 1) * p) * V ^ 2) := by
        rw [haU, hbU, hcU, hA, hB]
        field_simp
        ring
      rw [hrepr]
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (mul_nonneg hκ0.le (by linarith)) (by linarith [hp.2]))
          (sq_nonneg _)
      · exact mul_nonneg (by linarith) (sq_nonneg _)
    have hQ := integral_quadratic hμ (fun p => aU + bU * p + cU * p ^ 2) aU bU cU (fun p => rfl)
    have hmono : ∫ p, Fκ κ p ∂μ ≤ ∫ p, (aU + bU * p + cU * p ^ 2) ∂μ := by
      apply integral_mono_ae hFi
      · exact integrable_of_continuousOn hμ (by fun_prop)
      · filter_upwards [ae_mem_Icc hμ] with p hp
        exact hpt p hp
    have hval : upperHS d φ κ = aU + bU * φ + cU * (φ - φ * (1 - φ) / D) := by
      have hden : (κ - 1)⁻¹ - φ / (D * κ) = V / ((κ - 1) * D * κ) := by
        rw [hV]
        field_simp
      rw [upperHS, ← hDdef, hden, haU, hbU, hcU, hA, hB]
      field_simp
      rw [hV]
      ring
    rw [hval]
    rw [hQ, hm₁, hm₂] at hmono
    exact hmono

end Spectral

end

end CompositeCorrelation
