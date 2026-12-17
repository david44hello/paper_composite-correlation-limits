-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CompositeCorrelation.Defs.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Theorem 4: Lagrange weights, the two laws, the tail bound and the parameter checks

* `thm4_lagrange_kill_proved`: the weights `wᵢ = ∏_{j ≠ i} (mᵢ - m_j)⁻¹` annihilate every polynomial
  of degree `≤ K` on `K + 2` distinct nodes (the `(K+1)`-st coefficient of the Lagrange interpolant).
* `thm4_laws_proved`: for increasing nodes the signed weights alternate and the even/odd parts have
  equal mass and moments of orders `1, …, K`.
* `thm4_tail_proved`: for the nodes `0, 1, L, …, L^K` with `L ≥ 4`, the tail weights are
  geometrically small relative to `w₀`.
* `thm4_parameters_proved`: the explicit parameter certificates of the proof of Theorem 4.
-/

@[expose] public section

namespace CompositeCorrelation

open Finset

noncomputable section

/-! ### Lagrange weights -/

theorem thm4_lagrange_kill_proved (K : ℕ) (m : Fin (K + 2) → ℝ) (hm : Function.Injective m)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ K) :
    ∑ i, (∏ j ∈ Finset.univ.erase i, (m i - m j))⁻¹ * P.eval (m i) = 0 := by
  have hdeg : P.degree < ((Finset.univ : Finset (Fin (K + 2))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_of_natDegree_le hP).trans_lt (by exact_mod_cast (by omega : K < K + 2))
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := m) hm.injOn hdeg
  rw [Finset.card_univ, Fintype.card_fin,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < K + 2 - 1)] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by rw [div_eq_inv_mul]

/-! ### The two laws -/

/-- The product `∏_{j ≠ i} (mᵢ - m_j)` over increasing nodes has sign `(-1)^(K + 1 - i)`. -/
private theorem thm4_prod_sign (K : ℕ) (m : Fin (K + 2) → ℝ) (hm : StrictMono m) (i : Fin (K + 2)) :
    ∏ j ∈ Finset.univ.erase i, (m i - m j) =
      (-1) ^ (K + 1 - (i : ℕ)) * ∏ j ∈ Finset.univ.erase i, |m i - m j| := by
  classical
  have hsplit : ∀ j ∈ Finset.univ.erase i,
      m i - m j = (if i < j then (-1 : ℝ) else 1) * |m i - m j| := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    by_cases hij : i < j
    · have : m i < m j := hm hij
      rw [ite_eq_left hij, abs_of_neg (by linarith)]
      ring
    · have hlt : j < i := lt_of_le_of_ne (not_lt.1 hij) hji
      have : m j < m i := hm hlt
      rw [ite_eq_right hij, abs_of_pos (by linarith)]
      ring
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one]
  congr 2
  have hfil : (Finset.univ.erase i).filter (fun j => i < j) = Finset.Ioi i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, Finset.mem_Ioi]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨⟨(ne_of_lt h).symm, trivial⟩, h⟩
  rw [hfil, Fin.card_Ioi]
  omega

/-- The signed weight `(-1)^(K+1) ∏_{j ≠ i} (mᵢ - m_j)⁻¹` equals `(-1)^i` times a positive number. -/
private theorem thm4_weight_sign (K : ℕ) (m : Fin (K + 2) → ℝ) (hm : StrictMono m)
    (i : Fin (K + 2)) :
    (-1) ^ (K + 1) * (∏ j ∈ Finset.univ.erase i, (m i - m j))⁻¹ =
      (-1) ^ (i : ℕ) * (∏ j ∈ Finset.univ.erase i, |m i - m j|)⁻¹ := by
  rw [thm4_prod_sign K m hm i, mul_inv]
  obtain ⟨t, ht⟩ : ∃ t, K + 1 = (i : ℕ) + t := ⟨K + 1 - i, by omega⟩
  have hti : K + 1 - (i : ℕ) = t := by omega
  rw [hti, ht, pow_add, ← inv_pow, inv_neg, inv_one]
  have h2 : ((-1 : ℝ) ^ t) * (-1) ^ t = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (-1 : ℝ) ^ (i : ℕ) * (-1) ^ t * ((-1) ^ t * (∏ j ∈ Finset.univ.erase i, |m i - m j|)⁻¹)
      = (-1) ^ (i : ℕ) * ((-1) ^ t * (-1) ^ t) * (∏ j ∈ Finset.univ.erase i, |m i - m j|)⁻¹ := by
        ring
    _ = _ := by rw [h2, mul_one]

private theorem thm4_abs_prod_pos (K : ℕ) (m : Fin (K + 2) → ℝ) (hm : StrictMono m)
    (i : Fin (K + 2)) : 0 < (∏ j ∈ Finset.univ.erase i, |m i - m j|)⁻¹ := by
  refine inv_pos.2 (Finset.prod_pos fun j hj => abs_pos.2 ?_)
  exact sub_ne_zero.2 (hm.injective.ne (Finset.ne_of_mem_erase hj).symm)

theorem thm4_laws_proved (K : ℕ) (m : Fin (K + 2) → ℝ) (hm : StrictMono m) :
    let w : Fin (K + 2) → ℝ := fun i => (-1) ^ (K + 1) * (∏ j ∈ Finset.univ.erase i, (m i - m j))⁻¹
    (∀ i : Fin (K + 2), Even (i : ℕ) → 0 < w i) ∧ (∀ i : Fin (K + 2), Odd (i : ℕ) → w i < 0) ∧
      ∀ e : ℕ, e ≤ K →
        ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => Even (i : ℕ)), w i * m i ^ e =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => Odd (i : ℕ)), (-w i) * m i ^ e := by
  intro w
  have hw : ∀ i, w i = (-1) ^ (i : ℕ) * (∏ j ∈ Finset.univ.erase i, |m i - m j|)⁻¹ :=
    fun i => thm4_weight_sign K m hm i
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun e he => ?_⟩
  · rw [hw i, hi.neg_one_pow, one_mul]
    exact thm4_abs_prod_pos K m hm i
  · rw [hw i, hi.neg_one_pow, neg_one_mul, neg_lt_zero]
    exact thm4_abs_prod_pos K m hm i
  · have hkill := thm4_lagrange_kill_proved K m hm.injective (Polynomial.X ^ e)
      (by rw [Polynomial.natDegree_X_pow]; exact he)
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hkill
    have htot : ∑ i, w i * m i ^ e = 0 := by
      calc ∑ i, w i * m i ^ e
          = (-1) ^ (K + 1) * ∑ i, (∏ j ∈ Finset.univ.erase i, (m i - m j))⁻¹ * m i ^ e := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
        _ = 0 := by rw [hkill, mul_zero]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (K + 2) => Even (i : ℕ)) (fun i => w i * m i ^ e)
    simp only [Nat.not_even_iff_odd] at hsplit
    have hneg : ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => Odd (i : ℕ)), (-w i) * m i ^ e =
        -∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => Odd (i : ℕ)), w i * m i ^ e := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hneg]
    linarith

/-! ### The tail bound -/

/-- `∏_{j ≠ i} f j` over `Fin n`, split at `i` into the indices below and above `i`. -/
private theorem thm4_prod_erase_fin (n : ℕ) (f : ℕ → ℝ) (i : Fin n) :
    ∏ j ∈ Finset.univ.erase i, f (j : ℕ) =
      (∏ j ∈ Finset.range i, f j) * ∏ t ∈ Finset.range (n - 1 - i), f (i + 1 + t) := by
  classical
  set g : ℕ → ℝ := fun j => if j = (i : ℕ) then 1 else f j with hg
  have h1 : ∏ j ∈ Finset.univ.erase i, f (j : ℕ) = ∏ j : Fin n, g j := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n => g j) (Finset.mem_univ i)]
    simp only [hg, ite_eq_left rfl, one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    have : (j : ℕ) ≠ i := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
    simp [this]
  rw [h1, Fin.prod_univ_eq_prod_range g n]
  have hn : Finset.range n = Finset.range (((i : ℕ) + 1) + (n - 1 - i)) := by
    congr 1
    omega
  rw [hn, Finset.prod_range_add, Finset.prod_range_succ]
  have hA : ∏ j ∈ Finset.range i, g j = ∏ j ∈ Finset.range i, f j :=
    Finset.prod_congr rfl fun j hj => by
      have : j ≠ (i : ℕ) := (Finset.mem_range.1 hj).ne
      simp [hg, this]
  have hB : ∏ t ∈ Finset.range (n - 1 - i), g (i + 1 + t) =
      ∏ t ∈ Finset.range (n - 1 - i), f (i + 1 + t) :=
    Finset.prod_congr rfl fun t _ => by
      have : (i : ℕ) + 1 + t ≠ i := by omega
      simp [hg, this]
  rw [hA, hB]
  simp [hg]

/-- `(1 - x) ∑_{t < n} x^(t+1) = x - x^(n+1)`, hence `∑_{t < n} x^(t+1) ≤ x/(1 - x)`. -/
private theorem thm4_geom_tail_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ t ∈ Finset.range n, x ^ (t + 1) ≤ x / (1 - x) := by
  have key : (1 - x) * ∑ t ∈ Finset.range n, x ^ (t + 1) = x - x ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀ (by linarith), mul_comm, key]
  have : 0 ≤ x ^ (n + 1) := pow_nonneg hx0 _
  linarith

/-- Weierstrass product inequality: `1 - ∑ xₜ ≤ ∏ (1 - xₜ)` for `xₜ ∈ [0, 1]`. -/
private theorem thm4_one_sub_sum_le_prod (n : ℕ) (x : ℕ → ℝ) (h0 : ∀ t, 0 ≤ x t)
    (h1 : ∀ t, x t ≤ 1) :
    1 - ∑ t ∈ Finset.range n, x t ≤ ∏ t ∈ Finset.range n, (1 - x t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ t ∈ Finset.range n, x t := Finset.sum_nonneg fun t _ => h0 t
    nlinarith [mul_nonneg (sub_nonneg.2 ih) (sub_nonneg.2 (h1 n)), mul_nonneg hS (h0 n)]

/-- The nodes `0, 1, L, …, L^K` as a function of the index in `ℕ`. -/
private def thm4Node (L : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else L ^ (n - 1)

private theorem thm4Node_zero (L : ℝ) : thm4Node L 0 = 0 := by simp [thm4Node]

private theorem thm4Node_succ (L : ℝ) (n : ℕ) : thm4Node L (n + 1) = L ^ n := by simp [thm4Node]

private theorem thm4_abs_prod_zero (K : ℕ) (L : ℝ) (hL : 4 ≤ L) :
    |∏ j ∈ (Finset.univ : Finset (Fin (K + 2))).erase 0, (thm4Node L 0 - thm4Node L j)| =
      ∏ t ∈ Finset.range (K + 1), L ^ t := by
  rw [thm4_prod_erase_fin (K + 2) (fun n => thm4Node L 0 - thm4Node L n) 0, abs_mul,
    Finset.abs_prod, Finset.abs_prod]
  simp only [Fin.val_zero, Finset.range_zero, Finset.prod_empty, one_mul]
  rw [show K + 2 - 1 - 0 = K + 1 by omega]
  refine Finset.prod_congr rfl fun t _ => ?_
  show |thm4Node L 0 - thm4Node L (0 + 1 + t)| = L ^ t
  rw [show 0 + 1 + t = t + 1 by omega, thm4Node_zero, thm4Node_succ, zero_sub, abs_neg]
  exact abs_of_pos (pow_pos (by linarith) _)

/-- The factor `L^(k+1+t) - L^k = L^(k+1+t) (1 - L⁻¹^(t+1))`. -/
private theorem thm4_upper_factor (L : ℝ) (hL : 4 ≤ L) (k t : ℕ) :
    L ^ (k + 1 + t) - L ^ k = L ^ (k + 1 + t) * (1 - L⁻¹ ^ (t + 1)) := by
  have hL0 : L ≠ 0 := by positivity
  rw [show k + 1 + t = k + (t + 1) by ring, pow_add, inv_pow]
  field_simp

private theorem thm4_abs_prod_succ (K k : ℕ) (hk : k ≤ K) (L : ℝ) (hL : 4 ≤ L)
    (i : Fin (K + 2)) (hi : (i : ℕ) = k + 1) :
    |∏ j ∈ (Finset.univ : Finset (Fin (K + 2))).erase i, (thm4Node L i - thm4Node L j)| =
      (∏ j ∈ Finset.range k, (L ^ k - L ^ j)) * L ^ k *
        ((∏ t ∈ Finset.range (K - k), L ^ (k + 1 + t)) *
          ∏ t ∈ Finset.range (K - k), (1 - L⁻¹ ^ (t + 1))) := by
  have hL1 : 1 ≤ L := by linarith
  rw [thm4_prod_erase_fin (K + 2) (fun n => thm4Node L i - thm4Node L n) i, abs_mul,
    Finset.abs_prod, Finset.abs_prod, hi, show K + 2 - 1 - (k + 1) = K - k by omega,
    Finset.prod_range_succ']
  have hfirst : ∏ j ∈ Finset.range k, |thm4Node L (k + 1) - thm4Node L (j + 1)| =
      ∏ j ∈ Finset.range k, (L ^ k - L ^ j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [thm4Node_succ, thm4Node_succ]
    exact abs_of_nonneg (sub_nonneg.2 (pow_le_pow_right₀ hL1 (Finset.mem_range.1 hj).le))
  have hmid : |thm4Node L (k + 1) - thm4Node L 0| = L ^ k := by
    rw [thm4Node_succ, thm4Node_zero, sub_zero]
    exact abs_of_pos (pow_pos (by linarith) _)
  have hlast : ∏ t ∈ Finset.range (K - k), |thm4Node L (k + 1) - thm4Node L (k + 1 + 1 + t)| =
      (∏ t ∈ Finset.range (K - k), L ^ (k + 1 + t)) *
        ∏ t ∈ Finset.range (K - k), (1 - L⁻¹ ^ (t + 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [show k + 1 + 1 + t = (k + 1 + t) + 1 by omega, thm4Node_succ, thm4Node_succ, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (pow_le_pow_right₀ hL1 (by omega : k ≤ k + 1 + t))),
      thm4_upper_factor L hL k t]
  rw [hfirst, hmid, hlast]

/-- `∏_{t < n} (1 - L⁻¹^(t+1)) ≥ 2/3` for `L ≥ 4`. -/
private theorem thm4_prod_lower (L : ℝ) (hL : 4 ≤ L) (n : ℕ) :
    2 / 3 ≤ ∏ t ∈ Finset.range n, (1 - L⁻¹ ^ (t + 1)) := by
  have hx0 : 0 ≤ L⁻¹ := by positivity
  have hx1 : L⁻¹ ≤ 1 / 4 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hL
  have hW := thm4_one_sub_sum_le_prod n (fun t => L⁻¹ ^ (t + 1)) (fun t => pow_nonneg hx0 _)
    (fun t => pow_le_one₀ hx0 (by linarith))
  have hG := thm4_geom_tail_le L⁻¹ hx0 (by linarith) n
  have hq : L⁻¹ / (1 - L⁻¹) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- The ratio bound `|w_{k+1}|/|w₀| ≤ (3/2) (L - 1)^(-k)`. -/
private theorem thm4_ratio_le (K k : ℕ) (hk : k ≤ K) (L : ℝ) (hL : 4 ≤ L)
    (i : Fin (K + 2)) (hi : (i : ℕ) = k + 1) :
    |∏ j ∈ (Finset.univ : Finset (Fin (K + 2))).erase 0, (thm4Node L 0 - thm4Node L j)| /
        |∏ j ∈ (Finset.univ : Finset (Fin (K + 2))).erase i, (thm4Node L i - thm4Node L j)| ≤
      3 / 2 * ((L - 1) ^ k)⁻¹ := by
  have hLpos : 0 < L := by linarith
  rw [thm4_abs_prod_zero K L hL, thm4_abs_prod_succ K k hk L hL i hi]
  set A1 := ∏ t ∈ Finset.range k, L ^ t with hA1
  set A2 := ∏ j ∈ Finset.range k, (L ^ k - L ^ j) with hA2
  set B1 := ∏ t ∈ Finset.range (K - k), L ^ (k + 1 + t) with hB1
  set P := ∏ t ∈ Finset.range (K - k), (1 - L⁻¹ ^ (t + 1)) with hP
  have hsplit : ∏ t ∈ Finset.range (K + 1), L ^ t = A1 * L ^ k * B1 := by
    rw [show K + 1 = (k + 1) + (K - k) by omega, Finset.prod_range_add, Finset.prod_range_succ]
  rw [hsplit]
  have hPge : 2 / 3 ≤ P := thm4_prod_lower L hL (K - k)
  have hA1pos : 0 < A1 := Finset.prod_pos fun t _ => pow_pos hLpos _
  have hB1pos : 0 < B1 := Finset.prod_pos fun t _ => pow_pos hLpos _
  have hc : 0 < (L - 1) ^ k := pow_pos (by linarith) _
  have hA : A1 * (L - 1) ^ k ≤ A2 := by
    rw [hA1, hA2, ← Finset.card_range k, ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (pow_nonneg (by linarith) _) (by linarith))
      fun j hj => ?_
    have hjk : j + 1 ≤ k := Finset.mem_range.1 hj
    have : L ^ (j + 1) ≤ L ^ k := pow_le_pow_right₀ (by linarith) hjk
    rw [pow_succ] at this
    nlinarith
  have hA2pos : 0 < A2 := lt_of_lt_of_le (mul_pos hA1pos hc) hA
  have hPpos : 0 < P := by linarith
  have hLk : 0 < L ^ k := pow_pos hLpos _
  rw [show A1 * L ^ k * B1 / (A2 * L ^ k * (B1 * P)) = A1 / (A2 * P) by
    field_simp]
  rw [div_le_iff₀ (mul_pos hA2pos hPpos)]
  have h1 : A1 ≤ A2 / (L - 1) ^ k := by rw [le_div_iff₀ hc]; exact hA
  calc A1 ≤ A2 / (L - 1) ^ k := h1
    _ = 3 / 2 * ((L - 1) ^ k)⁻¹ * (A2 * (2 / 3)) := by field_simp
    _ ≤ 3 / 2 * ((L - 1) ^ k)⁻¹ * (A2 * P) := by gcongr

theorem thm4_tail_proved (K : ℕ) (L : ℝ) (hL : 4 ≤ L) :
    let m : Fin (K + 2) → ℝ := fun i => if (i : ℕ) = 0 then 0 else L ^ ((i : ℕ) - 1)
    let w : Fin (K + 2) → ℝ := fun i => (∏ j ∈ Finset.univ.erase i, (m i - m j))⁻¹
    (∀ i : Fin (K + 2), 2 ≤ (i : ℕ) → |w i| / |w 0| < 2 * ((L - 1) ^ ((i : ℕ) - 1))⁻¹) ∧
      ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => 2 ≤ (i : ℕ)), |w i| / |w 0| ≤ 4 / L := by
  intro m w
  have hm : ∀ j, m j = thm4Node L j := fun j => rfl
  have hratio : ∀ i : Fin (K + 2), 1 ≤ (i : ℕ) →
      |w i| / |w 0| ≤ 3 / 2 * ((L - 1) ^ ((i : ℕ) - 1))⁻¹ := by
    intro i hi
    simp only [w, hm, abs_inv, inv_div_inv]
    exact thm4_ratio_le K ((i : ℕ) - 1) (by omega) L hL i (by omega)
  have hy0 : 0 < (L - 1)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨fun i hi => ?_, ?_⟩
  · have hpos : 0 < ((L - 1) ^ ((i : ℕ) - 1))⁻¹ := inv_pos.2 (pow_pos (by linarith) _)
    linarith [hratio i (by omega)]
  · calc ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => 2 ≤ (i : ℕ)), |w i| / |w 0|
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (K + 2) => 2 ≤ (i : ℕ)),
            3 / 2 * ((L - 1)⁻¹) ^ ((i : ℕ) - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_filter] at hi
          rw [inv_pow]
          exact hratio i (by omega)
      _ = 3 / 2 * ∑ t ∈ Finset.range K, ((L - 1)⁻¹) ^ (t + 1) := by
          rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range
            (fun n => if 2 ≤ n then 3 / 2 * ((L - 1)⁻¹) ^ (n - 1) else 0) (K + 2),
            Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
          simp
      _ ≤ 3 / 2 * ((L - 1)⁻¹ / (1 - (L - 1)⁻¹)) := by
          gcongr
          exact thm4_geom_tail_le _ hy0.le
            (by rw [inv_lt_one₀ (by linarith)]; linarith) K
      _ ≤ 4 / L := by
          set y := (L - 1)⁻¹ with hy
          have hy1 : y * (L - 1) = 1 := inv_mul_cancel₀ (by linarith)
          have hy3 : 3 * y ≤ 1 := by nlinarith
          have h1y : 0 < 1 - y := by linarith
          have hq : y / (1 - y) ≤ 8 / (3 * L) := by
            rw [div_le_div_iff₀ h1y (by positivity)]
            nlinarith
          calc 3 / 2 * (y / (1 - y)) ≤ 3 / 2 * (8 / (3 * L)) := by gcongr
            _ = 4 / L := by ring

/-! ### Parameter certificates -/

/-- `(3^d - 1) e^(-2d) < 1/4` for `d ≥ 2`. -/
private theorem thm4_empty_cube (d : ℕ) (hd : 2 ≤ d) :
    (3 ^ d - 1) * Real.exp (-(2 * d)) < 1 / 4 := by
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have := Real.quadratic_le_exp_of_nonneg (x := 1) (by norm_num)
    norm_num at this ⊢
    linarith
  have he2 : (6 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith
  have hu : 3 * Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 2)]
    linarith
  have hu0 : 0 ≤ 3 * Real.exp (-2) := by positivity
  have hexp : Real.exp (-(2 * d)) = Real.exp (-2) ^ d := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hpow : (3 * Real.exp (-2)) ^ d ≤ 1 / 4 := by
    calc (3 * Real.exp (-2)) ^ d ≤ (1 / 2) ^ d := pow_le_pow_left₀ hu0 hu d
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      _ = 1 / 4 := by norm_num
  have hpos : 0 < Real.exp (-(2 * d)) := Real.exp_pos _
  calc (3 ^ d - 1) * Real.exp (-(2 * d)) < 3 ^ d * Real.exp (-(2 * d)) := by
        nlinarith
    _ = (3 * Real.exp (-2)) ^ d := by rw [hexp, mul_pow]
    _ ≤ 1 / 4 := hpow

set_option linter.unusedVariables false in
-- `hK : 1 ≤ K` is part of the paper's statement; the certificates hold for every `K`.
theorem thm4_parameters_proved (d K : ℕ) (hd : 2 ≤ d) (hK : 1 ≤ K) (φ : ℝ)
    (hφ : φ ∈ Set.Ioo (0 : ℝ) 1) :
    let lam : ℝ := (2 * d) ^ (d + 1)
    let L : ℝ := 16 * lam * 24 ^ d
    let N : ℝ := L ^ K
    let w : ℝ := (1 - φ) / (4 * lam * d * 2 ^ (2 * d - 1) * N)
    let a : ℝ := φ / (4 * d)
    let h : ℝ := a * w / 10
    (3 ^ d - 1) * Real.exp (-(2 * d)) < 1 / 4 ∧ lam * (4 / L) * 24 ^ d = 1 / 4 ∧
      w < 1 / (4 * N) ∧ h < min (a / 3) (min (w / 4) (1 / 4)) ∧
      1 - 2 * d * a ≤ ((1 - a) / (1 + a)) ^ d ∧
      1 - (1 - φ) / 4 ≤ Real.exp (-(1 - φ) / 4) ∧ φ < 1 - (1 - φ) / 4 ∧ 6 + 4 * h < 7 := by
  intro lam L N w a h
  obtain ⟨hφ0, hφ1⟩ := hφ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 1 ≤ lam := one_le_pow₀ (by linarith)
  have h24 : (1 : ℝ) ≤ 24 ^ d := one_le_pow₀ (by norm_num)
  have hL : 1 ≤ L := by
    show 1 ≤ 16 * lam * 24 ^ d
    nlinarith
  have hN : 1 ≤ N := one_le_pow₀ hL
  have h2pow : (1 : ℝ) ≤ 2 ^ (2 * d - 1) := one_le_pow₀ (by norm_num)
  have hQ : 1 ≤ lam * d * 2 ^ (2 * d - 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hlam hd1) h2pow
  have hD : 4 * lam * d * 2 ^ (2 * d - 1) * N = 4 * (lam * d * 2 ^ (2 * d - 1)) * N := by ring
  have hDpos : 0 < 4 * lam * d * 2 ^ (2 * d - 1) * N := by rw [hD]; positivity
  have hw : w < 1 / (4 * N) := by
    show (1 - φ) / (4 * lam * d * 2 ^ (2 * d - 1) * N) < 1 / (4 * N)
    calc (1 - φ) / (4 * lam * d * 2 ^ (2 * d - 1) * N)
        < 1 / (4 * lam * d * 2 ^ (2 * d - 1) * N) := div_lt_div_of_pos_right (by linarith) hDpos
      _ ≤ 1 / (4 * N) := by
          apply one_div_le_one_div_of_le (by positivity)
          rw [hD]
          nlinarith
  have hw0 : 0 < w := div_pos (by linarith) hDpos
  have hw1 : w < 1 / 4 := by
    calc w < 1 / (4 * N) := hw
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ha0 : 0 < a := div_pos hφ0 (by positivity)
  have ha1 : a < 1 / 8 := by
    show φ / (4 * d) < 1 / 8
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have haw : a * w < a := mul_lt_of_lt_one_right ha0 (by linarith)
  have haw' : a * w < w := mul_lt_of_lt_one_left hw0 (by linarith)
  have hh : h < 1 / 40 := by show a * w / 10 < 1 / 40; linarith
  refine ⟨thm4_empty_cube d hd, ?_, hw, ?_, ?_, ?_, by linarith, by linarith⟩
  · show (2 * (d : ℝ)) ^ (d + 1) * (4 / (16 * (2 * (d : ℝ)) ^ (d + 1) * 24 ^ d)) * 24 ^ d = 1 / 4
    have : (2 * (d : ℝ)) ^ (d + 1) ≠ 0 := by positivity
    have : (24 : ℝ) ^ d ≠ 0 := by positivity
    field_simp
    ring
  · refine lt_min ?_ (lt_min ?_ ?_)
    · show a * w / 10 < a / 3; linarith
    · show a * w / 10 < w / 4; linarith
    · linarith
  · have h1 : 1 - 2 * a ≤ (1 - a) / (1 + a) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h2 : 0 ≤ 1 - 2 * a := by linarith
    calc 1 - 2 * d * a = 1 + d * (-2 * a) := by ring
      _ ≤ (1 + -2 * a) ^ d := one_add_mul_le_pow (by linarith) d
      _ = (1 - 2 * a) ^ d := by ring
      _ ≤ ((1 - a) / (1 + a)) ^ d := pow_le_pow_left₀ h2 h1 d
  · have := Real.add_one_le_exp (-(1 - φ) / 4)
    linarith

end

end CompositeCorrelation
