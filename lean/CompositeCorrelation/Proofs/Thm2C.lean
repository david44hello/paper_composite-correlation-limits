-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Topology.Order.Compact
public import CompositeCorrelation.Defs.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-!
# Balancing the two signed errors

For a node in a compact interval, the signed cost vanishes at the node
and increases strictly with the node. A continuous nonnegative discount
bounded by one and tight at most once strictly lowers the minimax cost.
-/

open Set
noncomputable section
namespace CompositeCorrelation.Balance

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def peak (f : X → ℝ) := sSup (f '' univ)
private def trough (f : X → ℝ) := sInf (f '' univ)

private theorem peak_cont [CompactSpace X] {f : Y → X → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous fun y => peak (f y) :=
  isCompact_univ.continuous_sSup (f := f) hf

private theorem trough_cont [CompactSpace X] {f : Y → X → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous fun y => trough (f y) :=
  isCompact_univ.continuous_sInf (f := f) hf

variable [CompactSpace X] [Nonempty X]

private theorem peak_spec {f : X → ℝ} (hf : Continuous f) :
    ∃ x, peak f = f x ∧ ∀ z, f z ≤ f x := by
  obtain ⟨x, _, hx, h⟩ := isCompact_univ.exists_sSup_image_eq_and_ge univ_nonempty hf.continuousOn
  exact ⟨x, hx, fun z => h z (mem_univ z)⟩

private theorem trough_spec {f : X → ℝ} (hf : Continuous f) :
    ∃ x, trough f = f x ∧ ∀ z, f x ≤ f z := by
  obtain ⟨x, _, hx, h⟩ := isCompact_univ.exists_sInf_image_eq_and_le univ_nonempty hf.continuousOn
  exact ⟨x, hx, fun z => h z (mem_univ z)⟩

private theorem peak_mono {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≤ g x) : peak f ≤ peak g := by
  obtain ⟨x, hx, _⟩ := peak_spec hf
  obtain ⟨y, hy, hmax⟩ := peak_spec hg
  rw [hx, hy]
  exact (h x).trans (hmax x)

variable [LinearOrder X] [PreconnectedSpace X]

/-- At the balanced node the two signed peaks are opposite, even if the
discount vanishes identically. -/
private theorem balance (lo hi : X) (hl : ∀ t, lo ≤ t) (hr : ∀ t, t ≤ hi)
    (signed : X → X → ℝ) (hc : Continuous (Function.uncurry signed))
    (hmono : ∀ t, Monotone (fun a => signed a t)) (hzero : ∀ t, signed t t = 0) :
    ∃ b u v, signed b u = - signed b v ∧ ∀ t, |signed b t| ≤ signed b u := by
  have hc' : Continuous (Function.uncurry (fun a t => -signed a t)) := hc.neg
  have hc₁ (a : X) : Continuous (signed a) := hc.comp (.prodMk_right a)
  have left : peak (signed lo) ≤ peak (fun t => -signed lo t) := by
    apply peak_mono (hc₁ lo) (hc₁ lo).neg
    intro t
    have h : signed lo t ≤ 0 := (hmono t (hl t)).trans_eq (hzero t)
    exact h.trans (neg_nonneg.mpr h)
  have right : peak (fun t => -signed hi t) ≤ peak (signed hi) := by
    apply peak_mono (hc₁ hi).neg (hc₁ hi)
    intro t
    have h : 0 ≤ signed hi t := (hzero t).symm.trans_le (hmono t (hr t))
    exact (neg_nonpos.mpr h).trans h
  obtain ⟨b, hb⟩ := intermediate_value_univ₂ (peak_cont hc) (peak_cont hc') left right
  obtain ⟨u, hu, hmax⟩ := peak_spec (hc₁ b)
  obtain ⟨v, hv, hmin⟩ := peak_spec (hc₁ b).neg
  have heq : signed b u = -signed b v := hu.symm.trans (hb.trans hv)
  refine ⟨b, u, v, heq, fun t => abs_le.mpr ⟨?_, hmax t⟩⟩
  rw [heq, neg_neg]
  exact neg_le_neg_iff.mp (hmin t)

/-- At fixed design `a`, compare against a balanced discounted design `b`.
If both can reach the same positive value, strict monotonicity forces
`a = b`, then the discount must be tight at two different targets. -/
private theorem improve (lo hi : X) (hl : ∀ t, lo ≤ t) (hr : ∀ t, t ≤ hi) (hne : lo < hi)
    (d : X → X → ℝ) (hc : Continuous (Function.uncurry d))
    (hm : ∀ t, StrictMono (fun a => d a t)) (hz : ∀ t, d t t = 0)
    (p : X → ℝ) (hp : Continuous p) (hpI : ∀ t, p t ∈ Icc (0 : ℝ) 1)
    (htight : ∀ x y, p x = 1 → p y = 1 → x = y)
    (a : X) (M : ℝ) (hM : ∀ t, |d a t| ≤ M) :
    ∃ b, ∀ t, |d b t| * p t < M := by
  have hpos : 0 < M := by
    rcases (hl a).eq_or_lt with h | h
    · have h' : d a hi < 0 := (hm hi (h ▸ hne : a < hi)).trans_eq (hz hi)
      exact (abs_pos.mpr h'.ne).trans_le (hM hi)
    · have h' : 0 < d a lo := (hz lo).symm.trans_lt (hm lo h)
      exact h'.trans_le ((le_abs_self _).trans (hM lo))
  obtain ⟨b,u,v,huv,hbal⟩ := balance lo hi hl hr (fun x t => d x t * p t)
    (hc.mul (hp.comp continuous_snd))
    (fun t _ _ h => mul_le_mul_of_nonneg_right ((hm t).monotone h) (hpI t).1)
    (fun t => by rw [hz, zero_mul])
  have hlt : d b u * p u < M := by
    by_contra! h
    have huv' : M ≤ -d b v * p v := by rw [neg_mul]; exact h.trans_eq huv
    have bound {x r : ℝ} (hx : M ≤ x * r) (hr' : r ∈ Icc (0 : ℝ) 1) :
        M ≤ x ∧ (x ≤ M → r = 1) := by
      have hxpos : 0 < x := pos_of_mul_pos_left (hpos.trans_le hx) hr'.1
      have hxle := mul_le_of_le_one_right hxpos.le hr'.2
      refine ⟨hx.trans hxle, fun hxM => ?_⟩
      by_contra hne'
      exact (mul_lt_of_lt_one_right hxpos (lt_of_le_of_ne hr'.2 hne')).not_ge (hxM.trans hx)
    obtain ⟨hu, hpu⟩ := bound h (hpI u)
    obtain ⟨hv, hpv⟩ := bound huv' (hpI v)
    have hua := (le_abs_self _).trans (hM u)
    have hva := (neg_le_abs _).trans (hM v)
    have hab : a = b := le_antisymm ((hm u).le_iff_le.mp (hua.trans hu))
      ((hm v).le_iff_le.mp (neg_le_neg_iff.mp (hva.trans hv)))
    subst b
    have he := htight u v (hpu hua) (hpv hva)
    subst v
    linarith
  refine ⟨b, fun t => lt_of_le_of_lt ?_ hlt⟩
  have hh := hbal t
  rw [abs_mul, abs_of_nonneg (hpI t).1] at hh
  exact hh

/-- Strict minimax improvement for a continuous family of discounts. -/
private theorem strict_gap [CompactSpace Y] [Nonempty Y]
    (lo hi : X) (hl : ∀ t, lo ≤ t) (hr : ∀ t, t ≤ hi) (hne : lo < hi)
    (d : X → X → ℝ) (hc : Continuous (Function.uncurry d))
    (hm : ∀ t, StrictMono (fun a => d a t)) (hz : ∀ t, d t t = 0)
    (p : Y → X → ℝ) (hp : Continuous (Function.uncurry p))
    (hpI : ∀ y t, p y t ∈ Icc (0 : ℝ) 1)
    (htight : ∀ y u v, p y u = 1 → p y v = 1 → u = v) :
    (⨆ y, ⨅ a, ⨆ t, |d a t| * p y t) < (⨅ a, ⨆ t, |d a t|) := by
  let f := fun a t => |d a t|
  let g := fun y a t => f a t * p y t
  have hf : Continuous (Function.uncurry f) := hc.abs
  have hg : Continuous (Function.uncurry (fun z : Y × X => g z.1 z.2)) :=
    (hf.comp (continuous_fst.snd.prodMk continuous_snd)).mul
      (hp.comp (continuous_fst.fst.prodMk continuous_snd))
  have hg₁ : Continuous (Function.uncurry (fun y a => peak (g y a))) := peak_cont hg
  have hg₂ : Continuous (fun y => trough (fun a => peak (g y a))) := trough_cont hg₁
  obtain ⟨a, ha, _⟩ := trough_spec (peak_cont hf)
  obtain ⟨x, hx, hxmax⟩ := peak_spec (show Continuous (f a) from hf.comp (.prodMk_right a))
  obtain ⟨y, hy, _⟩ := peak_spec hg₂
  obtain ⟨b, hb⟩ := improve lo hi hl hr hne d hc hm hz (p y) (hp.comp (.prodMk_right y))
    (hpI y) (htight y) a (f a x) hxmax
  obtain ⟨c, hcy, hcmin⟩ := trough_spec
    (show Continuous (fun z => peak (g y z)) from hg₁.comp (.prodMk_right y))
  obtain ⟨w, hw, _⟩ := peak_spec
    (show Continuous (g y b) from hg.comp (.prodMk_right (y,b)))
  have key : peak (fun z => trough (fun n => peak (g z n))) < trough (fun n => peak (f n)) := by
    rw [hy, hcy, ha, hx]
    exact (hcmin b).trans_lt (hw.trans_lt (hb w))
  simpa only [peak, trough, image_univ, iSup, iInf, g, f] using key

end CompositeCorrelation.Balance
end

namespace CompositeCorrelation
noncomputable section
variable {A B : ℝ} (p s : ℕ)

private def weight (t : ℝ) : ℝ := (κOfT p t - 1) / 2 * t ^ s

private theorem coord_cont : Continuous (qOfT p) :=
  Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))

variable (hp : 0 < p)
include hp in
private theorem coord_bounds {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    qOfT p t ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos ht.1 _, Real.rpow_lt_one ht.1.le ht.2 (by positivity)⟩

include hp in
private theorem coord_inj {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (heq : qOfT p u = qOfT p v) : u = v := by
  have he : (0 : ℝ) < 1 / (p : ℝ) := by positivity
  exact le_antisymm
    (le_of_not_gt (fun h => (Real.rpow_lt_rpow hv h he).ne heq.symm))
    (le_of_not_gt (fun h => (Real.rpow_lt_rpow hu h he).ne heq))

private theorem one_sub_mul_pos {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ≤ 1) :
    0 < 1 - x * y :=
  sub_pos.mpr ((mul_le_of_le_one_right hx.1.le hy).trans_lt hx.2)

private theorem sq_lt_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : t ^ 2 < 1 := by
  rw [sq]
  exact (mul_le_of_le_one_right ht.1.le ht.2.le).trans_lt ht.2

include hp

private theorem weight_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < weight p s t := by
  obtain ⟨hq, hq'⟩ := coord_bounds p hp ht
  have hk : 1 < (1 + qOfT p t) / (1 - qOfT p t) := by
    rw [lt_div_iff₀ (sub_pos.mpr hq')]
    linarith
  exact mul_pos (div_pos (sub_pos.mpr (one_lt_pow₀ hk (by decide : 2 ≠ 0))) zero_lt_two)
    (pow_pos ht.1 _)

private theorem shift_sq_le {α t : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : wOf p α t ^ 2 ≤ 1 := by
  have hq := coord_bounds p hp ht
  have hd := one_sub_mul_pos hq hα.2
  have hα' : 0 ≤ 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  rw [wOf, div_pow, div_le_iff₀ (pow_pos hd 2)]
  nlinarith only [mul_nonneg hα' (sub_nonneg.mpr (sq_lt_one hq).le)]

private theorem factor_denom {α t : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < 1 - wOf p α t ^ 2 * t ^ 2 :=
  sub_pos.mpr ((mul_le_of_le_one_left (sq_nonneg _) (shift_sq_le p hp hα ht)).trans_lt
    (sq_lt_one ht))

private theorem factor_bounds {α t : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : Pfac p α t ∈ Icc (0 : ℝ) 1 := by
  have hd := factor_denom p hp hα ht
  refine ⟨div_nonneg (sub_nonneg.mpr (shift_sq_le p hp hα ht)) hd.le, ?_⟩
  rw [Pfac, div_le_iff₀ hd, one_mul]
  exact sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg _) (sq_lt_one ht).le) 1

private theorem factor_tight {α t : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (heq : Pfac p α t = 1) : α = qOfT p t := by
  rw [Pfac, div_eq_iff (factor_denom p hp hα ht).ne', one_mul] at heq
  have hw : wOf p α t = 0 := by
    by_contra hn
    exact (mul_lt_of_lt_one_right (sq_pos_of_ne_zero hn) (sq_lt_one ht)).ne
      (by linarith only [heq])
  have hd := one_sub_mul_pos (coord_bounds p hp ht) hα.2
  rw [wOf, div_eq_iff hd.ne', zero_mul] at hw
  exact sub_eq_zero.mp hw

private def signedCost (a t : ℝ) := weight p s t * ((a - t) / (1 - a * t))

private theorem signedCost_abs (a : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |signedCost p s a t| = Fabs p s a t := by
  rw [signedCost, abs_mul, abs_of_pos (weight_pos p s hp ht), Fabs, weight, abs_div, abs_div,
    abs_sub_comm a t]

private theorem signedCost_mono {a b t : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hab : a < b) :
    signedCost p s a t < signedCost p s b t := by
  apply mul_lt_mul_of_pos_left _ (weight_pos p s hp ht)
  rw [div_lt_div_iff₀ (one_sub_mul_pos ha ht.2.le) (one_sub_mul_pos hb ht.2.le)]
  nlinarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr (sq_lt_one ht))]

private theorem signedCost_cont (hI : Icc A B ⊆ Ioo (0 : ℝ) 1) :
    Continuous fun z : Icc A B × Icc A B => signedCost p s z.1 z.2 := by
  have ht : Continuous (fun z : Icc A B × Icc A B => (z.2 : ℝ)) := continuous_snd.subtype_val
  have ha : Continuous (fun z : Icc A B × Icc A B => (z.1 : ℝ)) := continuous_fst.subtype_val
  have hq := (coord_cont p).comp ht
  have hw : Continuous (fun z : Icc A B × Icc A B => weight p s z.2) := by
    have hh : Continuous fun z : Icc A B × Icc A B =>
        (1 + qOfT p z.2) / (1 - qOfT p z.2) :=
      (continuous_const.add hq).div (continuous_const.sub hq)
        (fun z => (sub_pos.mpr (coord_bounds p hp (hI z.2.property)).2).ne')
    exact (((hh.pow 2).sub continuous_const).div_const 2).mul (ht.pow s)
  exact hw.mul ((ha.sub ht).div (continuous_const.sub (ha.mul ht))
    (fun z => (one_sub_mul_pos (hI z.1.property) (hI z.2.property).2.le).ne'))

private theorem factor_cont (hI : Icc A B ⊆ Ioo (0 : ℝ) 1) :
    Continuous fun z : Icc (-1 : ℝ) 1 × Icc A B => Pfac p z.1 z.2 := by
  have ht : Continuous (fun z : Icc (-1 : ℝ) 1 × Icc A B => (z.2 : ℝ)) :=
    continuous_snd.subtype_val
  have ha : Continuous (fun z : Icc (-1 : ℝ) 1 × Icc A B => (z.1 : ℝ)) :=
    continuous_fst.subtype_val
  have hq := (coord_cont p).comp ht
  have hw : Continuous fun z : Icc (-1 : ℝ) 1 × Icc A B => wOf p z.1 z.2 :=
    (ha.sub hq).div (continuous_const.sub (hq.mul ha)) (fun z =>
      (one_sub_mul_pos (coord_bounds p hp (hI z.2.property)) z.1.property.2).ne')
  exact (continuous_const.sub (hw.pow 2)).div
    (continuous_const.sub ((hw.pow 2).mul (ht.pow 2)))
    (fun z => (factor_denom p hp z.1.property (hI z.2.property)).ne')

/-- The strict minimax inequality of Theorem 2C, for any exponent. -/
private theorem strict_improvement (hA : 0 < A) (hAB : A < B) (hB : B < 1) :
    (⨆ α : Icc (-1 : ℝ) 1, ⨅ a : Icc A B, ⨆ t : Icc A B, Fabs p s a t * Pfac p α t) <
    (⨅ a : Icc A B, ⨆ t : Icc A B, Fabs p s a t) := by
  have hI : Icc A B ⊆ Ioo (0 : ℝ) 1 := fun _ ht => ⟨hA.trans_le ht.1, ht.2.trans_lt hB⟩
  let lo : Icc A B := ⟨A, left_mem_Icc.mpr hAB.le⟩
  let hi : Icc A B := ⟨B, right_mem_Icc.mpr hAB.le⟩
  let _ : Nonempty (Icc A B) := ⟨lo⟩
  let _ : Nonempty (Icc (-1 : ℝ) 1) := ⟨⟨0, by constructor <;> norm_num⟩⟩
  let _ : PreconnectedSpace (Icc A B) := Subtype.preconnectedSpace isPreconnected_Icc
  have gap := Balance.strict_gap lo hi (fun t => t.property.1) (fun t => t.property.2) hAB
    (fun a t => signedCost p s a t) (signedCost_cont p s hp hI)
    (fun t a b hab => signedCost_mono p s hp (hI a.property) (hI b.property) (hI t.property) hab)
    (fun t => by simp [signedCost])
    (fun (α : Icc (-1 : ℝ) 1) t => Pfac p α t) (factor_cont p hp hI)
    (fun α t => factor_bounds p hp α.property (hI t.property))
    (fun α u v hu hv => Subtype.ext (coord_inj p hp (hI u.property).1.le (hI v.property).1.le
      ((factor_tight p hp α.property (hI u.property) hu).symm.trans
        (factor_tight p hp α.property (hI v.property) hv))))
  have hs (a t : Icc A B) : |signedCost p s a t| = Fabs p s a t :=
    signedCost_abs p s hp a (hI t.property)
  simpa only [hs] using gap

end

/-- Theorem 2C. The volume-fraction adaptive bound strictly improves on the
best precommitted one-node design for bandwise absolute error. -/
public theorem thm2C_strict_proved (p : ℕ) (hp : p = 1 ∨ p = 2) (s : ℕ) (hs : 1 ≤ s)
    (A B : ℝ) (hA : 0 < A) (hAB : A < B) (hB : B < 1) :
    (⨆ α : Set.Icc (-1 : ℝ) 1, ⨅ a : Set.Icc A B, ⨆ t : Set.Icc A B,
        Fabs p s a t * Pfac p α t) <
      ⨅ a : Set.Icc A B, ⨆ t : Set.Icc A B, Fabs p s a t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hs
  exact strict_improvement p (1 + n) (by omega) hA hAB hB

end CompositeCorrelation
