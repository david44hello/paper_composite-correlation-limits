-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CompositeCorrelation.Defs.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Zeros of bounded holomorphic functions

Divide out one real disk automorphism at a time. The difference quotient
supplies the removable value and Schwarz's lemma bounds each quotient.
-/

open Complex Metric Filter Set
open scoped Topology ENat

noncomputable section
namespace CompositeCorrelation

private abbrev disk := ball (0 : ℂ) 1

private theorem disk_zero : (0 : ℂ) ∈ disk := mem_ball_self one_pos

private theorem at_zero : disk ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos

private theorem in_disk {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := mem_ball_zero_iff

private theorem real_disk {a : ℝ} (ha : |a| < 1) : (a : ℂ) ∈ disk := by
  simpa [in_disk, Complex.norm_real, Real.norm_eq_abs] using ha

/-- The disk automorphism carrying a real node to the origin. -/
@[expose] public def diskStep (a : ℝ) (z : ℂ) : ℂ := (z - a) / (1 - a * z)

public theorem step_denom {a : ℝ} {z : ℂ} (ha : |a| < 1) (hz : ‖z‖ ≤ 1) :
    (1 : ℂ) - a * z ≠ 0 := by
  have h : ‖(a : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt ha
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact lt_irrefl _ h

private theorem step_identity (a : ℝ) (z : ℂ) :
    ‖1 - (a : ℂ) * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - a ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im,
    mul_re, mul_im, ofReal_re, ofReal_im]
  ring

public theorem diskStep_le {a : ℝ} {z : ℂ} (ha : |a| < 1) (hz : ‖z‖ ≤ 1) :
    ‖diskStep a z‖ ≤ 1 := by
  rw [diskStep, norm_div, div_le_iff₀ (norm_pos_iff.mpr (step_denom ha hz)), one_mul,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_nonneg, step_identity]
  exact mul_nonneg (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one a).mpr ha.le))
    (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg z) hz 2))

public theorem diskStep_lt {a : ℝ} {z : ℂ} (ha : |a| < 1) (hz : ‖z‖ < 1) :
    ‖diskStep a z‖ < 1 := by
  rw [diskStep, norm_div, div_lt_iff₀ (norm_pos_iff.mpr (step_denom ha hz.le)), one_mul,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_pos, step_identity]
  have h₁ : a ^ 2 < 1 := by simpa using (sq_lt_sq₀ (abs_nonneg a) zero_le_one).mpr ha
  have h₂ : ‖z‖ ^ 2 < 1 := by simpa using (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr hz
  exact mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)

private theorem step_maps {a : ℝ} (ha : |a| < 1) : MapsTo (diskStep a) disk disk :=
  fun _ hz => in_disk.mpr (diskStep_lt ha (in_disk.mp hz))

private theorem step_diff {a : ℝ} (ha : |a| < 1) :
    DifferentiableOn ℂ (diskStep a) disk := by
  exact (differentiableOn_id.sub_const (a : ℂ)).div
    ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (a : ℂ)))
    (fun z hz => step_denom ha (in_disk.mp hz).le)

private theorem step_inverse {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : z ∈ disk) :
    diskStep (-a) (diskStep a z) = z := by
  have hn : |(-a)| < 1 := by rwa [abs_neg]
  have h₁ := step_denom ha (in_disk.mp hz).le
  have h₂ := step_denom hn (diskStep_lt ha (in_disk.mp hz)).le
  unfold diskStep at h₂ ⊢
  rw [div_eq_iff h₂, ofReal_neg]
  linear_combination div_mul_cancel₀ (z - (a : ℂ)) h₁

variable {a : ℝ} {f : ℂ → ℂ}

private theorem node_bound (ha : |a| < 1)
    (hd : DifferentiableOn ℂ f disk) (hb : ∀ z ∈ disk, ‖f z‖ ≤ 1) (h0 : f a = 0)
    {z : ℂ} (hz : z ∈ disk) : ‖f z‖ ≤ ‖diskStep a z‖ := by
  have hn : |(-a)| < 1 := by rwa [abs_neg]
  have hmap : MapsTo (f ∘ diskStep (-a)) disk (closedBall (0 : ℂ) 1) :=
    fun w hw => mem_closedBall_zero_iff.mpr (hb _ (step_maps hn hw))
  have hzero : (f ∘ diskStep (-a)) 0 = 0 := by simp [diskStep, h0]
  have h := Complex.norm_le_norm_of_mapsTo_ball (hd.comp (step_diff hn) (step_maps hn))
    hmap hzero (diskStep_lt ha (in_disk.mp hz))
  rwa [Function.comp_apply, step_inverse ha hz] at h

private def peel (a : ℝ) (f : ℂ → ℂ) (z : ℂ) := (1 - a * z) * dslope f (a : ℂ) z

private theorem peel_diff (ha : |a| < 1) (hd : DifferentiableOn ℂ f disk) :
    DifferentiableOn ℂ (peel a f) disk :=
  ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (a : ℂ))).mul
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (real_disk ha))).mpr hd)

private theorem peel_eq (ha : |a| < 1) (h0 : f a = 0)
    {z : ℂ} (hz : z ∈ disk) : f z = diskStep a z * peel a f z := by
  have hs := sub_smul_dslope f (a : ℂ) z
  rw [smul_eq_mul, h0, sub_zero] at hs
  rw [diskStep, peel, ← mul_assoc, div_mul_cancel₀ _ (step_denom ha (in_disk.mp hz).le), hs]

private theorem peel_bound (ha : |a| < 1)
    (hd : DifferentiableOn ℂ f disk) (hb : ∀ z ∈ disk, ‖f z‖ ≤ 1) (h0 : f a = 0)
    (z : ℂ) (hz : z ∈ disk) : ‖peel a f z‖ ≤ 1 := by
  have away (w : ℂ) (hw : w ∈ disk) (hne : w ≠ ↑a) : ‖peel a f w‖ ≤ 1 := by
    have hp : 0 < ‖diskStep a w‖ :=
      norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hne) (step_denom ha (in_disk.mp hw).le))
    have h := node_bound ha hd hb h0 hw
    rw [peel_eq ha h0 hw, norm_mul] at h
    exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_one] using h)
  by_cases hze : z = ↑a
  · subst z
    have ht := ((peel_diff ha hd).continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).norm
    apply le_of_tendsto (ht.continuousWithinAt (s := {(a : ℂ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)]
      with w hw hw' using away w hw' hw
  · exact away z hz hze

private theorem centered_bound {s : ℕ}
    (hd : DifferentiableOn ℂ f disk) (hb : ∀ z ∈ disk, ‖f z‖ ≤ 1)
    (hord : s ≤ analyticOrderAt f 0) {z : ℂ} (hz : z ∈ disk) :
    ‖f z‖ ≤ ‖z ^ s‖ := by
  induction s generalizing f with
  | zero => simpa using hb z hz
  | succ s ih =>
    have h0 : f (↑(0 : ℝ) : ℂ) = 0 := by
      rw [ofReal_zero]
      apply apply_eq_zero_of_analyticOrderAt_ne_zero
      exact ne_of_gt (lt_of_lt_of_le (by positivity : (0 : ℕ∞) < ↑(s + 1)) hord)
    have ha : |(0 : ℝ)| < 1 := by simp
    have hg := peel_diff ha hd
    have he (w : ℂ) (hw : w ∈ disk) : f w = w * peel 0 f w := by
      simpa [diskStep] using peel_eq ha h0 hw
    have hfg : f =ᶠ[𝓝 0] id * peel 0 f := by
      filter_upwards [at_zero] with w hw using he w hw
    rw [analyticOrderAt_congr hfg, analyticOrderAt_mul analyticAt_id (hg.analyticAt at_zero),
      analyticOrderAt_id, Nat.cast_add_one, add_comm (s : ℕ∞),
      ENat.add_le_add_iff_left ENat.one_ne_top] at hord
    rw [he z hz, pow_succ', norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (ih hg (peel_bound ha hd hb h0) hord) (norm_nonneg _)

private theorem multiple_bound {r : ℕ} (nodes : Fin r → ℝ)
    (ha : ∀ i, nodes i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective nodes)
    (S : Finset (Fin r)) {s : ℕ} (hd : DifferentiableOn ℂ f disk)
    (hb : ∀ z ∈ disk, ‖f z‖ ≤ 1) (hord : s ≤ analyticOrderAt f 0)
    (hn : ∀ i ∈ S, f (nodes i) = 0) {z : ℂ} (hz : z ∈ disk) :
    ‖f z‖ ≤ ‖z ^ s * ∏ i ∈ S, diskStep (nodes i) z‖ := by
  induction S using Finset.induction_on generalizing f with
  | empty => simpa using centered_bound hd hb hord hz
  | @insert i S hi ih =>
    have hnode (j : Fin r) : |nodes j| < 1 := by rw [abs_of_pos (ha j).1]; exact (ha j).2
    have h0 := hn i (Finset.mem_insert_self _ _)
    have hg := peel_diff (hnode i) hd
    have hfg : f =ᶠ[𝓝 0] diskStep (nodes i) * peel (nodes i) f := by
      filter_upwards [at_zero] with w hw using peel_eq (hnode i) h0 hw
    have hstep := (step_diff (hnode i)).analyticAt at_zero
    have hstep0 : diskStep (nodes i) 0 ≠ 0 := by simp [diskStep, (ha i).1.ne']
    rw [analyticOrderAt_congr hfg, analyticOrderAt_mul hstep (hg.analyticAt at_zero),
      hstep.analyticOrderAt_eq_zero.mpr hstep0, zero_add] at hord
    have hremain : ∀ j ∈ S, peel (nodes i) f (nodes j) = 0 := by
      intro j hj
      have hj' : (nodes j : ℂ) ≠ (nodes i : ℂ) :=
        fun e => hi ((hinj (ofReal_injective e)) ▸ hj)
      have hmem := real_disk (hnode j)
      have hnz : diskStep (nodes i) (nodes j) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hj')
        (step_denom (hnode i) (in_disk.mp hmem).le)
      have he := hn j (Finset.mem_insert_of_mem hj)
      rw [peel_eq (hnode i) h0 hmem] at he
      exact (mul_eq_zero.mp he).resolve_left hnz
    rw [peel_eq (hnode i) h0 hz, Finset.prod_insert hi, mul_left_comm,
      norm_mul, norm_mul (diskStep _ _)]
    exact mul_le_mul_of_nonneg_left (ih hg (peel_bound (hnode i) hd hb h0) hord hremain)
      (norm_nonneg _)

/-- A bounded holomorphic disk function with a zero of order at least
`s` at the origin and zeros at distinct positive nodes is pointwise
dominated in modulus by the corresponding finite Blaschke product. -/
public theorem blaschke_zero_bound (s : ℕ) {r : ℕ} (nodes : Fin r → ℝ)
    (ha : ∀ i, nodes i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective nodes)
    (hd : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hord : s ≤ analyticOrderAt f 0)
    (hn : ∀ i, f (nodes i) = 0) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f z‖ ≤ ‖blaschke s nodes z‖ :=
  multiple_bound nodes ha hinj Finset.univ hd hb hord (fun i _ => hn i) (in_disk.mpr hz)

variable {g : ℂ → ℂ} {s r : ℕ}

public theorem IsRealSchur.real_at (hf : IsRealSchur f) {t : ℝ} (ht : |t| < 1) :
    ((f t).re : ℂ) = f t := by
  have he := hf.conj_symm _ (real_disk ht)
  rw [Complex.conj_ofReal] at he
  exact Complex.conj_eq_iff_re.mp he.symm

public theorem IsRealSchur.abs_re (hf : IsRealSchur f) {t : ℝ} (ht : |t| < 1) :
    |(f t).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (hf.norm_le_one _ (real_disk ht))

public theorem IsRealSchur.neg (hf : IsRealSchur f) : IsRealSchur (-f) := by
  refine ⟨hf.differentiableOn.neg, fun z hz => ?_, fun z hz => ?_⟩
  · simpa using hf.norm_le_one z hz
  · simp [hf.conj_symm z hz]

public theorem IsRealSchur.shift (hf : IsRealSchur f) (ha : |a| < 1) :
    IsRealSchur (fun z => diskStep a (f z)) := by
  refine ⟨?_, fun z hz => diskStep_le ha (hf.norm_le_one z hz), ?_⟩
  · exact (hf.differentiableOn.sub_const (a : ℂ)).div
      ((differentiableOn_const (1 : ℂ)).sub (hf.differentiableOn.const_mul (a : ℂ)))
      (fun z hz => step_denom ha (hf.norm_le_one z hz))
  · intro z hz
    simp [diskStep, hf.conj_symm z hz]

public theorem IsRealSchur.shift_re (hf : IsRealSchur f) (a : ℝ) {t : ℝ} (ht : |t| < 1) :
    (diskStep a (f t)).re = ((f t).re - a) / (1 - a * (f t).re) := by
  have h : diskStep a (f t) = ↑(((f t).re - a) / (1 - a * (f t).re)) := by
    simp only [diskStep, ofReal_div, ofReal_sub, ofReal_mul, ofReal_one, hf.real_at ht]
  rw [h, ofReal_re]

private theorem agree_iff (hf : IsRealSchur f) (hg : IsRealSchur g) :
    AgreeToOrder s f g ↔ s ≤ analyticOrderAt (f - g) 0 := by
  have af := hf.differentiableOn.analyticAt at_zero
  have ag := hg.differentiableOn.analyticAt at_zero
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (af.sub ag)]
  unfold AgreeToOrder
  exact forall_congr' fun i => forall_congr' fun _ => by
    rw [iteratedDeriv_sub af.contDiffAt ag.contDiffAt, sub_eq_zero]

public theorem AgreeToOrder.shift (h : AgreeToOrder s f g) (hf : IsRealSchur f)
    (hg : IsRealSchur g) (ha : |a| < 1) :
    AgreeToOrder s (fun z => diskStep a (f z)) (fun z => diskStep a (g z)) := by
  have af := hf.differentiableOn.analyticAt at_zero
  have ag := hg.differentiableOn.analyticAt at_zero
  let k := fun z => (1 - (a : ℂ) ^ 2) / ((1 - a * f z) * (1 - a * g z))
  have hk : AnalyticAt ℂ k 0 := by
    exact analyticAt_const.div
      ((analyticAt_const.sub (analyticAt_const.mul af)).mul
        (analyticAt_const.sub (analyticAt_const.mul ag)))
      (mul_ne_zero (step_denom ha (hf.norm_le_one _ disk_zero))
        (step_denom ha (hg.norm_le_one _ disk_zero)))
  have he : (fun z => diskStep a (f z)) - (fun z => diskStep a (g z)) =ᶠ[𝓝 0]
      (f - g) * k := by
    filter_upwards [at_zero] with z hz
    have h₁ := step_denom ha (hf.norm_le_one z hz)
    have h₂ := step_denom ha (hg.norm_le_one z hz)
    simp only [Pi.sub_apply, Pi.mul_apply, k, diskStep]
    rw [div_sub_div _ _ h₁ h₂, ← mul_div_assoc]
    congr 1
    ring
  rw [agree_iff (hf.shift ha) (hg.shift ha), analyticOrderAt_congr he,
    analyticOrderAt_mul (af.sub ag) hk]
  exact ((agree_iff hf hg).mp h).trans le_self_add

public theorem schur_blaschke (s : ℕ) (nodes : Fin r → ℝ)
    (ha : ∀ i, nodes i ∈ Ioo (0 : ℝ) 1) : IsRealSchur (blaschke s nodes) := by
  have hn (i : Fin r) : |nodes i| < 1 := by rw [abs_of_pos (ha i).1]; exact (ha i).2
  refine ⟨?_, ?_, ?_⟩
  · exact (differentiableOn_id.pow s).mul
      (DifferentiableOn.fun_finsetProd (f := fun i => diskStep (nodes i)) (u := Finset.univ)
        (fun i _ => step_diff (hn i)))
  · intro z hz
    rw [blaschke, norm_mul, norm_pow, norm_prod]
    apply le_trans (mul_le_of_le_one_right (by positivity) _)
      (pow_le_one₀ (norm_nonneg _) (in_disk.mp hz).le)
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => diskStep_le (hn i) (in_disk.mp hz).le)
  · intro z _
    simp [blaschke, map_prod]

public theorem blaschke_node (s : ℕ) (nodes : Fin r → ℝ) (i : Fin r) :
    blaschke s nodes (nodes i) = 0 := by
  unfold blaschke
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))

public theorem blaschke_agree_neg (s : ℕ) (nodes : Fin r → ℝ)
    (ha : ∀ i, nodes i ∈ Ioo (0 : ℝ) 1) :
    AgreeToOrder s (blaschke s nodes) (-blaschke s nodes) := by
  have hb := schur_blaschke s nodes ha
  have h : (s : ℕ∞) ≤ analyticOrderAt (blaschke s nodes) 0 := by
    apply (natCast_le_analyticOrderAt (hb.differentiableOn.analyticAt at_zero)).mpr
    have hn (i : Fin r) : |nodes i| < 1 := by rw [abs_of_pos (ha i).1]; exact (ha i).2
    refine ⟨fun z => ∏ i, diskStep (nodes i) z, ?_, by simp [blaschke, diskStep]⟩
    exact (DifferentiableOn.fun_finsetProd (f := fun i => diskStep (nodes i)) (u := Finset.univ)
      (fun i _ => step_diff (hn i))).analyticAt at_zero
  rw [agree_iff hb hb.neg]
  exact le_trans (le_min h (by simpa using h)) le_analyticOrderAt_sub

/-- The Euclidean gap follows by applying the zero bound to half the difference. -/
public theorem schur_gap (s : ℕ) {r : ℕ} (nodes : Fin r → ℝ)
    (ha : ∀ i, nodes i ∈ Set.Ioo (0 : ℝ) 1) (hinj : Function.Injective nodes)
    (hf : IsRealSchur f) (hg : IsRealSchur g)
    (hfg : AgreeToOrder s f g) (hnodes : ∀ i, f (nodes i) = g (nodes i))
    (t : ℝ) (ht : |t| < 1) :
    |(f t).re - (g t).re| ≤ 2 * ‖blaschke s nodes t‖ := by
  let v := (f - g) * (fun _ => (2 : ℂ)⁻¹)
  have hd : DifferentiableOn ℂ v disk :=
    (hf.differentiableOn.sub hg.differentiableOn).mul (differentiableOn_const _)
  have hb (z : ℂ) (hz : z ∈ disk) : ‖v z‖ ≤ 1 := by
    have h := (norm_sub_le (f z) (g z)).trans
      (add_le_add (hf.norm_le_one z hz) (hg.norm_le_one z hz))
    simp only [v, Pi.mul_apply, Pi.sub_apply, norm_mul, norm_inv, Complex.norm_ofNat]
    linarith
  have ho : s ≤ analyticOrderAt v 0 := by
    rw [show v = (f - g) * (fun _ => (2 : ℂ)⁻¹) from rfl,
      analyticOrderAt_mul ((hf.differentiableOn.sub hg.differentiableOn).analyticAt at_zero)
        analyticAt_const]
    exact ((agree_iff hf hg).mp hfg).trans le_self_add
  have hn (i : Fin r) : v (nodes i) = 0 := by simp [v, hnodes]
  have h := blaschke_zero_bound s nodes ha hinj hd hb ho hn (z := ↑t) (in_disk.mp (real_disk ht))
  simp only [v, Pi.mul_apply, Pi.sub_apply, norm_mul, norm_inv, Complex.norm_ofNat] at h
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (by linarith)

public theorem real_step_pos {c x : ℝ} (hc : |c| < 1) (hx : |x| ≤ 1) : 0 < 1 - c * x := by
  apply sub_pos.mpr
  calc c * x ≤ |c * x| := le_abs_self _
       _ = |c| * |x| := abs_mul _ _
       _ ≤ |c| := mul_le_of_le_one_right (abs_nonneg _) hx
       _ < 1 := hc

/-- Shift a real value strictly inside the interval to `D`. Substitution
in the entire family of Euclidean inequalities yields the invariant bound. -/
private theorem signed_interior {x y D : ℝ} (hx : |x| < 1) (hD : |D| < 1)
    (h : ∀ c : ℝ, |c| < 1 → (x - y) * (1 - c ^ 2) ≤ 2 * D * (1 - c * x) * (1 - c * y)) :
    (x - y) * (1 + D ^ 2) ≤ 2 * D * (1 - x * y) := by
  have hd := real_step_pos hD hx.le
  have hx' : 0 < 1 - x ^ 2 := sub_pos.mpr (by
    simpa using (sq_lt_sq₀ (abs_nonneg x) zero_le_one).mpr hx)
  let c := (x - D) / (1 - D * x)
  have hce : c * (1 - D * x) = x - D := div_mul_cancel₀ _ hd.ne'
  have hc : |c| < 1 := by
    rw [abs_lt]
    unfold c
    rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
    obtain ⟨hx₁,hx₂⟩ := abs_lt.mp hx
    obtain ⟨hd₁,hd₂⟩ := abs_lt.mp hD
    constructor <;> nlinarith
  have ha : (1 - c ^ 2) * (1 - D * x) ^ 2 = (1 - x ^ 2) * (1 - D ^ 2) := by
    rw [sub_mul, ← mul_pow, hce]; ring
  have hb : (1 - c * x) * (1 - D * x) = 1 - x ^ 2 := by
    linear_combination -x * hce
  have he : (1 - c * y) * (1 - D * x) = 1 - x * y - D * (x - y) := by
    linear_combination -y * hce
  have hh := mul_le_mul_of_nonneg_right (h c hc) (sq_nonneg (1 - D * x))
  rw [mul_assoc (x - y), ha, sq (1 - D * x), mul_mul_mul_comm (2 * D * (1 - c * x)),
    he, mul_assoc (2 * D), hb] at hh
  apply (mul_le_mul_iff_right₀ hx').mp
  linarith only [hh]

private theorem signed_hyperbolic {x y D : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hD₀ : 0 ≤ D) (hD₁ : D ≤ 1)
    (h : ∀ c : ℝ, |c| < 1 → (x - y) * (1 - c ^ 2) ≤ 2 * D * (1 - c * x) * (1 - c * y)) :
    (x - y) * (1 + D ^ 2) ≤ 2 * D * (1 - x * y) := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  rcases hD₁.eq_or_lt with rfl | hD
  · nlinarith
  have hd : |D| < 1 := by rwa [abs_of_nonneg hD₀]
  rcases hx.lt_or_eq with hx' | hx'
  · exact signed_interior hx' hd h
  rcases hy.lt_or_eq with hy' | hy'
  · have hn : |-y| < 1 := by rwa [abs_neg]
    have hf := signed_interior (y := -x) hn hd (fun c hc => by
      have hh := h (-c) (by rwa [abs_neg])
      linarith only [hh])
    linarith only [hf]
  have hzero := h 0 (by norm_num)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx' with rfl | rfl <;>
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hy' with rfl | rfl <;> nlinarith

private theorem invariant_gap {x y D : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hD₀ : 0 ≤ D) (hD₁ : D ≤ 1)
    (h : ∀ c : ℝ, |c| < 1 →
      |(x - c) / (1 - c * x) - (y - c) / (1 - c * y)| ≤ 2 * D) :
    |x - y| * (1 + D ^ 2) ≤ 2 * D * (1 - x * y) := by
  have he (c : ℝ) (hc : |c| < 1) :
      |(x - y) * (1 - c ^ 2)| ≤ 2 * D * (1 - c * x) * (1 - c * y) := by
    have hh := h c hc
    have hx' := real_step_pos hc hx
    have hy' := real_step_pos hc hy
    rw [div_sub_div _ _ hx'.ne' hy'.ne', abs_div, abs_of_pos (mul_pos hx' hy'),
      div_le_iff₀ (mul_pos hx' hy'), ← mul_assoc] at hh
    rwa [show (x - y) * (1 - c ^ 2) =
      (x - c) * (1 - c * y) - (1 - c * x) * (y - c) by ring]
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact signed_hyperbolic hx hy hD₀ hD₁ (fun c hc => (le_abs_self _).trans (he c hc))
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), mul_comm x y]
    apply signed_hyperbolic hy hx hD₀ hD₁
    intro c hc
    linarith only [(neg_le_abs _).trans (he c hc)]

/-- Display (8). Apply the ordinary gap estimate after every simultaneous
real disk shift. Optimizing the shift gives the hyperbolic inequality,
including the boundary cases of constant unit responses. -/
public theorem schwarzPick_blaschke_proved (s : ℕ) {r : ℕ} (a : Fin r → ℝ) (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective a) (f g : ℂ → ℂ) (hf : IsRealSchur f) (hg : IsRealSchur g)
    (hfg : AgreeToOrder s f g) (hnodes : ∀ i, f (a i) = g (a i))
    (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    |(f t).re - (g t).re| * (1 + ‖blaschke s a t‖ ^ 2) ≤
        2 * ‖blaschke s a t‖ * (1 - (f t).re * (g t).re) ∧
      |(f t).re - (g t).re| ≤ 2 * ‖blaschke s a t‖ := by
  have ht' : |t| < 1 := abs_lt.mpr ht
  refine ⟨?_, schur_gap s a ha hinj hf hg hfg hnodes t ht'⟩
  apply invariant_gap (hf.abs_re ht') (hg.abs_re ht') (norm_nonneg _)
    ((schur_blaschke s a ha).norm_le_one _ (real_disk ht'))
  intro c hc
  have hb := schur_gap s a ha hinj (hf.shift hc) (hg.shift hc) (hfg.shift hf hg hc)
    (fun i => by rw [hnodes i]) t ht'
  rwa [hf.shift_re c ht', hg.shift_re c ht'] at hb

end CompositeCorrelation
