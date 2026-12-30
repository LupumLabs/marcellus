import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldJet
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # One shell for all translated pairs of unit displacements

Move the two normalized site directions by any linear contraction.
The second direction stays away from zero on the half ball. Bounds
on a compact shell are independent of the original ratio of radii.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldUniform

open Set Metric FoldJet

set_option autoImplicit false
noncomputable section


abbrev Pair := Space × Space

def shell : Set Pair := closedBall (0 : Pair) 2 ∩ {x | 1/2 ≤ ‖x.2‖}

theorem compact : IsCompact shell :=
  (isCompact_closedBall ..).inter_right (isClosed_le continuous_const continuous_snd.norm)

theorem subset {o : Pair} (a : ‖o.1‖ = 1) (b : ‖o.2‖ = 1) :
    closedBall o (1/2) ⊆ shell := by
  intro x hx
  rw [mem_closedBall,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at hx
  have u := norm_sub_norm_le x.1 o.1
  have v := norm_sub_norm_le x.2 o.2
  have w := norm_sub_norm_le o.2 x.2
  rw [norm_sub_rev] at w
  refine ⟨?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    constructor <;> linarith
  change 1/2 ≤ ‖x.2‖
  linarith

def Uniform (k : Pair → ℝ) (C : ℝ) : Prop :=
  ∀ o : Pair, ‖o.1‖ = 1 → ‖o.2‖ = 1 → ∀ L : Space →L[ℝ] Pair,
    (∀ v, ‖L v‖ ≤ ‖v‖) → Bound (fun v => k (o + L v)) C

theorem uniform {k : Pair → ℝ} (smooth : ∀ x ∈ shell, ContDiffAt ℝ 2 k x) :
    ∃ C : ℝ, 1 ≤ C ∧ Uniform k C := by
  have d1 (x) (hx : x ∈ shell) : ContDiffAt ℝ 1 (fderiv ℝ k) x :=
    (smooth x hx).fderiv_right le_rfl
  obtain ⟨A,a⟩ := compact.exists_bound_of_continuousOn (f := k)
    fun x hx => (smooth x hx).continuousAt.continuousWithinAt
  obtain ⟨B,b⟩ := compact.exists_bound_of_continuousOn (f := fderiv ℝ k)
    fun x hx => (d1 x hx).continuousAt.continuousWithinAt
  obtain ⟨D,d⟩ := compact.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ k))
    fun x hx => ((d1 x hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  let C := max 1 (max A (max B D))
  have cap : 1 ≤ C := le_max_left ..
  have cp : 0 ≤ C := by linarith
  have va : A ≤ C := le_trans (le_max_left ..) (le_max_right ..)
  have vb : B ≤ C := le_trans (le_max_left ..)
    (le_trans (le_max_right ..) (le_max_right ..))
  have vd : D ≤ C := le_trans (le_max_right ..)
    (le_trans (le_max_right ..) (le_max_right ..))
  refine ⟨C,cap,?_⟩
  intro o ho ho' L short
  have inside := subset ho ho'
  have base := inside (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1/2))
  have origin : o + L 0 = o := by simp
  have slope := ((smooth _ (origin.symm ▸ base)).differentiableAt (by norm_num)).hasFDerivAt
  have h := slope.comp (0 : Space) ((L.hasFDerivAt).const_add o)
  unfold Function.comp at h
  refine ⟨h.differentiableAt,?_,?_,?_⟩
  · rw [origin,← Real.norm_eq_abs]
    exact (a o base).trans va
  · intro v
    rw [h.fderiv,ContinuousLinearMap.comp_apply,origin,← Real.norm_eq_abs]
    exact ((fderiv ℝ k o).le_opNorm _).trans (mul_le_mul
      ((b o base).trans vb) (short v) (norm_nonneg _) cp)
  intro v hv
  have fit : closedBall o ‖v‖ ⊆ shell := (closedBall_subset_closedBall hv).trans inside
  have start := mem_closedBall_self (x := o) (norm_nonneg v)
  have stop : o + L v ∈ closedBall o ‖v‖ := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact short v
  have cv := convex_closedBall o ‖v‖
  have change (z) (hz : z ∈ closedBall o ‖v‖) :
      ‖fderiv ℝ k z - fderiv ℝ k o‖ ≤ C*‖v‖ := by
    have le := cv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (d1 x (fit hx)).differentiableAt one_ne_zero)
      (C := C) (fun x hx => (d x (fit hx)).trans vd) start hz
    rw [mem_closedBall,dist_eq_norm] at hz
    exact le.trans (mul_le_mul_of_nonneg_left hz cp)
  have rem := cv.norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (smooth x (fit hx)).differentiableAt (by norm_num)) change start stop
  rw [add_sub_cancel_left] at rem
  rw [h.fderiv,ContinuousLinearMap.comp_apply,origin,← Real.norm_eq_abs,sq,← mul_assoc]
  exact rem.trans (mul_le_mul_of_nonneg_left (short v) (by positivity))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldUniform
