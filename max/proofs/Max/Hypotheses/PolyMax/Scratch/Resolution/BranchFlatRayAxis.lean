import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRay
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatNormal
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspQuartic

/-! # Exactly which cubics escape the annular test

A direction is invisible to the derivative of the operator if and
only if the normalized quadratic field is invariant under translation
in that direction. Thus lack of gain at every finite threshold is
equivalent to a leading field that depends on at most two coordinates
in some orthonormal frame. The zero leading field is included.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayAxis

open Electrostatics Conditioned SplitScale BranchCuspImplicit Filter Topology
open BranchFlatNormal BranchFlatRay
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x v : Space}

/-- Moving the base point along v differentiates the full linearization. -/
theorem along (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v : Space) :
    HasDerivAt (fun t : ℝ => J p q (x+t • v)) (H p q x v) 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, x + t • v ≠ p i := by
  let z (t : ℝ) := x + t • v
  have at0 : z 0 = x := by simp [z]
  have dz : HasDerivAt z v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hd : HasFDerivAt (J p q) (H p q x) (z 0) := by
    rw [at0]
    exact (analyticAt_field off q).fderiv.differentiableAt.hasFDerivAt
  refine ⟨hd.comp_hasDerivAt 0 dz,?_⟩
  exact eventually_all.mpr fun i =>
    (dz.continuousAt.ne_iff_eventually_ne continuousAt_const).mp (by rw [at0]; exact off i)

/-- Compliance of the explicit quadratic coefficient with the spatial differential. -/
theorem diagonal (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v : Space) :
    H p q x v v = (2:ℝ) • BranchFlatField.term p q x v := by
  apply ext_inner_left ℝ
  intro w
  rw [real_inner_smul_right,BranchFlatField.projection]
  obtain ⟨dj,near⟩ := along off q v
  have lhs := (hasDerivAt_const 0 w).inner ℝ (dj.clm_apply (hasDerivAt_const 0 v))
  have rhs := BranchMoment.second (x := x) (v := v) (t := 0)
    (by simpa only [zero_smul,add_zero] using off) q w
  have same : (fun s : ℝ => ⟪w,J p q (x+s • v) v⟫) =ᶠ[𝓝 (0:ℝ)]
      (fun s => BranchMoment.first p q (x+s • v) v w) := by
    filter_upwards [near] with s hs
    exact (BranchMoment.first_eq hs q v w).symm
  simpa only [map_zero,add_zero,inner_zero_left,zero_smul] using
    lhs.unique (rhs.congr_of_eventuallyEq same)

variable [NeZero n]

/-- Invariance of the full vector quadratic under all shifts along v. -/
def Invariant (p : Fin n → Space) (q : Fin n → ℝ) (x v : Space) : Prop :=
  ∀ w : Space, ∀ t : ℝ, leading p q x (w + t • v) = leading p q x w

theorem invariant (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) :
    Invariant p q x v ↔ H p q x v = 0 := by
  have eq (u w : Space) : leading p q x u = leading p q x w ↔
      H p q x u u = H p q x w w := by
    rw [leading,leading,diagonal off,diagonal off]
    exact (smul_right_injective Space (div_pos (gap_pos off) (slope_pos live off)).ne').eq_iff.trans
      (smul_right_injective Space (by norm_num : (2:ℝ) ≠ 0)).eq_iff.symm
  constructor
  · intro inv
    have null := (eq _ _).mp (inv 0 1)
    simp only [one_smul,zero_add,map_zero] at null
    apply ContinuousLinearMap.ext
    intro w
    have e := (eq _ _).mp (inv w 1)
    simp only [one_smul,map_add,add_apply,null,add_zero] at e
    rw [BranchCuspQuartic.symmetric off q v w] at e
    change H p q x v w = 0
    have twice : (2:ℝ) • H p q x v w = 0 := by
      rw [two_smul]
      apply add_left_cancel (a := H p q x w w)
      rw [add_zero]
      exact (by abel_nf at e ⊢; exact e)
    exact (smul_eq_zero.mp twice).resolve_left (by norm_num)
  intro null w t
  apply (eq _ _).mpr
  have sw := BranchCuspQuartic.symmetric off q v w
  rw [map_add (H p q x),map_smul (H p q x),null,smul_zero,add_zero,map_add,map_smul,
    sw,null,zero_apply,
    smul_zero,add_zero]

theorem injective (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (gain : SecondGain p q x K) :
    Function.Injective (H p q x) := by
  intro u w eq
  have low := gain (u-w)
  rw [map_sub,eq,sub_self,norm_zero,mul_zero,mul_zero] at low
  by_contra ne
  exact (mul_pos (slope_pos live off) (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).not_ge low

theorem gain_of_injective (off : ∀ i, x ≠ p i) (inj : Function.Injective (H p q x)) :
    ∃ K, SecondGain p q x K := by
  obtain ⟨B,_,bound⟩ := (H p q x).toLinearMap.injective_iff_antilipschitz.mp inj
  have gp := gap_pos off
  obtain ⟨K,high⟩ := pow_unbounded_of_one_lt (slope p q x * B / gap p x)
    (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ gp] at high
  refine ⟨K,fun v => ?_⟩
  have lo : ‖v‖ ≤ B * ‖H p q x v‖ := by
    simpa only [dist_zero_right,map_zero,ContinuousLinearMap.coe_coe] using bound.le_mul_dist v 0
  have nn : 0 ≤ slope p q x := by unfold Conditioned.slope; positivity
  refine (mul_le_mul_of_nonneg_left lo nn).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right high.le (norm_nonneg _)

/-- The qualitative exceptional locus, including the zero cubic. -/
theorem failure (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) :
    (∀ K, ¬ SecondGain p q x K) ↔ ∃ v, v ≠ 0 ∧ Invariant p q x v := by
  constructor
  · intro bad
    have no : ¬ Function.Injective (H p q x) :=
      fun hi => (gain_of_injective off hi).elim fun K gain => bad K gain
    unfold Function.Injective at no
    push Not at no
    obtain ⟨u,w,e,ne⟩ := no
    refine ⟨u-w,sub_ne_zero.mpr ne,(invariant live off).mpr ?_⟩
    rw [map_sub,e,sub_self]
  rintro ⟨v,ne,inv⟩ K gain
  exact ne (injective live off gain (((invariant live off).mp inv).trans (map_zero _).symm))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayAxis
