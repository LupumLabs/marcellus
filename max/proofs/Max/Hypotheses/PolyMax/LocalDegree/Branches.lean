import Max.Hypotheses.PolyMax.Index.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Function.Jacobian

/-! # The local degree on a compact neighborhood of regular zeros -/

namespace Max.Hypotheses.PolyMax.LocalDegree

open Filter Topology Set
open MeasureTheory

set_option autoImplicit false
noncomputable section

open Index

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E} {s : Finset E} {L : Set E}

omit [FiniteDimensional ℝ E] in
private theorem sign_near {x : E} (smooth : ContDiffAt ℝ 1 g x)
    (regular : Function.Bijective (fderiv ℝ g x)) :
    ∀ᶠ y in 𝓝 x, (fderiv ℝ g y).det =
      orientation (fderiv ℝ g x).det * |(fderiv ℝ g y).det| := by
  have nz : (fderiv ℝ g x).det ≠ 0 :=
    (LinearEquiv.ofBijective (fderiv ℝ g x).toLinearMap regular).isUnit_det'.ne_zero
  have c : ContinuousAt (fun y => (fderiv ℝ g y).det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (smooth.continuousAt_fderiv one_ne_zero)
  rcases nz.lt_or_gt with h | h
  · filter_upwards [c.eventually_lt continuousAt_const h] with y hy
    simp [orientation, h, h.not_gt, abs_of_neg hy]
  · filter_upwards [continuousAt_const.eventually_lt c h] with y hy
    simp [orientation, h, h.not_gt, abs_of_pos hy]

/-- A single local inverse branch with constant orientation. -/
private structure Branch (g : E → E) (x : E) (U : Set E) : Prop where
  isOpen : IsOpen U
  mem : x ∈ U
  target : g '' U ∈ 𝓝 0
  inj : Set.InjOn g U
  det : ∀ y ∈ U, (fderiv ℝ g y).det = orientation (fderiv ℝ g x).det * |(fderiv ℝ g y).det|

private theorem exists_branch {x : E} (smooth : ContDiffAt ℝ 1 g x)
    (zero : g x = 0) (regular : Function.Bijective (fderiv ℝ g x))
    {V : Set E} (hv : V ∈ 𝓝 x) :
    ∃ U ⊆ V, Branch g x U := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ g x)
    (LinearMap.ker_eq_bot.mpr regular.1) (LinearMap.range_eq_top.mpr regular.2)
  have hd : HasStrictFDerivAt g (L : E →L[ℝ] E) x :=
    smooth.hasStrictFDerivAt one_ne_zero
  obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp (inter_mem hv
    (inter_mem hd.eventually_left_inverse (sign_near smooth regular)))
  have near : g '' U ∈ 𝓝 0 := by
    rw [← zero, ← hd.map_nhds_eq_of_equiv]
    exact image_mem_map (op.mem_nhds mem)
  refine ⟨U, fun _ h => (sub h).1, op, mem, near, ?_, fun _ h => (sub h).2.2⟩
  intro y hy z hz eq
  exact (sub hy).2.1.symm.trans ((congrArg _ eq).trans (sub hz).2.1)

/-- Compact trapping rules out accumulation of regular zeros at the boundary. -/
theorem finite_zeros (compact : IsCompact L) (smooth : ∀ x ∈ L, ContDiffAt ℝ 1 g x)
    (reg : ∀ x ∈ L, g x = 0 → Function.Bijective (fderiv ℝ g x)) :
    (L ∩ g ⁻¹' {0}).Finite := by
  have c : ContinuousOn g L := fun x hx => (smooth x hx).continuousAt.continuousWithinAt
  have compact := compact.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed compact.isClosed (isClosed_singleton (x := 0)))
    inter_subset_left
  apply compact.finite
  refine isDiscrete_iff_forall_exists_isOpen.mpr fun x hx => ?_
  obtain ⟨U, _, branch⟩ := exists_branch (smooth x hx.1) hx.2 (reg x hx.1 hx.2) univ_mem
  refine ⟨U, branch.isOpen, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨branch.mem, hx⟩, ?_⟩⟩
  exact fun _ hy => branch.inj hy.1 branch.mem (hy.2.2.trans hx.2.symm)


private theorem branches
    (smooth : ∀ x ∈ L, ContDiffAt ℝ 1 g x)
    (loc : ∀ x ∈ s, x ∈ interior L ∧ g x = 0)
    (reg : ∀ x ∈ s, Function.Bijective (fderiv ℝ g x)) :
    ∃ U : E → Set E, (↑s : Set E).PairwiseDisjoint U ∧
      ∀ x ∈ s, U x ⊆ L ∧ Branch g x (U x) := by
  obtain ⟨V, hv, dis⟩ := s.finite_toSet.t2_separation
  have pick (x : E) (hx : x ∈ s) := exists_branch
    (smooth x (interior_subset (loc x hx).1)) (loc x hx).2 (reg x hx)
    (inter_mem ((hv x).2.mem_nhds (hv x).1) (mem_interior_iff_mem_nhds.mp (loc x hx).1))
  choose! U sub branch using pick
  exact ⟨U, dis.mono_on (fun x h => (sub x h).trans inter_subset_left),
    fun x h => ⟨(sub x h).trans inter_subset_right, branch x h⟩⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem Branch.integral {x : E} {U : Set E} (br : Branch g x U)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ g y) {φ : E → ℝ} (sub : Function.support φ ⊆ g '' U) :
    ∫ y in U, (fderiv ℝ g y).det * φ (g y) ∂μ =
      orientation (fderiv ℝ g x).det * ∫ y, φ y ∂μ := by
  have ms := br.isOpen.measurableSet
  have image := integral_image_eq_integral_abs_det_fderiv_smul μ ms
    (fun y hy => (hg y hy).hasFDerivAt.hasFDerivWithinAt) br.inj φ
  have integral : ∫ y in g '' U, φ y ∂μ = ∫ y, φ y ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by_contra fun h => hy (sub h)
  rw [← integral, image, ← integral_const_mul]
  refine setIntegral_congr_fun ms fun y hy => ?_
  nth_rw 1 [br.det y hy]
  rw [mul_assoc, smul_eq_mul]

/-- One target neighborhood works for every test function supported there. -/
theorem endpoint (compact : IsCompact L) (smooth : ∀ x ∈ L, ContDiffAt ℝ 1 g x)
    (zeros : ∀ x, x ∈ s ↔ x ∈ L ∧ g x = 0)
    (inside : ∀ x ∈ s, x ∈ interior L)
    (reg : ∀ x ∈ s, Function.Bijective (fderiv ℝ g x)) :
    ∃ V ∈ 𝓝 (0 : E), ∀ φ : E → ℝ, Continuous φ → Function.support φ ⊆ V →
      (∫ y in L, (fderiv ℝ g y).det * φ (g y) ∂μ) =
        (∑ x ∈ s, orientation (fderiv ℝ g x).det) * ∫ y, φ y ∂μ := by
  obtain ⟨U, dis, br⟩ := branches smooth
    (fun x hx => ⟨inside x hx, ((zeros x).mp hx).2⟩) reg
  let A := ⋃ x ∈ s, U x
  have op : IsOpen A := isOpen_biUnion fun x hx => (br x hx).2.isOpen
  have sub : A ⊆ L := iUnion₂_subset fun x hx => (br x hx).1
  have safe : (g '' (L \ A))ᶜ ∈ 𝓝 (0 : E) := by
    have c : ContinuousOn g (L \ A) :=
      fun x hx => (smooth x hx.1).continuousAt.continuousWithinAt
    refine ((compact.diff op).image_of_continuousOn c).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨x,⟨hx,h⟩,hz⟩
    have mem := (zeros x).mpr ⟨hx,hz⟩
    exact h (mem_biUnion mem (br x mem).2.mem)
  have all : ∀ᶠ y in 𝓝 (0 : E), ∀ x ∈ s, y ∈ g '' U x :=
    (eventually_all_finset s).mpr fun x hx => (br x hx).2.target
  refine ⟨_, inter_mem safe all, ?_⟩
  intro φ cont support
  let f := fun y => (fderiv ℝ g y).det * φ (g y)
  have cf : ContinuousOn f L := by
    intro x hx
    have h := smooth x hx
    exact ((ContinuousLinearMap.continuous_det.continuousAt.comp
      (h.continuousAt_fderiv one_ne_zero)).mul
        (cont.continuousAt.comp h.continuousAt)).continuousWithinAt
  have int := cf.integrableOn_compact (μ := μ) compact
  have small : ∫ y in L \ A, f y ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have vanish : φ (g y) = 0 := by_contra fun h => (support h).1 ⟨y, hy, rfl⟩
    simp [f, vanish]
  rw [setIntegral_sdiff op.measurableSet int sub, sub_eq_zero] at small
  rw [small, Finset.sum_mul]
  unfold A
  rw [integral_biUnion_finset s (fun x hx => (br x hx).2.isOpen.measurableSet) dis
    (fun x hx => int.mono_set (br x hx).1)]
  exact Finset.sum_congr rfl fun x hx => (br x hx).2.integral μ
    (fun y hy => (smooth y ((br x hx).1 hy)).differentiableAt one_ne_zero)
    (fun _ h => (support h).2 x hx)

end
end Max.Hypotheses.PolyMax.LocalDegree
