import Max.Hypotheses.PolyMax.Index.Basic
import Max.Hypotheses.PolyMax.Index.Integral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Signed local integrals on the inverse branches of a regular fiber

A proper map with a finite regular zero set has disjoint injective
neighborhoods covering the preimage of a small target neighborhood.
On each branch the signed change of variables contributes one copy of
the test integral with the orientation sign of that branch.
-/

namespace Max.Hypotheses.PolyMax.Index

open MeasureTheory Filter Topology

set_option autoImplicit false
noncomputable section

variable {g : Space → Space} {s : Finset Space}

private theorem sign_near (smooth : ContDiff ℝ 2 g) {x : Space}
    (regular : Function.Bijective (fderiv ℝ g x)) :
    ∀ᶠ y in 𝓝 x, (fderiv ℝ g y).det =
      orientation (fderiv ℝ g x).det * |(fderiv ℝ g y).det| := by
  have nz : (fderiv ℝ g x).det ≠ 0 :=
    (LinearEquiv.ofBijective (fderiv ℝ g x).toLinearMap regular).isUnit_det'.ne_zero
  have c : ContinuousAt (fun y => (fderiv ℝ g y).det) x :=
    (ContinuousLinearMap.continuous_det.comp (smooth.continuous_fderiv (by norm_num))).continuousAt
  rcases nz.lt_or_gt with h | h
  · filter_upwards [c.eventually_lt continuousAt_const h] with y hy
    simp [orientation, h, h.not_gt, abs_of_neg hy]
  · filter_upwards [continuousAt_const.eventually_lt c h] with y hy
    simp [orientation, h, h.not_gt, abs_of_pos hy]

/-- A single local inverse branch with constant orientation. -/
structure Branch (g : Space → Space) (x : Space) (U : Set Space) : Prop where
  isOpen : IsOpen U
  mem : x ∈ U
  target : g '' U ∈ 𝓝 0
  inj : Set.InjOn g U
  det : ∀ y ∈ U, (fderiv ℝ g y).det = orientation (fderiv ℝ g x).det * |(fderiv ℝ g y).det|

private theorem exists_branch (smooth : ContDiff ℝ 2 g) {x : Space}
    (zero : g x = 0) (regular : Function.Bijective (fderiv ℝ g x))
    {V : Set Space} (hv : V ∈ 𝓝 x) :
    ∃ U ⊆ V, Branch g x U := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ g x)
    (LinearMap.ker_eq_bot.mpr regular.1) (LinearMap.range_eq_top.mpr regular.2)
  have hd : HasStrictFDerivAt g (L : Space →L[ℝ] Space) x :=
    smooth.contDiffAt.hasStrictFDerivAt (by norm_num)
  obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp (inter_mem hv
    (inter_mem hd.eventually_left_inverse (sign_near smooth regular)))
  have near : g '' U ∈ 𝓝 0 := by
    rw [← zero, ← hd.map_nhds_eq_of_equiv]
    exact image_mem_map (op.mem_nhds mem)
  refine ⟨U, fun _ h => (sub h).1, op, mem, near, ?_, fun _ h => (sub h).2.2⟩
  intro y hy z hz eq
  exact (sub hy).2.1.symm.trans ((congrArg _ eq).trans (sub hz).2.1)

/-- A bounded regular fiber of a smooth map is finite. -/
theorem finite_regular_zeros (smooth : ContDiff ℝ 2 g)
    (bounded : ∃ R : ℝ, ∀ x, g x = 0 → ‖x‖ ≤ R)
    (reg : ∀ x, g x = 0 → Function.Bijective (fderiv ℝ g x)) :
    {x | g x = 0}.Finite := by
  obtain ⟨R, bound⟩ := bounded
  have compact : IsCompact {x | g x = 0} := by
    refine (isCompact_closedBall (0 : Space) R).of_isClosed_subset
      (isClosed_eq smooth.continuous continuous_const) ?_
    exact fun x hx => by rw [Metric.mem_closedBall, dist_zero_right]; exact bound x hx
  apply compact.finite
  refine isDiscrete_iff_forall_exists_isOpen.mpr fun x hx => ?_
  obtain ⟨U, _, branch⟩ := exists_branch smooth hx (reg x hx) univ_mem
  refine ⟨U, branch.isOpen, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨branch.mem, hx⟩, ?_⟩⟩
  exact fun _ hy => branch.inj hy.1 branch.mem (hy.2.trans hx.symm)

theorem proper_of_compact (hg : Continuous g) (compact : HasCompactSupport (g - id)) :
    IsProperMap g := by
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at compact
  exact isProperMap_iff_tendsto_cocompact.mpr
    ⟨hg, tendsto_id.congr' (compact.mono fun _ h => (sub_eq_zero.mp h).symm)⟩

theorem branches (smooth : ContDiff ℝ 2 g)
    (zeros : ∀ x, x ∈ s ↔ g x = 0) (regular : ∀ x ∈ s, Function.Bijective (fderiv ℝ g x)) :
    ∃ U : Space → Set Space, (↑s : Set Space).PairwiseDisjoint U ∧
      ∀ x ∈ s, Branch g x (U x) := by
  obtain ⟨V, hv, dis⟩ := s.finite_toSet.t2_separation
  have pick (x : Space) (hx : x ∈ s) :=
    exists_branch smooth ((zeros x).mp hx) (regular x hx) ((hv x).2.mem_nhds (hv x).1)
  choose! U sub branch using pick
  exact ⟨U, dis.mono_on (fun _ h => sub _ h), branch⟩

/-- Properness excludes extraneous sheets near zero. -/
theorem common_target (closed : IsClosedMap g)
    (zeros : ∀ x, x ∈ s ↔ g x = 0) {U : Space → Set Space}
    (br : ∀ x ∈ s, Branch g x (U x)) :
    ∃ V ∈ 𝓝 (0 : Space), (∀ x ∈ s, V ⊆ g '' U x) ∧
      g ⁻¹' V ⊆ ⋃ x ∈ s, U x := by
  let A := ⋃ x ∈ s, U x
  have op : IsOpen A := isOpen_biUnion fun x hx => (br x hx).isOpen
  have safe : (g '' Aᶜ)ᶜ ∈ 𝓝 (0 : Space) := by
    refine (closed _ op.isClosed_compl).isOpen_compl.mem_nhds ?_
    rintro ⟨x, hx, hz⟩
    have h := (zeros x).mpr hz
    exact hx (Set.mem_biUnion h (br x h).mem)
  have all : ∀ᶠ y in 𝓝 (0 : Space), ∀ x ∈ s, y ∈ g '' U x :=
    (eventually_all_finset s).mpr fun x hx => (br x hx).target
  refine ⟨_, inter_mem safe all, fun x hx _ h => h.2 x hx, ?_⟩
  intro y hy
  by_contra h
  exact hy.1 ⟨y, h, rfl⟩

theorem Branch.integral {x : Space} {U : Set Space} (br : Branch g x U)
    (hg : Differentiable ℝ g) {φ : Space → ℝ} (sub : Function.support φ ⊆ g '' U) :
    ∫ y in U, (fderiv ℝ g y).det * φ (g y) =
      orientation (fderiv ℝ g x).det * ∫ y, φ y := by
  have ms := br.isOpen.measurableSet
  have image := integral_image_eq_integral_abs_det_fderiv_smul volume ms
    (fun y _ => (hg y).hasFDerivAt.hasFDerivWithinAt) br.inj φ
  have integral : ∫ y in g '' U, φ y = ∫ y, φ y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by_contra fun h => hy (sub h)
  rw [← integral, image, ← integral_const_mul]
  refine setIntegral_congr_fun ms fun y hy => ?_
  nth_rw 1 [br.det y hy]
  rw [mul_assoc, smul_eq_mul]

end
end Max.Hypotheses.PolyMax.Index
