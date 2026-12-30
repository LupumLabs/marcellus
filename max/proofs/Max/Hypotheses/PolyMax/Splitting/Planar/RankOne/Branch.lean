import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Order.IntermediateValue

/-! # Two sides of an implicit branch

Solve for a strength parameter and one spatial coordinate as functions
of the remaining coordinate. Isolation at the original strength makes
the absolute strength change positive on each punctured side, so each
side attains every sufficiently small positive magnitude.
-/

namespace Max.Hypotheses.PolyMax.Strength.RankOne

open Filter Topology Set

set_option autoImplicit false

private theorem both_sides {b : ℝ → ℝ × ℝ} (start : b 0 = 0)
    {P : ℝ × ℝ × ℝ → Prop}
    (near : ∀ᶠ y in 𝓝 (0 : ℝ), ContinuousAt b y ∧ P (y,b y) ∧ ((b y).1 = 0 → y = 0)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (∃ z, 0 < z.1 ∧ |z.2.1| = t ∧ P z) ∧
      (∃ z, z.1 < 0 ∧ |z.2.1| = t ∧ P z) := by
  obtain ⟨r,hr,h⟩ := (nhds_basis_Icc_pos (0 : ℝ)).mem_iff.mp near
  rw [zero_sub,zero_add] at h
  let f (y : ℝ) := |(b y).1|
  have cont : ContinuousOn f (Icc (-r) r) :=
    fun y hy => (h hy).1.fst.abs.continuousWithinAt
  have start' : f 0 = 0 := by simp [f,start]
  have nz (y : ℝ) (hy : y ∈ Icc (-r) r) (ne : y ≠ 0) : 0 < f y :=
    abs_pos.mpr (fun eq => ne ((h hy).2.2 eq))
  have neg := neg_nonpos.mpr hr.le
  have le := neg.trans hr.le
  have right := nz r (right_mem_Icc.mpr le) hr.ne'
  have left := nz (-r) (left_mem_Icc.mpr le) (neg_ne_zero.mpr hr.ne')
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds right),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds left)] with t ht low high
  change 0 < t at ht
  have a : f 0 ≤ t := start'.trans_le ht.le
  have lt : t < f r := low
  have lt' : t < f (-r) := high
  have sub := Icc_subset_Icc neg (le_refl r)
  have sub' := Icc_subset_Icc (le_refl (-r)) hr.le
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc hr.le (cont.mono sub) ⟨a,lt.le⟩
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc' neg (cont.mono sub') ⟨a,lt'.le⟩
  have ne {x} (e : f x = t) : x ≠ 0 := by rintro rfl; exact ht.ne (start'.symm.trans e)
  exact ⟨⟨(u,b u),hu.1.lt_of_ne (ne eu).symm,eu,(h (sub hu)).2.1⟩,
    ⟨(v,b v),hv.2.lt_of_ne (ne ev),ev,(h (sub' hv)).2.1⟩⟩

theorem two_sides {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ × ℝ × ℝ → E} (smooth : ContDiffAt ℝ 1 F 0) (zero : F 0 = 0)
    (reg : (fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible)
    {P : ℝ × ℝ × ℝ → Prop}
    (near : ∀ᶠ z in 𝓝 0, F z = 0 → P z ∧ (z.2.1 = 0 → z.1 = 0)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (∃ z, 0 < z.1 ∧ |z.2.1| = t ∧ P z) ∧
      (∃ z, z.1 < 0 ∧ |z.2.1| = t ∧ P z) := by
  let b := smooth.implicitFunction one_ne_zero reg
  have start : b 0 = 0 := smooth.implicitFunction_apply_self _ _
  have c : ContDiffAt ℝ 1 b 0 := smooth.contDiffAt_implicitFunction _ _
  have lim : Tendsto (fun y => (y,b y)) (𝓝 0) (𝓝 0) := by
    simpa only [start,Prod.mk_zero_zero] using! (tendsto_id.prodMk_nhds c.continuousAt.tendsto)
  apply both_sides start
  filter_upwards [c.eventually (by simp),lim.eventually near,
    smooth.eventually_apply_implicitFunction one_ne_zero reg] with y cy ok hy
  exact ⟨cy.continuousAt,ok (hy.trans zero)⟩

end Max.Hypotheses.PolyMax.Strength.RankOne
