import Max.Hypotheses.PolyMax.Energy.RootTest.Chart
import Max.Hypotheses.PolyMax.Splitting.SingularAxis
import Max.Hypotheses.PolyMax.Splitting.Leading
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Singular axes under a linear constraint

A nontrivial harmonic gradient cannot have two independent normals
to its image. At a singular direction, the next principal field
already has that direction as a normal.
-/

namespace Max.Hypotheses.PolyMax.CircleSites

open Filter Topology Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H K : Space → Space} {x v w d m : Space} {k l : ℕ}

theorem next_principal (a : Principal f x H k) (zero : H v = 0) :
    ∃ K l, Principal H v K l := by
  have nonzero : ∃ᶠ y in 𝓝 v, H y ≠ 0 := by
    by_contra! hz
    have ha : AnalyticOnNhd ℝ H univ := fun y _ => a.analytic y
    obtain ⟨y,hy⟩ := a.nontrivial
    exact hy (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (mem_univ v) hz (mem_univ y))
  exact exists_principal (a.analytic v) zero nonzero
    (Eventually.of_forall a.symm) (Eventually.of_forall a.trace)

private theorem kills (a : Principal f x H k) (perp : ∀ z, ⟪m,H z⟫ = 0) (y : Space) :
    fderiv ℝ H y m = 0 := by
  have h := (innerSL ℝ m).hasFDerivAt.comp y (a.analytic y).differentiableAt.hasFDerivAt
  rw [show (innerSL ℝ m) ∘ H = (fun _ => (0 : ℝ)) from funext perp] at h
  have eq := h.unique (hasFDerivAt_const (0 : ℝ) y)
  apply ext_inner_right ℝ
  intro z
  rw [a.symm,inner_zero_left]
  exact DFunLike.congr_fun eq z

theorem normal_zero (a : Principal f x H k) (perp : ∀ z, ⟪m,H z⟫ = 0) : H m = 0 := by
  have h := kills a perp m
  rw [a.euler] at h
  exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast a.pos.ne')

private theorem unique_normal (a : Principal f x H k) (hv : v ≠ 0)
    (first : ∀ z, ⟪v,H z⟫ = 0) (second : ∀ z, ⟪w,H z⟫ = 0)
    (orth : ⟪w,v⟫ = 0) : w = 0 := by
  obtain ⟨y,hy⟩ := a.nontrivial
  let D := fderiv ℝ H y
  have nz : D ≠ 0 := by
    intro h
    have none : D y = 0 := by rw [h,zero_apply]
    rw [show D y = _ from a.euler y] at none
    exact smul_ne_zero (by exact_mod_cast a.pos.ne' : (k : ℝ) ≠ 0) hy none
  have small := Energy.RootTest.ker_bound (a.symm y) (a.trace y) nz
  have sub : ℝ ∙ v ≤ LinearMap.ker D.toLinearMap :=
    Submodule.span_le.mpr (singleton_subset_iff.mpr (kills a first y))
  have eq := Submodule.eq_of_le_of_finrank_le sub
    (by rw [finrank_span_singleton hv]; exact small)
  have mem : w ∈ ℝ ∙ v := by rw [eq]; exact kills a second y
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp mem
  rw [real_inner_smul_left] at orth
  rw [(mul_eq_zero.mp orth).resolve_right (inner_self_ne_zero.mpr hv),zero_smul]

theorem singular_normal (a : Principal f x H k) (b : Principal H v K l)
    (hv : v ≠ 0) (second : ∀ z, ⟪w,K z⟫ = 0) (orth : ⟪w,v⟫ = 0) : w = 0 :=
  unique_normal b hv (fun z => (real_inner_comm ..).trans (a.horizontal b z)) second orth

/-- A principal field with image in a plane cannot vanish on any
nonzero vector of that plane. -/
theorem nonzero_in_plane (a : Principal f x H k) (perp : ∀ z, ⟪m,H z⟫ = 0)
    (hm : m ≠ 0) (hv : v ≠ 0) (orth : ⟪m,v⟫ = 0) : H v ≠ 0 := by
  intro zero
  obtain ⟨K,l,b⟩ := next_principal a zero
  apply hm
  refine singular_normal a b hv (fun z => ?_) orth
  apply tendsto_nhds_unique ((tendsto_const_nhds (x := m)).inner (b.rescale z))
  simpa only [real_inner_smul_right,perp,mul_zero] using!
    (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ)))

end
end Max.Hypotheses.PolyMax.CircleSites
