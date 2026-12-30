import Max.Hypotheses.PolyMax.Conditioned.Directional.Kelvin
import Max.Hypotheses.PolyMax.Index.Physical.Cleared
import Mathlib.Analysis.Normed.Module.Connected

/-! # Nonvanishing of physical directional suprema

A component zero on a ball vanishes throughout the complement of the
sites. Differentiation of the cleared field at a single active pole
then forces the component itself to be zero.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Electrostatics Index Filter Topology Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {R C : ℝ} {v : Space}

theorem projection_unique (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (off : ∀ i, x ≠ p i) (zero : ∀ᶠ y in 𝓝 x, ⟪v,field p q y⟫ = 0) : v = 0 := by
  let b := innerSL ℝ v
  have an : AnalyticOnNhd ℝ (b ∘ field p q) (range p)ᶜ :=
    fun y hy => (b.analyticAt _).comp (analyticAt_field (fun i e => hy ⟨i,e.symm⟩) q)
  have dim : 1 < Module.rank ℝ Space :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Space])
  have con := ((finite_range p).countable.isPathConnected_compl_of_one_lt_rank dim).isConnected.isPreconnected
  have all := an.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0:ℝ))) con (show x ∈ (range p)ᶜ from
      fun ⟨i,e⟩ => off i e.symm) zero
  have eq : b ∘ cleared p q = fun _ => (0:ℝ) := by
    funext y
    by_cases hy : y ∈ range p
    · obtain ⟨i,rfl⟩ := hy
      simp [cleared_site]
    have id : b (field p q y) = 0 := all hy
    rw [Function.comp_apply,cleared_eq q (fun i e => hy ⟨i,e.symm⟩),map_smul,id,smul_zero]
  obtain ⟨i,hi⟩ := active
  have deriv := b.hasFDerivAt.comp (p i)
    (((contDiff_cleared p q).differentiable (by norm_num)) (p i)).hasFDerivAt
  rw [eq,cleared_deriv_site] at deriv
  have z := DFunLike.congr_fun (deriv.unique (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) (p i))) v
  have nz : factor p (Finset.univ.erase i) (p i) * q i ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero _ (dist_ne_zero.mpr (hp.ne (Finset.mem_erase.mp hj).1.symm))) hi
  change b ((factor p (Finset.univ.erase i) (p i) * q i) • v) = 0 at z
  rw [map_smul,smul_eq_mul] at z
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nz)

/-- The test itself forces a regular equilibrium for distinct active sites. -/
theorem regular (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (root : Equilibrium p q x) (hr : 0 < R)
    (cmp : ∀ v : Space, ∀ y, dist y x ≤ R →
      |⟪v,field p q y⟫| ≤ C * ‖fderiv ℝ (field p q) x v‖) : Nondegenerate p q x := by
  have inj : Function.Injective (fderiv ℝ (field p q) x) := by
    intro u v e
    apply sub_eq_zero.mp
    apply projection_unique hp active root.1
    filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
    have h := cmp (u-v) y (Metric.mem_closedBall.mp hy)
    rwa [map_sub,e,sub_self,norm_zero,mul_zero,abs_nonpos_iff] at h
  exact ⟨root,inj,LinearMap.injective_iff_surjective.mp inj⟩

/-- Symmetry identifies the slope of each output projection. -/
theorem slope_eq (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (b : Space →L[ℝ] ℝ) :
    ∃ v : Space, (∀ z, b z = ⟪v,z⟫) ∧
      ‖b.comp (fderiv ℝ (field p q) x)‖ = ‖fderiv ℝ (field p q) x v‖ := by
  obtain ⟨v,hv⟩ := dual b
  have e (z : Space) : b z = ⟪v,z⟫ := (hv z).symm.trans (real_inner_comm ..)
  refine ⟨v,e,?_⟩
  have eq : b.comp (fderiv ℝ (field p q) x) = innerSL ℝ (fderiv ℝ (field p q) x v) := by
    ext z
    exact (e _).trans (symmetric_fderiv_field off q v z).symm
  rw [eq,innerSL_apply_norm]

end
end Max.Hypotheses.PolyMax.Conditioned.Directional
