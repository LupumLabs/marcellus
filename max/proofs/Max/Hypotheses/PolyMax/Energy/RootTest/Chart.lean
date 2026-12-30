import Max.Hypotheses.PolyMax.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # A dimension bound for the zero set near a nonzero derivative

A nonzero symmetric trace-free endomorphism of three-space has kernel
dimension at most one. Adding the projection onto the kernel gives an
invertible derivative and maps the zero set into that kernel locally.
-/

namespace Max.Hypotheses.PolyMax.Energy.RootTest

open Filter Topology MeasureTheory Set Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {A : Space →L[ℝ] Space} {x : Space}

theorem ker_bound (symm : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (tr : LinearMap.trace ℝ Space A.toLinearMap = 0) (nz : A ≠ 0) :
    finrank ℝ (LinearMap.ker A.toLinearMap) ≤ 1 := by
  have h := A.toLinearMap.finrank_range_add_finrank_ker
  rw [show finrank ℝ Space = 3 by simp [Space]] at h
  by_contra! neg
  have small : finrank ℝ (LinearMap.range A.toLinearMap) ≤ 1 := by omega
  obtain ⟨v, all⟩ := finrank_le_one_iff.mp small
  have line (x : Space) : ∃ c : ℝ, c • v.val = A x := by
    obtain ⟨c, hc⟩ := all (A.toLinearMap.rangeRestrict x)
    exact ⟨c, congrArg Subtype.val hc⟩
  have nv : v.val ≠ 0 := by
    intro hv
    apply nz
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨c, hc⟩ := line y
    simp [← hc, hv]
  let L := ((‖v.val‖^2)⁻¹ : ℝ) • (innerₗ Space v.val).comp A.toLinearMap
  have rep : A.toLinearMap = L.smulRight v.val := by
    apply LinearMap.ext
    intro y
    obtain ⟨c, hc⟩ := line y
    change A y = ((‖v.val‖^2)⁻¹ * ⟪v.val, A y⟫) • v.val
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_comm c,
      inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr nv))]
  rw [rep, LinearMap.trace_smulRight] at tr
  have z : A v.val = 0 := by
    change A.toLinearMap v.val = _
    rw [DFunLike.congr_fun rep v.val, LinearMap.smulRight_apply, tr, zero_smul]
  obtain ⟨y, hy⟩ := v.property
  apply nv
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change A y = v.val at hy
  calc
    _ = ⟪A y, v.val⟫ := by rw [hy]
    _ = 0 := by rw [symm, z, inner_zero_right]

private theorem projection_injective (symm : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) :
    Function.Injective (A + (LinearMap.ker A.toLinearMap).starProjection) := by
  let K := LinearMap.ker A.toLinearMap
  apply (LinearMap.ker_eq_bot (f := (A + K.starProjection).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change A v + K.starProjection v = 0 at hv
  have z : A (K.starProjection v) = 0 := K.starProjection_apply_mem v
  have za : A v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have e := congrArg (fun w : Space => ⟪A v, w⟫) hv
    simpa only [inner_add_right, symm v (K.starProjection v), z, inner_zero_right, add_zero] using e
  rwa [za, zero_add, Submodule.starProjection_eq_self_iff.mpr (show v ∈ K from za)] at hv

theorem chart {f : Space → Space} (hf : HasStrictFDerivAt f A x)
    (symm : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (tr : LinearMap.trace ℝ Space A.toLinearMap = 0) (nz : A ≠ 0) :
    ∃ U ∈ 𝓝 x, dimH (U ∩ {y | f y = 0}) ≤ 1 := by
  let K := LinearMap.ker A.toLinearMap
  let G := fun y => f y + K.starProjection y
  let B := A + K.starProjection
  have inj : Function.Injective B.toLinearMap := projection_injective symm
  let E := ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  have hg : HasStrictFDerivAt G (E : Space →L[ℝ] Space) x :=
    hf.add K.starProjection.hasStrictFDerivAt
  obtain ⟨U, hx, op, app⟩ := hg.approximates_deriv_on_open_nhds
  have anti := app.antilipschitz (E.subsingleton_or_nnnorm_symm_pos.imp id fun h =>
    NNReal.half_lt_self (inv_pos.mpr h).ne')
  let S : Set U := {y | f y.val = 0}
  have eq : U ∩ {y | f y = 0} = Subtype.val '' S := by
    ext y
    exact ⟨fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩, fun ⟨z,hz,e⟩ => e ▸ ⟨z.property,hz⟩⟩
  have sub : U.restrict G '' S ⊆ (K : Set Space) := by
    rintro _ ⟨y, hy, rfl⟩
    change f y.val + K.starProjection y.val ∈ K
    rw [show f y.val = 0 from hy, zero_add]
    exact K.starProjection_apply_mem _
  refine ⟨U, op.mem_nhds hx, ?_⟩
  rw [eq, isometry_subtype_coe.dimH_image]
  refine (anti.le_dimH_image S).trans ((dimH_mono sub).trans ?_)
  have e : (K : Set Space) = Subtype.val '' (univ : Set K) := by simp
  rw [e, isometry_subtype_coe.dimH_image, Real.dimH_univ_eq_finrank]
  exact_mod_cast ker_bound symm tr nz

end
end Max.Hypotheses.PolyMax.Energy.RootTest
