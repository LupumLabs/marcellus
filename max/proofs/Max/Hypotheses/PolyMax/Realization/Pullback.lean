import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.PolyMax.SignedBranch
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Regular field zeros under a change of coordinates

At a zero the derivative of a pulled-back gradient is a congruence.
The Jacobian of the chart enters twice, so its orientation is immaterial.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics ContinuousLinearMap

set_option autoImplicit false
noncomputable section

variable {φ T : Space → Space} {a : ℝ} {x : Space}

def pull (φ : Space → Space) (a : ℝ) (T : Space → Space) (x : Space) :=
  a • (fderiv ℝ φ x).adjoint (T (φ x))

private theorem det_adj (L : Space →L[ℝ] Space) : L.adjoint.det = L.det := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  change LinearMap.det L.adjoint.toLinearMap = LinearMap.det L.toLinearMap
  rw [← adjoint_toLinearMap, ← LinearMap.det_toMatrix e.toBasis, LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]

private theorem adj_smooth (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (fun y => (fderiv ℝ φ y).adjoint) x := by
  have hd := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let A : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    { toFun := adjoint
      map_add' := map_add _
      map_smul' := fun c L => by simp
      cont := adjoint.continuous }
  exact A.differentiableAt.comp x hd

theorem pull_regular (hφ : ContDiffAt ℝ 2 φ x) (bij : Function.Bijective (fderiv ℝ φ x))
    (ha : 0 < a) (ht : DifferentiableAt ℝ T (φ x)) (zero : pull φ a T x = 0) :
    T (φ x) = 0 ∧ DifferentiableAt ℝ (pull φ a T) x ∧
      (fderiv ℝ (pull φ a T) x).det =
        (a^3 * (fderiv ℝ φ x).det^2) * (fderiv ℝ T (φ x)).det := by
  have hL : (fderiv ℝ φ x).adjoint.det ≠ 0 :=
    by rw [det_adj]; exact (det_ne_iff_bijective _).mpr bij
  have hz : T (φ x) = 0 := by
    apply ((det_ne_iff_bijective _).mp hL).injective
    rw [map_zero]
    exact (smul_eq_zero.mp zero).resolve_left ha.ne'
  have der := (((adj_smooth hφ).hasFDerivAt.clm_apply
    (ht.hasFDerivAt.comp x (hφ.differentiableAt (by norm_num)).hasFDerivAt)).fun_const_smul a)
  refine ⟨hz, der.differentiableAt, ?_⟩
  simp only [Function.comp_def, hz, map_zero, add_zero] at der
  unfold pull
  rw [der.fderiv]
  change LinearMap.det (a • ((fderiv ℝ φ x).adjoint.toLinearMap ∘ₗ
    (fderiv ℝ T (φ x)).toLinearMap ∘ₗ (fderiv ℝ φ x).toLinearMap)) = _
  rw [LinearMap.det_smul, LinearMap.det_comp, LinearMap.det_comp,
    show Module.finrank ℝ Space = 3 by simp [Space]]
  change a^3 * ((fderiv ℝ φ x).adjoint.det * ((fderiv ℝ T (φ x)).det * (fderiv ℝ φ x).det)) = _
  rw [det_adj]
  ring

end
end Max.Hypotheses.PolyMax.Realization
