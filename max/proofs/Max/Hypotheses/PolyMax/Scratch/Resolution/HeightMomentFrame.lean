import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartPlane
import Max.Hypotheses.PolyMax.Scratch.Resolution.LiftProject
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Orthogonal frames for relative determinant counts

A weak direction can be made the first coordinate before the signed
sample is tested. This preserves the exact field equation, the tested
transverse gain and each individual relative determinant, even under
orientation reversal.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentFrame

open Electrostatics Conditioned SplitScale BranchCone BranchChartPlane LiftProject
open scoped RealInnerProductSpace InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {B : Space →L[ℝ] Space}

abbrev Frame := Space ≃ₗᵢ[ℝ] Space

def axis : Space := EuclideanSpace.single 0 1

theorem place (unit : ‖e‖ = 1) : ∃ U : Frame, U e = axis := by
  have h : ‖e‖ = ‖axis‖ := by simp [unit,axis]
  exact ⟨_, Submodule.reflection_sub h⟩

theorem root (U : Frame) (h : Equilibrium p q x) : Equilibrium (U ∘ p) q (U x) := by
  refine ⟨fun i => U.injective.ne (h.1 i),?_⟩
  simpa only [field,weight,Function.comp_apply,U.isometry.dist_eq,map_sum,map_smul,
    map_sub,map_zero] using congrArg U h.2

theorem slope_eq (U : Frame) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    slope (U ∘ p) q (U x) = slope p q x := by
  simp only [Conditioned.slope,Function.comp_apply,U.isometry.dist_eq]

theorem gap_eq [NeZero n] (U : Frame) (p : Fin n → Space) (x : Space) :
    gap (U ∘ p) (U x) = gap p x := by
  simp only [gap,Function.comp_apply,U.isometry.dist_eq]

theorem derivative (U : Frame) (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v : Space) :
    fderiv ℝ (field (U ∘ p) q) (U x) (U v) = U (fderiv ℝ (field p q) x v) := by
  rw [fderiv_field (p := U ∘ p) (fun i => U.injective.ne (off i)), fderiv_field off,
    jacobian_apply,jacobian_apply]
  simp only [Function.comp_apply,U.isometry.dist_eq,map_sum,map_smul,map_sub]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_sub, U.inner_map_map,map_sub]

theorem invariant (U : Frame) (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    relative (U ∘ p) q (U x) = relative p q x := by
  rw [relative,relative,slope_eq]
  let F := (fderiv ℝ (field p q) x).toLinearMap
  let G := (fderiv ℝ (field (U ∘ p) q) (U x)).toLinearMap
  have conj : G = U.toLinearEquiv.toLinearMap ∘ₗ F ∘ₗ U.toLinearEquiv.symm.toLinearMap := by
    ext v : 1
    change fderiv ℝ (field (U ∘ p) q) (U x) v = U (F (U.symm v))
    simpa [F] using derivative U off q (U.symm v)
  congr 1
  change LinearMap.det G = LinearMap.det F
  rw [conj,LinearMap.det_conj]

theorem inverse (U : Frame) (off : ∀ i, x ≠ p i) (inv : Inverse p q x e L B) :
    ∃ D, Inverse (U ∘ p) q (U x) (U e) L D := by
  let D := U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (B.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have act (v) : D (U v) = U (B v) := by
    change U (B (U.symm (U v))) = _
    rw [U.symm_apply_apply]
  have proj (v) : perp (U e) (U v) = U (perp e v) := by
    simp only [perp,U.inner_map_map,map_sub,map_smul]
  refine ⟨D,by rw [U.norm_map,inv.unit],by rw [act,inv.zero,map_zero],?_,?_,?_,?_⟩
  · intro v
    obtain ⟨w,rfl⟩ := U.surjective v
    rw [act,U.inner_map_map,inv.ortho]
  · intro v
    obtain ⟨w,rfl⟩ := U.surjective v
    rw [derivative U off,act,inv.left,proj]
  · intro v
    obtain ⟨w,rfl⟩ := U.surjective v
    rw [act,derivative U off,inv.right,proj]
  intro v
  obtain ⟨w,rfl⟩ := U.surjective v
  rw [act,U.norm_map,U.norm_map,slope_eq]
  exact inv.bound _

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentFrame
