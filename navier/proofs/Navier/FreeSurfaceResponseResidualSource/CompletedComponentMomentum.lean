import Navier.FreeSurfaceResponse.ResidualCharge

/-! The momentum functional acts on the entire original modal velocity space.
Zero-height pullback removes the kinematic term by exact evaluation; it does
not discard a term from the full residual majorant. -/

namespace Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum

open Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction
open Navier.FreeSurfaceResponse ResidualPath ResidualDualBound ResidualMoments
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def zeroHeight (p : Point) (k : Frequency) : V p k →L[ℝ] W p k :=
  (PiLp.continuousLinearEquiv 2 ℝ (FormComponent p k)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun | false => ContinuousLinearMap.id ℝ (V p k) | true => 0))

theorem zeroHeight_apply (p : Point) (k : Frequency) (test : V p k) :
    zeroHeight p k test = encodeForm p k test 0 := by
  apply PiLp.ext
  intro phase
  cases phase <;> simp [zeroHeight, encodeForm, energyForm]

theorem zeroHeight_norm (p : Point) (k : Frequency) (test : V p k) :
    ‖encodeForm p k test 0‖ = ‖test‖ := by
  have square := encodeForm_norm_sq p k test 0
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at square
  nlinarith [norm_nonneg (encodeForm p k test 0), norm_nonneg test]

theorem momentumInsert_norm (p : Point) (k : Frequency) (residual : StrongDual ℝ (V p k)) :
    ‖momentumInsert p k residual‖ = ‖residual‖ := by
  apply le_antisymm (momentumInsert_norm_le p k residual)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro test
  have bound := (momentumInsert p k residual).le_opNorm (encodeForm p k test 0)
  simpa only [momentumInsert_apply, encodeForm_velocity, zeroHeight_norm] using bound

def physicalMomentum (p : Parameters) (k : Frequency)
    (w potential rate potentialRate : Fin 2 → Profile) (heightRate eta : PhaseVector)
    (load : OriginalLoad.Load) : StrongDual ℝ (V p.semanticPoint k) :=
  (ResidualCharge.physicalResidual p k w potential rate potentialRate heightRate eta load).comp
    (zeroHeight p.semanticPoint k)

theorem physicalMomentum_apply (p : Parameters) (k : Frequency)
    (w potential rate potentialRate : Fin 2 → Profile) (heightRate eta : PhaseVector)
    (load : OriginalLoad.Load) (test : V p.semanticPoint k) :
    physicalMomentum p k w potential rate potentialRate heightRate eta load test =
      momentumResidual p.semanticPoint k (modalVelocity p k rate potentialRate)
        (modalVelocity p k w potential) eta (OriginalLoad.physical p k load) test := by
  rw [physicalMomentum, ContinuousLinearMap.comp_apply, zeroHeight_apply,
    ResidualCharge.physicalResidual, residual_split]
  simp only [inner_zero_right, mul_zero, add_zero]

theorem momentum_path_apply (p : Parameters) (k : Frequency)
    (w potential rate potentialRate : Fin 3 → Fin 2 → Profile)
    (heightRate eta : Fin 3 → PhaseVector) (load : Fin 3 → OriginalLoad.Load)
    (theta : ℝ) (test : V p.semanticPoint k) :
    path (fun i => physicalMomentum p k (w i) (potential i) (rate i) (potentialRate i)
      (heightRate i) (eta i) (load i)) theta test =
    path (fun i => ResidualCharge.physicalResidual p k (w i) (potential i) (rate i) (potentialRate i)
      (heightRate i) (eta i) (load i)) theta (encodeForm p.semanticPoint k test 0) := by
  simp only [path, sum_apply, smul_apply, physicalMomentum,
    ContinuousLinearMap.comp_apply, zeroHeight_apply]

theorem momentum_path_representation (p : Parameters) (k : Frequency)
    (w potential rate potentialRate : Fin 3 → Fin 2 → Profile)
    (heightRate eta : Fin 3 → PhaseVector) (load : Fin 3 → OriginalLoad.Load)
    (theta : ℝ) (f g : Fin 2 → L2) :
    path (fun i => physicalMomentum p k (w i) (potential i) (rate i) (potentialRate i)
      (heightRate i) (eta i) (load i)) theta (primitiveTest p k f g) =
      inner ℝ (path (fun i => poloidalFields p k (w i) (rate i) (eta i) (load i)) theta)
        (WithLp.toLp 2 f) +
      inner ℝ (path (fun i => transverseFields p k (potential i) (potentialRate i) (load i)) theta)
        (WithLp.toLp 2 g) := by
  rw [momentum_path_apply, ResidualCharge.physical_path_representation]
  simp only [inner_zero_right, mul_zero, add_zero]

theorem momentum_path_integral_bound (p : Parameters) (k : Frequency)
    (dt : ℝ) (positive : 0 < dt)
    (w potential rate potentialRate : Fin 3 → Fin 2 → Profile)
    (heightRate eta : Fin 3 → PhaseVector) (load : Fin 3 → OriginalLoad.Load) :
    (∫ time in (0 : ℝ)..dt,
      ‖path (fun i => physicalMomentum p k (w i) (potential i) (rate i) (potentialRate i)
        (heightRate i) (eta i) (load i)) (time / dt)‖^2) ≤
      dt * (poloidalFactor p k * gram (fun i => poloidalFields p k (w i) (rate i) (eta i) (load i)) +
        transverseFactor p k * gram (fun i => transverseFields p k (potential i) (potentialRate i) (load i))) := by
  let residual := fun theta => momentumInsert p.semanticPoint k
    (path (fun i => physicalMomentum p k (w i) (potential i) (rate i) (potentialRate i)
      (heightRate i) (eta i) (load i)) theta)
  have bound := ResidualCharge.integrated_bound p k dt positive residual
    ((momentumInsert p.semanticPoint k).continuous.comp (path_continuous _))
    (fun i => poloidalFields p k (w i) (rate i) (eta i) (load i))
    (fun i => transverseFields p k (potential i) (potentialRate i) (load i)) (fun _ => 0) (by
      intro theta
      apply norm_square_le_of_representation
      intro f g xi
      rw [momentumInsert_apply, encodeForm_velocity, momentum_path_representation]
      simp [path])
  have zeroGram : gram (fun _ : Fin 3 => (0 : PhaseVector)) = 0 := by simp [gram]
  simpa only [residual, momentumInsert_norm, ResidualCharge.charge, zeroGram, mul_zero, add_zero] using bound

end
end Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum
