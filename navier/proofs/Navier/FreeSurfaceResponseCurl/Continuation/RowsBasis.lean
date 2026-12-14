import Navier.FreeSurfaceResponseCurl.Continuation.LinearStage

/-! Pairing each rational native matrix entry with its physical test. The
kinematic row has the restoring weight only in the physical dual form. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters rational_polynomialL2)
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeTraction FreeSurfaceVertical FreeSurfacePolynomialDenotation
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

private theorem zero_profile :
    zeroProfile.profile.valueL2 = 0 ∧ zeroProfile.profile.slopeL2 = 0 ∧
      zeroProfile.profile.secondL2 = 0 ∧ zeroProfile.profile.top = 0 := by
  have zero : polynomialL2 (0 : Polynomial ℚ) = 0 := rational_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [ClampedPolynomial.valueL2, zeroProfile] using zero
  · simpa only [ClampedPolynomial.slopeL2, zeroProfile, Polynomial.derivative_zero] using zero
  · simpa only [ClampedPolynomial.secondL2, zeroProfile, Polynomial.derivative_zero] using zero
  · simp [zeroProfile, Profile.top, ClampedPolynomial.profile, realPolynomial]

private theorem phaseMass (p : Parameters) (k : Frequency) (w b z d : Profile) (a ph : Fin 2) :
    inner ℝ (inclusion p.semanticPoint k (phaseVelocity p k w b a))
        (inclusion p.semanticPoint k (phaseVelocity p k z d ph)) =
      if a = ph then poloidalMass p k w z + transverseMass p k b d else 0 := by
  have coord (v : V p.semanticPoint k) (i : Fin 2) :
      inclusion p.semanticPoint k v i = scalarInclusion p.semanticPoint k (v i) := rfl
  rw [PiLp.inner_apply]
  fin_cases a <;> fin_cases ph <;>
    simp [Fin.sum_univ_two, coord, phaseVelocity]
  all_goals simpa using scalar_mass p k w b z d

private theorem phaseStrain (p : Parameters) (k : Frequency) (w b z d : Profile) (a ph : Fin 2) :
    inner ℝ (phaseVelocity p k w b a) (phaseVelocity p k z d ph) =
      if a = ph then poloidalStrain p k w z + transverseStrain p k b d else 0 := by
  rw [PiLp.inner_apply]
  fin_cases a <;> fin_cases ph <;>
    simp [Fin.sum_univ_two, phaseVelocity]
  all_goals simpa using scalar_strain p k w b z d

private theorem phaseInner (a ph : Fin 2) :
    inner ℝ (phaseUnit a) (phaseUnit ph) = if a = ph then 1 else 0 := by
  fin_cases a <;> fin_cases ph <;> simp [PiLp.inner_apply, phaseUnit]

private theorem basisP (p : Parameters) (k : Frequency) (i : Fin 8) (ph : Fin 2) :
    basisForm p k (poloidalRow i) ph =
      encodeForm p.semanticPoint k (phaseVelocity p k (poloidal i).profile zeroProfile.profile ph) 0 := by
  simp [basisForm, poloidalRow, i.isLt]

private theorem basisT (p : Parameters) (k : Frequency) (i : Fin 8) (ph : Fin 2) :
    basisForm p k (transverseRow i) ph =
      encodeForm p.semanticPoint k (phaseVelocity p k zeroProfile.profile (transversePotential i).profile ph) 0 := by
  simp [basisForm, transverseRow, show ¬ 8 + i.val < 8 by omega, show 8 + i.val < 16 by omega]

private theorem basisH (p : Parameters) (k : Frequency) (ph : Fin 2) :
    basisForm p k heightRow ph = encodeForm p.semanticPoint k 0 (phaseUnit ph) := rfl

private theorem scaleP (p : Parameters) (k : Frequency) (i : Fin 8) : rowScale p k (poloidalRow i) = 1 := by
  simp [rowScale, poloidalRow, show i.val ≠ 16 by omega]

private theorem scaleT (p : Parameters) (k : Frequency) (i : Fin 8) : rowScale p k (transverseRow i) = 1 := by
  simp [rowScale, transverseRow, show 8 + i.val ≠ 16 by omega]

private theorem scaleH (p : Parameters) (k : Frequency) : rowScale p k heightRow = p.restoring k := rfl

theorem nativeMass_basis (r : RationalParameters) (k : Frequency) (trial test : Fin 17) (a ph : Fin 2) :
    pivot r.parameters.semanticPoint k
      (stateInclusion r.parameters.semanticPoint k (basisForm r.parameters k trial a))
      (basisForm r.parameters k test ph) =
    if a = ph then rowScale r.parameters k test * (massQ r k trial test : ℝ) else 0 := by
  rw [pivot_apply]
  rcases row_cases trial with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;>
    rcases row_cases test with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  all_goals
    simp only [basisP, basisT, basisH, scaleP, scaleT, scaleH, stateInclusion_encodeForm, encodeState_inner,
      phaseMass, phaseInner, massQ, rowKind_poloidal, rowKind_transverse, rowKind_height,
      poloidalMassQ_cast, transverseMassQ_cast, massEntry_meaning, transverseMassEntry_meaning,
      (r.parameters.coefficient_adapter k).2.2.2.2.2]
    split_ifs <;>
      simp [poloidalMass, transverseMass, zero_profile.1, zero_profile.2.1]

private theorem coupled_encode (p : Parameters) (k : Frequency) (v w : V p.semanticPoint k)
    (eta xi : PhaseVector) :
    coupledForm p.semanticPoint k (encodeForm p.semanticPoint k v eta) (encodeForm p.semanticPoint k w xi) =
      inner ℝ v w + p.restoring k * (inner ℝ eta (normalVelocityTrace p.semanticPoint k w) -
        inner ℝ (normalVelocityTrace p.semanticPoint k v) xi) := by
  simp only [coupledForm_apply, encodeForm_velocity, encodeForm_heightEnergy, energyNormalTrace_apply,
    normalVelocityTrace_inclusion, real_inner_smul_left, inner_smul_right]
  rw [← (p.coefficient_adapter k).2.2.2.2.2, ← heightScale_sq]
  ring

theorem nativeSpatial_basis (r : RationalParameters) (k : Frequency) (trial test : Fin 17) (a ph : Fin 2) :
    coupledForm r.parameters.semanticPoint k (basisForm r.parameters k trial a) (basisForm r.parameters k test ph) =
    if a = ph then rowScale r.parameters k test * (spatialQ r k trial test : ℝ) else 0 := by
  rcases row_cases trial with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;>
    rcases row_cases test with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  all_goals
    simp only [basisP, basisT, basisH, scaleP, scaleT, scaleH, coupled_encode, phaseStrain,
      OriginalLoad.phaseVelocity_normal_trace, spatialQ, rowKind_poloidal, rowKind_transverse,
      rowKind_height, poloidalStrainQ_cast, transverseStrainQ_cast, strainEntry_meaning,
      transverseStrainEntry_meaning, Rat.cast_mul, Rat.cast_neg, r.restoring_cast, poloidalTop_cast,
      real_inner_smul_left, inner_smul_right, phaseInner]
    split_ifs <;>
      simp [poloidalStrain, transverseStrain, zero_profile.1, zero_profile.2.1,
        zero_profile.2.2.1, zero_profile.2.2.2, mul_comm]

theorem nativeForce_basis (r : RationalParameters) (k : Frequency) (load : TractionQ)
    (test : Fin 17) (ph : Fin 2) :
    OriginalLoad.physical r.parameters k load.realLoad
      (formVelocity r.parameters.semanticPoint k (basisForm r.parameters k test ph)) =
    rowScale r.parameters k test * (forceQ r k load test ph : ℝ) := by
  rcases row_cases test with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · simp [basisP, scaleP, forceQ, poloidalForceQ_cast, encodeForm_velocity,
      OriginalLoad.poloidal_basis_action]
  · simp [basisT, scaleT, forceQ, transverseForceQ_cast, encodeForm_velocity,
      OriginalLoad.transverse_basis_action]
  · simp [basisH, forceQ, encodeForm_velocity]

end
end Navier.FreeSurfaceResponseCurl.Continuation
