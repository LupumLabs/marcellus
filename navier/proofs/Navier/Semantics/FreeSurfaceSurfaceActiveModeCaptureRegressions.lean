import Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture

/-! Controls for raw cosine normalization, full-mass coupling, both active
directions, phase/sign, zero/nonunit loads, and retained height/shear startup. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions

open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeStateSpaceRegressions FreeSurfaceModeFamilyRegressions
open FreeSurfaceModeKineticRegressions FreeSurfaceModeTraction
open FreeSurfaceModeTractionRegressions
open FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveModeBridge FreeSurfaceSurfaceActiveModeCapture
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def basis (i : Fin 6) : Coeff := Pi.single i 1

theorem raw_cosine_normalization :
    ‖cosine 1‖ ^ 2 = 1 / 2 ∧
      FreeSurfaceHorizontalRealization.height unitX.wavevector (cosine 1) ![0, 0] = 1 ∧
      FreeSurfaceHorizontalRealization.height unitX.wavevector (sine 1) ![0, 0] = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [cosine_norm_sq]
  · rw [height_cosine unitX]
    norm_num [unitX, FreeSurfaceHorizontalRealization.angle]
  · rw [height_sine unitX]
    norm_num [unitX, FreeSurfaceHorizontalRealization.angle]

theorem D_E_coupling :
    (∑ m : Fin 3, inner ℝ (kineticVelocity (basis 3) m) (kineticVelocity (basis 4) m)) = 1 / 15 ∧
      (∑ m : Fin 3, inner ℝ (modalVelocity (basis 3) m) (modalVelocity (basis 4) m)) = 33 / 20 := by
  rw [modal_mass, modal_stiffness]
  norm_num [basis, FreeSurfaceSurfaceActiveMoments.mass, FreeSurfaceSurfaceActiveMoments.stiffness,
    FreeSurfaceSurfaceActiveMoments.cross, Pi.single_apply, Fin.ext_iff]

def diagonalOnly : Coeff := fun i => if i = 4 then 15 / 23 else if i = 5 then 15 / 8 else 0

/-- Dropping D/E coupling leaves an actual nonzero residual on the D test. -/
theorem diagonal_only_fails_projection :
    inner ℝ (normalForce (fun _ => 1) - embedded diagonalOnly) (embedded (basis 3)) = -1 / 23 := by
  rw [inner_sub_left, normalForce_inner, embedded_inner]
  norm_num [diagonalOnly, basis, FreeSurfaceSurfaceActiveWork.work,
    FreeSurfaceSurfaceActiveMoments.mass, FreeSurfaceSurfaceActiveMoments.cross,
    Pi.single_apply, Fin.ext_iff]

theorem actual_full_mass_rates :
    ![projectedCoefficients (fun _ => 1) 3, projectedCoefficients (fun _ => 1) 4,
      projectedCoefficients (fun _ => 1) 5] = ![-210 / 317, 225 / 317, 15 / 8] := by
  have hD : projectedCoefficients (fun _ => 1) 3 = -210 * 1 / 317 :=
    congrArg (fun a : Coeff => a 3) (projectedCoefficients_rates (fun _ => 1))
  have hE : projectedCoefficients (fun _ => 1) 4 = 225 * 1 / 317 :=
    congrArg (fun a : Coeff => a 4) (projectedCoefficients_rates (fun _ => 1))
  have hF : projectedCoefficients (fun _ => 1) 5 = 15 * 1 / 8 :=
    congrArg (fun a : Coeff => a 5) (projectedCoefficients_rates (fun _ => 1))
  funext i
  fin_cases i
  · change projectedCoefficients (fun _ => 1) 3 = -210 / 317
    simpa only [mul_one] using hD
  · change projectedCoefficients (fun _ => 1) 4 = 225 / 317
    simpa only [mul_one] using hE
  · change projectedCoefficients (fun _ => 1) 5 = 15 / 8
    simpa only [mul_one] using hF

theorem both_normal_directions_nonzero :
    projectedForce (fun _ => 1) 0 ≠ 0 ∧ projectedForce (fun _ => 1) 1 ≠ 0 := by
  constructor
  · intro hz
    have h := projectedForce_mode_norm_sq (fun _ => 1) 0
    rw [hz, norm_zero] at h
    norm_num at h
  · intro hz
    have h := projectedForce_mode_norm_sq (fun _ => 1) 1
    rw [hz, norm_zero] at h
    norm_num at h

theorem signed_nonunit_load :
    ‖projectedForce ![2, -3]‖ ^ 2 = 49995 / 5072 ∧
      ‖normalResidual ![2, -3]‖ ^ 2 ≤ 5797 / 5072 := by
  constructor
  · rw [projectedForce_norm_sq]
    norm_num
  · have h := normalResidual_norm_sq_le ![2, -3]
    norm_num at h ⊢
    exact h

theorem opposite_raw_force_changes_D_sign :
    projectedCoefficients (fun _ => -1) 3 = 210 / 317 := by
  have h := congrArg (fun a : Coeff => a 3) (projectedCoefficients_rates (fun _ => -1))
  norm_num at h ⊢
  exact h

theorem zero_load_control : normalForce 0 = 0 ∧ projectedForce 0 = 0 ∧ normalResidual 0 = 0 := by
  have hf := normalForce_norm_sq_le 0
  have hp := projectedForce_norm_sq 0
  norm_num at hf hp
  exact ⟨hf, hp, by rw [normalResidual, hf, hp, sub_self]⟩

theorem sine_cosine_orthogonal (a b : ℝ) : inner ℝ (sine a) (cosine b) = 0 := by
  simp [sine, cosine, PiLp.inner_apply, Fin.sum_univ_two]

/-- A genuine second real phase is orthogonal to this cosine-only normal span. -/
theorem sine_force_no_cosine_capture (c : ℝ) (b : Coeff) (m : Fin 3) :
    inner ℝ (normalKineticInsert nominalPoint (frequency m) (sine c)) (kineticVelocity b m) = 0 := by
  rw [normalKineticInsert, ContinuousLinearMap.adjoint_inner_left, normal_trace,
    sine_cosine_orthogonal]

/-- The actual projected normal acceleration has zero transverse form data. -/
theorem normal_projection_transverse_data_zero (n : Height) (m : Fin 3) (j : Fin 2) :
    (strainCoordinates nominalPoint (frequency m)).symm
      (modalVelocity (projectedCoefficients n) m j) 1 = 0 := by
  change ((strainCoordinates nominalPoint (frequency m)).symm
    (normalization • strainCoordinates nominalPoint (frequency m)
      (rawData (projectedCoefficients n) m j))) 1 = 0
  rw [map_smul, ContinuousLinearEquiv.symm_apply_apply]
  fin_cases j <;> simp [rawData, projected_shearSlope]

theorem nonunit_original_kinetic_bound (v : H nonunitDepthPoint doubleY) :
    ‖normalTrace nonunitDepthPoint doubleY v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 :=
  (nonunit_depth_and_frequency v).1

theorem retained_initial_height :
    (∑ m : Fin 3, ‖stateInclusion nominalPoint (frequency m) (modalForm 0 ![1, 0] m)‖ ^ 2) = 1 := by
  rw [physical_state_energy]
  norm_num [FreeSurfaceSurfaceActiveMoments.mass, FreeSurfaceSurfaceActiveMoments.cross,
    FreeSurfaceSurfaceActiveWork.potential]

theorem retained_shear_work :
    (∑ m : Fin 3, (normalLoad nominalPoint (frequency m) (heightPhase 0 m) (modalVelocity (basis 0) m) +
      transverseLoad nominalPoint (frequency m) (shearPhase (fun _ => 1) m) (modalVelocity (basis 0) m))) = 1 / 2 := by
  rw [physical_modal_work]
  norm_num [basis, FreeSurfaceSurfaceActiveWork.work, Pi.single_apply, Fin.ext_iff]

end
end Navier.Semantics.FreeSurfaceSurfaceActiveModeCaptureRegressions
