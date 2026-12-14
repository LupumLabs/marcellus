import Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge

/-! Full-mass normal-force projection in the actual original kinetic spaces.
Projection equations concern the embedded six-field span. The residual remains
an exact functional on every original V test; shear is not given an H lift. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture

open FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeStateSpaceRegressions FreeSurfaceModeFamilyRegressions
open FreeSurfaceModeKineticRegressions FreeSurfaceModeKineticTrace FreeSurfaceModeTraction
open FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveModeBridge
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

abbrev JointH := PiLp 2 (fun m : Fin 3 => H nominalPoint (frequency m))

def embedded (a : Coeff) : JointH := WithLp.toLp 2 (fun m => kineticVelocity a m)

theorem embedded_inner (a b : Coeff) :
    inner ℝ (embedded a) (embedded b) = FreeSurfaceSurfaceActiveMoments.mass a b := by
  rw [PiLp.inner_apply]
  exact modal_mass a b

def normalForce (n : Height) : JointH :=
  WithLp.toLp 2 (fun m => normalKineticInsert nominalPoint (frequency m) (heightPhase n m))

def projectedCoefficients (n : Height) : Coeff :=
  FreeSurfaceSurfaceActiveWork.linearRate 0 0 n 0

def projectedForce (n : Height) : JointH := embedded (projectedCoefficients n)
def normalResidual (n : Height) : JointH := normalForce n - projectedForce n

theorem inner_cosine (a b : ℝ) : inner ℝ (cosine a) (cosine b) = a * b / 2 := by
  have hc (c : ℝ) : cosine c = c • rawCosine := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [cosine, rawCosine, normalization,
      FreeSurfaceModeTractionRegressions.cosinePhase, mul_comm]
  rw [hc, hc, real_inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, rawCosine_norm_sq]
  ring

theorem normalForce_inner (n : Height) (b : Coeff) :
    inner ℝ (normalForce n) (embedded b) = FreeSurfaceSurfaceActiveWork.work n 0 b := by
  rw [PiLp.inner_apply]
  change (∑ m : Fin 3, inner ℝ
    (normalKineticInsert nominalPoint (frequency m) (heightPhase n m)) (kineticVelocity b m)) = _
  simp_rw [normalKineticInsert, ContinuousLinearMap.adjoint_inner_left, normal_trace]
  simp [heightPhase, inner_cosine, FreeSurfaceSurfaceActiveWork.work, Fin.sum_univ_three]

theorem projectedCoefficients_rates (n : Height) :
    projectedCoefficients n = ![0, 0, 0, -210 * n 0 / 317, 225 * n 0 / 317, 15 * n 1 / 8] := by
  rw [projectedCoefficients, FreeSurfaceSurfaceActiveWork.from_rest_rates]
  funext i
  fin_cases i <;> norm_num [Fin.ext_iff]

theorem projectedForce_inner (n : Height) (b : Coeff) :
    inner ℝ (projectedForce n) (embedded b) = FreeSurfaceSurfaceActiveWork.work n 0 b := by
  rw [projectedForce, embedded_inner]
  have h := FreeSurfaceSurfaceActiveWork.projected_linear_equation 0 b 0 n 0
  simpa [projectedCoefficients, FreeSurfaceSurfaceActiveMoments.stiffness,
    FreeSurfaceSurfaceActiveMoments.cross, FreeSurfaceSurfaceActiveWork.restoringWork] using h

/-- Every embedded six-span test is orthogonal to the actual normal residual. -/
theorem normalResidual_orthogonal (n : Height) (b : Coeff) :
    inner ℝ (normalResidual n) (embedded b) = 0 := by
  rw [normalResidual, inner_sub_left, normalForce_inner, projectedForce_inner, sub_self]

theorem projectedForce_orthogonal (n : Height) :
    inner ℝ (normalResidual n) (projectedForce n) = 0 :=
  normalResidual_orthogonal n (projectedCoefficients n)

/-- Exact residual pairing for arbitrary original tests, beyond the projection span. -/
theorem normalResidual_load (n : Height) (m : Fin 3) (v : V nominalPoint (frequency m)) :
    normalLoad nominalPoint (frequency m) (heightPhase n m) v -
      inner ℝ (projectedForce n m) (inclusion nominalPoint (frequency m) v) =
        inner ℝ (normalResidual n m) (inclusion nominalPoint (frequency m) v) := by
  rw [normalLoad_kinetic_apply]
  change inner ℝ (normalForce n m) _ - inner ℝ (projectedForce n m) _ =
    inner ℝ (normalForce n m - projectedForce n m) _
  rw [inner_sub_left]

theorem projectedForce_norm_sq (n : Height) :
    ‖projectedForce n‖ ^ 2 = 225 * (n 0) ^ 2 / 634 + 15 * (n 1) ^ 2 / 16 := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (projectedForce n) (embedded (projectedCoefficients n)) = _
  rw [projectedForce_inner, FreeSurfaceSurfaceActiveWork.work]
  have hE : projectedCoefficients n 4 = 225 * n 0 / 317 :=
    congrArg (fun a : Coeff => a 4) (projectedCoefficients_rates n)
  have hF : projectedCoefficients n 5 = 15 * n 1 / 8 :=
    congrArg (fun a : Coeff => a 5) (projectedCoefficients_rates n)
  simp only [Pi.zero_apply, zero_mul, zero_div, zero_add]
  rw [hE, hF]
  ring

theorem normalForce_norm_sq_le (n : Height) :
    ‖normalForce n‖ ^ 2 ≤ (n 0) ^ 2 / 2 + (n 1) ^ 2 := by
  have hx := normalKineticInsert_norm_sq_le nominalPoint unitX (cosine (n 0))
  have hy := normalKineticInsert_norm_sq_le nominalPoint doubleY (cosine (n 1))
  rw [unitX_waveNumber, cosine_norm_sq] at hx
  rw [doubleY_waveNumber, cosine_norm_sq] at hy
  norm_num [nominalPoint] at hx hy
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  change ‖normalKineticInsert nominalPoint unitX (cosine (n 0))‖ ^ 2 +
    ‖normalKineticInsert nominalPoint doubleY (cosine (n 1))‖ ^ 2 +
    ‖normalKineticInsert nominalPoint FreeSurfaceSurfaceActiveModeBridge.diagonal (cosine 0)‖ ^ 2 ≤ _
  have zero : cosine 0 = 0 := by
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [cosine]
  rw [zero, map_zero, norm_zero]
  linarith

theorem normalResidual_norm_sq_le (n : Height) :
    ‖normalResidual n‖ ^ 2 ≤ 46 * (n 0) ^ 2 / 317 + (n 1) ^ 2 / 16 := by
  have h := normalForce_norm_sq_le n
  have orthogonal := projectedForce_orthogonal n
  have pair : inner ℝ (normalForce n) (projectedForce n) = ‖projectedForce n‖ ^ 2 := by
    simpa only [normalResidual, inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] using orthogonal
  rw [normalResidual, norm_sub_sq_real, pair, projectedForce_norm_sq]
  linarith

theorem raw_unit_capture : ‖projectedForce (fun _ => 1)‖ ^ 2 = 6555 / 5072 := by
  rw [projectedForce_norm_sq]
  norm_num

theorem raw_unit_normal_bound : ‖normalForce (fun _ => 1)‖ ^ 2 ≤ 3 / 2 := by
  have h := normalForce_norm_sq_le (fun _ => 1)
  norm_num at h ⊢
  exact h

theorem raw_unit_residual_bound : ‖normalResidual (fun _ => 1)‖ ^ 2 ≤ 1053 / 5072 := by
  have h := normalResidual_norm_sq_le (fun _ => 1)
  norm_num at h ⊢
  exact h

theorem raw_unit_full_mass_orthogonality :
    inner ℝ (normalResidual (fun _ => 1)) (projectedForce (fun _ => 1)) = 0 :=
  projectedForce_orthogonal _

theorem inner_sine (a b : ℝ) : inner ℝ (sine a) (sine b) = a * b / 2 := by
  have hs (c : ℝ) : sine c = phaseTurn (cosine (-c)) := by
    rw [phaseTurn_eq_rotate, rotate_cosine, neg_neg]
  rw [hs, hs, phaseTurn_inner, inner_cosine]
  ring

theorem transverse_trace (a : Coeff) (m : Fin 3) :
    transverseVelocityTrace nominalPoint (frequency m) (modalVelocity a m) =
      sine (waveNumber (frequency m) * ![a 0, a 1, a 2] m) := by
  have index : a (m.castAdd 3) = ![a 0, a 1, a 2] m := by
    fin_cases m <;> rfl
  apply PiLp.ext
  intro j
  rw [transverseVelocityTrace_apply]
  change FreeSurfacePrimitive.trace
    (((strainCoordinates nominalPoint (frequency m)).symm
      (normalization • strainCoordinates nominalPoint (frequency m) (rawData a m j))) 1) = _
  rw [map_smul, ContinuousLinearEquiv.symm_apply_apply]
  fin_cases j <;>
    simp [rawData, shearSlope, sine, FreeSurfaceSurfaceActiveModeBridgePolynomial.trace_monomial, index]

def shearPhase (s : FreeSurfaceSurfaceActiveWork.Shear) (m : Fin 3) : PhaseVector :=
  sine (waveNumber (frequency m) * s m)

theorem normalVelocity_trace (a : Coeff) (m : Fin 3) :
    normalVelocityTrace nominalPoint (frequency m) (modalVelocity a m) =
      cosine (![a 4, a 5, 0] m) := normal_trace a m

/-- Full physical boundary work uses original V-dual transverse shear loads. -/
theorem physical_modal_work (n : Height) (s : FreeSurfaceSurfaceActiveWork.Shear) (b : Coeff) :
    (∑ m : Fin 3,
      (normalLoad nominalPoint (frequency m) (heightPhase n m) (modalVelocity b m) +
      transverseLoad nominalPoint (frequency m) (shearPhase s m) (modalVelocity b m))) =
        FreeSurfaceSurfaceActiveWork.work n s b := by
  simp_rw [normalLoad_apply, normalVelocity_trace,
    transverseLoad_apply, transverse_trace]
  simp only [heightPhase, shearPhase, inner_cosine, inner_sine, Fin.sum_univ_three,
    frequency, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num [FreeSurfaceSurfaceActiveWork.work, unitX_waveNumber, doubleY_waveNumber]
  ring_nf
  rw [diagonal_waveNumber_sq]
  ring

theorem physical_modal_restoring (z : Height) (b : Coeff) :
    (∑ m : Fin 3, restoringWeight nominalPoint (frequency m) *
      inner ℝ (heightPhase z m) (normalTrace nominalPoint (frequency m) (kineticVelocity b m))) =
        FreeSurfaceSurfaceActiveWork.restoringWork z b := by
  simp_rw [normal_trace]
  simp only [heightPhase, inner_cosine, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num [frequency, restoringWeight, nominalPoint, unitX_waveNumber,
    doubleY_waveNumber, FreeSurfaceSurfaceActiveWork.restoringWork]
  ring

theorem physical_state_energy (a : Coeff) (z : Height) :
    (∑ m : Fin 3, ‖stateInclusion nominalPoint (frequency m) (modalForm a z m)‖ ^ 2) =
      FreeSurfaceSurfaceActiveMoments.mass a a + 2 * FreeSurfaceSurfaceActiveWork.potential z := by
  have kinetic : (∑ m : Fin 3, ‖kineticVelocity a m‖ ^ 2) = FreeSurfaceSurfaceActiveMoments.mass a a := by
    simpa only [real_inner_self_eq_norm_sq] using modal_mass a a
  simp_rw [modalForm_state, encodeState_norm_sq]
  rw [Finset.sum_add_distrib, kinetic]
  congr 1
  simp only [heightPhase, cosine_norm_sq, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num [frequency, restoringWeight, nominalPoint, unitX_waveNumber,
    doubleY_waveNumber, FreeSurfaceSurfaceActiveWork.potential]
  ring

def heightPhaseLinear (m : Fin 3) : Height →ₗ[ℝ] PhaseVector where
  toFun z := heightPhase z m
  map_add' z w := by
    apply PiLp.ext
    intro j
    fin_cases m <;> fin_cases j <;> simp [heightPhase, cosine, mul_add]
  map_smul' c z := by
    apply PiLp.ext
    intro j
    fin_cases m <;> fin_cases j <;> simp [heightPhase, cosine, mul_left_comm]

def modalFormLinear (m : Fin 3) : (Coeff × Height) →ₗ[ℝ] W nominalPoint (frequency m) where
  toFun az := modalForm az.1 az.2 m
  map_add' az bw := by
    apply form_ext nominalPoint (frequency m)
    · exact (modalVelocityLinear m).map_add az.1 bw.1
    · change heightScale nominalPoint (frequency m) • heightPhase (az.2 + bw.2) m =
        heightScale nominalPoint (frequency m) • heightPhase az.2 m +
          heightScale nominalPoint (frequency m) • heightPhase bw.2 m
      rw [show heightPhase (az.2 + bw.2) m = heightPhase az.2 m + heightPhase bw.2 m from
        (heightPhaseLinear m).map_add az.2 bw.2, smul_add]
  map_smul' c az := by
    apply form_ext nominalPoint (frequency m)
    · exact (modalVelocityLinear m).map_smul c az.1
    · change heightScale nominalPoint (frequency m) • heightPhase (c • az.2) m =
        c • (heightScale nominalPoint (frequency m) • heightPhase az.2 m)
      rw [show heightPhase (c • az.2) m = c • heightPhase az.2 m from
        (heightPhaseLinear m).map_smul c az.2, smul_comm]

def modalFormCLM (m : Fin 3) : (Coeff × Height) →L[ℝ] W nominalPoint (frequency m) :=
  (modalFormLinear m).toContinuousLinearMap

theorem modalFormCLM_apply (m : Fin 3) (a : Coeff) (z : Height) :
    modalFormCLM m (a, z) = modalForm a z m := rfl

theorem projected_curvature (n : Height) (m : Fin 3) :
    curvature (projectedCoefficients n) m =
      ![(870 * n 0 / 317) • FreeSurfaceSurfaceActiveModeBridgePolynomial.monomial 0 +
          (-1260 * n 0 / 317) • FreeSurfaceSurfaceActiveModeBridgePolynomial.monomial 1,
        (15 * n 1 / 4) • FreeSurfaceSurfaceActiveModeBridgePolynomial.monomial 0, 0] m := by
  have hD : projectedCoefficients n 3 = -210 * n 0 / 317 :=
    congrArg (fun a : Coeff => a 3) (projectedCoefficients_rates n)
  have hE : projectedCoefficients n 4 = 225 * n 0 / 317 :=
    congrArg (fun a : Coeff => a 4) (projectedCoefficients_rates n)
  have hF : projectedCoefficients n 5 = 15 * n 1 / 8 :=
    congrArg (fun a : Coeff => a 5) (projectedCoefficients_rates n)
  fin_cases m <;> simp only [curvature, Matrix.cons_val_zero', Matrix.cons_val_succ',
    hD, hE, hF] <;> module

theorem projected_shearSlope (n : Height) (m : Fin 3) :
    shearSlope (projectedCoefficients n) m = 0 := by
  have hz (i : Fin 3) : projectedCoefficients n (i.castAdd 3) = 0 := by
    rw [projectedCoefficients_rates]
    fin_cases i <;> rfl
  rw [shearSlope, hz, mul_zero, zero_smul]

theorem projectedForce_mode_norm_sq (n : Height) (m : Fin 3) :
    ‖projectedForce n m‖ ^ 2 = ![225 * (n 0) ^ 2 / 634, 15 * (n 1) ^ 2 / 16, 0] m := by
  change ‖kineticVelocity (projectedCoefficients n) m‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, kinetic_inner]
  simp only [projected_curvature, projected_shearSlope, normalization_sq]
  fin_cases m <;>
    simp only [Matrix.cons_val_zero', Matrix.cons_val_succ',
      map_add, map_smul, map_zero, FreeSurfaceSurfaceActiveModeBridgePolynomial.K_monomial,
      inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      inner_zero_right, FreeSurfaceSurfaceActiveModeBridgePolynomial.inner_monomial,
      smul_smul]
  all_goals norm_num [frequency, unitX_waveNumber, doubleY_waveNumber]
  all_goals ring

theorem normalForce_mode_inner (n : Height) (m : Fin 3) :
    inner ℝ (normalForce n m) (projectedForce n m) =
      ![225 * (n 0) ^ 2 / 634, 15 * (n 1) ^ 2 / 16, 0] m := by
  change inner ℝ (normalKineticInsert nominalPoint (frequency m) (heightPhase n m))
    (kineticVelocity (projectedCoefficients n) m) = _
  rw [normalKineticInsert, ContinuousLinearMap.adjoint_inner_left, normal_trace]
  simp only [heightPhase, inner_cosine]
  have hE : projectedCoefficients n 4 = 225 * n 0 / 317 :=
    congrArg (fun a : Coeff => a 4) (projectedCoefficients_rates n)
  have hF : projectedCoefficients n 5 = 15 * n 1 / 8 :=
    congrArg (fun a : Coeff => a 5) (projectedCoefficients_rates n)
  rw [hE, hF]
  fin_cases m <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> ring

theorem normalResidual_mode_orthogonal (n : Height) (m : Fin 3) :
    inner ℝ (normalResidual n m) (projectedForce n m) = 0 := by
  change inner ℝ (normalForce n m - projectedForce n m) (projectedForce n m) = 0
  rw [inner_sub_left, normalForce_mode_inner, real_inner_self_eq_norm_sq,
    projectedForce_mode_norm_sq, sub_self]

theorem normalResidual_mode_norm_sq_le (n : Height) (m : Fin 3) :
    ‖normalResidual n m‖ ^ 2 ≤ ![46 * (n 0) ^ 2 / 317, (n 1) ^ 2 / 16, 0] m := by
  have orthogonal := normalResidual_mode_orthogonal n m
  have bound := normal_projection_residual_norm_sq_le nominalPoint (frequency m)
    (heightPhase n m) (projectedForce n m) orthogonal
  calc
    ‖normalResidual n m‖ ^ 2 ≤ waveNumber (frequency m) / nominalPoint.1.density *
        ‖heightPhase n m‖ ^ 2 - ‖projectedForce n m‖ ^ 2 := bound
    _ = _ := by
      rw [projectedForce_mode_norm_sq]
      simp only [heightPhase, cosine_norm_sq]
      fin_cases m <;> norm_num [frequency, unitX_waveNumber, doubleY_waveNumber, nominalPoint] <;> ring

theorem raw_unit_mode_residual_bounds :
    ‖normalResidual (fun _ => 1) 0‖ ≤ 2 / 5 ∧
      ‖normalResidual (fun _ => 1) 1‖ ≤ 1 / 4 ∧ normalResidual (fun _ => 1) 2 = 0 := by
  have hx := normalResidual_mode_norm_sq_le (fun _ => 1) 0
  have hy := normalResidual_mode_norm_sq_le (fun _ => 1) 1
  have hz := normalResidual_mode_norm_sq_le (fun _ => 1) 2
  norm_num [Matrix.cons_val_two] at hx hy hz
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [norm_nonneg (normalResidual (fun _ => 1) 0)]
  · nlinarith [norm_nonneg (normalResidual (fun _ => 1) 1)]
  · exact hz

end
end Navier.Semantics.FreeSurfaceSurfaceActiveModeCapture
