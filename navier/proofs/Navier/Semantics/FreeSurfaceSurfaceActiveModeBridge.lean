import Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial
import Navier.Semantics.FreeSurfaceSurfaceActiveHistory
import Navier.Semantics.FreeSurfaceModeKineticRegressions
import Navier.Semantics.FreeSurfaceHorizontalRealization

/-! The actual six Cartesian fields in the original modal form and energy spaces.
The sine transverse coordinates and cosine poloidal coordinates are retained as
the two real phases of each original nonzero mode. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge

open Set MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceModeFamily
open FreeSurfaceModeStateSpace FreeSurfaceModeStateSpaceRegressions
open FreeSurfaceModeFamilyRegressions FreeSurfaceModeKineticRegressions
open FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveModeBridgePolynomial
open FreeSurfaceCellCertificate
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def diagonal : Frequency := ⟨![1, 2], by
  intro h
  have h0 := congrFun h 0
  norm_num at h0⟩

def frequency (m : Fin 3) : Frequency := ![unitX, doubleY, diagonal] m

theorem diagonal_waveNumber_sq : waveNumber diagonal ^ 2 = 5 := by
  rw [waveNumber_sq]
  norm_num [waveSquare, diagonal]

theorem diagonal_waveNumber_four : waveNumber diagonal ^ 4 = 25 := by
  calc
    _ = (waveNumber diagonal ^ 2) ^ 2 := by ring
    _ = _ := by rw [diagonal_waveNumber_sq]; norm_num

theorem frequency_waveNumber_sq (m : Fin 3) :
    waveNumber (frequency m) ^ 2 = ![(1 : ℝ), 4, 5] m := by
  fin_cases m <;> norm_num [frequency, unitX_waveNumber, doubleY_waveNumber, diagonal_waveNumber_sq]

def normalization : ℝ := (Real.sqrt 2)⁻¹

theorem normalization_sq : normalization ^ 2 = 1 / 2 := by
  rw [normalization, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem sqrt_mul_normalization : Real.sqrt 2 * normalization = 1 :=
  mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))

def cosine (c : ℝ) : PhaseVector := WithLp.toLp 2 ![normalization * c, 0]
def sine (c : ℝ) : PhaseVector := WithLp.toLp 2 ![0, normalization * c]

theorem cosine_one : cosine 1 = rawCosine := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [cosine, rawCosine, normalization, FreeSurfaceModeTractionRegressions.cosinePhase]

theorem cosine_norm_sq (c : ℝ) : ‖cosine c‖ ^ 2 = c ^ 2 / 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [cosine, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, mul_pow, normalization_sq]
  ring

/-- Raw second vertical derivative; normalization is applied to both phases below. -/
def curvature (a : Coeff) (m : Fin 3) : L2 :=
  ![(2 * a 4 - 2 * a 3) • monomial 0 + (6 * a 3) • monomial 1,
    (2 * a 5) • monomial 0, 0] m

def shearSlope (a : Coeff) (m : Fin 3) : L2 :=
  (waveNumber (frequency m) * a (m.castAdd 3)) • monomial 0

theorem shearSlope_coefficients (a : Coeff) (m : Fin 3) :
    shearSlope a m = (waveNumber (frequency m) * ![a 0, a 1, a 2] m) • monomial 0 := by
  fin_cases m <;> rfl

def rawData (a : Coeff) (m : Fin 3) (j : Fin 2) : Data :=
  if j = 0 then WithLp.toLp 2 ![curvature a m, 0]
  else WithLp.toLp 2 ![0, shearSlope a m]

def rawVelocity (a : Coeff) (m : Fin 3) : V nominalPoint (frequency m) :=
  WithLp.toLp 2 (fun j => strainCoordinates nominalPoint (frequency m) (rawData a m j))

def modalVelocity (a : Coeff) (m : Fin 3) : V nominalPoint (frequency m) :=
  normalization • rawVelocity a m

def kineticVelocity (a : Coeff) (m : Fin 3) : H nominalPoint (frequency m) :=
  inclusion nominalPoint (frequency m) (modalVelocity a m)

theorem kineticVelocity_coordinates (a : Coeff) (m : Fin 3) (j : Fin 2) :
    (massCoordinates nominalPoint (frequency m)).symm (kineticVelocity a m j) =
      normalization • FreeSurfaceHilbert.primitiveData (rawData a m j) := by
  change (massCoordinates nominalPoint (frequency m)).symm
    (scalarInclusion nominalPoint (frequency m)
      (normalization • strainCoordinates nominalPoint (frequency m) (rawData a m j))) = _
  rw [map_smul, scalarInclusion_coordinates, ← map_smul,
    ContinuousLinearEquiv.symm_apply_apply]

theorem verticalValue_kineticVelocity (a : Coeff) (m : Fin 3) (j : Fin 2) (r : ℝ) :
    verticalValue nominalPoint (frequency m) (kineticVelocity a m) j r =
      normalization * primitive (K (rawData a m j 0)) r := by
  unfold verticalValue
  rw [kineticVelocity_coordinates]
  change primitive (normalization • K (rawData a m j 0)) r = _
  exact primitive_smul _ _ _

theorem curvature_primitive (a : Coeff) (m : Fin 3) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    primitive (curvature a m) r =
      ![-a 3 * FreeSurfacePoloidalTriadAlgebra.fp r + 2 * a 4 * r,
        2 * a 5 * r, 0] m := by
  fin_cases m <;>
    simp [curvature, primitive_add, primitive_smul, primitive_monomial _ hr,
      FreeSurfacePoloidalTriadAlgebra.fp]
  ring

theorem curvature_double_primitive (a : Coeff) (m : Fin 3) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    primitive (K (curvature a m)) r =
      ![-a 3 * FreeSurfacePoloidalTriadAlgebra.f r + a 4 * r ^ 2,
        a 5 * r ^ 2, 0] m := by
  fin_cases m <;>
    simp [curvature, map_add, map_smul, K_monomial, primitive_add, primitive_smul,
      primitive_monomial _ hr, FreeSurfacePoloidalTriadAlgebra.f] <;> ring

theorem shear_primitive (a : Coeff) (m : Fin 3) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    primitive (shearSlope a m) r = waveNumber (frequency m) * a (m.castAdd 3) * r := by
  simp [shearSlope, primitive_smul, primitive_monomial _ hr]

theorem vertical_phase (a : Coeff) (m : Fin 3) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    WithLp.toLp 2 (fun j => verticalValue nominalPoint (frequency m) (kineticVelocity a m) j r) =
      cosine (![-a 3 * FreeSurfacePoloidalTriadAlgebra.f r + a 4 * r ^ 2,
        a 5 * r ^ 2, 0] m) := by
  apply PiLp.ext
  intro j
  fin_cases j
  · change verticalValue nominalPoint (frequency m) (kineticVelocity a m) 0 r = _
    rw [verticalValue_kineticVelocity]
    change normalization * primitive (K (curvature a m)) r = _
    exact congrArg (normalization * ·) (curvature_double_primitive a m hr)
  · simp [verticalValue_kineticVelocity, rawData, cosine]

theorem normal_trace (a : Coeff) (m : Fin 3) :
    normalTrace nominalPoint (frequency m) (kineticVelocity a m) =
      cosine (![a 4, a 5, 0] m) := by
  have h := vertical_phase a m (r := 1) (by norm_num)
  apply PiLp.ext
  intro j
  rw [normalTrace_verticalValue]
  have hj := congrArg (fun v : PhaseVector => v j) h
  simpa [FreeSurfacePoloidalTriadAlgebra.f] using hj

def heightPhase (z : Height) (m : Fin 3) : PhaseVector := cosine (![z 0, z 1, 0] m)

def modalForm (a : Coeff) (z : Height) (m : Fin 3) : W nominalPoint (frequency m) :=
  encodeForm nominalPoint (frequency m) (modalVelocity a m) (heightPhase z m)

theorem modalForm_velocity (a : Coeff) (z : Height) (m : Fin 3) :
    formVelocity nominalPoint (frequency m) (modalForm a z m) = modalVelocity a m := rfl

theorem modalForm_physicalHeight (a : Coeff) (z : Height) (m : Fin 3) :
    formPhysicalHeight nominalPoint (frequency m) (modalForm a z m) = heightPhase z m :=
  encodeForm_physicalHeight _ _ _ _

theorem modalForm_state (a : Coeff) (z : Height) (m : Fin 3) :
    stateInclusion nominalPoint (frequency m) (modalForm a z m) =
      encodeState nominalPoint (frequency m) (kineticVelocity a m) (heightPhase z m) :=
  stateInclusion_encodeForm _ _ _ _

theorem height_cosine (k : Frequency) (c : ℝ) (x : Fin 2 → ℝ) :
    FreeSurfaceHorizontalRealization.height k.wavevector (cosine c) x =
      c * Real.cos (FreeSurfaceHorizontalRealization.angle k.wavevector x) := by
  rw [FreeSurfaceHorizontalRealization.height_apply]
  change Real.sqrt 2 * (normalization * c * Real.cos _ + 0 * Real.sin _) = _
  rw [zero_mul, add_zero, ← mul_assoc, ← mul_assoc, sqrt_mul_normalization, one_mul]

theorem height_sine (k : Frequency) (c : ℝ) (x : Fin 2 → ℝ) :
    FreeSurfaceHorizontalRealization.height k.wavevector (sine c) x =
      c * Real.sin (FreeSurfaceHorizontalRealization.angle k.wavevector x) := by
  rw [FreeSurfaceHorizontalRealization.height_apply]
  change Real.sqrt 2 * (0 * Real.cos _ + normalization * c * Real.sin _) = _
  rw [zero_mul, zero_add, ← mul_assoc, ← mul_assoc, sqrt_mul_normalization, one_mul]

theorem rotate_cosine (c : ℝ) :
    FreeSurfaceHorizontalRealization.rotate (cosine c) = sine (-c) := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [FreeSurfaceHorizontalRealization.rotate, cosine, sine]

/-- Canonical continuous representatives for this smooth form-space candidate.
No pointwise tangential trace is defined on arbitrary kinetic states. -/
def slopePhase (a : Coeff) (m : Fin 3) (r : ℝ) : PhaseVector :=
  normalization • WithLp.toLp 2 (fun j => primitive (rawData a m j 0) r)

def transversePhase (a : Coeff) (m : Fin 3) (r : ℝ) : PhaseVector :=
  normalization • WithLp.toLp 2 (fun j => primitive (rawData a m j 1) r)

def verticalPhase (a : Coeff) (m : Fin 3) (r : ℝ) : PhaseVector :=
  WithLp.toLp 2 (fun j => verticalValue nominalPoint (frequency m) (kineticVelocity a m) j r)

theorem slopePhase_eq (a : Coeff) (m : Fin 3) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    slopePhase a m r = cosine (![-a 3 * FreeSurfacePoloidalTriadAlgebra.fp r + 2 * a 4 * r,
      2 * a 5 * r, 0] m) := by
  apply PiLp.ext
  intro j
  fin_cases j
  · change normalization * primitive (curvature a m) r = _
    exact congrArg (normalization * ·) (curvature_primitive a m hr)
  · simp [slopePhase, rawData, cosine]

theorem transversePhase_eq (a : Coeff) (m : Fin 3) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    transversePhase a m r = sine (waveNumber (frequency m) * a (m.castAdd 3) * r) := by
  apply PiLp.ext
  intro j
  fin_cases j
  · simp [transversePhase, rawData, sine]
  · change normalization * primitive (shearSlope a m) r = _
    exact congrArg (normalization * ·) (shear_primitive a m hr)

theorem slopePhase_ae (a : Coeff) (m : Fin 3) (j : Fin 2) :
    (fun r => (massCoordinates nominalPoint (frequency m)).symm (kineticVelocity a m j) 0 r) =ᵐ[unitMeasure]
      (fun r => slopePhase a m r j) := by
  rw [kineticVelocity_coordinates]
  change (normalization • K (rawData a m j 0)) =ᵐ[unitMeasure] _
  filter_upwards [Lp.coeFn_smul normalization (K (rawData a m j 0)), K_coe (rawData a m j 0)] with r hs hk
  rw [hs]
  change normalization * K (rawData a m j 0) r = normalization * primitive (rawData a m j 0) r
  rw [hk]

theorem transversePhase_ae (a : Coeff) (m : Fin 3) (j : Fin 2) :
    transverseValue nominalPoint (frequency m) (kineticVelocity a m) j =ᵐ[unitMeasure]
      (fun r => transversePhase a m r j) := by
  unfold transverseValue
  rw [kineticVelocity_coordinates]
  change (normalization • K (rawData a m j 1)) =ᵐ[unitMeasure] _
  filter_upwards [Lp.coeFn_smul normalization (K (rawData a m j 1)), K_coe (rawData a m j 1)] with r hs hk
  rw [hs]
  change normalization * K (rawData a m j 1) r = normalization * primitive (rawData a m j 1) r
  rw [hk]

def modalField (a : Coeff) (m : Fin 3) (x y r : ℝ) (i : Fin 3) : ℝ :=
  if i = 2 then
    FreeSurfaceHorizontalRealization.height (frequency m).wavevector (verticalPhase a m r) ![x, y]
  else
    (if i = 0 then ((frequency m).wavevector 0 : ℝ) else ((frequency m).wavevector 1 : ℝ)) /
      waveNumber (frequency m) ^ 2 *
        FreeSurfaceHorizontalRealization.height (frequency m).wavevector
          (FreeSurfaceHorizontalRealization.rotate (slopePhase a m r)) ![x, y] +
    (if i = 0 then -((frequency m).wavevector 1 : ℝ) else ((frequency m).wavevector 0 : ℝ)) /
      waveNumber (frequency m) *
        FreeSurfaceHorizontalRealization.height (frequency m).wavevector (transversePhase a m r) ![x, y]

theorem modalField_formula (a : Coeff) (m : Fin 3) (x y : ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
    modalField a m x y r i =
      if i = 2 then
        ![-a 3 * FreeSurfacePoloidalTriadAlgebra.f r + a 4 * r ^ 2, a 5 * r ^ 2, 0] m *
          Real.cos (FreeSurfaceHorizontalRealization.angle (frequency m).wavevector ![x, y])
      else
        (if i = 0 then ((frequency m).wavevector 0 : ℝ) else ((frequency m).wavevector 1 : ℝ)) /
          waveNumber (frequency m) ^ 2 *
            (-![-a 3 * FreeSurfacePoloidalTriadAlgebra.fp r + 2 * a 4 * r, 2 * a 5 * r, 0] m *
              Real.sin (FreeSurfaceHorizontalRealization.angle (frequency m).wavevector ![x, y])) +
        (if i = 0 then -((frequency m).wavevector 1 : ℝ) else ((frequency m).wavevector 0 : ℝ)) *
          a (m.castAdd 3) * r * Real.sin (FreeSurfaceHorizontalRealization.angle (frequency m).wavevector ![x, y]) := by
  unfold modalField
  rw [show verticalPhase a m r = cosine _ from vertical_phase a m hr,
    slopePhase_eq a m hr, transversePhase_eq a m hr, rotate_cosine, height_cosine,
    height_sine, height_sine]
  split_ifs
  · rfl
  · field_simp [waveNumber_ne_zero]
  · field_simp [waveNumber_ne_zero]

/-- All three components equal the actual Cartesian six-field sum on the slab. -/
theorem cartesian_velocity (a : Coeff) (x y : ℝ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
    (∑ m : Fin 3, modalField a m x y r i) = FreeSurfaceSurfaceActiveAlgebra.velocity a x y r i := by
  simp_rw [modalField_formula a _ x y hr i]
  rw [FreeSurfaceSurfaceActiveMoments.velocity_series]
  fin_cases i <;>
    norm_num [Fin.ext_iff, Fin.castAdd, frequency, unitX, doubleY, diagonal, waveNumber, waveSquare,
      FreeSurfaceHorizontalRealization.angle,
      FreeSurfacePoloidalTriadMoments.series, FreeSurfaceSurfaceActiveMoments.velocitySin,
      FreeSurfaceSurfaceActiveMoments.velocityCos, FreeSurfacePoloidalTriadConvection.wave,
      FreeSurfacePoloidalTriadConvection.phase, Fin.sum_univ_succ] <;> ring

theorem cartesian_height (z : Height) (x y : ℝ) :
    (∑ m : Fin 3, FreeSurfaceHorizontalRealization.height (frequency m).wavevector
      (heightPhase z m) ![x, y]) = FreeSurfaceSurfaceActiveAlgebra.height z x y := by
  simp [heightPhase, height_cosine, frequency, unitX, doubleY, diagonal,
    FreeSurfaceHorizontalRealization.angle, FreeSurfaceSurfaceActiveAlgebra.height, Fin.sum_univ_three]

theorem raw_inclusion_coordinates (a : Coeff) (m : Fin 3) (j : Fin 2) :
    inclusion nominalPoint (frequency m) (rawVelocity a m) j =
      massCoordinates nominalPoint (frequency m) (FreeSurfaceHilbert.primitiveData (rawData a m j)) :=
  scalarInclusion_coordinates _ _ _

theorem kinetic_inner (a b : Coeff) (m : Fin 3) :
    inner ℝ (kineticVelocity a m) (kineticVelocity b m) = normalization ^ 2 *
      (inner ℝ (K (K (curvature a m))) (K (K (curvature b m))) +
        (1 / waveNumber (frequency m) ^ 2) * inner ℝ (K (curvature a m)) (K (curvature b m)) +
        inner ℝ (K (shearSlope a m)) (K (shearSlope b m))) := by
  unfold kineticVelocity modalVelocity
  rw [map_smul, map_smul, real_inner_smul_left, inner_smul_right,
    PiLp.inner_apply, Fin.sum_univ_two]
  rw [raw_inclusion_coordinates, raw_inclusion_coordinates,
    raw_inclusion_coordinates, raw_inclusion_coordinates]
  change normalization * (normalization *
    (inner ℝ (massMap nominalPoint (frequency m) (FreeSurfaceHilbert.primitiveData (rawData a m 0)))
        (massMap nominalPoint (frequency m) (FreeSurfaceHilbert.primitiveData (rawData b m 0))) +
      inner ℝ (massMap nominalPoint (frequency m) (FreeSurfaceHilbert.primitiveData (rawData a m 1)))
        (massMap nominalPoint (frequency m) (FreeSurfaceHilbert.primitiveData (rawData b m 1))))) = _
  rw [massMap_inner, massMap_inner]
  simp [nominalPoint, FreeSurfaceHilbert.primitiveData_apply, rawData]
  ring

theorem velocity_inner (a b : Coeff) (m : Fin 3) :
    inner ℝ (modalVelocity a m) (modalVelocity b m) = normalization ^ 2 *
      (4 * inner ℝ (K (curvature a m)) (K (curvature b m)) +
        (1 / waveNumber (frequency m) ^ 2) *
          inner ℝ (curvature a m + waveNumber (frequency m) ^ 2 • K (K (curvature a m)))
            (curvature b m + waveNumber (frequency m) ^ 2 • K (K (curvature b m))) +
        inner ℝ (shearSlope a m) (shearSlope b m) +
        waveNumber (frequency m) ^ 2 * inner ℝ (K (shearSlope a m)) (K (shearSlope b m))) := by
  unfold modalVelocity
  rw [real_inner_smul_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
  change normalization * (normalization *
    (inner ℝ (strainMap nominalPoint (frequency m) (rawData a m 0))
        (strainMap nominalPoint (frequency m) (rawData b m 0)) +
      inner ℝ (strainMap nominalPoint (frequency m) (rawData a m 1))
        (strainMap nominalPoint (frequency m) (rawData b m 1)))) = _
  rw [strainMap_inner, strainMap_inner]
  simp [nominalPoint, rawData]
  ring

/-- Original kinetic inner products equal the physical full mass matrix,
including its D/E off-diagonal entries. -/
theorem modal_mass (a b : Coeff) :
    (∑ m : Fin 3, inner ℝ (kineticVelocity a m) (kineticVelocity b m)) =
      FreeSurfaceSurfaceActiveMoments.mass a b := by
  simp_rw [kinetic_inner, shearSlope_coefficients]
  simp only [Fin.sum_univ_three, normalization_sq, frequency,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, curvature]
  simp only [map_add, map_smul, K_monomial, inner_add_left, inner_add_right,
    real_inner_smul_left, inner_smul_right, inner_monomial, smul_smul]
  norm_num [FreeSurfaceSurfaceActiveMoments.mass, FreeSurfaceSurfaceActiveMoments.cross,
    unitX_waveNumber, doubleY_waveNumber]
  ring_nf
  rw [diagonal_waveNumber_sq]
  ring

/-- Original V inner products equal physical twice-strain work. -/
theorem modal_stiffness (a b : Coeff) :
    (∑ m : Fin 3, inner ℝ (modalVelocity a m) (modalVelocity b m)) =
      FreeSurfaceSurfaceActiveMoments.stiffness a b := by
  simp_rw [velocity_inner, shearSlope_coefficients]
  simp only [Fin.sum_univ_three, normalization_sq, frequency,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, curvature]
  simp only [map_add, map_smul, K_monomial, inner_add_left, inner_add_right,
    real_inner_smul_left, inner_smul_right, inner_monomial, smul_smul]
  norm_num [FreeSurfaceSurfaceActiveMoments.stiffness, FreeSurfaceSurfaceActiveMoments.cross,
    unitX_waveNumber, doubleY_waveNumber]
  ring_nf
  rw [diagonal_waveNumber_sq, diagonal_waveNumber_four]
  ring

def modalVelocityLinear (m : Fin 3) : Coeff →ₗ[ℝ] V nominalPoint (frequency m) where
  toFun a := modalVelocity a m
  map_add' a b := by
    unfold modalVelocity
    rw [← smul_add]
    congr 1
    apply PiLp.ext
    intro j
    change strainCoordinates nominalPoint (frequency m) (rawData (a + b) m j) =
      strainCoordinates nominalPoint (frequency m) (rawData a m j) +
        strainCoordinates nominalPoint (frequency m) (rawData b m j)
    rw [← map_add]
    congr 1
    apply PiLp.ext
    intro i
    fin_cases j <;> fin_cases i <;> fin_cases m <;>
      simp [rawData, curvature, shearSlope, Fin.castAdd] <;> module
  map_smul' c a := by
    change modalVelocity (c • a) m = c • modalVelocity a m
    unfold modalVelocity
    rw [smul_comm c normalization]
    congr 1
    apply PiLp.ext
    intro j
    change strainCoordinates nominalPoint (frequency m) (rawData (c • a) m j) =
      c • strainCoordinates nominalPoint (frequency m) (rawData a m j)
    rw [← map_smul]
    congr 1
    apply PiLp.ext
    intro i
    fin_cases j <;> fin_cases i <;> fin_cases m <;>
      simp [rawData, curvature, shearSlope, Fin.castAdd, smul_eq_mul] <;> module

def modalVelocityCLM (m : Fin 3) : Coeff →L[ℝ] V nominalPoint (frequency m) :=
  (modalVelocityLinear m).toContinuousLinearMap

theorem modalVelocityCLM_apply (m : Fin 3) (a : Coeff) : modalVelocityCLM m a = modalVelocity a m := rfl

end
end Navier.Semantics.FreeSurfaceSurfaceActiveModeBridge
