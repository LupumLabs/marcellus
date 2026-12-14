import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedPressure
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualReality
import Navier.Stokes3Analytic.Observation.DegreeTwoFixtureNormal
import Navier.Stokes3Analytic.Observation.TwoSlabNormal
import Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow

/-! Exact finite signed normal traction of the archived endpoint on the original patch. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedSignedFold

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Bilinear Pressure Trace Lattice Supplier FinitePath
open ArchivedCorrection (endpoint endpointCarrier endpoint_onCarrier secondCoefficients secondRows)
open ArchivedResidual (character lookup)
open ArchivedPressure (pressureAmplitude endpoint_pressure_at)
open DegreeTwoSignedRow (patchWeight prescribedRows prescribed_rows)
open Observation.DegreeTwoFixtureNormal (primaryPatch)
open Observation.FinitePolynomialNormal (normalTraction)
open Observation.TwoSlabNormal (referenceNormal referenceNormal_eq)

set_option autoImplicit false

private noncomputable def turns (i : Fin 3) : ℝ := (PrimarySeeds.turns i : ℝ)

/-- Evaluate the original phase-free signed velocity amplitude by rational Horner at elapsed 1/32. -/
def velocityAmplitude (n : Mode) (i : Fin 3) : ℚ :=
  lookup secondRows 0 n i + (1 / 32) * (lookup secondRows 1 n i + (1 / 32) * lookup secondRows 2 n i)

theorem endpoint_velocity_at (n : Mode) (i : Fin 3) :
    endpoint (frequency fixtureK n) i =
      -Complex.I * Residual.phase (fun j => (PrimarySeeds.turns j : ℝ)) n * (velocityAmplitude n i : ℂ) := by
  rw [endpoint, PhysicalTimePolynomial.value_eq, Residual.polynomial_four,
    ArchivedCorrection.second_cubic_zero, smul_zero, add_zero]
  simp only [Pi.add_apply, Pi.smul_apply, ArchivedCaps.second_coefficients,
    ArchivedResidual.coefficient_at ArchivedCaps.second_nodup_keys, PiLp.add_apply, PiLp.smul_apply,
    Complex.real_smul, smul_eq_mul, EnergyBasis.vecC, character]
  push_cast [velocityAmplitude]
  ring

private theorem endpoint_reality : IsReal endpoint := by
  have coefficient (q : Fin 4) : IsReal (secondCoefficients q) :=
    ArchivedResidual.second_coeff_real q
  have scale {v : Coeff} (h : IsReal v) (a : ℝ) : IsReal (a • v) := by
    intro l i
    simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, h l i, map_mul, Complex.conj_ofReal]
  rw [endpoint, PhysicalTimePolynomial.value_eq, Residual.polynomial_four,
    ArchivedCorrection.second_cubic_zero, smul_zero, add_zero]
  exact Local.IsReal.add (Local.IsReal.add (coefficient 0) (scale (coefficient 1) _))
    (scale (coefficient 2) _)

private theorem determinant : fixtureK.det ≠ 0 := by rw [fixtureK_det]; decide

private theorem opposite (N : ℕ) :
    (positiveCarrier fixtureK N).image Neg.neg = negativeCarrier fixtureK N := by
  unfold positiveCarrier negativeCarrier
  rw [Finset.image_image]
  rfl

private theorem covers (N : ℕ) :
    carrier fixtureK N ∪ Residual.sumCarrier (carrier fixtureK N) (carrier fixtureK N) ∪
      (∅ : Finset Mode) ⊆
      insert 0 (positiveCarrier fixtureK (2 * N) ∪ (positiveCarrier fixtureK (2 * N)).image Neg.neg) := by
  rw [Finset.union_empty, opposite]
  intro l inside
  by_cases zero : l = 0
  · simp [zero]
  · apply Finset.mem_insert_of_mem
    exact residual_carrier_subset fixtureK N (Finset.mem_erase.mpr ⟨zero, inside⟩)

/-- The prescribed modes retain their own support and phase through the exact signed trace. -/
private theorem separate_prescribed (P : Patch) :
    normalTraction (1 / 20) fixtureLengths P endpoint PrescribedCosines.fixturePressure =
      normalTraction (1 / 20) fixtureLengths P endpoint 0 -
        P.sign.re * P.area * prescribedRows fixtureLengths P PrescribedCosines.fixtureModes := by
  let L := fixtureLengths
  let f := PrescribedCosines.fixturePressure
  let nu : ℝ := 1 / 20
  have finite := inX endpoint_onCarrier 0 L
  have first := inH endpoint_onCarrier 0 L
  have pres := (pressure_estimate le_rfl finite finite).2.1
  have finite_f := PrescribedCosines.fixturePressure_inS
  have difference : traction nu L P endpoint (pressure L endpoint endpoint + f) -
      traction nu L P endpoint (pressure L endpoint endpoint) = pressureTraction L P f := by
    simp only [traction, add_sub_add_left_eq_sub]
    rw [pressureTraction_sub P (pres.add finite_f) pres, add_sub_cancel_left]
  have normal := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => (v P.axis).re) difference
  simp only [PiLp.sub_apply, Complex.sub_re, pressureTraction, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, if_true, mul_one, Complex.neg_re] at normal
  have prescribed := prescribed_rows L P PrescribedCosines.fixtureModes
  change ((P.sign * ∑' l, patchIntegral L P l * f l).re) = _ at prescribed
  simp only [normalTraction, add_zero]
  rw [Physical.traction_eq_physicalTrue (nu := nu) P finite first (pres.add finite_f),
    Physical.traction_eq_physicalTrue (nu := nu) P finite first pres]
  rw [prescribed] at normal
  linarith

/-- The two dynamic normal amplitudes have the same phase. The viscosity is the original 1/20. -/
noncomputable def stressAmplitude (P : Patch) (n : Mode) : ℝ :=
  2 * (1 / 20) * kappa fixtureLengths (frequency fixtureK n) P.axis * (velocityAmplitude n P.axis : ℝ) -
    (pressureAmplitude n : ℝ)

/-- One real contribution for each positive order-six mode, then the six original
prescribed cosines and a single area and orientation factor. -/
noncomputable def normalFold (P : Patch) : ℝ :=
  P.sign.re * P.area * (2 * (∑ m : Index 6,
    patchWeight fixtureLengths P (frequency fixtureK m.val) (Residual.phaseAngle turns m.val) *
      stressAmplitude P m.val) - prescribedRows fixtureLengths P PrescribedCosines.fixtureModes)

private noncomputable def normalTerm (P : Patch) (l : Mode) : ℝ :=
  (patchIntegral fixtureLengths P l * P.sign *
    (2 * ((1 / 20 : ℝ) : ℂ) * Complex.I * (kappa fixtureLengths l P.axis : ℂ) * endpoint l P.axis -
      pressure fixtureLengths endpoint endpoint l)).re

private theorem term_eq (P : Patch) (n : Mode) :
    normalTerm P (frequency fixtureK n) = P.sign.re * P.area *
      (patchWeight fixtureLengths P (frequency fixtureK n) (Residual.phaseAngle turns n) * stressAmplitude P n) := by
  let l := frequency fixtureK n
  let θ := Residual.phaseAngle turns n
  let b : ℝ := (velocityAmplitude n P.axis : ℚ)
  let q : ℝ := (pressureAmplitude n : ℚ)
  have velocity : endpoint l P.axis = phase θ * (Complex.I * ((-b : ℝ) : ℂ)) := by
    rw [endpoint_velocity_at]
    change -Complex.I * phase θ * (velocityAmplitude n P.axis : ℂ) =
      phase θ * (Complex.I * ((-((velocityAmplitude n P.axis : ℚ) : ℝ) : ℝ) : ℂ))
    push_cast
    ring
  have pressure_value : pressure fixtureLengths endpoint endpoint l = phase θ * (q : ℂ) := by
    rw [endpoint_pressure_at]
    change phase θ * (pressureAmplitude n : ℂ) =
      phase θ * (((pressureAmplitude n : ℚ) : ℝ) : ℂ)
    push_cast
    rfl
  unfold normalTerm
  rw [velocity, pressure_value, ← sub_zero
    (2 * ((1 / 20 : ℝ) : ℂ) * Complex.I * (kappa fixtureLengths l P.axis : ℂ) *
      (phase θ * (Complex.I * ((-b : ℝ) : ℂ))) - phase θ * (q : ℂ)),
    FinitePressureNormal.phased_stress_term]
  simp only [patchWeight, stressAmplitude, b, q, mul_zero, Complex.zero_re, sub_zero]
  ring

set_option maxRecDepth 1024 in
/-- The exact signed dynamic and prescribed traction fold of the original terminal state. -/
theorem normalTraction_eq_fold (P : Patch) :
    normalTraction (1 / 20) fixtureLengths P endpoint PrescribedCosines.fixturePressure = normalFold P := by
  let R := positiveCarrier fixtureK 6
  have finite : OnCarrier (carrier fixtureK 3) endpoint := endpoint_onCarrier.mono
    (show endpointCarrier ⊆ carrier fixtureK 3 from ArchivedCaps.second_carrier_subset)
  have disjoint : Disjoint R (R.image Neg.neg) := by
    change Disjoint (positiveCarrier fixtureK 6) ((positiveCarrier fixtureK 6).image Neg.neg)
    rw [opposite]
    exact carrier_disjoint determinant
  have reduced := FinitePressureNormal.physical_normal_eq_twice (S := carrier fixtureK 3)
    (F := ∅) (R := R) (z := endpoint) (f := 0) finite (fun _ _ => rfl) endpoint_reality
    (by intro l; simp) disjoint (covers 3) (1 / 20) fixtureLengths P
  rw [separate_prescribed, normalTraction, reduced]
  simp only [Pi.zero_apply, mul_zero, Complex.zero_re, neg_zero, zero_add, sub_zero]
  have sum_rows : (∑ l ∈ R, normalTerm P l) = P.sign.re * P.area * ∑ m : Index 6,
      patchWeight fixtureLengths P (frequency fixtureK m.val) (Residual.phaseAngle turns m.val) *
        stressAmplitude P m.val := by
    unfold R positiveCarrier
    rw [Finset.sum_image (fun _ _ _ _ equal => index_frequency_injective determinant equal), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => term_eq P m.val
  change 2 * (∑ l ∈ R, normalTerm P l) -
    P.sign.re * P.area * prescribedRows fixtureLengths P PrescribedCosines.fixtureModes = normalFold P
  rw [sum_rows]
  unfold normalFold
  ring

/-- The existing archived verdict's exact reference operand is the finite signed fold
on the original wrapped positive-X rectangle. The zero gauge is inherited by both pressures. -/
theorem referenceNormal_eq_fold :
    referenceNormal (1 / 20) fixtureLengths primaryPatch endpointCarrier
      (PrescribedCosines.carrier PrescribedCosines.fixtureModes) endpoint
      PrescribedCosines.fixturePressure = normalFold primaryPatch := by
  rw [← referenceNormal_eq (f := PrescribedCosines.fixturePressure) endpoint_onCarrier
    (fun _ outside => PrescribedCosines.coefficients_off_carrier PrescribedCosines.fixtureModes outside)]
  exact normalTraction_eq_fold primaryPatch

end NavierStokes3ArchivedRowMaximumCapture.ArchivedSignedFold

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedSignedFold.endpoint_velocity_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedSignedFold.endpoint_velocity_at

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedSignedFold.normalTraction_eq_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedSignedFold.normalTraction_eq_fold

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedSignedFold.referenceNormal_eq_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedSignedFold.referenceNormal_eq_fold
