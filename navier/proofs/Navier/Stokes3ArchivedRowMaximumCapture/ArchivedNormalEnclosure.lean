import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedSharpExistence
import Navier.Stokes3Analytic.Observation.TwoSlabNormal

/-! The sharp signed terminal enclosure uses the verified archived continuation. -/

open Aeneas Std Result Set
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation
open Navier.Stokes3Analytic.Reference

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence

open ArchivedCorrection Lattice Mild
open DegreeTwoFixtureNormal (primaryPatch)
open FinitePolynomialNormal (normalTraction mem_interval_of_error)
open cartesian.stokes3.certificate.observation.row.mixed_core (Maximum fixture_maximum)

set_option autoImplicit false

/-- The same unique mild solution has the verified terminal radius and signed normal enclosure
on the original wrapped positive-X rectangle. The finite premises are the successful emitted
near maximum and an enclosure of the signed reference sum on the exact archived endpoint. -/
theorem exists_with_verified_normal_enclosure (maximum : Maximum)
    (maximumSuccess : fixture_maximum = ok (.Ok maximum)) {lower upper : ℝ}
    (signed : TwoSlabNormal.referenceNormal (1 / 20) fixtureLengths primaryPatch endpointCarrier
      (PrescribedCosines.carrier PrescribedCosines.fixtureModes) endpoint
      PrescribedCosines.fixturePressure ∈ Icc lower upper) :
    let r : ℝ := 145 / 10 ^ 6
    let W : ℝ := (863 / 1000 : ℝ) * r + (12 / 25 : ℝ) * r ^ 2
    let f := PrescribedCosines.fixturePressure
    ∃ u, Solution u ∧ normRho 0 fixtureLengths (u (1 / 16) - endpoint) ≤ r ∧
      (Pressure.pressure fixtureLengths (u (1 / 16)) (u (1 / 16)) + f) 0 = 0 ∧
      (Pressure.pressure fixtureLengths endpoint endpoint + f) 0 = 0 ∧
      normalTraction (1 / 20) fixtureLengths primaryPatch (u (1 / 16)) f ∈
        Icc (lower - W) (upper + W) := by
  obtain ⟨u, solution, radius⟩ := exists_with_verified_terminal_radius
  have atEnd : (1 / 16 : ℝ) ∈ Icc 0 (1 / 16) := ⟨by norm_num, le_rfl⟩
  obtain ⟨solenoidal, mean, supported⟩ := terminal_difference solution
  obtain ⟨gauge, referenceGauge, error⟩ := terminal_normal_error_of_archived_endpoint
    maximum maximumSuccess rfl (solution.path.inX atEnd) solution.terminalMoment
    solenoidal mean supported radius
  have reference : normalTraction (1 / 20) fixtureLengths primaryPatch endpoint
      PrescribedCosines.fixturePressure ∈ Icc lower upper := by
    rw [TwoSlabNormal.referenceNormal_eq (f := PrescribedCosines.fixturePressure) endpoint_onCarrier
      (fun _ outside => PrescribedCosines.coefficients_off_carrier PrescribedCosines.fixtureModes outside)]
    exact signed
  exact ⟨u, solution, radius, gauge, referenceGauge, mem_interval_of_error reference error⟩

end NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.exists_with_verified_normal_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.exists_with_verified_normal_enclosure
