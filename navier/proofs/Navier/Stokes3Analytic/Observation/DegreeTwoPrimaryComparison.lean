import Navier.Stokes3Analytic.Observation.DegreeTwoArchivedWords
import Navier.Stokes3Analytic.Observation.DegreeTwoFixtureNormal
import Navier.Stokes3Analytic.Reference.DegreeTwoCaps
import Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow

/-! The primary word and pressure control share one degree-two continuum enclosure. -/

namespace Navier.Stokes3Analytic.Observation.DegreeTwoPrimaryComparison

open Set Mild Lattice Reference Supplier
open FinitePolynomialNormal FinitePolynomialExistence DegreeTwoFixtureNormal
open DegreeTwoArchivedWords PrescribedCosines
open DegreeTwoCaps

private noncomputable abbrev traction (z : Coeff) :=
  normalTraction (1 / 20) fixtureLengths primaryPatch z fixturePressure

/-- Positive unphased caps and a signed fold interval certify the archived pair
and separate the control that replaced the recovered pressure. -/
theorem paired_pass_and_pressure_control_fails {A D : Fin 4 → ℝ} {δ : ℕ → ℝ}
    (mass : ∀ j, (2 * ∑ m ∈ rawModes 3, ‖plainCoefficients j (frequency fixtureK m)‖) ≤ A j)
    (moment : ∀ j, (2 * ∑ m ∈ rawModes 3, ‖kappa fixtureLengths (frequency fixtureK m)‖ *
      ‖plainCoefficients j (frequency fixtureK m)‖) ≤ D j)
    (defects : ∀ j : Fin 7, (2 * ∑ m ∈ rawModes 6, ‖plainDefect j (frequency fixtureK m)‖) ≤ δ j)
    (mass_horizon : horizonCap A (1 / 16) ≤ 818 / 1000)
    (moment_horizon : horizonCap D (1 / 16) ≤ 3822 / 1000)
    (defect_limits : ∀ q ∈ Finset.range 7, δ q ≤ degreeTwoDefectCap q)
    (signed : DegreeTwoSignedRow.normalFold (1 / 20) (1 / 16) primaryPatch ∈
      Icc (20013 / 10 ^ 6) (20014 / 10 ^ 6)) :
    ∃ u paired control, Gluing.Solves (1 / 20) (1 / 2000) fixtureLengths 2 PrimarySeeds.velocity
        (Residual.forcing (1 / 20) fixtureLengths PrimarySeeds.velocity) (1 / 16) u ∧
      positiveValue 0x3f94adccb2bf0136 = some paired ∧
      positiveValue 0x3fad6e17f530a885 = some control ∧
      |paired - traction (u (1 / 16))| ≤ 1 / 500 ∧ 1 / 500 < control - traction (u (1 / 16)) := by
  have proposal_signed : traction (PhysicalTimePolynomial.value phasedCoefficients (1 / 16)) ∈
      Icc (20013 / 10 ^ 6) (20014 / 10 ^ 6) := by
    change normalTraction (1 / 20) fixtureLengths primaryPatch
      (DegreeTwoSignedRow.phased (1 / 20) fixtureLengths (1 / 16)) fixturePressure ∈ _
    rw [normalTraction, DegreeTwoSignedRow.physical_normal_eq_fold]
    exact signed
  obtain ⟨u, solution, _, enclosure, _⟩ := exists_through_normal_enclosure
    PrimarySeeds.velocity_onCarrier PrimarySeeds.velocity_real PrimarySeeds.velocity_solenoidal
    (fun j => (mass_eq_twice j).le.trans (mass j))
    (fun j => (first_moment_eq_twice j).le.trans (moment j))
    (fun j => (defect_eq_twice j).le.trans (defects j))
    mass_horizon moment_horizon defect_limits fixturePressure_inS fixturePressure_zero proposal_signed
  obtain ⟨paired, control, p, c, pass, fail⟩ := primary_decisions enclosure
  exact ⟨u, paired, control, solution, p, c, pass, fail⟩

end Navier.Stokes3Analytic.Observation.DegreeTwoPrimaryComparison

/-- info: 'Navier.Stokes3Analytic.Observation.DegreeTwoPrimaryComparison.paired_pass_and_pressure_control_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.DegreeTwoPrimaryComparison.paired_pass_and_pressure_control_fails
