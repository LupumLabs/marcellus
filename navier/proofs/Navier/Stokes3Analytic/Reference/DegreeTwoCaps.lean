import Navier.Stokes3Analytic.Reference.DegreeTwoPhase
import Navier.Stokes3Analytic.Reference.SignedBounds

/-! The per-power full norms supplied by the positive catalogues in `DegreeTwo::finite_caps`. -/

namespace Navier.Stokes3Analytic.Reference.DegreeTwoCaps

open Lattice Supplier FinitePath PhaseTransfer

private theorem norm_neg_mode {z : Coeff} (real : IsReal z) (l : Mode) : ‖z (-l)‖ = ‖z l‖ := by
  have conjugate : z (-l) = WithLp.toLp 2 (fun i => starRingEnd ℂ (z l i)) := by
    ext i
    exact real l i
  rw [conjugate, norm_conjugate]

private theorem norm_hasPhase {K : IntMatrix} {φ : Fin 3 → ℝ} {a b : Coeff}
    (phase : HasPhase K φ a b) (m : Mode) : ‖b (frequency K m)‖ = ‖a (frequency K m)‖ := by
  rw [phase m, norm_smul, Residual.norm_phase, one_mul]

private theorem coefficient_moment_eq {K : IntMatrix} {N : ℕ} (determinant : K.det ≠ 0)
    {z z' : Coeff} {φ : Fin 3 → ℝ} (real : IsReal z') (phase : HasPhase K φ z z')
    (L : Lengths) (p : ℕ) :
    (∑ l ∈ carrier K N, ‖kappa L l‖ ^ p * ‖z' l‖) =
      2 * ∑ m ∈ rawModes N, ‖kappa L (frequency K m)‖ ^ p * ‖z (frequency K m)‖ := by
  rw [SignedBounds.sum_carrier_eq_twice determinant (fun l => by
    rw [kappa_neg, norm_neg, norm_neg_mode real])]
  simp only [norm_hasPhase phase]

private theorem residual_phase_real {K : IntMatrix} (determinant : K.det ≠ 0) {φ : Fin 3 → ℝ}
    {U U' : Coeff} (initial : HasPhase K φ U U') (real : IsReal U')
    (base : OnCarrier (carrier K 1) U) (phased : OnCarrier (carrier K 1) U')
    (nu : ℝ) (L : Lengths) (j : Fin 7) :
    let c := DegreeTwoTaylor.coefficients nu L U
    let c' := DegreeTwoTaylor.coefficients nu L U'
    IsReal (Residual.residualCoefficients nu L 2 U' c' j) ∧
      HasPhase K φ (Residual.residualCoefficients nu L 2 U c j)
        (Residual.residualCoefficients nu L 2 U' c' j) := by
  intro c c'
  have finite : ∀ j, OnCarrier (carrier K 3) (c j) :=
    DegreeTwoTaylor.coefficients_catalogue determinant base nu L
  have finite' : ∀ j, OnCarrier (carrier K 3) (c' j) :=
    DegreeTwoTaylor.coefficients_catalogue determinant phased nu L
  have lattice {N : ℕ} {z : Coeff} (hz : OnCarrier (carrier K N) z) : Supported (latticeOf K) z :=
    fun l outside => hz l (fun inside => outside (carrier_lattice K N inside))
  have phase := DegreeTwoPhase.coefficients_hasPhase initial (lattice base) (lattice phased) nu L
  exact ⟨SignedBounds.residual_coefficients_real real
    (DegreeTwoTaylor.coefficients_real phased real nu L) finite' nu L 2 j,
    residual_hasPhase initial phase (fun j => lattice (finite j)) (fun j => lattice (finite' j)) nu 2 L j⟩

private theorem determinant : fixtureK.det ≠ 0 := by rw [fixtureK_det]; norm_num

/-- The exact coefficients whose real amplitudes are stored by the unphased recurrence. -/
noncomputable abbrev plainCoefficients : Fin 4 → Coeff :=
  DegreeTwoTaylor.coefficients (1 / 20) fixtureLengths (initialField fixtureK 0 PrimarySeeds.amplitudes)

/-- The exact coefficients consumed by the primary continuum comparison. -/
noncomputable abbrev phasedCoefficients : Fin 4 → Coeff :=
  DegreeTwoTaylor.coefficients (1 / 20) fixtureLengths PrimarySeeds.velocity

private theorem primary_coefficient_moment_eq (p : ℕ) (j : Fin 4) :
    (∑ l ∈ carrier fixtureK 3, ‖kappa fixtureLengths l‖ ^ p * ‖phasedCoefficients j l‖) =
      2 * ∑ m ∈ rawModes 3, ‖kappa fixtureLengths (frequency fixtureK m)‖ ^ p *
        ‖plainCoefficients j (frequency fixtureK m)‖ :=
  coefficient_moment_eq determinant
    (DegreeTwoTaylor.coefficients_real PrimarySeeds.velocity_onCarrier PrimarySeeds.velocity_real
      (1 / 20) fixtureLengths j)
    (DegreeTwoPhase.coefficients_of_initial_hasPhase determinant PrimarySeeds.turns
      PrimarySeeds.amplitudes (1 / 20) fixtureLengths j) fixtureLengths p

/-- Each Taylor mass cap uses the positive order-three inputs, doubled exactly once. -/
theorem mass_eq_twice (j : Fin 4) :
    (∑ l ∈ carrier fixtureK 3, ‖phasedCoefficients j l‖) =
      2 * ∑ m ∈ rawModes 3, ‖plainCoefficients j (frequency fixtureK m)‖ := by
  simpa only [pow_zero, one_mul] using primary_coefficient_moment_eq 0 j

/-- Each first moment uses the physical wavevector norm of the same input mode. -/
theorem first_moment_eq_twice (j : Fin 4) :
    (∑ l ∈ carrier fixtureK 3, ‖kappa fixtureLengths l‖ * ‖phasedCoefficients j l‖) =
      2 * ∑ m ∈ rawModes 3, ‖kappa fixtureLengths (frequency fixtureK m)‖ *
        ‖plainCoefficients j (frequency fixtureK m)‖ := by
  simpa only [pow_one] using primary_coefficient_moment_eq 1 j

/-- The phase-free exact residual powers before the finite cap takes their norms. -/
noncomputable abbrev plainDefect : Fin 7 → Coeff :=
  Residual.residualCoefficients (1 / 20) fixtureLengths 2
    (initialField fixtureK 0 PrimarySeeds.amplitudes) plainCoefficients

/-- The exact residual powers of the original phase reference. -/
noncomputable abbrev phasedDefect : Fin 7 → Coeff :=
  Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity phasedCoefficients

/-- Each defect cap uses the complete order-six output catalogue and the same factor two.
The exact mean mode is zero, and the velocity carrier alone would omit nonlinear outputs. -/
theorem defect_eq_twice (j : Fin 7) :
    (∑ l ∈ carrier fixtureK 6, ‖phasedDefect j l‖) =
      2 * ∑ m ∈ rawModes 6, ‖plainDefect j (frequency fixtureK m)‖ := by
  obtain ⟨real, phase⟩ := residual_phase_real determinant
    (PhaseTransfer.initial_hasPhase determinant PrimarySeeds.turns PrimarySeeds.amplitudes)
    (U' := PrimarySeeds.velocity) PrimarySeeds.velocity_real
    (initialField_onCarrier le_rfl fixtureK 0 PrimarySeeds.amplitudes)
    PrimarySeeds.velocity_onCarrier (1 / 20) fixtureLengths j
  simpa only [pow_zero, one_mul] using
    (coefficient_moment_eq (N := 6) (z := plainDefect j) (z' := phasedDefect j)
      determinant real phase fixtureLengths 0)

private theorem normRho_zero_eq_sum {S : Finset Mode} {z : Coeff} (finite : OnCarrier S z) (L : Lengths) :
    normRho 0 L z = ∑ l ∈ S, ‖z l‖ := by
  rw [normRho_eq_sum finite 0 L]
  simp only [Trace.weight_zero, one_mul]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- The geometric proof's complete convolution carrier agrees with the same positive
defect cap. The exact zero mode and any zero padding are accounted for. -/
theorem full_defect_eq_twice (j : Fin 7) :
    let S := carrier fixtureK 3
    (∑ l ∈ S ∪ Residual.sumCarrier S S, ‖phasedDefect j l‖) =
      2 * ∑ m ∈ rawModes 6, ‖plainDefect j (frequency fixtureK m)‖ := by
  intro S
  have finite : ∀ i, OnCarrier S (phasedCoefficients i) :=
    DegreeTwoTaylor.coefficients_catalogue determinant PrimarySeeds.velocity_onCarrier (1 / 20) fixtureLengths
  have whole := PhysicalTimePolynomial.defect_coefficient_norm_eq_sum
    (S := S) (U := PrimarySeeds.velocity) (c := phasedCoefficients) rfl finite (1 / 20) fixtureLengths j
  have catalogue := DegreeTwoTaylor.residual_catalogue determinant PrimarySeeds.velocity_onCarrier
    (1 / 20) fixtureLengths j
  exact whole.symm.trans ((normRho_zero_eq_sum catalogue fixtureLengths).trans (defect_eq_twice j))

end Navier.Stokes3Analytic.Reference.DegreeTwoCaps

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoCaps.mass_eq_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoCaps.mass_eq_twice

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoCaps.first_moment_eq_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoCaps.first_moment_eq_twice

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoCaps.defect_eq_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoCaps.defect_eq_twice

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoCaps.full_defect_eq_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoCaps.full_defect_eq_twice
