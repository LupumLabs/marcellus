import Navier.Stokes3Analytic.Reference.DegreeTwoTaylor
import Navier.Stokes3Analytic.Reference.PhaseTransfer
import Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial
import Navier.Stokes3Analytic.Reference.PrimarySeeds

/-! The common Fourier phase of the exact physical-time Taylor reference and its pressure. -/

namespace Navier.Stokes3Analytic.Reference.DegreeTwoPhase

open Bilinear FinitePath Lattice PhaseTransfer Supplier

/-- Every Taylor power carries the same output character, including the two ordered
convection terms of the quadratic coefficient. -/
theorem coefficients_hasPhase {K : IntMatrix} {φ : Fin 3 → ℝ} {U U' : Coeff}
    (initial : HasPhase K φ U U') (base : Supported (latticeOf K) U)
    (phased : Supported (latticeOf K) U') (nu : ℝ) (L : Lengths) (j : Fin 4) :
    HasPhase K φ (DegreeTwoTaylor.coefficients nu L U j) (DegreeTwoTaylor.coefficients nu L U' j) := by
  have first : HasPhase K φ (DegreeTwoTaylor.first L U) (DegreeTwoTaylor.first L U') := by
    simpa only [DegreeTwoTaylor.first, neg_one_smul] using
      ((initial.convection initial base phased L).smul (-1))
  have first_supported {u : Coeff} (support : Supported (latticeOf K) u) :
      Supported (latticeOf K) (DegreeTwoTaylor.first L u) := by
    simpa only [DegreeTwoTaylor.first, neg_one_smul] using (supported_B L support support).smul (-1 : ℝ)
  fin_cases j
  · exact initial
  · exact first
  · exact ((((first.diagonal nu L).add (first.convection initial base phased L)).add
      (initial.convection first (first_supported base) (first_supported phased) L)).smul (-(1 / 2)))
  · exact HasPhase.zero

/-- Evaluation in physical time preserves the coefficientwise phase relation. -/
theorem value_hasPhase {K : IntMatrix} {φ : Fin 3 → ℝ} {c c' : Fin 4 → Coeff}
    (coefficients : ∀ j, HasPhase K φ (c j) (c' j)) (t : ℝ) :
    HasPhase K φ (PhysicalTimePolynomial.value c t) (PhysicalTimePolynomial.value c' t) := by
  simp only [PhysicalTimePolynomial.value_eq, Residual.polynomial_four]
  exact (((coefficients 0).add ((coefficients 1).smul t)).add ((coefficients 2).smul (t ^ 2))).add
    ((coefficients 3).smul (t ^ 3))

private theorem in_lattice {K : IntMatrix} {N : ℕ} {z : Coeff} (finite : OnCarrier (carrier K N) z) :
    Supported (latticeOf K) z := fun l outside => finite l (fun member => outside (carrier_lattice K N member))

/-- The original seed phases can be applied after forming every Taylor coefficient. -/
theorem coefficients_of_initial_hasPhase {K : IntMatrix} (determinant : K.det ≠ 0) (φ : Fin 3 → ℚ)
    (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) (j : Fin 4) :
    HasPhase K (fun i => (φ i : ℝ))
      (DegreeTwoTaylor.coefficients nu L (initialField K 0 A) j)
      (DegreeTwoTaylor.coefficients nu L (initialField K φ A) j) :=
  coefficients_hasPhase (PhaseTransfer.initial_hasPhase determinant φ A)
    (in_lattice (initialField_onCarrier (N := 1) le_rfl K 0 A))
    (in_lattice (initialField_onCarrier (N := 1) le_rfl K φ A)) nu L j

/-- The Euclidean norm of every Taylor power at a physical mode is phase independent. -/
theorem coefficient_norm_eq_zero_phases {K : IntMatrix} (determinant : K.det ≠ 0) (φ : Fin 3 → ℚ)
    (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) (j : Fin 4) (m : Mode) :
    ‖DegreeTwoTaylor.coefficients nu L (initialField K φ A) j (frequency K m)‖ =
      ‖DegreeTwoTaylor.coefficients nu L (initialField K 0 A) j (frequency K m)‖ := by
  rw [coefficients_of_initial_hasPhase determinant φ A nu L j m, norm_smul, Residual.norm_phase, one_mul]

/-- For the same Taylor field, the bilinear pressure has exactly the same output phase.
The prescribed pressure potential can be added separately with its own phases. -/
theorem pressure_of_initial_hasPhase {K : IntMatrix} (determinant : K.det ≠ 0) (φ : Fin 3 → ℚ)
    (A : Fin 3 → Fin 3 → ℚ) (nu : ℝ) (L : Lengths) (t : ℝ) (m : Mode) :
    let v := PhysicalTimePolynomial.value (DegreeTwoTaylor.coefficients nu L (initialField K 0 A)) t
    let v' := PhysicalTimePolynomial.value (DegreeTwoTaylor.coefficients nu L (initialField K φ A)) t
    Pressure.pressure L v' v' (frequency K m) =
      Residual.phase (fun i => (φ i : ℝ)) m * Pressure.pressure L v v (frequency K m) := by
  intro v v'
  have phase : HasPhase K (fun i => (φ i : ℝ)) v v' :=
    value_hasPhase (coefficients_of_initial_hasPhase determinant φ A nu L) t
  have supported (turns : Fin 3 → ℚ) :
      Supported (latticeOf K)
        (PhysicalTimePolynomial.value (DegreeTwoTaylor.coefficients nu L (initialField K turns A)) t) := by
    rw [PhysicalTimePolynomial.value_eq]
    exact in_lattice (Residual.polynomial_onCarrier
      (DegreeTwoTaylor.coefficients_catalogue determinant (initialField_onCarrier le_rfl K turns A) nu L) t)
  exact phase.pressure phase (supported 0) (supported φ) L m

/-- The primary seed has the same phase relation at the fixture viscosity. -/
theorem primary_value_hasPhase (t : ℝ) :
    HasPhase fixtureK (fun i => (PrimarySeeds.turns i : ℝ))
      (PhysicalTimePolynomial.value
        (DegreeTwoTaylor.coefficients (1 / 20) fixtureLengths (initialField fixtureK 0 PrimarySeeds.amplitudes)) t)
      (PhysicalTimePolynomial.value
        (DegreeTwoTaylor.coefficients (1 / 20) fixtureLengths PrimarySeeds.velocity) t) :=
  value_hasPhase (coefficients_of_initial_hasPhase (by rw [fixtureK_det]; norm_num)
    PrimarySeeds.turns PrimarySeeds.amplitudes (1 / 20) fixtureLengths) t

end Navier.Stokes3Analytic.Reference.DegreeTwoPhase

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoPhase.coefficients_hasPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoPhase.coefficients_hasPhase

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoPhase.coefficient_norm_eq_zero_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoPhase.coefficient_norm_eq_zero_phases

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoPhase.pressure_of_initial_hasPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoPhase.pressure_of_initial_hasPhase

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoPhase.primary_value_hasPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoPhase.primary_value_hasPhase
