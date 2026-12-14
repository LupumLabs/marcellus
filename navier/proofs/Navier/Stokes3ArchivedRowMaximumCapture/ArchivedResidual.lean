import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualRows
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedContinuation

/-! Exact rational pi-polynomials for every residual coefficient of the two original slabs. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Lattice Supplier FinitePath Bilinear
open EnergyBasis (vecC normSq fixture_scaled norm_kappa_sq)
open ArchivedCorrection (ArchiveRow firstRows secondRows firstCoefficients secondCoefficients archived_initial)
open ArchivedCaps (coefficients first_coefficients second_coefficients first_nodup_keys second_nodup_keys
  first_finite second_finite)
open ArchivedContinuation (first second)

set_option autoImplicit false

/-- Rational coordinate vectors for powers zero, one and two of physical pi. -/
structure Parts where
  rate : Fin 3 → ℚ
  convection : Fin 3 → ℚ
  diagonal : Fin 3 → ℚ

noncomputable def Parts.value (p : Parts) (i : Fin 3) : ℝ :=
  (p.rate i : ℝ) + Real.pi * (p.convection i : ℝ) + Real.pi ^ 2 * (p.diagonal i : ℝ)

/-- The exact imaginary-signed rational residual, kept split only by the powers of pi. -/
def evaluate (rows : List ArchiveRow) (d : Fin 7) (m : Mode) : Parts :=
  let a (q : Fin 4) := lookup rows q m
  let b (p q : Fin 4) := project m (gather rows p q m)
  let viscousScale : ℚ := (normSq (integerWave m) : ℚ) / 4500
  ⟨![a 1, (2 : ℚ) • a 2, (3 : ℚ) • a 3, 0, 0, 0, 0] d,
   (1 / 15 : ℚ) • ![b 0 0, b 0 1 + b 1 0, b 0 2 + b 1 1 + b 2 0,
    b 0 3 + b 1 2 + b 2 1 + b 3 0, b 1 3 + b 2 2 + b 3 1,
    b 2 3 + b 3 2, b 3 3] d,
   viscousScale • ![a 0 - lookup firstRows 0 m, a 1, a 2, a 3, 0, 0, 0] d⟩

private theorem coeff_formula {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    (d : Fin 7) (m : Mode) :
    Residual.residualCoefficients (1 / 20) fixtureLengths 2 (coefficients firstRows 0)
        (coefficients rows) d (frequency fixtureK m) =
      character m • Residual.complexVector (evaluate rows d m).value := by
  have projected (p q : Fin 4) := convection_at keys p q m
  have fromRows (q : Fin 4) := coefficient_at keys q m
  have force := coefficient_at first_nodup_keys 0 m
  have square := norm_kappa_sq fixture_scaled (frequency fixtureK m)
  change ‖kappa fixtureLengths (frequency fixtureK m)‖ ^ 2 =
    (Real.pi / (15 : ℕ)) ^ 2 * (normSq (integerWave m) : ℝ) at square
  fin_cases d <;> ext i <;>
    simp only [Residual.residualCoefficients, Residual.linearCoefficients, Residual.convectionCoefficients,
      evaluate, Parts.value, Residual.complexVector, Pi.add_apply, Pi.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    norm_num <;>
    simp only [Residual.diagonal, Pi.sub_apply, fromRows, projected, force, square, vecC,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow] <;>
    push_cast <;> norm_num
  all_goals try simp
  all_goals try ring_nf
  all_goals simp

private theorem force_eq : PrimarySeeds.velocity = coefficients firstRows 0 :=
  archived_initial.symm.trans (congrFun first_coefficients 0)

/-- The first slab uses its exact original coefficients and the original forcing row. -/
theorem first_at (d : Fin 7) (m : Mode) :
    Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity
        first.coeff d (frequency fixtureK m) =
      character m • Residual.complexVector (evaluate firstRows d m).value := by
  change Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity
      firstCoefficients d (frequency fixtureK m) = _
  rw [first_coefficients, force_eq]
  exact coeff_formula first_nodup_keys d m

/-- The second slab uses its independent coefficients and the same original forcing row. -/
theorem second_at (d : Fin 7) (m : Mode) :
    Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity
        second.coeff d (frequency fixtureK m) =
      character m • Residual.complexVector (evaluate secondRows d m).value := by
  change Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity
      secondCoefficients d (frequency fixtureK m) = _
  rw [second_coefficients, force_eq]
  exact coeff_formula second_nodup_keys d m

private theorem supported_residual {s : TwoSlab.Slab}
    (finite : ∀ q, OnCarrier s.carrier (s.coeff q)) (d : Fin 7) :
    OnCarrier (s.residualCarrier (carrier fixtureK 1))
      (Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity s.coeff d) := by
  have inside := Residual.linear_coefficients_onCarrier
    (PrimarySeeds.velocity_onCarrier.mono (Finset.subset_union_right : carrier fixtureK 1 ⊆
      s.carrier ∪ carrier fixtureK 1)) (fun q => (finite q).mono Finset.subset_union_left)
    (1 / 20) fixtureLengths 2 d
  exact (inside.mono Finset.subset_union_left).add ((Residual.convection_coefficients_onCarrier
    finite fixtureLengths d).mono Finset.subset_union_right)

/-- The finite sum for each exact first-slab cap includes the full residual union. -/
theorem first_supported (d : Fin 7) :
    OnCarrier (first.residualCarrier (carrier fixtureK 1))
      (Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff d) :=
  supported_residual first_finite d

/-- The finite sum for each exact second-slab cap includes the full residual union. -/
theorem second_supported (d : Fin 7) :
    OnCarrier (second.residualCarrier (carrier fixtureK 1))
      (Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff d) :=
  supported_residual second_finite d

theorem norm_character (m : Mode) : ‖character m‖ = 1 := by
  simp [character, Residual.norm_phase]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_at

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_at
