import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Controls
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.State

/-! A unit Backward Euler wind cell with flat initial height and an explicit
poloidal increment in the incoming velocity. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Controls

open Polynomial Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Controls (unitParameters)
open Navier.FreeSurfaceResponseCurl.Projection.Controls
open Navier.FreeSurfaceResponseDetail (Sector)
open Navier.Semantics FreeSurfacePolynomialDenotation
open Continuation
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000

noncomputable section

def wind (m : Fin 3) : TractionQ :=
  ⟨0, fun axis ph => if m = 0 ∧ axis = 1 ∧ ph = 0 then 1 else 0⟩

def crossedCell : WindCell :=
  ⟨unitParameters, fun _ => 2, responseBand.frequency, 1, .BackwardEuler, wind, wind⟩

/-- The old transverse amplitudes are the negative mass inverse of the unit
shear load, so both transverse amplitudes vanish at the end of the cell. -/
def flatOld : StageState where
  velocity := fun s m ph i =>
    if s = .transverse ∧ m = 0 ∧ ph = 0 then
      if i = 0 then -8 else if i = 1 then -20 else 0
    else 0
  height := 0

/-- These are the incoming poloidal amplitudes obtained by solving the mass
equations backwards from the specified endpoint. The incoming height is zero. -/
def initialIncrement (a : ℚ) : StageState where
  velocity := fun s m ph i =>
    if s = .poloidal ∧ m = 1 ∧ ph = 0 then
      if i = 0 then (59045 / 2297) * a else if i = 1 then (80080 / 2297) * a else 0
    else 0
  height := 0

def oldState (a : ℚ) : StageState := Wake.addState flatOld (initialIncrement a)

/-- The first poloidal shape has unit lid trace, giving the endpoint
kinematic equation `a - 0 = a` in the unit cell. -/
def endState (a : ℚ) : StageState where
  velocity := fun s m ph i => if s = .poloidal ∧ m = 1 ∧ ph = 0 ∧ i = 0 then a else 0
  height := fun m ph => if m = 1 ∧ ph = 0 then a else 0

private theorem X_monomial : (X : Polynomial ℚ) = monomial 1 1 := by
  simpa using Polynomial.X_pow_eq_monomial (R := ℚ) 1

local macro "reduce_moments" : tactic =>
  `(tactic| norm_num [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X_pow,
    Polynomial.derivative_C_mul, Polynomial.derivative_monomial, Polynomial.X_pow_eq_monomial, X_monomial,
    add_mul, mul_add, sub_mul, mul_sub, Polynomial.monomial_mul_monomial, Polynomial.C_mul_monomial,
    Polynomial.monomial_mul_C, ← Polynomial.C_mul, FreeSurfacePolynomial.moment_add, moment_sub,
    moment_monomial, moment_C, moment_one, moment_zero])

private theorem poloidal_mass (i j : Fin 2) :
    poloidalMassQ unitParameters (responseBand.frequency 1) (Fin.castLE (by decide) i)
        (Fin.castLE (by decide) j) = (![![8 / 15, 1 / 120], ![1 / 120, 3 / 70]] : Fin 2 → Fin 2 → ℚ) i j := by
  fin_cases i <;> fin_cases j
  all_goals norm_num [poloidalMassQ, poloidal, Fin.castLE, beta0, beta1, unitParameters,
    RationalParameters.lambda, catalogue_words, Matrix.tail_cons]
  all_goals reduce_moments

private theorem poloidal_strain (j : Fin 2) :
    poloidalStrainQ unitParameters (responseBand.frequency 1) 0 (Fin.castLE (by decide) j) =
      (![127 / 15, 17 / 10] : Fin 2 → ℚ) j := by
  fin_cases j
  all_goals norm_num [poloidalStrainQ, poloidal, Fin.castLE, beta0, beta1, unitParameters,
    RationalParameters.lambda, catalogue_words, Matrix.tail_cons]
  all_goals reduce_moments

private theorem transverse_mass (i j : Fin 2) :
    transverseMassQ unitParameters (responseBand.frequency 0) (Fin.castLE (by decide) i)
        (Fin.castLE (by decide) j) = (![![1 / 3, -1 / 12], ![-1 / 12, 1 / 30]] : Fin 2 → Fin 2 → ℚ) i j := by
  have first : (transversePotential 0).polynomial.derivative = (X : Polynomial ℚ) := shape_transverse_zero
  have second : (transversePotential 1).polynomial.derivative = (X : Polynomial ℚ) ^ 2 - X :=
    shape_transverse_one
  fin_cases i <;> fin_cases j
  all_goals norm_num [transverseMassQ, first, second, Fin.castLE,
    unitParameters, RationalParameters.lambda, catalogue_words, Matrix.tail_cons]
  all_goals reduce_moments

private theorem active_support (f : Fin 17 → ℚ) :
    (∑ j, activeQ crossedCell.order j * f j) =
      f (poloidalRow 0) + f (poloidalRow 1) + f (transverseRow 0) + f (transverseRow 1) + f heightRow := by
  norm_num [Fin.sum_univ_succ, activeQ, rowKind, crossedCell, poloidalRow, transverseRow, heightRow]
  change f 0 + (f 1 + (f 8 + (f 9 + f 16))) = f 0 + f 1 + f 8 + f 9 + f 16
  ring

private theorem active_rows {r : Fin 17} (hr : crossedCell.ActiveRow r) :
    r = poloidalRow 0 ∨ r = poloidalRow 1 ∨ r = transverseRow 0 ∨ r = transverseRow 1 ∨ r = heightRow := by
  fin_cases r
  all_goals norm_num [WindCell.ActiveRow, crossedCell, active] at hr
  all_goals norm_num [poloidalRow, transverseRow, heightRow] <;> rfl

/-- The exact original momentum and kinematic rows of the unit-duration cell. -/
theorem crossed_fits (a : ℚ) :
    crossedCell.Fits (oldState a) (fun _ => endState a) := by
  intro m j r ph time row
  have jFirst : j = 0 := Fin.ext (by change j.val < 1 at time; omega)
  subst j
  have distinct : Sector.transverse ≠ .poloidal := by decide
  have distinct' : Sector.poloidal ≠ .transverse := by decide
  have mp00 : poloidalMassQ unitParameters (responseBand.frequency 1) 0 0 = 8 / 15 :=
    poloidal_mass 0 0
  have mp01 : poloidalMassQ unitParameters (responseBand.frequency 1) 0 1 = 1 / 120 :=
    poloidal_mass 0 1
  have mp10 : poloidalMassQ unitParameters (responseBand.frequency 1) 1 0 = 1 / 120 :=
    poloidal_mass 1 0
  have mp11 : poloidalMassQ unitParameters (responseBand.frequency 1) 1 1 = 3 / 70 :=
    poloidal_mass 1 1
  have sp00 : poloidalStrainQ unitParameters (responseBand.frequency 1) 0 0 = 127 / 15 :=
    poloidal_strain 0
  have sp01 : poloidalStrainQ unitParameters (responseBand.frequency 1) 0 1 = 17 / 10 :=
    poloidal_strain 1
  have mt00 : transverseMassQ unitParameters (responseBand.frequency 0) 0 0 = 1 / 3 :=
    transverse_mass 0 0
  have mt01 : transverseMassQ unitParameters (responseBand.frequency 0) 0 1 = -1 / 12 :=
    transverse_mass 0 1
  have mt10 : transverseMassQ unitParameters (responseBand.frequency 0) 1 0 = -1 / 12 :=
    transverse_mass 1 0
  have mt11 : transverseMassQ unitParameters (responseBand.frequency 0) 1 1 = 1 / 30 :=
    transverse_mass 1 1
  rcases active_rows row with rfl | rfl | rfl | rfl | rfl
  all_goals simp only [WindCell.rowResidual, active_support, stageRate_coordinate]
  all_goals fin_cases m <;> fin_cases ph
  all_goals norm_num [crossedCell, WindCell.load, TractionQ.affine, stageNode, stageRateQ,
    oldState, Wake.addState, endState, flatOld, initialIncrement, wind, massQ, spatialQ, forceQ, poloidalTop,
    poloidalForceQ, transverseForceQ, turnedLongitudinalQ, longitudinalQ, transverseQ,
    transverseTop, waveQ, distinct, distinct', catalogue_words, Matrix.cons_val_two, Matrix.tail_cons]
  all_goals norm_num [mp00, mp01, mp10, mp11, sp00, sp01, mt00, mt01, mt10, mt11]
  all_goals norm_num [unitParameters, catalogue_words, RationalParameters.lambda, RationalParameters.restoring,
    Matrix.cons_val_two] <;> ring

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Controls
