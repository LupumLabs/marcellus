import Navier.FreeSurfaceResponseCurl.Continuation.ControlsProfiles
import Navier.FreeSurfaceResponseCurl.Continuation.LinearStage
import Navier.FreeSurfaceResponseCurl.Continuation.ObservableHeight

/-! Two transverse shears have a nonzero projected normal velocity. A solved
wind cell converts its carried increment into a height difference. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation.Controls

open Navier.FreeSurfaceResponse Reconstruction Projection Transport
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.FreeSurfaceResponseSource.Capture (stageCount)
open Navier.Semantics FreeSurfaceModeFamily FreeSurfacePolynomialDenotation Polynomial
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

noncomputable section

private def unitParameters : RationalParameters :=
  ⟨1, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def wind (m : Fin 3) : TractionQ :=
  ⟨0, fun ax ph => if ph = 0 then
    if m = 0 ∧ ax = 1 then 1 else if m = 1 ∧ ax = 0 then -1 else 0
  else 0⟩

/-- A backward-Euler cell with an affine transverse wind load in the first two modes. -/
def contactCell : WindCell :=
  ⟨unitParameters, controlOrder, responseBand.frequency, 1 / 64, .BackwardEuler,
    fun _ => TractionQ.zero, wind⟩

def contactBase : StageState := ⟨shearPair 1 1, 0⟩

def contactRadical : StageState := ⟨durationRate (1 / 64) (shearPairRate 1 1), 0⟩

private def resetEndpoint : StageState := ⟨shearPair (67 / 68) (131 / 142), 0⟩

private def radicalEndpoint : StageState where
  velocity := fun s m ph i => if m = 2 then
    match s with
    | .poloidal => if ph = 0 then
        if i = 0 then 69824 / 3622325 else if i = 1 then 3916 / 103495 else 0
      else 0
    | .transverse => if ph = 1 ∧ i = 0 then 1 / 80 else 0
  else 0
  height := fun m ph => if m = 2 ∧ ph = 0 then 1091 / 3622325 else 0

def contactStages : StagePair := ⟨fun _ => resetEndpoint, fun _ => radicalEndpoint⟩

private theorem active_support (f : Fin 17 → ℚ) :
    (∑ j, activeQ controlOrder j * f j) =
      f (poloidalRow 0) + f (poloidalRow 1) + f (transverseRow 0) + f heightRow := by
  norm_num [Fin.sum_univ_succ, activeQ, rowKind, controlOrder, Projection.Controls.controlOrder,
    poloidalRow, transverseRow, heightRow]
  change f 0 + (f 1 + (f 8 + f 16)) = f 0 + f 1 + f 8 + f 16
  ring

private theorem contact_rows {row : Fin 17} (active_row : contactCell.ActiveRow row) :
    row = poloidalRow 0 ∨ row = poloidalRow 1 ∨ row = transverseRow 0 ∨ row = heightRow := by
  fin_cases row
  all_goals norm_num [WindCell.ActiveRow, contactCell, active, controlOrder,
    Projection.Controls.controlOrder] at active_row
  all_goals norm_num [poloidalRow, transverseRow, heightRow] <;> rfl

private theorem X_monomial : (X : Polynomial ℚ) = monomial 1 1 := by
  simpa using Polynomial.X_pow_eq_monomial (R := ℚ) 1

local macro "reduce_contact_moments" : tactic =>
  `(tactic| norm_num [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X_pow,
    Polynomial.derivative_C_mul, Polynomial.derivative_monomial, Polynomial.X_pow_eq_monomial, X_monomial,
    add_mul, mul_add, sub_mul, mul_sub, Polynomial.monomial_mul_monomial, Polynomial.C_mul_monomial,
    Polynomial.monomial_mul_C, ← Polynomial.C_mul, FreeSurfacePolynomial.moment_add, moment_monomial, moment_sub,
    moment_C, moment_one, moment_zero])

private theorem unit_mass_p (i j : Fin 2) :
    poloidalMassQ unitParameters (responseBand.frequency 2) (Fin.castLE (by decide) i)
        (Fin.castLE (by decide) j) = (![![7 / 15, 0], ![0, 19 / 525]] : Fin 2 → Fin 2 → ℚ) i j := by
  fin_cases i <;> fin_cases j
  all_goals norm_num [poloidalMassQ, poloidal, Fin.castLE, beta0, beta1, unitParameters,
    RationalParameters.lambda, catalogue_words, Matrix.cons_val_two, Matrix.tail_cons]
  all_goals reduce_contact_moments

private theorem unit_strain_p (i j : Fin 2) :
    poloidalStrainQ unitParameters (responseBand.frequency 2) (Fin.castLE (by decide) i)
      (Fin.castLE (by decide) j) = (![![127 / 15, 47 / 30], ![47 / 30, 39 / 35]] : Fin 2 → Fin 2 → ℚ) i j := by
  fin_cases i <;> fin_cases j
  all_goals norm_num [poloidalStrainQ, poloidal, Fin.castLE, beta0, beta1, unitParameters,
    RationalParameters.lambda, catalogue_words, Matrix.cons_val_two, Matrix.tail_cons]
  all_goals reduce_contact_moments

private theorem unit_mass_t (m : Fin 3) :
    transverseMassQ unitParameters (responseBand.frequency m) 0 0 =
      (![1 / 3, 4 / 3, 5 / 3] : Fin 3 → ℚ) m := by
  fin_cases m
  all_goals norm_num [transverseMassQ, unitParameters, RationalParameters.lambda, catalogue_words,
    first_shapes.2.2, Matrix.cons_val_two, Matrix.tail_cons]
  all_goals reduce_contact_moments

private theorem unit_strain_t (m : Fin 3) :
    transverseStrainQ unitParameters (responseBand.frequency m) 0 0 =
      (![4 / 3, 28 / 3, 40 / 3] : Fin 3 → ℚ) m := by
  fin_cases m
  all_goals norm_num [transverseStrainQ, unitParameters, RationalParameters.lambda, catalogue_words,
    first_shapes.2.2, Matrix.cons_val_two, Matrix.tail_cons]
  all_goals reduce_contact_moments

private theorem unit_mass_p00 :
    poloidalMassQ unitParameters (responseBand.frequency ⟨2, by decide⟩) 0 0 = 7 / 15 := unit_mass_p 0 0

private theorem unit_mass_p01 :
    poloidalMassQ unitParameters (responseBand.frequency ⟨2, by decide⟩) 0 1 = 0 := unit_mass_p 0 1

private theorem unit_mass_p10 :
    poloidalMassQ unitParameters (responseBand.frequency ⟨2, by decide⟩) 1 0 = 0 := unit_mass_p 1 0

private theorem unit_mass_p11 :
    poloidalMassQ unitParameters (responseBand.frequency ⟨2, by decide⟩) 1 1 = 19 / 525 := unit_mass_p 1 1

private theorem unit_strain_p00 :
    poloidalStrainQ unitParameters (responseBand.frequency ⟨2, by decide⟩) 0 0 = 127 / 15 := unit_strain_p 0 0

private theorem unit_strain_p01 :
    poloidalStrainQ unitParameters (responseBand.frequency ⟨2, by decide⟩) 0 1 = 47 / 30 := unit_strain_p 0 1

private theorem unit_strain_p10 :
    poloidalStrainQ unitParameters (responseBand.frequency ⟨2, by decide⟩) 1 0 = 47 / 30 := unit_strain_p 1 0

private theorem unit_strain_p11 :
    poloidalStrainQ unitParameters (responseBand.frequency ⟨2, by decide⟩) 1 1 = 39 / 35 := unit_strain_p 1 1

local macro "contact_rows_finish" : tactic =>
  `(tactic| (
    all_goals norm_num [contactStages, contactBase, contactRadical, resetEndpoint, radicalEndpoint,
      WindCell.load, WindCell.zeroLoad, contactCell, stageRate, stageRateQ, stageNode,
      StageState.coordinate_poloidal, StageState.coordinate_transverse, StageState.coordinate_height,
      TractionQ.affine, TractionQ.zero, wind, durationRate, shearPair, shearPairRate,
      Matrix.cons_val_two, Matrix.tail_cons, massQ, spatialQ, forceQ, poloidalTop, transverseTop,
      poloidalForceQ, transverseForceQ, turnedLongitudinalQ, longitudinalQ, transverseQ, waveQ,
      unit_mass_t, unit_strain_t, unit_mass_p00, unit_mass_p01, unit_mass_p10, unit_mass_p11,
      unit_strain_p00, unit_strain_p01, unit_strain_p10, unit_strain_p11]
    all_goals try simp (disch := decide) only [if_pos, if_neg]
    all_goals norm_num [RationalParameters.restoring, RationalParameters.lambda, unitParameters,
      catalogue_words, Matrix.cons_val_two, Matrix.tail_cons]))

/-- The rational reset path solves the original wind equations. -/
theorem contactReset_fits : contactCell.Fits contactBase contactStages.reset := by
  intro mode stage row phase activeStage activeRow
  have j : stage = 0 := Fin.ext (by change stage.val < 1 at activeStage; omega)
  subst stage
  rcases contact_rows activeRow with rfl | rfl | rfl | rfl
  all_goals simp only [WindCell.rowResidual, show contactCell.order = controlOrder from rfl,
    active_support]
  all_goals fin_cases mode <;> fin_cases phase
  contact_rows_finish

/-- The full homogeneous response, including the kinematic and transverse rows. -/
theorem contactRadical_fits : contactCell.zeroLoad.Fits contactRadical contactStages.radical := by
  intro mode stage row phase activeStage activeRow
  change contactCell.ActiveRow row at activeRow
  have j : stage = 0 := Fin.ext (by change stage.val < 1 at activeStage; omega)
  subst stage
  rcases contact_rows activeRow with rfl | rfl | rfl | rfl
  all_goals simp only [WindCell.rowResidual,
    show contactCell.zeroLoad.order = controlOrder from rfl, active_support]
  all_goals fin_cases mode <;> fin_cases phase
  contact_rows_finish

theorem contact_first_poloidal : shearPairRate 1 1 .poloidal 2 0 0 = 12 / 7 := by
  norm_num [shearPairRate]

theorem contact_first_projection (test : RealRate) :
    kineticPair unitParameters.parameters (activeVelocity unitParameters.parameters controlOrder test)
        (projectedAcceleration unitParameters.parameters controlOrder (shearPairRate 1 1)) =
      kineticPair unitParameters.parameters (activeVelocity unitParameters.parameters controlOrder test)
        (convectiveAcceleration (rationalVelocity unitParameters.parameters controlOrder (shearPair 1 1))) :=
  kineticProjection_of_fitsRate _ 1 1 (by norm_num [unitParameters, RationalParameters.parameters])
    (by norm_num [unitParameters, RationalParameters.parameters]) _ _ _ (shearPairFits 1 1) test

theorem contact_height_mse : nativeHeightMse (contactStages.radical 0) = 1190281 / 26242476811250 := by
  norm_num [nativeHeightMse, contactStages, radicalEndpoint, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Carry and reset share their join graph. The next genuinely solved wind
cell separates them in the physical full-period height norm. -/
theorem equal_join_graph_split_after_wind :
    let p := unitParameters.parameters
    contactCell.Fits contactBase contactStages.reset ∧
      contactCell.zeroLoad.Fits contactRadical contactStages.radical ∧
      (∀ test : RealRate, kineticPair p (activeVelocity p controlOrder test)
        (projectedAcceleration p controlOrder (shearPairRate 1 1)) =
          kineticPair p (activeVelocity p controlOrder test)
            (convectiveAcceleration (rationalVelocity p controlOrder (shearPair 1 1)))) ∧
      shearPairRate 1 1 .poloidal 2 0 0 = 12 / 7 ∧
      carriedGraph p contactBase contactRadical = resetGraph p contactBase ∧
      normalizedMean p (fun x => (carriedGraph p (contactStages.reset 0) (contactStages.radical 0) x -
        resetGraph p (contactStages.reset 0) x) ^ 2) = 1190281 / 26242476811250 ∧
      carriedGraph p (contactStages.reset 0) (contactStages.radical 0) ≠ resetGraph p (contactStages.reset 0) := by
  dsimp only
  refine ⟨contactReset_fits, contactRadical_fits, contact_first_projection, contact_first_poloidal,
    carriedGraph_eq_resetGraph_of_height_zero _ _ _ rfl, ?_, ?_⟩
  · rw [← nativeHeightMse_eq, contact_height_mse]
    norm_num
  · intro same
    have norm_eq := nativeHeightMse_eq unitParameters.parameters (contactStages.reset 0) (contactStages.radical 0)
    rw [contact_height_mse, same] at norm_eq
    norm_num [normalizedMean, FreeSurfaceHorizontalRealization.patchMean] at norm_eq

end
end Navier.FreeSurfaceResponseCurl.Continuation.Controls
