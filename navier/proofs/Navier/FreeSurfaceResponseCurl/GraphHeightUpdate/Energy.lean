import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Modal

/-! Mechanical energy of the physical phase pair and its exact stage loss. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Modal

open Continuation
open GraphWindImpulse
open Navier.FreeSurfaceResponse Reconstruction
open Navier.Semantics FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def energy (c : WindCell) (k : Frequency) (x : Coefficients) : ℝ :=
  FreeSurfaceResponse.Temporal.energy (physicalState c k x)

def viscousPower (c : WindCell) (k : Frequency) (x : Coefficients) : ℝ :=
  ‖formVelocity c.parameters.parameters.semanticPoint k (form c k x)‖ ^ 2

def temporalLoss (c : WindCell) (k : Frequency) (old : Coefficients)
    (stages : Fin 2 → Coefficients) : ℝ :=
  match c.method with
  | .BackwardEuler =>
    FreeSurfaceResponse.Temporal.energy (physicalState c k (stages 0) - physicalState c k old)
  | .RadauIIA =>
    FreeSurfaceResponse.Temporal.radauLoss (physicalState c k old) (fun j => physicalState c k (stages j))

def viscousLoss (c : WindCell) (k : Frequency) (stages : Fin 2 → Coefficients) : ℝ :=
  (c.duration : ℝ) * match c.method with
    | .BackwardEuler => viscousPower c k (stages 0)
    | .RadauIIA => FreeSurfaceResponse.Temporal.weighted (fun j => viscousPower c k (stages j))

theorem energy_nonneg (c : WindCell) (k : Frequency) (x : Coefficients) : 0 ≤ energy c k x := by
  unfold energy FreeSurfaceResponse.Temporal.energy
  positivity

theorem temporalLoss_nonneg (c : WindCell) (k : Frequency) (old : Coefficients)
    (stages : Fin 2 → Coefficients) : 0 ≤ temporalLoss c k old stages := by
  cases h : c.method
  · simp only [temporalLoss, h, FreeSurfaceResponse.Temporal.energy]
    positivity
  · simpa only [temporalLoss, h] using
      FreeSurfaceResponse.Temporal.radauLoss_nonnegative (physicalState c k old)
        (fun j => physicalState c k (stages j))

theorem viscousLoss_nonneg (c : WindCell) (k : Frequency) (stages : Fin 2 → Coefficients)
    (time : 0 ≤ (c.duration : ℝ)) : 0 ≤ viscousLoss c k stages := by
  apply mul_nonneg time
  cases c.method
  · unfold viscousPower
    positivity
  · unfold FreeSurfaceResponse.Temporal.weighted viscousPower
    positivity

/-- The actual kinetic and gravity-capillary energy contracts by the
algebraic-stability loss and physical viscosity in both implicit methods. -/
theorem UnitStep.energy_account {c : WindCell} {k : Frequency} (step : UnitStep c k)
    (a b : Fin 2 → ℚ) (time : (c.duration : ℝ) ≠ 0) :
    let old := scalePhases unitInitial a b
    let stages := fun j => scalePhases (step.stage j) a b
    energy c k (scalePhases step.endpoint a b) + temporalLoss c k old stages + viscousLoss c k stages =
      energy c k old := by
  let mode := unforcedMode c k
  let steps : ∀ m : Fin 3, UnitStep mode (mode.frequency m) := fun _ => step.atMode
  let old := bandInitial (fun _ => a) (fun _ => b)
  let stages := bandStages mode steps (fun _ => a) (fun _ => b)
  have fit : TrueArea.RealHomogeneous mode old.coefficients (fun j => (stages j).coefficients) :=
    TrueArea.realHomogeneous_of_split (band_fits mode steps (fun _ => a) (fun _ => b))
  have modeAccount := TrueArea.realMode_account mode _ _ fit time 0
  have old_eq : old.coefficients 0 = scalePhases unitInitial a b := bandInitial_coefficients _ _ _
  have stage_eq (j : Fin 2) : (stages j).coefficients 0 = scalePhases (step.stage j) a b :=
    bandStages_coefficients _ _ _ _ _ _
  simp only [TrueArea.realModeLoss, TrueArea.realModeDissipation, TrueArea.realEndState,
    TrueArea.realState, TrueArea.realForm, Wake.slab] at modeAccount
  simp only [old_eq, stage_eq] at modeAccount
  dsimp only
  have eq :
      energy c k (scalePhases step.endpoint a b) - energy c k (scalePhases unitInitial a b) +
        temporalLoss c k (scalePhases unitInitial a b) (fun j => scalePhases (step.stage j) a b) +
        viscousLoss c k (fun j => scalePhases (step.stage j) a b) = 0 := modeAccount
  linarith only [eq]

theorem UnitStep.energy_nonincrease {c : WindCell} {k : Frequency} (step : UnitStep c k)
    (a b : Fin 2 → ℚ) (time : 0 < (c.duration : ℝ)) :
    energy c k (scalePhases step.endpoint a b) ≤ energy c k (scalePhases unitInitial a b) := by
  have account := step.energy_account a b time.ne'
  dsimp only at account
  linarith only [account, temporalLoss_nonneg c k (scalePhases unitInitial a b)
    (fun j => scalePhases (step.stage j) a b),
    viscousLoss_nonneg c k (fun j => scalePhases (step.stage j) a b) time.le]

private def weightedRowScale (c : WindCell) (k : Frequency) (r : Fin 17) : ℚ :=
  if r.val = 16 then c.parameters.restoring k else 1

private theorem weightedRowScale_cast (c : WindCell) (k : Frequency) (r : Fin 17) :
    (weightedRowScale c k r : ℝ) = rowScale c.parameters.parameters k r := by
  by_cases h : r.val = 16 <;> simp [weightedRowScale, rowScale, h, c.parameters.restoring_cast]

/-- The scalar quadratic evaluated by the exact solver. The height weight
applies to the form pairing and the kinematic mass entry remains one. -/
def scalarQuadratic (c : WindCell) (k : Frequency) (entries : Fin 17 → Fin 17 → ℚ) (x : ScalarState) : ℚ :=
  ∑ r : Fin 17, activeQ c.order r * x r *
    (weightedRowScale c k r * ∑ i : Fin 17, activeQ c.order i * (entries i r * x i))

def scalarEnergy (c : WindCell) (k : Frequency) (x : ScalarState) : ℚ :=
  scalarQuadratic c k (massQ c.parameters k) x / 2

def scalarViscousPower (c : WindCell) (k : Frequency) (x : ScalarState) : ℚ :=
  scalarQuadratic c k (spatialQ c.parameters k) x

theorem scalarEnergy_unitInitial (c : WindCell) (k : Frequency) :
    scalarEnergy c k unitInitial = c.parameters.restoring k / 2 := by
  have offHeight (r : Fin 17) (different : r ≠ heightRow) : unitInitial r = 0 := by
    rcases row_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · simp [unitInitial]
    · simp [unitInitial]
    · exact (different rfl).elim
  have entry : (∑ i : Fin 17,
      activeQ c.order i * (massQ c.parameters k i heightRow * unitInitial i)) = 1 := by
    rw [Finset.sum_eq_single heightRow]
    · simp [massQ, activeQ, unitInitial]
    · intro i _ different
      simp [offHeight i different]
    · simp
  unfold scalarEnergy scalarQuadratic
  rw [Finset.sum_eq_single heightRow]
  · rw [entry]
    simp [activeQ, weightedRowScale, unitInitial, show heightRow.val = 16 by rfl]
  · intro r _ different
    simp [offHeight r different]
  · simp

private theorem formPair (c : WindCell) (k : Frequency) (entries : Fin 17 → Fin 17 → ℚ)
    (L : W c.parameters.parameters.semanticPoint k →L[ℝ]
      StrongDual ℝ (W c.parameters.parameters.semanticPoint k))
    (basis : ∀ (i r : Fin 17) (a ph : Fin 2),
      L (basisForm c.parameters.parameters k i a) (basisForm c.parameters.parameters k r ph) =
        if a = ph then rowScale c.parameters.parameters k r * (entries i r : ℝ) else 0)
    (x : Coefficients) :
    L (form c k x) (form c k x) =
      ∑ ph : Fin 2, ∑ r : Fin 17, (activeQ c.order r : ℝ) * x r ph *
        (rowScale c.parameters.parameters k r *
          ∑ i : Fin 17, (activeQ c.order i : ℝ) * ((entries i r : ℝ) * x i ph)) := by
  unfold form
  rw [residual_work, rowWork, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ph _ => Finset.sum_congr rfl fun r _ => ?_
  rw [evaluate_matrix c.parameters.parameters k c.order L entries basis, activeQ_cast]

private theorem formPair_scale (c : WindCell) (k : Frequency) (entries : Fin 17 → Fin 17 → ℚ)
    (L : W c.parameters.parameters.semanticPoint k →L[ℝ]
      StrongDual ℝ (W c.parameters.parameters.semanticPoint k))
    (basis : ∀ (i r : Fin 17) (a ph : Fin 2),
      L (basisForm c.parameters.parameters k i a) (basisForm c.parameters.parameters k r ph) =
        if a = ph then rowScale c.parameters.parameters k r * (entries i r : ℝ) else 0)
    (x : ScalarState) (a b : Fin 2 → ℚ) :
    L (form c k (scalePhases x a b)) (form c k (scalePhases x a b)) =
      ∑ ph : Fin 2, phaseValue (a ph) (b ph) ^ 2 * (scalarQuadratic c k entries x : ℝ) := by
  rw [formPair c k entries L basis]
  refine Finset.sum_congr rfl fun ph _ => ?_
  simp only [scalePhases, scalarQuadratic, Rat.cast_sum, Rat.cast_mul, weightedRowScale_cast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

/-- The native unit-height kinetic mass and restoring quadratic use the
physical mechanical energy for each of the two independently scaled phases. -/
theorem energy_scalePhases (c : WindCell) (k : Frequency) (x : ScalarState) (a b : Fin 2 → ℚ) :
    energy c k (scalePhases x a b) =
      ∑ ph : Fin 2, phaseValue (a ph) (b ph) ^ 2 * (scalarEnergy c k x : ℝ) := by
  unfold energy FreeSurfaceResponse.Temporal.energy physicalState
  rw [← real_inner_self_eq_norm_sq, ← pivot_apply]
  let p := c.parameters.parameters
  let L := (pivot p.semanticPoint k).comp (stateInclusion p.semanticPoint k)
  change L (form c k (scalePhases x a b)) (form c k (scalePhases x a b)) / 2 = _
  rw [formPair_scale c k (massQ c.parameters k) L (nativeMass_basis c.parameters k)]
  simp only [scalarEnergy, Rat.cast_div, Rat.cast_ofNat, ← mul_div_assoc, Finset.sum_div]

/-- The height and kinematic coupling cancels in the spatial quadratic. The
remaining form is the slab's viscous power. -/
theorem viscousPower_scalePhases (c : WindCell) (k : Frequency) (x : ScalarState) (a b : Fin 2 → ℚ) :
    viscousPower c k (scalePhases x a b) =
      ∑ ph : Fin 2, phaseValue (a ph) (b ph) ^ 2 * (scalarViscousPower c k x : ℝ) := by
  rw [viscousPower, ← coupledForm_self]
  exact formPair_scale c k _ _ (nativeSpatial_basis c.parameters k) x a b

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Modal
