import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Install
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Energy

/-! Exact comparison of two forced solves through the original joined cell. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Continuation GraphWindImpulse
open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponseSource Capture
open Navier.FreeSurfaceResponseDetailSource
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def sourceCell (c : Trajectory) : WindCell := sourceWindCell c.receipt c.admitted

/-- When the retained Gram inverse is certified, the rows alone determine
the same active coordinates as the scaled unit solve. -/
theorem retained_coordinates_of_rows (next : Trajectory) (a b : Modal.PhaseLimbs)
    (unit : ∀ m : Fin 3, Modal.UnitStep (sourceCell next) ((sourceCell next).frequency m))
    (inverse : TrueArea.CheckedInverse (sourceCell next).parameters (sourceCell next).order)
    (actual : Wake.SplitStages) (fits : Wake.Homogeneous (sourceCell next) (Modal.bandInitial a b) actual)
    (j : Fin 2) (m : Fin 3) (r : Fin 17) (ph : Fin 2)
    (time : j.val < stageCount (sourceCell next).method) (active : (sourceCell next).ActiveRow r) :
    (actual j).coefficients m r ph = Modal.scalePhases ((unit m).stage j) (a m) (b m) r ph := by
  rw [← Modal.bandStages_coefficients (sourceCell next) unit a b j m]
  exact TrueArea.realForced_active_unique (sourceCell next).zeroLoad rfl inverse next.duration_pos
    (TrueArea.realHomogeneous_of_split fits)
    (TrueArea.realHomogeneous_of_split (Modal.band_fits (sourceCell next) unit a b))
    j m r ph time active

/-- The original successor is solved twice with its unchanged affine wind.
The stage comparison checks the exact limbs, independently of the physical
conversion and any table of reported observables. -/
structure RetainedWake (first next : Trajectory) (a b : Modal.PhaseLimbs) where
  contact : ReceiptContact first.receipt next.receipt
  referenceStages : Stages
  carriedStages : Wake.SplitStages
  referenceRows : (sourceCell next).Fits (sourceBase first.receipt) referenceStages
  carriedRows : Wake.Forced (sourceCell next) (installHeight (Feedback.beforeFirst first) a b).state carriedStages
  unitSteps : ∀ m : Fin 3, Modal.UnitStep (sourceCell next) ((sourceCell next).frequency m)
  checkedDifference : ∀ (j : Fin 2) (m : Fin 3) (r : Fin 17) (ph : Fin 2),
    j.val < stageCount (sourceCell next).method → (sourceCell next).ActiveRow r →
    let δ := (carriedStages j).sub (Feedback.rationalState (referenceStages j))
    let unit := Modal.bandStages (sourceCell next) unitSteps a b j
    δ.rational.coordinate m r ph = unit.rational.coordinate m r ph ∧
      δ.inverseRootTwo.coordinate m r ph = unit.inverseRootTwo.coordinate m r ph

namespace RetainedWake

variable {first next : Trajectory} {a b : Modal.PhaseLimbs}

def reference (wake : RetainedWake first next a b) : Feedback.Path :=
  ⟨next, (Feedback.beforeFirst first).state, fun j => Feedback.rationalState (wake.referenceStages j)⟩

def carried (wake : RetainedWake first next a b) : Feedback.Path :=
  ⟨next, (installHeight (Feedback.beforeFirst first) a b).state, wake.carriedStages⟩

def difference (wake : RetainedWake first next a b) (j : Fin 2) : Wake.SplitState :=
  (wake.carried.stages j).sub (wake.reference.stages j)

def unitStages (wake : RetainedWake first next a b) : Wake.SplitStages :=
  Modal.bandStages (sourceCell next) wake.unitSteps a b

theorem reference_initial (wake : RetainedWake first next a b) :
    wake.reference.old.coefficients = Meaning.old next.receipt := by
  exact (Feedback.rationalState_coefficients _).trans wake.contact.base_coefficients

theorem carried_initial (wake : RetainedWake first next a b) :
    wake.carried.old.coefficients = Meaning.old next.receipt + (Modal.bandInitial a b).coefficients := by
  funext m
  change (wake.reference.old.add (Modal.bandInitial a b)).coefficients m = _
  rw [Wake.SplitState.coefficients_add, congrFun wake.reference_initial m]
  rfl

theorem reference_forced (wake : RetainedWake first next a b) : wake.reference.Forced := by
  refine ⟨wake.referenceRows, ?_⟩
  simpa only [reference, Feedback.beforeFirst, Feedback.Path.wind, Feedback.rationalState,
    Wake.subState, sub_self, sourceCell] using Wake.fits_sub wake.referenceRows wake.referenceRows

theorem carried_forced (wake : RetainedWake first next a b) : wake.carried.Forced :=
  wake.carriedRows

/-- Both paths use the stage equations denoted by the next receipt. -/
theorem original_rows (wake : RetainedWake first next a b) (domain : Meaning.Domain next.receipt)
    (j : Fin 2) (m : Fin 3) (r : Fin 17) (ph : Fin 2)
    (time : j.val < stageCount next.receipt.method) (active : (sourceCell next).ActiveRow r) :
    originalStageRow next.receipt domain (Meaning.old next.receipt)
      (fun k => (wake.reference.stages k).coefficients) m j r ph = 0 ∧
    originalStageRow next.receipt domain (Meaning.old next.receipt + (Modal.bandInitial a b).coefficients)
      (fun k => (wake.carried.stages k).coefficients) m j r ph = 0 := by
  constructor
  · rw [← wake.reference_initial]
    exact wake.reference.original_rows wake.reference_forced domain m j r ph time active
  · rw [← wake.carried_initial]
    exact wake.carried.original_rows wake.carried_forced domain m j r ph time active

/-- Subtraction cancels the original wind on every active row. -/
theorem difference_homogeneous (wake : RetainedWake first next a b) :
    Wake.Homogeneous (sourceCell next) (Modal.bandInitial a b) wake.difference := by
  have rows := Wake.forced_sub wake.carried_forced wake.reference_forced
  change Wake.Homogeneous (sourceCell next) ((wake.reference.old.add (Modal.bandInitial a b)).sub wake.reference.old)
    wake.difference at rows
  have initial (x y : Wake.SplitState) : (x.add y).sub x = y := by
    apply congrArg₂ Wake.SplitState.mk <;> apply StageState.ext <;>
      simp [Wake.SplitState.add, Wake.addState, Wake.subState]
  rwa [initial] at rows

theorem scaled_unit_homogeneous (wake : RetainedWake first next a b) :
    Wake.Homogeneous (sourceCell next) (Modal.bandInitial a b) wake.unitStages :=
  Modal.band_fits (sourceCell next) wake.unitSteps a b

/-- The independent forced-minus-forced replay and scaled unit response
denote the same active physical coordinates, including both height phases. -/
theorem difference_coefficients (wake : RetainedWake first next a b)
    (j : Fin 2) (m : Fin 3) (r : Fin 17) (ph : Fin 2)
    (time : j.val < stageCount (sourceCell next).method) (active : (sourceCell next).ActiveRow r) :
    (wake.difference j).coefficients m r ph =
      Modal.scalePhases ((wake.unitSteps m).stage j) (a m) (b m) r ph := by
  have check := wake.checkedDifference j m r ph time active
  change (wake.difference j).rational.coordinate m r ph = (wake.unitStages j).rational.coordinate m r ph ∧
    (wake.difference j).inverseRootTwo.coordinate m r ph =
      (wake.unitStages j).inverseRootTwo.coordinate m r ph at check
  rw [← Modal.bandStages_coefficients (sourceCell next) wake.unitSteps a b j m]
  change (wake.difference j).coefficients m r ph = (wake.unitStages j).coefficients m r ph
  simp only [Wake.SplitState.coefficients, carryCoefficients, StageState.coefficients, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, check.1, check.2]

theorem difference_mode_energy (wake : RetainedWake first next a b) (j : Fin 2) (m : Fin 3)
    (time : j.val < stageCount (sourceCell next).method) :
    Modal.energy (sourceCell next) ((sourceCell next).frequency m) ((wake.difference j).coefficients m) =
      Modal.energy (sourceCell next) ((sourceCell next).frequency m)
        (Modal.scalePhases ((wake.unitSteps m).stage j) (a m) (b m)) := by
  let c := sourceCell next
  have forms :
      Modal.form c (c.frequency m) ((wake.difference j).coefficients m) =
        Modal.form c (c.frequency m) (Modal.scalePhases ((wake.unitSteps m).stage j) (a m) (b m)) := by
    unfold Modal.form value
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ph _ => ?_
    by_cases activeRow : c.ActiveRow r
    · rw [wake.difference_coefficients j m r ph time activeRow]
    · have inactive : active (c.order .poloidal) (c.order .transverse) r = 0 := by
        unfold WindCell.ActiveRow active at *
        split_ifs at * <;> simp_all
      simp only [inactive, zero_mul]
  exact congrArg (fun v => FreeSurfaceResponse.Temporal.energy
    (FreeSurfaceModeStateSpace.stateInclusion c.parameters.parameters.semanticPoint (c.frequency m) v)) forms

theorem stage_transverse (wake : RetainedWake first next a b) (j : Fin 2) (m : Fin 3) (i : Fin 8)
    (ph : Fin 2) (time : j.val < stageCount (sourceCell next).method)
    (active : (sourceCell next).ActiveRow (transverseRow i)) :
    (wake.difference j).coefficients m (transverseRow i) ph = 0 := by
  rw [wake.difference_coefficients j m (transverseRow i) ph time active]
  simp [Modal.scalePhases]

def heightPhases (wake : RetainedWake first next a b) (m : Fin 3) : PhaseVector :=
  WithLp.toLp 2 (Modal.scalePhases (wake.unitSteps m).endpoint (a m) (b m) heightRow)

def surfaceDifference (wake : RetainedWake first next a b) (x : Horizontal) : ℝ :=
  Wake.surface next.parameters wake.carried.endpoint x - Wake.surface next.parameters wake.reference.endpoint x

theorem lastStage_active (c : WindCell) : (lastStage c.method).val < stageCount c.method := by
  cases c.method <;> simp [lastStage, stageCount]

theorem heightRow_active (c : WindCell) : c.ActiveRow heightRow := by
  norm_num [WindCell.ActiveRow, active, heightRow]

theorem surfaceDifference_eq_phase (wake : RetainedWake first next a b) (x : Horizontal) :
    wake.surfaceDifference x = physicalHeight next.parameters wake.heightPhases x := by
  rw [surfaceDifference, ← Wake.surface_sub]
  change Wake.surface next.parameters (wake.difference (lastStage (sourceCell next).method)) x = _
  unfold Wake.surface
  congr 1
  funext m
  apply PiLp.ext
  intro ph
  exact wake.difference_coefficients _ m heightRow ph
    (lastStage_active _) (heightRow_active _)

end RetainedWake
end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
