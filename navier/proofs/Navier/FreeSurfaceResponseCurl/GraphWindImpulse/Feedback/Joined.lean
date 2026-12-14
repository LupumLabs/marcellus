import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Path
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.WellPosed

/-! A joined successor is re-solved from the committed first endpoint. The
first cubic impulse determines the old velocity of an exact homogeneous
difference. The carried dense path includes its full stages and elevation. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback

open Continuation Projection Wake
open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseSource Capture
open NavierFreeSurfaceResponseSource.free_surface.response (Method)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def rationalState (state : StageState) : SplitState := ⟨state, ⟨0, 0⟩⟩

/-- Exact input stage rows on one original joined successor. The first kick
has already been expressed in the two coefficient limbs. -/
structure JoinedCell (first : Receipt) (next : Trajectory) (a b : Rate) where
  contact : ReceiptContact first next.receipt
  domain : Meaning.Domain next.receipt
  referenceStages : Stages
  carriedStages : SplitStages
  referenceRows : (sourceWindCell next.receipt next.admitted).Fits (sourceBase first) referenceStages
  carriedRows : Forced (sourceWindCell next.receipt next.admitted)
    ((rationalState (sourceBase first)).add (seed a b)) carriedStages

@[simp] theorem rationalState_coefficients (x : StageState) :
    (rationalState x).coefficients = x.coefficients := by
  funext m r ph
  rcases row_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
    simp [rationalState, SplitState.coefficients, carryCoefficients, StageState.coefficients]

variable {first : Receipt} {next : Trajectory} {a b : Rate}

def JoinedCell.reference (joined : JoinedCell first next a b) : Path :=
  ⟨next, rationalState (sourceBase first), fun j => rationalState (joined.referenceStages j)⟩

def JoinedCell.carried (joined : JoinedCell first next a b) : Path :=
  ⟨next, joined.reference.old.add (seed a b), joined.carriedStages⟩

def JoinedCell.increment (joined : JoinedCell first next a b) : Path :=
  ⟨next, seed a b, fun j => (joined.carried.stages j).sub (joined.reference.stages j)⟩

theorem JoinedCell.reference_initial (joined : JoinedCell first next a b) :
    joined.reference.old.coefficients = Meaning.old next.receipt := by
  rw [JoinedCell.reference, rationalState_coefficients, joined.contact.base_coefficients]

theorem JoinedCell.reference_forced (joined : JoinedCell first next a b) : joined.reference.Forced := by
  refine ⟨joined.referenceRows, ?_⟩
  simpa only [JoinedCell.reference, Path.wind, rationalState, subState, sub_self] using
    fits_sub joined.referenceRows joined.referenceRows

theorem JoinedCell.carried_forced (joined : JoinedCell first next a b) : joined.carried.Forced :=
  joined.carriedRows

private theorem split_add_sub (x y : SplitState) : (x.add y).sub x = y := by
  apply congrArg₂ SplitState.mk <;> apply StageState.ext <;>
    simp [SplitState.add, addState, subState]

private theorem split_add_difference (x y : SplitState) : x.add (y.sub x) = y := by
  apply congrArg₂ SplitState.mk <;> apply StageState.ext <;>
    simp [SplitState.sub, addState, subState]

theorem JoinedCell.increment_homogeneous (joined : JoinedCell first next a b) :
    Homogeneous joined.increment.wind joined.increment.old joined.increment.stages := by
  have rows := forced_sub joined.carried_forced joined.reference_forced
  change Homogeneous joined.increment.wind ((joined.reference.old.add (seed a b)).sub joined.reference.old)
    joined.increment.stages at rows
  rw [split_add_sub] at rows
  exact rows

theorem JoinedCell.carried_initial (joined : JoinedCell first next a b) :
    joined.carried.old.coefficients = Meaning.old next.receipt + (seed a b).coefficients := by
  funext m
  rw [JoinedCell.carried, SplitState.coefficients_add, congrFun joined.reference_initial m]
  rfl

theorem JoinedCell.original_stage_rows (joined : JoinedCell first next a b)
    (m : Fin 3) (j : Fin 2) (row : Fin 17) (ph : Fin 2)
    (activeStage : j.val < stageCount next.receipt.method) (activeRow : joined.reference.wind.ActiveRow row) :
    originalStageRow next.receipt joined.domain (Meaning.old next.receipt)
      (fun k => (joined.reference.stages k).coefficients) m j row ph = 0 ∧
    originalStageRow next.receipt joined.domain (Meaning.old next.receipt + (seed a b).coefficients)
      (fun k => (joined.carried.stages k).coefficients) m j row ph = 0 := by
  constructor
  · rw [← joined.reference_initial]
    exact joined.reference.original_rows joined.reference_forced joined.domain m j row ph activeStage activeRow
  · rw [← joined.carried_initial]
    exact joined.carried.original_rows joined.carried_forced joined.domain m j row ph activeStage activeRow

theorem JoinedCell.carried_stage (joined : JoinedCell first next a b) (j : Fin 2) :
    joined.carried.stages j = (joined.reference.stages j).add (joined.increment.stages j) :=
  (split_add_difference (joined.reference.stages j) (joined.carried.stages j)).symm

theorem JoinedCell.carried_endpoint (joined : JoinedCell first next a b) :
    joined.carried.endpoint = joined.reference.endpoint.add joined.increment.endpoint :=
  joined.carried_stage (lastStage next.receipt.method)

private theorem denseCoefficient_add (method : Method) (a b c x y z : ℚ) (j : Fin 3) :
    denseCoefficient method (a + x) (b + y) (c + z) j =
      denseCoefficient method a b c j + denseCoefficient method x y z j := by
  unfold denseCoefficient
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  fin_cases v <;> simp <;> ring

private theorem JoinedCell.carried_coefficient (joined : JoinedCell first next a b) (j : Fin 3) :
    joined.carried.coefficient j =
      (joined.reference.coefficient j).add (joined.increment.coefficient j) := by
  unfold Path.coefficient
  rw [joined.carried_stage 0, joined.carried_stage 1]
  apply congrArg₂ SplitState.mk
  all_goals
    apply StageState.ext
    · funext s m ph i
      apply denseCoefficient_add
    · funext m ph
      apply denseCoefficient_add

/-- Every coordinate of the dense path carries the first perturbation,
including both height phases and the endpoint used by the second kick. -/
theorem JoinedCell.carried_dense (joined : JoinedCell first next a b) (θ : ℝ) (m : Fin 3) :
    joined.carried.coefficients θ m =
      joined.reference.coefficients θ m + joined.increment.coefficients θ m := by
  funext row ph
  simp only [Path.coefficients, Pi.add_apply, joined.carried_coefficient, SplitState.coefficients_add,
    add_mul, Finset.sum_add_distrib]

theorem Path.active_stages_unique (path : Path) (fits : path.Forced)
    (inverse : TrueArea.CheckedInverse path.wind.parameters path.wind.order)
    {stages : TrueArea.RealStages}
    (rows : TrueArea.RealForced path.wind path.old.coefficients stages)
    (j : Fin 2) (m : Fin 3) (row : Fin 17) (ph : Fin 2)
    (activeStage : j.val < stageCount path.wind.method) (activeRow : path.wind.ActiveRow row) :
    (path.stages j).coefficients m row ph = stages j m row ph :=
  TrueArea.realForced_active_unique path.wind rfl inverse path.trajectory.duration_pos
    (TrueArea.realForced_of_split fits) rows j m row ph activeStage activeRow

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback
