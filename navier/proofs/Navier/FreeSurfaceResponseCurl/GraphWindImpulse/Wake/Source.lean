import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.Energy
import Navier.FreeSurfaceResponseCurl.Continuation.Source
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.ReportDynamics

/-! The checked successor cells use the original clock, order, medium and wind
schedule. The previous exact endpoint, including both height limbs, supplies
the next exact initial state. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake

open Continuation
open Navier.FreeSurfaceResponse ResidualWords
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseDetailSource
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open Navier.FreeSurfaceResponseSource Capture
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open Projection (Rate)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

structure CheckedCell where
  receipt : Receipt
  domain : Meaning.Domain receipt
  stages : SplitStages

def CheckedCell.wind (cell : CheckedCell) : WindCell :=
  sourceWindCell cell.receipt (Meaning.Domain.parameters (self := cell.receipt) cell.domain)

def CheckedCell.endpoint (cell : CheckedCell) : SplitState := endState cell.wind cell.stages

theorem CheckedCell.duration_pos (cell : CheckedCell) : 0 < (cell.wind.duration : ℝ) := by
  rw [CheckedCell.wind, sourceWindCell_duration]
  exact Meaning.duration_positive cell.receipt cell.domain

private theorem parameterWords_eq {a b : Array U64 6#usize}
    (ha : Admission.AdmittedPrefix a 6) (hb : Admission.AdmittedPrefix b 6) (same : a = b) :
    Admission.originalWords a ha = Admission.originalWords b hb := by
  subst b
  rfl

theorem sourceSlab_contact {first next : Receipt} (contact : ReceiptContact first next)
    (a : AdmittedParameters first) (b : AdmittedParameters next) :
    slab (sourceWindCell first a) = slab (sourceWindCell next b) := by
  have p := congrArg rationalParameters (parameterWords_eq a b contact.parameters)
  change Slab.mk _ (receiptOrder first) responseBand.frequency =
    Slab.mk _ (receiptOrder next) responseBand.frequency
  rw [contact.order_eq]
  exact congrArg (fun parameters => Slab.mk parameters (receiptOrder next) responseBand.frequency) p

/-- A successor's original source words are used for the receipt contact check.
The initial value of its exact wake solve is the preceding exact last stage. -/
inductive CheckedWake : Receipt → SplitState → List CheckedCell → Prop where
  | nil (previous : Receipt) (old : SplitState) : CheckedWake previous old []
  | cons {previous : Receipt} {old : SplitState} {cell : CheckedCell} {tail : List CheckedCell}
      (contact : ReceiptContact previous cell.receipt)
      (rows : Homogeneous cell.wind old cell.stages)
      (rest : CheckedWake cell.receipt cell.endpoint tail) : CheckedWake previous old (cell :: tail)

theorem CheckedWake.cons_of_commit {previous : Receipt} {old : SplitState} {tail : List CheckedCell}
    (prepared : Prepared) (below : prepared.state.steps.val < U64.max)
    (domain : Meaning.Domain prepared.receipt) (stages : SplitStages)
    (contact : ReceiptContact previous prepared.receipt)
    (rows : Homogeneous (CheckedCell.wind ⟨prepared.receipt, domain, stages⟩) old stages)
    (rest : CheckedWake prepared.receipt (CheckedCell.endpoint ⟨prepared.receipt, domain, stages⟩) tail) :
    Prepared.commit prepared = Result.ok (prepared.receipt, Commit.committed prepared below) ∧
      (Commit.committed prepared below).state.time = Commit.endpointTime prepared.receipt ∧
      CheckedWake previous old (⟨prepared.receipt, domain, stages⟩ :: tail) :=
  ⟨Commit.commit_call prepared below, (Commit.installed_endpoint_history prepared below).2.1,
    CheckedWake.cons contact rows rest⟩

theorem CheckedWake.take {previous : Receipt} {old : SplitState} {cells : List CheckedCell}
    (checked : CheckedWake previous old cells) (n : ℕ) : CheckedWake previous old (cells.take n) := by
  induction checked generalizing n with
  | nil => simpa only [List.take_nil] using CheckedWake.nil _ _
  | cons contact rows _ ih =>
    cases n with
    | zero => exact .nil _ _
    | succ n => exact .cons contact rows (ih n)

def finalState (old : SplitState) : List CheckedCell → SplitState
  | [] => old
  | cell :: tail => finalState cell.endpoint tail

def totalTemporalLoss (old : SplitState) : List CheckedCell → ℝ
  | [] => 0
  | cell :: tail => temporalLoss cell.wind old cell.stages + totalTemporalLoss cell.endpoint tail

def totalDissipation : List CheckedCell → ℝ
  | [] => 0
  | cell :: tail => dissipation cell.wind cell.stages + totalDissipation tail

theorem totalTemporalLoss_nonneg (old : SplitState) (cells : List CheckedCell) :
    0 ≤ totalTemporalLoss old cells := by
  induction cells generalizing old with
  | nil => exact le_rfl
  | cons cell tail ih => exact add_nonneg (temporalLoss_nonneg cell.wind old cell.stages) (ih cell.endpoint)

theorem totalDissipation_nonneg (cells : List CheckedCell) : 0 ≤ totalDissipation cells := by
  induction cells with
  | nil => exact le_rfl
  | cons cell tail ih => exact add_nonneg (dissipation_nonneg cell.wind cell.stages cell.duration_pos.le) ih

theorem CheckedWake.energy_account {previous : Receipt} {old : SplitState} {cells : List CheckedCell}
    (checked : CheckedWake previous old cells) (admitted : AdmittedParameters previous) :
    let s := slab (sourceWindCell previous admitted)
    s.energy (finalState old cells) + totalTemporalLoss old cells + totalDissipation cells = s.energy old := by
  induction checked with
  | nil => simp [finalState, totalTemporalLoss, totalDissipation]
  | @cons previous old cell tail contact rows _ ih =>
    let a := Meaning.Domain.parameters (self := cell.receipt) cell.domain
    have common : slab (sourceWindCell previous admitted) = slab cell.wind := sourceSlab_contact contact admitted a
    dsimp only
    rw [common]
    have step := Wake.energy_account cell.wind old cell.stages rows cell.duration_pos.ne'
    change (slab cell.wind).energy cell.endpoint + _ + _ = _ at step
    have rest := ih a
    change (slab cell.wind).energy (finalState cell.endpoint tail) + _ + _ =
      (slab cell.wind).energy cell.endpoint at rest
    simp only [finalState, totalTemporalLoss, totalDissipation]
    linarith only [step, rest]

theorem CheckedWake.energy_nonincrease {previous : Receipt} {old : SplitState} {cells : List CheckedCell}
    (checked : CheckedWake previous old cells) (admitted : AdmittedParameters previous) :
    let s := slab (sourceWindCell previous admitted)
    s.energy (finalState old cells) ≤ s.energy old := by
  dsimp only
  linarith only [checked.energy_account admitted, totalTemporalLoss_nonneg old cells,
    totalDissipation_nonneg cells]

theorem CheckedWake.energy_at_successor_le {previous : Receipt} {old : SplitState} {cells : List CheckedCell}
    (checked : CheckedWake previous old cells) (admitted : AdmittedParameters previous) (n : ℕ) :
    let s := slab (sourceWindCell previous admitted)
    s.energy (finalState old (cells.take (n + 1))) ≤ s.energy (finalState old (cells.take n)) := by
  induction checked generalizing n with
  | nil => simp [finalState]
  | @cons previous old cell tail contact rows _ ih =>
    let a := Meaning.Domain.parameters (self := cell.receipt) cell.domain
    have common : slab (sourceWindCell previous admitted) = slab cell.wind := sourceSlab_contact contact admitted a
    dsimp only
    rw [common]
    cases n with
    | zero =>
      change (slab cell.wind).energy cell.endpoint ≤ (slab cell.wind).energy old
      exact Wake.energy_nonincrease cell.wind old cell.stages rows cell.duration_pos
    | succ n =>
      simp only [List.take_succ_cons, finalState]
      exact ih a n

/-- The native homogeneous rows can be added to any exact solve driven by
the original affine wind. Both resulting solves satisfy the original rows. -/
theorem CheckedCell.original_stage_rows (cell : CheckedCell) (old base : SplitState)
    (baseStages : SplitStages) (wakeFits : Homogeneous cell.wind old cell.stages)
    (baseFits : Forced cell.wind base baseStages) (m : Fin 3) (j : Fin 2) (row : Fin 17) (ph : Fin 2)
    (time : j.val < stageCount cell.receipt.method) (active : cell.wind.ActiveRow row) :
    originalStageRow cell.receipt cell.domain base.coefficients
      (fun k => (baseStages k).coefficients) m j row ph = 0 ∧
    originalStageRow cell.receipt cell.domain (base.add old).coefficients
      (fun k => ((baseStages k).add (cell.stages k)).coefficients) m j row ph = 0 := by
  rw [← sourceStageRow_denotes, ← sourceStageRow_denotes]
  exact ⟨baseFits.physical_rows m j row ph time active,
    (wakeFits.add_to_forced baseFits).physical_rows m j row ph time active⟩

/-- The wind impulse changes the endpoint velocity while its elevation
increment starts at zero in every phase. -/
def seed (a b : Rate) : SplitState := ⟨⟨a, 0⟩, ⟨b, 0⟩⟩

theorem seed_elevation_zero (a b : Rate) (m : Fin 3) (ph : Fin 2) :
    (seed a b).coefficients m heightRow ph = 0 := by
  simp [seed, SplitState.coefficients, carryCoefficients, StageState.coefficients]

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake
