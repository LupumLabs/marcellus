import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.RealWakeCell
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.Source

/-! The true-area wake uses real physical stages over the same prescribed
successors as the checked cubic wake. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

open Continuation
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseSource Capture
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open Wake (CheckedCell CheckedWake SplitState)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

/-- Each stage set belongs to one specific successor of the original receipt. -/
inductive RealPath : List CheckedCell → Type where
  | nil : RealPath []
  | cons {cell : CheckedCell} {tail : List CheckedCell}
      (stages : RealStages) (rest : RealPath tail) : RealPath (cell :: tail)

def RealPath.take {cells : List CheckedCell} (path : RealPath cells) (n : ℕ) : RealPath (cells.take n) :=
  match path, n with
  | _, 0 => .nil
  | .nil, _ + 1 => .nil
  | .cons stages rest, n + 1 => .cons stages (rest.take n)

def realFinalState (old : RealState) {cells : List CheckedCell} (path : RealPath cells) : RealState :=
  match path with
  | .nil => old
  | @RealPath.cons cell _ stages rest => realFinalState (realEndState cell.wind stages) rest

/-- The initial states of these homogeneous physical rows include the previous
real endpoint, with both elevation phases carried forward. -/
def RealWake (old : RealState) {cells : List CheckedCell} (path : RealPath cells) : Prop :=
  match path with
  | .nil => True
  | @RealPath.cons cell _ stages rest =>
    RealHomogeneous cell.wind old stages ∧ RealWake (realEndState cell.wind stages) rest

theorem RealWake.take {old : RealState} {cells : List CheckedCell} {path : RealPath cells}
    (fits : RealWake old path) (n : ℕ) : RealWake old (path.take n) := by
  induction path generalizing old n with
  | nil => cases n <;> trivial
  | cons stages rest ih =>
    cases n with
    | zero => trivial
    | succ n => exact ⟨fits.1, ih fits.2 n⟩

theorem realForced_original_rows (cell : CheckedCell) {old : RealState} {stages : RealStages}
    (fits : RealForced cell.wind old stages) (m : Fin 3) (j : Fin 2) (r : Fin 17) (ph : Fin 2)
    (time : j.val < stageCount cell.receipt.method) (row : cell.wind.ActiveRow r) :
    originalStageRow cell.receipt cell.domain old stages m j r ph = 0 := by
  rw [← sourceStageRow_denotes]
  exact fits m j r ph time row

private theorem energy_error_all {previous : Receipt} {cubicOld : SplitState} {trueOld : RealState}
    {cells : List CheckedCell} {path : RealPath cells} (cubic : CheckedWake previous cubicOld cells)
    (trueFits : RealWake trueOld path) (admitted : AdmittedParameters previous) :
    let s := Wake.slab (sourceWindCell previous admitted)
    realEnergy s (realFinalState trueOld path - (Wake.finalState cubicOld cells).coefficients) ≤
      realEnergy s (trueOld - cubicOld.coefficients) := by
  induction cubic generalizing trueOld with
  | nil =>
    cases path
    exact le_rfl
  | @cons previous cubicOld cell tail contact rows _ ih =>
    cases path with
    | cons stages rest =>
      let next := Meaning.Domain.parameters (self := cell.receipt) cell.domain
      have common : Wake.slab (sourceWindCell previous admitted) = Wake.slab cell.wind :=
        Wake.sourceSlab_contact contact admitted next
      have difference := real_homogeneous_sub trueFits.1 (realHomogeneous_of_split rows)
      have step := realEnergy_nonincrease cell.wind _ _ difference cell.duration_pos
      have finish := ih trueFits.2 next
      change realEnergy (Wake.slab cell.wind) (realFinalState (realEndState cell.wind stages) rest -
        (Wake.finalState cell.endpoint tail).coefficients) ≤
        realEnergy (Wake.slab cell.wind) (realEndState cell.wind stages - cell.endpoint.coefficients) at finish
      dsimp only
      rw [common]
      exact finish.trans step

/-- Every prefix of the common receipt chain contracts the error between the
real true-area wake and the checked cubic wake. The real stages satisfy the
homogeneous rows obtained by subtracting two solves with the same wind. -/
theorem realWake_error_le {previous : Receipt} {cubicOld : SplitState} {trueOld : RealState}
    {cells : List CheckedCell} {path : RealPath cells} (cubic : CheckedWake previous cubicOld cells)
    (trueFits : RealWake trueOld path) (admitted : AdmittedParameters previous) (elapsed : ℕ) :
    let s := Wake.slab (sourceWindCell previous admitted)
    realEnergy s (realFinalState trueOld (path.take elapsed) -
      (Wake.finalState cubicOld (cells.take elapsed)).coefficients) ≤
      realEnergy s (trueOld - cubicOld.coefficients) :=
  energy_error_all (cubic.take elapsed) (trueFits.take elapsed) admitted

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea
