import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.WellPosedReport
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake.Report

/-! Full original-wind suffix paths realize the exact homogeneous difference
checked on the joined receipts. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback

open Continuation Wake TrueArea
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

private def splitPath : (cells : List CheckedCell) → RealPath cells
  | [] => .nil
  | cell :: tail => .cons (fun j => (cell.stages j).coefficients) (splitPath tail)

private theorem splitPath_take (cells : List CheckedCell) (n : ℕ) :
    (splitPath cells).take n = splitPath (cells.take n) := by
  induction cells generalizing n with
  | nil => cases n <;> rfl
  | cons cell tail ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change RealPath.cons _ ((splitPath tail).take n) = RealPath.cons _ (splitPath (tail.take n))
      rw [ih n]

private theorem splitPath_fitted {previous : Receipt} {old : SplitState} {cells : List CheckedCell}
    (checked : CheckedWake previous old cells) : RealWake old.coefficients (splitPath cells) := by
  induction checked with
  | nil => trivial
  | cons _ rows _ ih => exact ⟨realHomogeneous_of_split rows, ih⟩

private theorem splitPath_final (old : SplitState) (cells : List CheckedCell) :
    realFinalState old.coefficients (splitPath cells) = (finalState old cells).coefficients := by
  induction cells generalizing old with
  | nil => rfl
  | cons cell tail ih => exact ih cell.endpoint

private def addPaths {cells : List CheckedCell} (a b : RealPath cells) : RealPath cells :=
  match a, b with
  | .nil, .nil => .nil
  | .cons x tailA, .cons y tailB => .cons (fun j => x j + y j) (addPaths tailA tailB)

private theorem addPaths_fitted {cells : List CheckedCell} {a b : RealPath cells}
    {base delta : RealState} (fitsA : RealForcedWake base a) (fitsB : RealWake delta b) :
    RealForcedWake (base + delta) (addPaths a b) := by
  induction a generalizing base delta with
  | nil => cases b; trivial
  | @cons cell tail x tailA ih =>
    cases b with
    | cons y tailB =>
      exact ⟨real_homogeneous_add_to_forced fitsA.1 fitsB.1, ih fitsA.2 fitsB.2⟩

private theorem addPaths_sub {cells : List CheckedCell} (a b : RealPath cells) :
    (addPaths a b).sub a = b := by
  induction a with
  | nil => cases b; rfl
  | @cons cell tail x tailA ih =>
    cases b with
    | cons y tailB =>
      change RealPath.cons (fun j => x j + y j - x j) ((addPaths tailA tailB).sub tailA) =
        RealPath.cons y tailB
      simp only [add_sub_cancel_left, ih tailB]

private theorem addPaths_final {cells : List CheckedCell} (reference : RealPath cells)
    (base : RealState) (delta : SplitState) (elapsed : ℕ) :
    realFinalState (base + delta.coefficients) ((addPaths reference (splitPath cells)).take elapsed) -
      realFinalState base (reference.take elapsed) = (finalState delta (cells.take elapsed)).coefficients := by
  rw [← realFinalState_sub, add_sub_cancel_left, ← RealPath.take_sub,
    addPaths_sub reference (splitPath cells), splitPath_take, splitPath_final]

/-- The reference is a full forced solve. Each cell starts at the exact
reference endpoint of the preceding solve on the checked receipt chain. -/
inductive CheckedForcedSuffix : SplitState → List CheckedCell → Type
  | nil (old : SplitState) : CheckedForcedSuffix old []
  | cons {old : SplitState} {cell : CheckedCell} {tail : List CheckedCell} (stages : SplitStages)
      (rows : Forced cell.wind old stages) (rest : CheckedForcedSuffix (endState cell.wind stages) tail) :
      CheckedForcedSuffix old (cell :: tail)

def CheckedForcedSuffix.reference {old : SplitState} {cells : List CheckedCell}
    (suffix : CheckedForcedSuffix old cells) : RealPath cells :=
  match suffix with
  | .nil _ => .nil
  | .cons stages _ rest => .cons (fun j => (stages j).coefficients) rest.reference

def CheckedForcedSuffix.feedback {old : SplitState} {cells : List CheckedCell}
    (suffix : CheckedForcedSuffix old cells) : RealPath cells :=
  addPaths suffix.reference (splitPath cells)

theorem CheckedForcedSuffix.reference_fitted {old : SplitState} {cells : List CheckedCell}
    (suffix : CheckedForcedSuffix old cells) : RealForcedWake old.coefficients suffix.reference := by
  induction suffix with
  | nil => trivial
  | cons _ rows _ ih => exact ⟨realForced_of_split rows, ih⟩

theorem CheckedForcedSuffix.feedback_fitted {previous : Receipt} {old delta : SplitState}
    {cells : List CheckedCell} (suffix : CheckedForcedSuffix old cells)
    (checked : CheckedWake previous delta cells) :
    RealForcedWake (old.coefficients + delta.coefficients) suffix.feedback :=
  addPaths_fitted suffix.reference_fitted (splitPath_fitted checked)

def CheckedForcedSuffix.difference {old : SplitState} {cells : List CheckedCell}
    (suffix : CheckedForcedSuffix old cells) (delta : SplitState) (elapsed : ℕ) : RealState :=
  realFinalState (old.coefficients + delta.coefficients) (suffix.feedback.take elapsed) -
    realFinalState old.coefficients (suffix.reference.take elapsed)

theorem CheckedForcedSuffix.difference_eq {old : SplitState} {cells : List CheckedCell}
    (suffix : CheckedForcedSuffix old cells) (delta : SplitState) (elapsed : ℕ) :
    suffix.difference delta elapsed = (finalState delta (cells.take elapsed)).coefficients :=
  addPaths_final suffix.reference old.coefficients delta elapsed

def suffixReport (c : Trajectory) (delta : SplitState) (cells : List CheckedCell) (elapsed : ℕ) :
    Wake.EndpointReport :=
  Wake.endpointReport c.parametersQ c.order (finalState delta (cells.take elapsed))

theorem CheckedForcedSuffix.report_correct {c : Trajectory} {old delta : SplitState}
    {cells : List CheckedCell} (suffix : CheckedForcedSuffix old cells)
    (checked : CheckedWake c.receipt delta cells) (elapsed : ℕ) :
    let s := responseSlab c.parametersQ c.order
    let difference := suffix.difference delta elapsed
    let elevation :=
      coefficientSurface c.parameters
        (realFinalState (old.coefficients + delta.coefficients) (suffix.feedback.take elapsed)) 0 -
      coefficientSurface c.parameters (realFinalState old.coefficients (suffix.reference.take elapsed)) 0
    let report := suffixReport c delta cells elapsed
    let energy := realEnergy s difference
    report.originWords.Encloses elevation ∧ report.originSign = compare elevation 0 ∧
      report.energyWords.Encloses energy ∧
      energy + totalTemporalLoss delta (cells.take elapsed) + totalDissipation (cells.take elapsed) =
        s.energy delta ∧
      0 ≤ energy ∧ energy ≤ s.energy delta := by
  dsimp only
  rw [← coefficientSurface_sub]
  change (suffixReport c delta cells elapsed).originWords.Encloses
      (coefficientSurface c.parameters (suffix.difference delta elapsed) 0) ∧
    (suffixReport c delta cells elapsed).originSign =
      compare (coefficientSurface c.parameters (suffix.difference delta elapsed) 0) 0 ∧ _
  rw [suffix.difference_eq, realEnergy_split]
  let endpoint := finalState delta (cells.take elapsed)
  let s := responseSlab c.parametersQ c.order
  obtain ⟨words, sign, energyWords⟩ := endpointReport_denotes c.parametersQ c.order endpoint
  exact ⟨words, sign, energyWords, (checked.take elapsed).energy_account c.admitted,
    energy_nonneg s endpoint, (checked.take elapsed).energy_nonincrease c.admitted⟩

theorem CheckedForcedSuffix.energy_at_successor_le {c : Trajectory} {old delta : SplitState}
    {cells : List CheckedCell} (suffix : CheckedForcedSuffix old cells)
    (checked : CheckedWake c.receipt delta cells) (elapsed : ℕ) :
    let s := responseSlab c.parametersQ c.order
    realEnergy s (suffix.difference delta (elapsed + 1)) ≤ realEnergy s (suffix.difference delta elapsed) := by
  simp only [suffix.difference_eq, realEnergy_split]
  exact checked.energy_at_successor_le c.admitted elapsed

/-- Two joined paths driven by the original affine wind realize the checked
full-state difference from their respective post-impulse initial states. -/
theorem same_wind_suffix_exists {previous : Receipt} {delta : SplitState} {cells : List CheckedCell}
    (checked : CheckedWake previous delta cells) (admitted : AdmittedParameters previous)
    (inverse : CheckedInverse (sourceWindCell previous admitted).parameters (receiptOrder previous))
    (base : RealState) :
    ∃ reference feedback : RealPath cells,
      RealForcedWake base reference ∧ RealForcedWake (base + delta.coefficients) feedback ∧
      ∀ elapsed : ℕ,
        realFinalState (base + delta.coefficients) (feedback.take elapsed) -
          realFinalState base (reference.take elapsed) =
            (finalState delta (cells.take elapsed)).coefficients := by
  obtain ⟨reference, fits⟩ := realForcedWake_exists checked admitted inverse base
  let feedback := addPaths reference (splitPath cells)
  exact ⟨reference, feedback, fits, addPaths_fitted fits (splitPath_fitted checked),
    addPaths_final reference base delta⟩

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback
