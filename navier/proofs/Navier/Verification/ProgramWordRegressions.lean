import Navier.Verification.ProgramHistory

/-! Receipt projection cannot substitute for the complete occurrence word. -/

namespace Navier.Verification.ProgramWordRegressions

open Aeneas Aeneas.Std
open NavierSource NavierSource.hybrid

private def occurrence (index : Usize) (receipt : InventoryAcceptance)
    (readout : Option program.Readout) : program.Step := ⟨index, receipt, readout⟩

theorem changed_instruction (receipt : InventoryAcceptance) :
    [occurrence 0#usize receipt none].map program.Step.receipt =
      [occurrence 1#usize receipt none].map program.Step.receipt ∧
    [occurrence 0#usize receipt none] ≠ [occurrence 1#usize receipt none] := by
  simp [occurrence]

theorem changed_readout (receipt : InventoryAcceptance) :
    [occurrence 0#usize receipt (some ⟨.CheckerCredit, false⟩)].map program.Step.receipt =
      [occurrence 0#usize receipt (some ⟨.CheckerCredit, true⟩)].map program.Step.receipt ∧
    [occurrence 0#usize receipt (some ⟨.CheckerCredit, false⟩)] ≠
      [occurrence 0#usize receipt (some ⟨.CheckerCredit, true⟩)] := by
  simp [occurrence]

theorem changed_observation (receipt : InventoryAcceptance) :
    [occurrence 0#usize receipt (some ⟨.CheckerCredit, true⟩)].map program.Step.receipt =
      [occurrence 0#usize receipt (some ⟨.DelayAllowances, true⟩)].map program.Step.receipt ∧
    [occurrence 0#usize receipt (some ⟨.CheckerCredit, true⟩)] ≠
      [occurrence 0#usize receipt (some ⟨.DelayAllowances, true⟩)] := by
  simp [occurrence]

theorem reordered_occurrences (receipt : InventoryAcceptance) :
    [occurrence 0#usize receipt none, occurrence 1#usize receipt none].map program.Step.receipt =
      [occurrence 1#usize receipt none, occurrence 0#usize receipt none].map program.Step.receipt ∧
    [occurrence 0#usize receipt none, occurrence 1#usize receipt none] ≠
      [occurrence 1#usize receipt none, occurrence 0#usize receipt none] := by
  simp [occurrence]

theorem duplicated_occurrence (step : program.Step) : [step] ≠ [step, step] := by
  intro equal
  have lengths := congrArg List.length equal
  simp at lengths

end Navier.Verification.ProgramWordRegressions

/-- info: 'Navier.Verification.ProgramWordRegressions.changed_instruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramWordRegressions.changed_instruction
/-- info: 'Navier.Verification.ProgramWordRegressions.changed_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramWordRegressions.changed_readout
/-- info: 'Navier.Verification.ProgramWordRegressions.changed_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramWordRegressions.changed_observation
/-- info: 'Navier.Verification.ProgramWordRegressions.reordered_occurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramWordRegressions.reordered_occurrences
/-- info: 'Navier.Verification.ProgramWordRegressions.duplicated_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ProgramWordRegressions.duplicated_occurrence
