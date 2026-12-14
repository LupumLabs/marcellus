import Navier.Policy

/-! Discrete readouts of the supplied receipt and resource snapshots. -/

namespace Navier.SourceProofs.Observation

open Aeneas Aeneas.Std Result WP
open NavierSource NavierSource.hybrid NavierSource.inventory
open Inventory

theorem exact_inventory (report : InventoryReport) :
    InventoryReport.is_exact report = ok (decide (value report.drift.val 33 = 0)) := by
  have zero : value ScaledInventory.ZERO.val 33 = 0 := by
    unfold ScaledInventory.ZERO
    exact Tolerance.value_repeat_zero 33 (by decide)
  obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec report.drift ScaledInventory.ZERO)
  simp only [InventoryReport.is_exact, compared, bind_tc_ok]
  cases order <;> simp_all [Ordered]
  omega

theorem checker_credit (checks : InventoryBudget) :
    InventoryBudget.has_credit checks = ok (decide (0 < checks.remaining.val)) := by
  simp only [InventoryBudget.has_credit]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq]
  scalar_tac

theorem delay_allowances (delays : DelayBudget) :
    DelayBudget.has_allowances delays =
      ok (decide (0 < delays.accepted.val ∧ 0 < delays.attempts.val)) := by
  have accepted : (delays.accepted != 0#u64) = decide (0 < delays.accepted.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq]
    scalar_tac
  have attempts : (delays.attempts != 0#u64) = decide (0 < delays.attempts.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq]
    scalar_tac
  simp only [DelayBudget.has_allowances, accepted, attempts]
  by_cases available : 0 < delays.accepted.val <;> simp [available]

def Holds (selected : observation.DelayObservation) (receipt : InventoryAcceptance)
    (delays : DelayBudget) (checks : InventoryBudget) : Prop :=
  match selected with
  | .ExactInventory => value receipt.inventory.drift.val 33 = 0
  | .CheckerCredit => 0 < checks.remaining.val
  | .DelayAllowances => 0 < delays.accepted.val ∧ 0 < delays.attempts.val

def readout (selected : observation.DelayObservation) (receipt : InventoryAcceptance)
    (delays : DelayBudget) (checks : InventoryBudget) : Bool :=
  match selected with
  | .ExactInventory => decide (value receipt.inventory.drift.val 33 = 0)
  | .CheckerCredit => decide (0 < checks.remaining.val)
  | .DelayAllowances => decide (0 < delays.accepted.val ∧ 0 < delays.attempts.val)

theorem read_source (selected : observation.DelayObservation) (receipt : InventoryAcceptance)
    (delays : DelayBudget) (checks : InventoryBudget) :
    observation.DelayObservation.read selected receipt delays checks = ok (readout selected receipt delays checks) := by
  cases selected <;> simp only [observation.DelayObservation.read, readout,
    exact_inventory, checker_credit, delay_allowances]

theorem readout_true (selected : observation.DelayObservation) (receipt : InventoryAcceptance)
    (delays : DelayBudget) (checks : InventoryBudget) :
    readout selected receipt delays checks = true ↔ Holds selected receipt delays checks := by
  cases selected <;> simp [readout, Holds]

theorem exact_inventory_accepted (policy : InventoryPolicy) (source candidate : Slice Std.U64)
    (report : InventoryReport) (accepted : Policy.Accepted policy source candidate report) :
    InventoryReport.is_exact report = ok true ↔
      (source.val.map Word.magnitude).sum = (candidate.val.map Word.magnitude).sum := by
  rw [exact_inventory, accepted.2.2]
  simp only [Result.ok.injEq, decide_eq_true_eq, Policy.exact_drift]
  exact ⟨Nat.eq_of_dist_eq_zero, Nat.dist_eq_zero⟩

end Navier.SourceProofs.Observation

/-- info: 'Navier.SourceProofs.Observation.exact_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Observation.exact_inventory

/-- info: 'Navier.SourceProofs.Observation.checker_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Observation.checker_credit

/-- info: 'Navier.SourceProofs.Observation.delay_allowances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Observation.delay_allowances

/-- info: 'Navier.SourceProofs.Observation.read_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Observation.read_source

/-- info: 'Navier.SourceProofs.Observation.readout_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Observation.readout_true

/-- info: 'Navier.SourceProofs.Observation.exact_inventory_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Observation.exact_inventory_accepted
