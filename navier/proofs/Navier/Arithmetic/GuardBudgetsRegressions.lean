import Navier.Arithmetic.GuardBudgets

open Aeneas Aeneas.Std Result NavierArithmeticSource
open reference.transport.periodic.audit.affine.time.guard
open reference.transport.periodic.audit.polygon
open Navier.SourceProofs.Arithmetic.GuardBudgets

namespace Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions

private def maximum : Std.Usize := UScalar.ofNatCore Usize.max (by scalar_tac)

private theorem maximum_value : maximum.val = Usize.max := rfl

theorem cell_zero :
    CellGuardBudget.charge ⟨0#usize⟩ = ok (.Err .Exhausted, ⟨0#usize⟩) ∧
      CellGuardBudget.impl.remaining ⟨0#usize⟩ = ok 0#usize :=
  ⟨cell_charge_zero _ rfl, cell_remaining_eq _⟩

theorem polygon_zero :
    PolygonBudget.charge ⟨0#usize⟩ = ok (.Err .Exhausted, ⟨0#usize⟩) ∧
      PolygonBudget.impl.remaining ⟨0#usize⟩ = ok 0#usize :=
  ⟨polygon_charge_zero _ rfl, polygon_remaining_eq _⟩

theorem cell_one_to_zero :
    CellGuardBudget.charge ⟨1#usize⟩ = ok (.Ok (), ⟨0#usize⟩) ∧
      CellGuardBudget.impl.remaining ⟨0#usize⟩ = ok 0#usize := by
  exact ⟨(cell_charge_success_iff _ _).mpr rfl, cell_remaining_eq _⟩

theorem polygon_one_to_zero :
    PolygonBudget.charge ⟨1#usize⟩ = ok (.Ok (), ⟨0#usize⟩) ∧
      PolygonBudget.impl.remaining ⟨0#usize⟩ = ok 0#usize := by
  exact ⟨(polygon_charge_success_iff _ _).mpr rfl, polygon_remaining_eq _⟩

theorem cell_maximum :
    ∃ updated, CellGuardBudget.charge ⟨maximum⟩ = ok (.Ok (), updated) ∧
      updated.remaining.val + 1 = Usize.max ∧
      CellGuardBudget.impl.remaining updated = ok updated.remaining := by
  have positive : 0 < maximum.val := by rw [maximum_value]; scalar_tac
  obtain ⟨remaining, called, arithmetic⟩ := cell_charge_positive ⟨maximum⟩ positive
  refine ⟨⟨remaining⟩, called, ?_, cell_remaining_eq _⟩
  simpa only [maximum_value] using arithmetic

theorem polygon_maximum :
    ∃ updated, PolygonBudget.charge ⟨maximum⟩ = ok (.Ok (), updated) ∧
      updated.remaining.val + 1 = Usize.max ∧
      PolygonBudget.impl.remaining updated = ok updated.remaining := by
  have positive : 0 < maximum.val := by rw [maximum_value]; scalar_tac
  obtain ⟨remaining, called, arithmetic⟩ := polygon_charge_positive ⟨maximum⟩ positive
  refine ⟨⟨remaining⟩, called, ?_, polygon_remaining_eq _⟩
  simpa only [maximum_value] using arithmetic

theorem cell_consecutive_exhaustion :
    CellGuardBudget.charge ⟨2#usize⟩ = ok (.Ok (), ⟨1#usize⟩) ∧
      CellGuardBudget.charge ⟨1#usize⟩ = ok (.Ok (), ⟨0#usize⟩) ∧
      CellGuardBudget.charge ⟨0#usize⟩ = ok (.Err .Exhausted, ⟨0#usize⟩) ∧
      CellGuardBudget.impl.remaining ⟨0#usize⟩ = ok 0#usize := by
  exact ⟨(cell_charge_success_iff _ _).mpr rfl, cell_one_to_zero.1, cell_zero⟩

theorem polygon_consecutive_exhaustion :
    PolygonBudget.charge ⟨2#usize⟩ = ok (.Ok (), ⟨1#usize⟩) ∧
      PolygonBudget.charge ⟨1#usize⟩ = ok (.Ok (), ⟨0#usize⟩) ∧
      PolygonBudget.charge ⟨0#usize⟩ = ok (.Err .Exhausted, ⟨0#usize⟩) ∧
      PolygonBudget.impl.remaining ⟨0#usize⟩ = ok 0#usize := by
  exact ⟨(polygon_charge_success_iff _ _).mpr rfl, polygon_one_to_zero.1, polygon_zero⟩

end Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.cell_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.cell_zero

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.polygon_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.polygon_zero

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.cell_one_to_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.cell_one_to_zero

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.polygon_one_to_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.polygon_one_to_zero

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.cell_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.cell_maximum

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.polygon_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.polygon_maximum

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.cell_consecutive_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.cell_consecutive_exhaustion

/-- info: 'Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.polygon_consecutive_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardBudgetsRegressions.polygon_consecutive_exhaustion
