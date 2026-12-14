import Navier.Endpoint.PreparedPlan

namespace Navier.Endpoint.Uniformization.PreparationRegressions

private def third : UnitEncoding (1 / 3) :=
  ⟨2, ⟨6, by decide⟩, by norm_num, by decide⟩

theorem unreduced_fraction : (third.units ⟨4⟩).val = 5 := by decide +kernel

theorem retained_remainder : (third.division ⟨4⟩).remainder = 2 := by decide +kernel

theorem precision_zero : (third.units ⟨0⟩).val = 0 := by decide +kernel

private def full : UnitEncoding 1 := ⟨7, ⟨7, by decide⟩, by norm_num, le_rfl⟩

theorem full_grid : (full.units ⟨4⟩).val = 16 := by decide +kernel

private def empty : UnitEncoding 0 := ⟨0, ⟨7, by decide⟩, by norm_num, by decide⟩

theorem zero_source : (empty.units ⟨4⟩).val = 0 := by decide +kernel

theorem preparation_capacity : UnitOperandsFit third ⟨4⟩ 3 :=
  third.operands_fit ⟨4⟩ (by decide)

end Navier.Endpoint.Uniformization.PreparationRegressions

/-- info: 'Navier.Endpoint.Uniformization.PreparationRegressions.unreduced_fraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparationRegressions.unreduced_fraction

/-- info: 'Navier.Endpoint.Uniformization.PreparationRegressions.retained_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparationRegressions.retained_remainder

/-- info: 'Navier.Endpoint.Uniformization.PreparationRegressions.precision_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparationRegressions.precision_zero

/-- info: 'Navier.Endpoint.Uniformization.PreparationRegressions.full_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparationRegressions.full_grid

/-- info: 'Navier.Endpoint.Uniformization.PreparationRegressions.zero_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparationRegressions.zero_source

/-- info: 'Navier.Endpoint.Uniformization.PreparationRegressions.preparation_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PreparationRegressions.preparation_capacity
