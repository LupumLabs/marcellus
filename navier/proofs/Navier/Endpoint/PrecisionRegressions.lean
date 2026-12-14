import Navier.Endpoint.Radius
import Mathlib.Tactic.NormNum.NatSqrt

namespace Navier.Endpoint.Uniformization.Regressions

theorem singleton_can_widen :
    (Grid.weights ⟨0⟩ ⟨1, by norm_num⟩ 0).diameter = 0 ∧
    (Grid.weights ⟨0⟩ ⟨1, by norm_num⟩ 1).diameter = 1 := by
  have half : ⌊(1 / 2 : ℚ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  norm_num [half, Grid.weights, WeightBounds.diameter, WeightBounds.initial, WeightBounds.next,
    WeightBounds.lowerValue, WeightBounds.upperValue, Grid.scale, Grid.size, weightUpdate, lowerClamp]

theorem zero_stiffness :
    (Grid.weights ⟨0⟩ ⟨0, le_rfl⟩ 1).lower = 0 ∧
    (Grid.weights ⟨0⟩ ⟨0, le_rfl⟩ 1).upper = 0 := by
  norm_num [Grid.weights, WeightBounds.initial, WeightBounds.next,
    WeightBounds.lowerValue, WeightBounds.upperValue, Grid.scale, Grid.size, weightUpdate, lowerClamp]

theorem exact_mode_has_no_clamp : lowerClamp ⟨4, by norm_num⟩ 4 = 0 := by norm_num [lowerClamp]

theorem fractional_pre_mode : lowerClamp ⟨17 / 4, by norm_num⟩ 4 = 1 / 17 := by norm_num [lowerClamp]

theorem square_boundary : widthScale ⟨4, by norm_num⟩ = 2 ∧
    widthScale ⟨17 / 4, by norm_num⟩ = 3 := by
  have fractional : ⌈(17 / 4 : ℚ)⌉₊ = 5 := by
    apply (Nat.ceil_eq_iff (by omega : (5 : Nat) ≠ 0)).mpr
    norm_num
  norm_num [widthScale, fractional]

theorem profile_coefficient : radiusCoefficient 64 ⟨2048, by norm_num⟩ 2517 = 662650 := by
  rw [radiusCoefficient_closed]
  have scale : widthScale ⟨2048, by norm_num⟩ = 46 := by norm_num [widthScale]
  rw [scale]
  norm_num

theorem profile_allowance : radiusCoefficient 64 ⟨2048, by norm_num⟩ 2517 ≤ 2097152 ∧
    2097152 < 64 + (2 * 64 + 1) * 2517 + 2517 * (2517 + 1) / 2 := by
  rw [profile_coefficient]
  decide

end Navier.Endpoint.Uniformization.Regressions

/-- info: 'Navier.Endpoint.Uniformization.Regressions.singleton_can_widen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Regressions.singleton_can_widen

/-- info: 'Navier.Endpoint.Uniformization.Regressions.zero_stiffness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Regressions.zero_stiffness

/-- info: 'Navier.Endpoint.Uniformization.Regressions.exact_mode_has_no_clamp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Regressions.exact_mode_has_no_clamp

/-- info: 'Navier.Endpoint.Uniformization.Regressions.fractional_pre_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Regressions.fractional_pre_mode

/-- info: 'Navier.Endpoint.Uniformization.Regressions.square_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Regressions.square_boundary

/-- info: 'Navier.Endpoint.Uniformization.Regressions.profile_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Regressions.profile_coefficient

/-- info: 'Navier.Endpoint.Uniformization.Regressions.profile_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Regressions.profile_allowance
