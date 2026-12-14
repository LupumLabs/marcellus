import Navier.Endpoint.IntegerPlan

namespace Navier.Endpoint.Uniformization.IntegerRegressions

theorem exact_division :
    (Division.compute 12 ⟨3, by decide⟩).quotient = 4 ∧
    (Division.compute 12 ⟨3, by decide⟩).ceiling = 4 := by decide +kernel

theorem inexact_division :
    (Division.compute 13 ⟨3, by decide⟩).quotient = 4 ∧
    (Division.compute 13 ⟨3, by decide⟩).remainder = 1 ∧
    (Division.compute 13 ⟨3, by decide⟩).ceiling = 5 := by decide +kernel

theorem zero_dividend : (Division.compute 0 ⟨7, by decide⟩).ceiling = 0 := by decide +kernel

theorem ceiling_without_extra_numerator :
    (Division.compute 255 ⟨2, by decide⟩).ceiling = 128 ∧
    255 + (2 - 1) = 2 ^ 8 := by decide +kernel

theorem grid_endpoint_needs_extra_bit : (Grid.mk 8).size = 2 ^ 8 ∧ (Grid.mk 8).size < 2 ^ 9 := by decide +kernel

private def zero : Stiffness := ⟨0, le_rfl⟩
private def integral : Stiffness := ⟨4, by norm_num⟩
private def fractional : Stiffness := ⟨17 / 4, by norm_num⟩

theorem zero_scalar :
    (Grid.integerWeights ⟨4⟩ zero (StiffnessEncoding.canonical zero) 1).lower = 0 ∧
    (Grid.integerWeights ⟨4⟩ zero (StiffnessEncoding.canonical zero) 1).upper = 0 := by decide +kernel

theorem clamp_boundary :
    (StiffnessEncoding.canonical integral).clamp ⟨8⟩ 4 = 0 ∧
    (StiffnessEncoding.canonical fractional).clamp ⟨8⟩ 4 = 15 := by decide +kernel

theorem fractional_scalar :
    (Grid.integerWeights ⟨4⟩ fractional (StiffnessEncoding.canonical fractional) 2).lower = 9 ∧
    (Grid.integerWeights ⟨4⟩ fractional (StiffnessEncoding.canonical fractional) 2).upper = 11 := by decide +kernel

theorem unreduced_encoding :
    let encoding : StiffnessEncoding fractional := ⟨34, ⟨8, by decide⟩, by norm_num [fractional]⟩
    (Grid.integerWeights ⟨4⟩ fractional encoding 2).lower = 9 ∧
    (Grid.integerWeights ⟨4⟩ fractional encoding 2).upper = 11 := by decide +kernel

theorem ceiling_at_grid :
    let encoding := StiffnessEncoding.canonical ⟨65535, by norm_num⟩
    (encoding.divide ⟨8⟩ 0 256).quotient = 255 ∧
    (encoding.divide ⟨8⟩ 0 256).ceiling = 256 := by decide +kernel

theorem clamp_after_numerator :
    let encoding := StiffnessEncoding.canonical integral
    256 * encoding.denominator.val > encoding.numerator ∧ encoding.clamp ⟨8⟩ 256 = 0 := by decide +kernel

end Navier.Endpoint.Uniformization.IntegerRegressions

/-- info: 'Navier.Endpoint.Uniformization.IntegerRegressions.exact_division' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerRegressions.exact_division

/-- info: 'Navier.Endpoint.Uniformization.IntegerRegressions.inexact_division' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerRegressions.inexact_division

/-- info: 'Navier.Endpoint.Uniformization.IntegerRegressions.zero_dividend' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerRegressions.zero_dividend

/-- info: 'Navier.Endpoint.Uniformization.IntegerRegressions.ceiling_without_extra_numerator' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerRegressions.ceiling_without_extra_numerator

/-- info: 'Navier.Endpoint.Uniformization.IntegerRegressions.grid_endpoint_needs_extra_bit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerRegressions.grid_endpoint_needs_extra_bit

/-- info: 'Navier.Endpoint.Uniformization.IntegerRegressions.zero_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerRegressions.zero_scalar

/-- info: 'Navier.Endpoint.Uniformization.IntegerRegressions.clamp_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerRegressions.clamp_boundary

/-- info: 'Navier.Endpoint.Uniformization.IntegerRegressions.fractional_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerRegressions.fractional_scalar

/-- info: 'Navier.Endpoint.Uniformization.IntegerRegressions.unreduced_encoding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerRegressions.unreduced_encoding

/-- info: 'Navier.Endpoint.Uniformization.IntegerRegressions.ceiling_at_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerRegressions.ceiling_at_grid

/-- info: 'Navier.Endpoint.Uniformization.IntegerRegressions.clamp_after_numerator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.IntegerRegressions.clamp_after_numerator
