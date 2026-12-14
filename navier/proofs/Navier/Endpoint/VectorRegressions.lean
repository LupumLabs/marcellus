import Navier.Endpoint.VectorPlan

namespace Navier.Endpoint.Uniformization.VectorRegressions

private abbrev grid : Grid := ⟨2⟩

theorem combined_product_floor :
    let mix : GridMix grid := ⟨1, 3, by decide⟩
    (mix.apply ⟨3, by decide⟩ ⟨3, by decide⟩).val = 3 ∧
    (1 * 3 / 4 + 3 * 3 / 4 : Nat) = 2 := by decide +kernel

theorem coefficient_floor_loss :
    let mix : GridMix grid := ⟨⌊(1 / 3 : ℚ) * grid.scale⌋₊, ⌊(2 / 3 : ℚ) * grid.scale⌋₊, by decide +kernel⟩
    (mix.apply ⟨4, by decide⟩ ⟨4, by decide⟩).val = 3 ∧
    grid.down ((1 / 3 : ℚ) * 1 + (2 / 3 : ℚ) * 1) = 1 := by decide +kernel

theorem asymmetric_center :
    let theta : Stiffness := ⟨1 / 2, by norm_num⟩
    let weights := grid.integerWeights theta (StiffnessEncoding.canonical theta) 1
    weights.lower = 1 ∧ weights.upper = 2 ∧
    (weights.mix.apply ⟨3, by decide⟩ ⟨1, by decide⟩).val = 1 ∧
    ((4 - 1) * 3 + 1 * 1) / 4 = (2 : Nat) ∧
    ((4 - 2) * 3 + 2 * 1) / 4 = (2 : Nat) := by decide +kernel

theorem cyclic_orientation :
    let mix : GridMix grid := ⟨1, 3, by decide⟩
    let source : GridVector grid 3 := ![⟨0, by decide⟩, ⟨0, by decide⟩, ⟨4, by decide⟩]
    (fun i => (mix.stencil source i).val) = ![1, 3, 0] := by decide +kernel

theorem maximal_product :
    let mix : GridMix grid := ⟨4, 0, by decide⟩
    mix.numerator ⟨4, by decide⟩ ⟨4, by decide⟩ = 2 ^ 4 ∧
    (mix.apply ⟨4, by decide⟩ ⟨4, by decide⟩).val = 4 := by decide +kernel

theorem zero_precision :
    let mix : GridMix ⟨0⟩ := ⟨1, 0, by decide⟩
    (mix.apply ⟨1, by decide⟩ ⟨1, by decide⟩).val = 1 ∧
    (mix.division ⟨1, by decide⟩ ⟨1, by decide⟩).remainder = 0 := by decide +kernel

end Navier.Endpoint.Uniformization.VectorRegressions

/-- info: 'Navier.Endpoint.Uniformization.VectorRegressions.combined_product_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.VectorRegressions.combined_product_floor

/-- info: 'Navier.Endpoint.Uniformization.VectorRegressions.coefficient_floor_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.VectorRegressions.coefficient_floor_loss

/-- info: 'Navier.Endpoint.Uniformization.VectorRegressions.asymmetric_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.VectorRegressions.asymmetric_center

/-- info: 'Navier.Endpoint.Uniformization.VectorRegressions.cyclic_orientation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.VectorRegressions.cyclic_orientation

/-- info: 'Navier.Endpoint.Uniformization.VectorRegressions.maximal_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.VectorRegressions.maximal_product

/-- info: 'Navier.Endpoint.Uniformization.VectorRegressions.zero_precision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.VectorRegressions.zero_precision
