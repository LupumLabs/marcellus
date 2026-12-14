import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic.Dyadic

/-! The coefficient-domain arithmetic and its exact closing comparison.

`PacketTotals` records the external replay's totals from `checks/corner_witness.json`.
Connecting those three integers to every node of that packet requires a separate replay in Lean.
The interpretation as Sobolev field energies and the transfer to the physical patch are analytic
obligations. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic

theorem quotient_lt_iff_cross_mul {n e p q : ℚ} (hn : 0 < n) (hq : 0 < q) :
    e / n < p / q ↔ q * e < p * n := by
  rw [div_lt_iff₀ hn, div_mul_eq_mul_div, lt_div_iff₀ hq, mul_comm e q]

namespace Grid

variable {nx ny : ℕ} (grid : Grid nx ny) (inQ : Cell nx ny → Bool) (χ ψ : NodalValues ℚ nx ny)

theorem quotient_eq_of_scaledTotals {scale : ℚ} (hscale : 0 < scale)
    {n g b : ℤ} (hn : 0 < n)
    (hN : scale * grid.fieldEnergy inQ χ = (n : ℚ))
    (hG : scale * grid.comparisonEnergy ψ = (g : ℚ))
    (hB : scale * grid.crossEnergy inQ χ ψ = (b : ℚ)) :
    0 < grid.fieldEnergy inQ χ ∧
    grid.residualEnergy inQ χ ψ / grid.fieldEnergy inQ χ = (↑(n + g - 2 * b) : ℚ) / (n : ℚ) := by
  have hmass : 0 < scale * grid.fieldEnergy inQ χ := by
    rw [hN]
    exact_mod_cast hn
  refine ⟨(mul_pos_iff_of_pos_left hscale).mp hmass, ?_⟩
  have hE : scale * grid.residualEnergy inQ χ ψ = (↑(n + g - 2 * b) : ℚ) := by
    push_cast
    rw [residualEnergy_eq, mul_sub, mul_add, hN, hG, ← mul_assoc, mul_comm scale 2, mul_assoc, hB]
  rw [← mul_div_mul_left _ _ hscale.ne', hE, hN]

end Grid

namespace PacketTotals

def field : ℤ := 79228162514263074901575756288
def comparison : ℤ := 61354376154379495278048663072
def cross : ℤ := 61354376154384764472224808960
def residual : ℤ := field + comparison - 2 * cross
def scale : ℚ := 2 ^ (96 : ℕ)

theorem scale_eq : scale = Dyadic.energyScale 40 15 := rfl

theorem residual_eq : residual = 17873786359873041235174801440 := by decide

theorem closing_integer_comparison :
    0 < field ∧ 0 ≤ residual ∧
    141 * field - 625 * residual = 54439590442789137930736608 ∧
    625 * residual < 141 * field := by decide

theorem quotient_eq : (residual : ℚ) / (field : ℚ) =
    186185274582010846199737515 / 825293359523573696891414128 := by
  norm_num [residual, field, comparison, cross]

theorem quotient_lt : (residual : ℚ) / (field : ℚ) < 141 / 625 := by
  have hn : (0 : ℚ) < (field : ℚ) := by exact_mod_cast closing_integer_comparison.1
  apply (quotient_lt_iff_cross_mul hn (by decide : (0 : ℚ) < 625)).2
  exact_mod_cast closing_integer_comparison.2.2.2

theorem threshold_gap : (100 : ℚ) / 441 - 141 / 625 = 319 / 275625 := by norm_num

theorem threshold_lt : (141 : ℚ) / 625 < 100 / 441 := by norm_num

theorem threshold_lt_factor421 : (141 : ℚ) / 625 < ((200 : ℚ) / 421) ^ 2 := by norm_num

end PacketTotals

/-- The model's arithmetic conclusion once a replay supplies the three grid energy identities. -/
theorem Grid.quotient_lt_of_packetTotals {nx ny : ℕ} (grid : Grid nx ny)
    (inQ : Grid.Cell nx ny → Bool) (χ ψ : Grid.NodalValues ℚ nx ny)
    (hN : PacketTotals.scale * grid.fieldEnergy inQ χ = (PacketTotals.field : ℚ))
    (hG : PacketTotals.scale * grid.comparisonEnergy ψ = (PacketTotals.comparison : ℚ))
    (hB : PacketTotals.scale * grid.crossEnergy inQ χ ψ = (PacketTotals.cross : ℚ)) :
    0 < grid.fieldEnergy inQ χ ∧ grid.residualEnergy inQ χ ψ / grid.fieldEnergy inQ χ < 141 / 625 := by
  obtain ⟨hn, hq⟩ := grid.quotient_eq_of_scaledTotals inQ χ ψ (by decide : 0 < PacketTotals.scale)
    PacketTotals.closing_integer_comparison.1 hN hG hB
  exact ⟨hn, hq ▸ PacketTotals.quotient_lt⟩

/-- The signed integer replay of the dyadic nodes suffices for the grid quotient bound. -/
theorem Grid.DyadicLayout.quotient_lt_of_packetTotals {nx ny : ℕ} {grid : Grid nx ny}
    (layout : grid.DyadicLayout) (inQ : Grid.Cell nx ny → Bool) (χ ψ : Grid.NodalValues ℤ nx ny)
    (hShift : layout.shift = 15)
    (hN : layout.fieldNumerator inQ χ = PacketTotals.field)
    (hG : layout.comparisonNumerator ψ = PacketTotals.comparison)
    (hB : layout.crossNumerator inQ χ ψ = PacketTotals.cross) :
    0 < grid.fieldEnergy inQ (decodeNodes 40 χ) ∧
    grid.residualEnergy inQ (decodeNodes 40 χ) (decodeNodes 40 ψ) /
      grid.fieldEnergy inQ (decodeNodes 40 χ) < 141 / 625 := by
  apply grid.quotient_lt_of_packetTotals
  · rw [PacketTotals.scale_eq, ← hShift, layout.scaledFieldEnergy, hN]
  · rw [PacketTotals.scale_eq, ← hShift, layout.scaledComparisonEnergy, hG]
  · rw [PacketTotals.scale_eq, ← hShift, layout.scaledCrossEnergy, hB]

namespace Controls

private def gridWithRowBelow : Grid 2 3 where
  x i := if i = 2 then 2 else (i.val : ℚ) - 1
  y j := (j.val : ℚ) - 1
  x_strict := by decide +kernel
  y_strict := by decide +kernel

/-- An aligned grid can extend below the polygon. Only its interior cells count. -/
theorem mask_excludes_exterior_rows :
    gridWithRowBelow.CornerLines ∧
    gridWithRowBelow.cornerMask (0, 0) = false ∧
    gridWithRowBelow.cornerMask (0, 1) = true ∧
    gridWithRowBelow.cornerMask (0, 2) = false ∧
    gridWithRowBelow.cornerMask (1, 2) = true := by
  refine ⟨?_, by decide +kernel⟩
  refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩, ⟨1, ?_⟩, ⟨2, ?_⟩, ⟨2, ?_⟩, ⟨3, ?_⟩⟩ <;> decide +kernel

private def gridWithStepMidpoint : Grid 1 1 where
  x i := 2 * (i.val : ℚ)
  y j := 2 * (j.val : ℚ)
  x_strict := by decide +kernel
  y_strict := by decide +kernel

/-- The step height is interior to the right-hand rectangle. -/
theorem mask_includes_right_step_midpoint :
    gridWithStepMidpoint.cornerMask (0, 0) = true := by decide +kernel

private def unitSides : Sides := ⟨1, 1, by decide, by decide⟩
private def yNodes : CellNodes ℚ := ⟨0, 0, 1, 1⟩
private def negYNodes : CellNodes ℚ := yNodes.map Neg.neg
private def xNodes : CellNodes ℚ := ⟨0, 1, 0, 1⟩

/-- With `χ=t` and `ψ=s` on the unit square, reversing rotation changes residual `0` to `4`. -/
theorem reversed_rotation_changes_residual :
    unitSides.rectangleResidual true yNodes xNodes = 0 ∧
    unitSides.rectangleCross yNodes xNodes = 1 ∧
    unitSides.rectangleCross negYNodes xNodes = -1 ∧
    unitSides.rectangleResidual true negYNodes xNodes = 4 := by decide +kernel

private def unitGrid : Grid 3 3 where
  x i := i.val
  y j := j.val
  x_strict := fun _ _ h => Nat.cast_lt.mpr (Fin.lt_def.mp h)
  y_strict := fun _ _ h => Nat.cast_lt.mpr (Fin.lt_def.mp h)

private def centralCell (c : Grid.Cell 3 3) : Bool := decide (c = (1, 1))

private def trialNodes : Grid.NodalValues ℚ 3 3 := fun _ j => j.val

private def comparisonNodes : Grid.NodalValues ℚ 3 3 := fun i j =>
  if i = 2 ∧ (j = 1 ∨ j = 2) then 1 else 0

/-- The comparison nodes vanish at the enclosing boundary of this fixture. Dropping their
exterior energy gives a false pass at the exact quotient threshold. -/
theorem omitting_exterior_energy_gives_false_pass :
    (∀ i j, i = 0 ∨ i = 3 ∨ j = 0 ∨ j = 3 → comparisonNodes i j = 0) ∧
    unitGrid.fieldEnergy centralCell trialNodes = 1 ∧
    unitGrid.insideResidualEnergy centralCell trialNodes comparisonNodes = 0 ∧
    unitGrid.outsideComparisonEnergy centralCell comparisonNodes = 5 ∧
    unitGrid.residualEnergy centralCell trialNodes comparisonNodes = 5 ∧
    unitGrid.insideResidualEnergy centralCell trialNodes comparisonNodes /
      unitGrid.fieldEnergy centralCell trialNodes < 141 / 625 ∧
    141 / 625 ≤ unitGrid.residualEnergy centralCell trialNodes comparisonNodes /
      unitGrid.fieldEnergy centralCell trialNodes := by decide +kernel

/-- A quotient alone would accept a zero field because division by zero is totalized. -/
theorem zero_field_requires_positive_mass :
    unitGrid.fieldEnergy centralCell (fun _ _ => 0) = 0 ∧
    unitGrid.residualEnergy centralCell (fun _ _ => 0) (fun _ _ => 0) = 0 ∧
    unitGrid.residualEnergy centralCell (fun _ _ => 0) (fun _ _ => 0) /
      unitGrid.fieldEnergy centralCell (fun _ _ => 0) < 141 / 625 ∧
    ¬ (625 * unitGrid.residualEnergy centralCell (fun _ _ => 0) (fun _ _ => 0) <
      141 * unitGrid.fieldEnergy centralCell (fun _ _ => 0)) := by decide +kernel

end Controls

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.CornerArithmetic
