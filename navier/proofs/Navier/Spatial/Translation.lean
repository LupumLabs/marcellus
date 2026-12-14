import Navier.Spatial.BoxAverage
import Mathlib.Algebra.Group.Fin.Basic

/-! Physical translations of the centered-cell readout. -/

namespace Navier.Spatial

open MeasureTheory

noncomputable section

variable {domain : Domain}

theorem Grid.center_add (grid : Grid domain) (left right : Fin grid.cells) :
    (grid.center (left + right) : Position domain) =
      (grid.center left : Position domain) + (grid.center right : Position domain) := by
  have divide : (((left.val + right.val) % grid.cells : Nat) : ℝ) +
      (grid.cells : ℝ) * ((left.val + right.val) / grid.cells : Nat) =
      (left.val : ℝ) + right.val := by
    exact_mod_cast Nat.mod_add_div (left.val + right.val) grid.cells
  have centers : grid.center left + grid.center right = grid.center (left + right) +
      (((left.val + right.val) / grid.cells : Nat) : ℝ) * domain.length := by
    dsimp [center]
    rw [Fin.val_add]
    rw [← add_mul, ← divide, ← grid.cover_length]
    ring
  rw [← AddCircle.coe_add, centers, AddCircle.coe_add, ← nsmul_eq_mul,
    AddCircle.coe_nsmul, AddCircle.coe_period, nsmul_zero, add_zero]

theorem Grid.average_translate (grid : Grid domain) (probe : Position domain → ℝ)
    (continuous : Continuous probe) (cell offset : Fin grid.cells) :
    grid.average (fun point => probe (point + (grid.center offset : Position domain))) cell =
      grid.average probe (cell + offset) := by
  have integrable : Integrable probe := continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have translated : Continuous (fun point => probe (point + (grid.center offset : Position domain))) :=
    continuous.comp (continuous_id.add continuous_const)
  rw [grid.average_eq_box _ (translated.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)), grid.average_eq_box _ integrable,
    grid.center_add]
  simp only [boxAverage, add_right_comm]

theorem Grid.shift_readout (grid : Grid domain) (amounts : Fin grid.cells → ℝ)
    (probe : Position domain → ℝ) (continuous : Continuous probe) (offset : Fin grid.cells) :
    (∫ point, probe point * grid.reconstruct (fun i => amounts (i - offset)) point) =
      ∫ point, probe (point + (grid.center offset : Position domain)) *
        grid.reconstruct amounts point := by
  have integrable : Integrable probe := continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have translated : Integrable (fun point => probe (point + (grid.center offset : Position domain))) :=
    (continuous.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [grid.reconstruct_readout _ _ integrable, grid.reconstruct_readout _ _ translated]
  rw [← Equiv.sum_comp (Equiv.addRight offset)
    (fun i => grid.average probe i * amounts (i - offset))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, grid.average_translate probe continuous]

end
end Navier.Spatial

/-- info: 'Navier.Spatial.Grid.center_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.center_add

/-- info: 'Navier.Spatial.Grid.average_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.average_translate

/-- info: 'Navier.Spatial.Grid.shift_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.shift_readout
