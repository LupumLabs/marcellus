import Navier.CyclicTail.PathReplay
import Navier.CyclicTail.SquareFar
import Navier.CyclicTail.SquareScan
import Navier.CyclicTail.Admissible

/-! Assemble all rows of the squared symmetric drift on the infinite lattice. -/

namespace Navier.CyclicTail

open scoped InnerProductSpace

set_option autoImplicit false

namespace Lattice

open TwoHop

private theorem row (k : Wave) : RowAt (fun m => witness m) k := by
  by_cases hk : ∀ i, (k i).natAbs < 8
  · refine orbit_rows _ ?_ ?_ k hk
    · exact fun l m h => congrArg Nat.cast (witness_rot l m h)
    · exact fun x y z hx hy hz => checkRow_sound witness _ (checked x y z hx hy hz)
  · push Not at hk
    exact square_far _ (fun l hl => by rw [witness_far l hl]; norm_num) k hk

/-- The bound includes longitudinal components and the identity on the core. -/
theorem square_floor (x : Lattice) :
    (16 / 25 : ℝ) * ‖x‖ ^ 2 ≤ ⟪operator x, x⟫_ℝ := by
  choose c block cost using row
  have rows : SquareRows (129600 / 1000000) (fun k => witness k) c :=
    ⟨fun k => Nat.cast_pos.mpr (witness_pos k), block, cost⟩
  exact rows.floor_16_25 x

theorem square_inverse :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = operator ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ 25 / 16 := by
  simpa only [inv_div] using AccretiveSchurReturn.inverse_of_floor operator
    (by norm_num : (0 : ℝ) < 16 / 25) square_floor

theorem symmetric_bound (x : Lattice) :
    |⟪drift x, x⟫_ℝ| ≤ 9 / 25 * ‖x‖ ^ 2 := by
  apply (floor_iff_radius (9 / 25)).mp _ x
  rw [show (1 - 9 / 25 : ℝ) = 16 / 25 by norm_num]
  exact square_floor

end Lattice

theorem Admissible.of_square {γ : ℝ} (h : γ ≤ 16 / 25) : Admissible γ :=
  Admissible.mono Lattice.square_floor h

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.Lattice.square_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.square_floor

/-- info: 'Navier.CyclicTail.Lattice.square_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.square_inverse
