import Navier.Arithmetic.Product
import Navier.Arithmetic.Subtract
import Navier.Release.Lattice

/-! Six restoring rounds compute the coordinates of the admitted release geometry. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.SourceProofs.ReleaseCoordinate

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def Admitted (geometry : reference.release.Geometry) : Prop :=
  3 ≤ geometry.cells.val ∧ geometry.cells.val ≤ 64 ∧
  0 < denote geometry.length ∧ denote geometry.length < 2 ^ 2098

private theorem product_capacity (amount factor : Nat)
    (bounded : amount < 2 ^ 2098) (small : factor ≤ 64) :
    amount * factor < radix ^ 33 := by
  calc
    amount * factor ≤ 2 ^ 2098 * 64 := Nat.mul_le_mul bounded.le small
    _ = 2 ^ 2104 := by rw [show (64 : Nat) = 2 ^ 6 from rfl, ← pow_add]
    _ < 2 ^ 2112 := Nat.pow_lt_pow_right (by decide) (by decide)
    _ = radix ^ 33 := by rw [radix, ← pow_mul]

private theorem mul_exact {N : Std.Usize} (source : reference.Register N) (factor : Std.U64)
    (fits : denote source * factor.val < radix ^ N.val) :
    reference.Register.mul_word source factor ⦃ returned =>
      denote returned.1 = denote source * factor.val ∧ returned.2.val = 0 ⦄ := by
  obtain ⟨⟨low, high⟩, called, equation⟩ := spec_imp_exists (mul_word_spec source factor)
  dsimp only at equation
  rw [called]
  simp only [spec_ok]
  have capacity : 0 < radix ^ N.val := Nat.pow_pos (by decide)
  have no_carry : high.val = 0 := by
    have small : high.val * radix ^ N.val < 1 * radix ^ N.val := by omega
    have : high.val < 1 := (Nat.mul_lt_mul_right capacity).mp small
    omega
  simp only [no_carry, zero_mul, Nat.add_zero] at equation
  exact ⟨equation, no_carry⟩

private theorem top_limb_bound (length : reference.Register 33#usize) :
    length.limbs.val[32]!.val < 2 ^ 50 ↔ denote length < 2 ^ 2098 := by
  have prefix_bound := value_bound length.limbs.val 32
  have radix_power : radix ^ 32 * 2 ^ 50 = 2 ^ 2098 := by rw [radix, ← pow_mul, ← pow_add]
  change _ ↔ value length.limbs.val (32 + 1) < _
  rw [value_succ, ← radix_power, Nat.mul_comm (radix ^ 32) (2 ^ 50)]
  constructor
  · intro bound
    have scaled := Nat.mul_le_mul_right (radix ^ 32) (Nat.succ_le_of_lt bound)
    rw [Nat.succ_mul] at scaled
    omega
  · intro bound
    by_contra large
    have scaled := Nat.mul_le_mul_right (radix ^ 32) (Nat.le_of_not_gt large)
    omega

theorem geometry_new_spec (cells : Std.Usize) (length : reference.NonZeroRegister 33#usize) :
    reference.release.Geometry.new cells length ⦃ returned =>
      returned = if cells.val < 3 ∨ 64 < cells.val then
        .Err (.Dimension cells)
      else if 2 ^ 2098 ≤ denote length then .Err .LengthRange
      else .Ok ⟨cells, length⟩ ⦄ := by
  obtain ⟨top, read, top_value⟩ := spec_imp_exists
    (Array.index_usize_spec length.limbs 32#usize (by scalar_tac))
  have digit : length.limbs.val[32]!.val = top.val := by
    have inside : 32 < length.limbs.val.length := by simp
    simp only [getElem!_pos length.limbs.val 32 inside]
    simpa using congrArg (fun word : Std.U64 => word.val) top_value.symm
  have bound := top_limb_bound length
  rw [digit] at bound
  have shifted : (1#u64 <<< 50#i32) = ok 1125899906842624#u64 := by rfl
  unfold reference.release.Geometry.new reference.NonZeroRegister.register reference.Register.impl.limbs
  by_cases low : 3#usize ≤ cells
  · by_cases high : cells ≤ 64#usize
    · have admitted : ¬(cells.val < 3 ∨ 64 < cells.val) := by scalar_tac
      simp only [if_pos low, if_pos high, bind_tc_ok, read, shifted, if_neg admitted]
      by_cases large : top ≥ 1125899906842624#u64
      · have outside : 2 ^ 2098 ≤ denote length := by
          have : ¬top.val < 2 ^ 50 := by scalar_tac
          omega
        simp only [if_pos large, spec_ok, if_pos outside]
      · have inside : ¬2 ^ 2098 ≤ denote length := by
          have : top.val < 2 ^ 50 := by scalar_tac
          omega
        simp only [if_neg large, spec_ok, if_neg inside]
    · have outside : cells.val < 3 ∨ 64 < cells.val := by scalar_tac
      simp [low, high, outside]
  · have outside : cells.val < 3 ∨ 64 < cells.val := by scalar_tac
    simp [low, outside]

theorem geometry_new_admitted (cells : Std.Usize) (length : reference.NonZeroRegister 33#usize)
    (positive : 0 < denote length) (geometry : reference.release.Geometry)
    (actual : reference.release.Geometry.new cells length = ok (.Ok geometry)) :
    geometry.cells = cells ∧ geometry.length = length ∧ Admitted geometry := by
  obtain ⟨returned, called, result⟩ := spec_imp_exists (geometry_new_spec cells length)
  rw [actual] at called
  cases called
  by_cases outside : cells.val < 3 ∨ 64 < cells.val
  · rw [if_pos outside] at result
    cases result
  · rw [if_neg outside] at result
    by_cases large : 2 ^ 2098 ≤ denote length
    · rw [if_pos large] at result
      cases result
    · rw [if_neg large] at result
      have same : geometry = ⟨cells, length⟩ := core.result.Result.Ok.inj result
      subst geometry
      exact ⟨rfl, rfl, by dsimp [Admitted]; omega⟩

theorem geometry_from_constructors (input length : reference.Register 33#usize)
    (nonzero : reference.NonZeroRegister.new input = ok (some length))
    (cells : Std.Usize) (geometry : reference.release.Geometry)
    (actual : reference.release.Geometry.new cells length = ok (.Ok geometry)) :
    geometry.cells = cells ∧ geometry.length = input ∧ Admitted geometry := by
  obtain ⟨same, positive⟩ := nonzero_new_positive input length nonzero
  obtain ⟨count, retained, admitted⟩ := geometry_new_admitted cells length positive geometry actual
  exact ⟨count, retained.trans same, admitted⟩

theorem locate_loop_spec (length : reference.NonZeroRegister 33#usize)
    (bounded : denote length < 2 ^ 2098)
    (initial : reference.Register 33#usize) (small : denote initial < 64 * denote length) :
    reference.release.Geometry.locate_loop length initial 0#u8 6#u32 ⦃ returned =>
      denote initial = returned.2.val * denote length + denote returned.1 ∧
      denote returned.1 < denote length ⦄ := by
  unfold reference.release.Geometry.locate_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, bit) => bit.val)
    (inv := fun (current, left, bit) => bit.val ≤ 6 ∧
      denote initial = left.val * denote length + denote current ∧
      denote current < denote length * 2 ^ bit.val)
    (post := fun returned => denote initial = returned.2.val * denote length + denote returned.1 ∧
      denote returned.1 < denote length)
    (body := fun (current, left, bit) =>
      reference.release.Geometry.locate_loop.body length current left bit)
    (x := (initial, 0#u8, 6#u32))
  · rintro ⟨current, left, bit⟩ ⟨bit_bound, arithmetic, remainder_bound⟩
    dsimp only
    by_cases empty : bit = 0#u32
    · subst bit
      unfold reference.release.Geometry.locate_loop.body
      simpa using And.intro arithmetic remainder_bound
    · have remaining : 0 < bit.val := by scalar_tac
      obtain ⟨previous, decremented, previous_value⟩ := spec_imp_exists
        (Std.U32.sub_spec (x := bit) (y := 1#u32) (by scalar_tac))
      have successor : bit.val = previous.val + 1 := by scalar_tac
      have previous_bound : previous.val < 6 := by omega
      have power_bound : 2 ^ previous.val < 64 :=
        Nat.pow_lt_pow_right (by decide) previous_bound
      obtain ⟨factor, shifted, factor_value, _⟩ := spec_imp_exists
        (Std.U64.ShiftLeft_spec 1#u64 previous (by omega))
      have factor_nat : factor.val = 2 ^ previous.val := by
        have : factor.val = 2 ^ previous.val % radix := by
          simpa [Nat.shiftLeft_eq, U64.size, U64.numBits, radix] using factor_value
        rw [this, Nat.mod_eq_of_lt (by unfold radix; omega)]
      obtain ⟨⟨step, carry⟩, multiplied, step_value, _⟩ := spec_imp_exists
        (mul_exact length factor (product_capacity _ _ bounded (by rw [factor_nat]; omega)))
      rw [factor_nat] at step_value
      obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec current step)
      have flag : (bit != 0#u32) = true := by simp [empty]
      by_cases take : order ≠ .lt
      · have large : denote step ≤ denote current := by
          cases order with
          | lt => contradiction
          | eq => exact ordered.symm.le
          | gt => exact ordered.le
        obtain ⟨next, subtracted, difference⟩ := spec_imp_exists (subtract_exact current step large)
        obtain ⟨mask, masked, mask_value, _⟩ := spec_imp_exists
          (Std.U8.ShiftLeft_spec 1#u8 previous (by omega))
        have mask_nat : mask.val = 2 ^ previous.val := by
          have : mask.val = 2 ^ previous.val % 256 := by
            simpa [Nat.shiftLeft_eq, U8.size, U8.numBits] using mask_value
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have next_small : left.val + mask.val < 64 := by
          rw [mask_nat]
          nlinarith only [small, arithmetic, large, step_value]
        obtain ⟨next_left, advanced, next_value⟩ := spec_imp_exists
          (Std.U8.add_spec (x := left) (y := mask) (by rw [U8.max_eq]; omega))
        have next_nat : next_left.val = left.val + 2 ^ previous.val := by
          simpa only [mask_nat] using next_value
        have body_eq : reference.release.Geometry.locate_loop.body length current left bit =
            ok (.cont (next, next_left, previous)) := by
          unfold reference.release.Geometry.locate_loop.body
          simp! only [flag, ↓reduceIte, decremented, bind_tc_ok,
            reference.NonZeroRegister.register, shifted, multiplied, compared]
          cases order with
          | lt => exact False.elim (take rfl)
          | eq => simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, subtracted, masked, advanced]
          | gt => simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, subtracted, masked, advanced]
        rw [body_eq]
        simp only [spec_ok]
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [next_nat]
          nlinarith only [arithmetic, difference, step_value]
        · rw [successor, pow_succ] at remainder_bound
          nlinarith only [difference, step_value, remainder_bound]
      · have same : order = .lt := Classical.not_not.mp take
        subst order
        have body_eq : reference.release.Geometry.locate_loop.body length current left bit =
            ok (.cont (current, left, previous)) := by
          unfold reference.release.Geometry.locate_loop.body
          simp! only [flag, ↓reduceIte, decremented, bind_tc_ok,
            reference.NonZeroRegister.register, shifted, multiplied, compared]
        rw [body_eq]
        simp only [spec_ok]
        refine ⟨⟨by omega, arithmetic, ?_⟩, by omega⟩
        have less : denote current < denote step := ordered
        simpa only [step_value] using less
  · change 6 ≤ 6 ∧ denote initial = 0 * denote length + denote initial ∧
      denote initial < denote length * 2 ^ 6
    exact ⟨Nat.le_refl _, by omega, by simpa [Nat.mul_comm] using small⟩

theorem locate_inside (geometry : reference.release.Geometry) (admitted : Admitted geometry)
    (position : reference.Register 33#usize) (inside : denote position < denote geometry.length) :
    reference.release.Geometry.locate geometry position ⦃ returned =>
      ∃ coordinate, returned = .Ok coordinate ∧
        geometry.cells.val * denote position =
          coordinate.left.val * denote geometry.length + denote coordinate.remainder ∧
        denote coordinate.remainder < denote geometry.length ∧
        coordinate.left.val < geometry.cells.val ⦄ := by
  obtain ⟨minimum, maximum, positive, bounded⟩ := admitted
  obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec position geometry.length)
  have selects : order = .lt := by
    cases order with
    | lt => rfl
    | eq => have same : denote position = denote geometry.length := ordered; omega
    | gt => have opposite : denote geometry.length < denote position := ordered; omega
  subst order
  have factor_nat : (UScalar.cast .U64 geometry.cells).val = geometry.cells.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    change geometry.cells.val < 2 ^ 64
    omega
  obtain ⟨⟨initial, carry⟩, multiplied, initial_value, _⟩ := spec_imp_exists
    (mul_exact position (UScalar.cast .U64 geometry.cells)
      (product_capacity _ _ (inside.trans bounded) (by rw [factor_nat]; exact maximum)))
  dsimp only at initial_value
  rw [factor_nat] at initial_value
  have small : denote initial < 64 * denote geometry.length := by
    have increasing := Nat.mul_lt_mul_of_pos_right inside (show 0 < geometry.cells.val by omega)
    rw [initial_value]
    nlinarith only [increasing, maximum]
  obtain ⟨⟨remainder, left⟩, called, equation, reduced⟩ := spec_imp_exists
    (locate_loop_spec geometry.length bounded initial small)
  dsimp only at equation reduced
  have index : left.val < geometry.cells.val := by
    rw [initial_value] at equation
    have increasing := Nat.mul_lt_mul_of_pos_right inside (show 0 < geometry.cells.val by omega)
    have scaled : left.val * denote geometry.length < geometry.cells.val * denote geometry.length := by
      nlinarith only [equation, increasing]
    exact (Nat.mul_lt_mul_right positive).mp scaled
  unfold reference.release.Geometry.locate
  simp! only [reference.NonZeroRegister.register, bind_tc_ok, compared, ↓reduceIte,
    lift, multiplied, called, spec_ok]
  refine ⟨⟨left, remainder⟩, rfl, ?_, reduced, index⟩
  simpa only [initial_value, Nat.mul_comm] using equation

theorem locate_from_constructors (input length : reference.Register 33#usize)
    (nonzero : reference.NonZeroRegister.new input = ok (some length))
    (cells : Std.Usize) (geometry : reference.release.Geometry)
    (constructed : reference.release.Geometry.new cells length = ok (.Ok geometry))
    (position : reference.Register 33#usize) (inside : denote position < denote input) :
    reference.release.Geometry.locate geometry position ⦃ returned =>
      ∃ coordinate, returned = .Ok coordinate ∧
        cells.val * denote position =
          coordinate.left.val * denote input + denote coordinate.remainder ∧
        denote coordinate.remainder < denote input ∧ coordinate.left.val < cells.val ⦄ := by
  obtain ⟨count, retained, admitted⟩ := geometry_from_constructors input length nonzero cells geometry constructed
  have within : denote position < denote geometry.length := by simpa only [retained] using inside
  simpa only [count, retained] using locate_inside geometry admitted position within

theorem locate_outside (geometry : reference.release.Geometry)
    (position : reference.Register 33#usize) (outside : denote geometry.length ≤ denote position) :
    reference.release.Geometry.locate geometry position = ok (.Err .Position) := by
  obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec position geometry.length)
  unfold reference.release.Geometry.locate
  simp only [reference.NonZeroRegister.register, bind_tc_ok, compared]
  cases order with
  | lt => have opposite : denote position < denote geometry.length := ordered; omega
  | eq => rfl
  | gt => rfl

theorem locate_lattice (geometry : reference.release.Geometry) (admitted : Admitted geometry)
    (position : reference.Register 33#usize) (lattice : Navier.Release.Lattice)
    (cells : geometry.cells.val = lattice.cells)
    (length : denote geometry.length = lattice.length)
    (point : denote position = lattice.position.val)
    (coordinate : reference.release.Coordinate)
    (actual : reference.release.Geometry.locate geometry position = ok (.Ok coordinate)) :
    coordinate.left.val = lattice.left.val ∧ denote coordinate.remainder = lattice.remainder.val := by
  have inside : denote position < denote geometry.length := by
    rw [point, length]
    exact lattice.position.isLt
  obtain ⟨returned, called, result, same, equation, reduced, _⟩ :=
    spec_imp_exists (locate_inside geometry admitted position inside)
  rw [actual] at called
  cases called
  have identical : coordinate = result := core.result.Result.Ok.inj same
  subst result
  rw [cells, length, point] at equation
  rw [length] at reduced
  have quotient : lattice.cells * lattice.position.val / lattice.length = coordinate.left.val :=
    Nat.div_eq_of_lt_le (by omega) (by nlinarith only [equation, reduced])
  have remainder : lattice.cells * lattice.position.val % lattice.length = denote coordinate.remainder := by
    rw [Nat.mod_eq_sub_mul_div, quotient]
    rw [equation, Nat.mul_comm lattice.length coordinate.left.val]
    omega
  exact ⟨quotient.symm, remainder.symm⟩

def lattice (geometry : reference.release.Geometry) (admitted : Admitted geometry)
    (position : reference.Register 33#usize) (inside : denote position < denote geometry.length) :
    Navier.Release.Lattice where
  cells := geometry.cells.val
  minimum := admitted.1
  scale := 2 ^ 1074
  scale_positive := Nat.two_pow_pos _
  length := denote geometry.length
  length_positive := admitted.2.2.1
  position := ⟨denote position, inside⟩

theorem locate_barycentric (input length : reference.Register 33#usize)
    (nonzero : reference.NonZeroRegister.new input = ok (some length))
    (cells : Std.Usize) (geometry : reference.release.Geometry)
    (constructed : reference.release.Geometry.new cells length = ok (.Ok geometry))
    (position : reference.Register 33#usize) (inside : denote position < denote geometry.length)
    (coordinate : reference.release.Coordinate)
    (actual : reference.release.Geometry.locate geometry position = ok (.Ok coordinate)) :
    let admitted := (geometry_from_constructors input length nonzero cells geometry constructed).2.2
    let grid := lattice geometry admitted position inside
    (grid.grid.barycentric grid.point).left.val = coordinate.left.val ∧
      (grid.grid.barycentric grid.point).fraction.val =
        (denote coordinate.remainder : ℝ) / denote input ∧
      ∀ cell : Fin grid.cells, ((grid.grid.barycentric grid.point).weights cell : ℝ) =
        ((if cell.val = coordinate.left.val then denote input - denote coordinate.remainder else 0) +
          (if cell.val = (coordinate.left.val + 1) % cells.val then denote coordinate.remainder else 0) : Nat) /
          (denote input : ℝ) := by
  dsimp only
  have contact := geometry_from_constructors input length nonzero cells geometry constructed
  let grid := lattice geometry contact.2.2 position inside
  obtain ⟨left, remainder⟩ := locate_lattice geometry contact.2.2 position grid rfl rfl rfl coordinate actual
  change (grid.grid.barycentric grid.point).left.val = _ ∧
    (grid.grid.barycentric grid.point).fraction.val = _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [grid.barycentric_left, left]
  · rw [grid.barycentric_fraction]
    change (grid.remainder.val : ℝ) / denote geometry.length = _
    rw [← remainder, contact.2.1]
  · intro cell
    rw [grid.barycentric_weights]
    have retained : grid.length = denote input := congrArg denote contact.2.1
    have count : grid.cells = cells.val := congrArg UScalar.val contact.1
    simp only [Navier.Release.Lattice.weight, Navier.Release.Lattice.right, Fin.ext_iff,
      ← left, ← remainder, retained, count]

theorem coordinate_left (coordinate : reference.release.Coordinate) :
    reference.release.Coordinate.impl.left coordinate =
      ok (core.convert.num.FromUsizeU8.from coordinate.left) := rfl

theorem coordinate_remainder (coordinate : reference.release.Coordinate) :
    reference.release.Coordinate.impl.remainder coordinate = ok coordinate.remainder := rfl

end Navier.SourceProofs.ReleaseCoordinate

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.Admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.Admitted

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.geometry_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.geometry_new_spec

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.geometry_new_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.geometry_new_admitted

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.geometry_from_constructors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.geometry_from_constructors

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.locate_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.locate_loop_spec

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.locate_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.locate_inside

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.locate_from_constructors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.locate_from_constructors

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.locate_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.locate_outside

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.locate_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.locate_lattice

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.lattice

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.locate_barycentric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.locate_barycentric

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.coordinate_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.coordinate_left

/-- info: 'Navier.SourceProofs.ReleaseCoordinate.coordinate_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.ReleaseCoordinate.coordinate_remainder
