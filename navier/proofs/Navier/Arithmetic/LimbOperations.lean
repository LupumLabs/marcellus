import Navier.Arithmetic.LimbValue

/-!
A descending comparison and an ascending subtraction on little-endian arrays.
The two comparison kernels reduce to the same step. Subtraction has different
state and return types, but advances the same borrow and untouched-suffix laws.
-/

open Aeneas Aeneas.Std Result WP

namespace Navier.SourceProofs.Inventory

/-- At equal high digits, only the shorter prefix remains to be compared. -/
def compareStep {N : Std.Usize} (left right : Array Std.U64 N) (index : Std.Usize) :
    Result (ControlFlow Std.Usize Ordering) := do
  if index != 0#usize then
    let previous ← index - 1#usize
    let a ← Array.index_usize left previous
    let b ← Array.index_usize right previous
    if a < b then ok (.done .lt)
    else if a > b then ok (.done .gt)
    else ok (.cont previous)
  else ok (.done .eq)

theorem compare_limbs_spec {N : Std.Usize} (left right : Array Std.U64 N)
    (index : Std.Usize) (bound : index.val ≤ N.val) :
    loop (compareStep left right) index ⦃ order =>
      Ordered (value left.val index.val) (value right.val index.val) order ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun next : Std.Usize => next.val)
    (inv := fun next => next.val ≤ N.val ∧ ∀ order,
      Ordered (value left.val next.val) (value right.val next.val) order ↔
        Ordered (value left.val index.val) (value right.val index.val) order)
    (post := fun order => Ordered (value left.val index.val) (value right.val index.val) order)
    (body := fun next => compareStep left right next)
    (x := index)
  · intro next invariant
    obtain ⟨next_bound, equivalent⟩ := invariant
    unfold compareStep
    by_cases empty : next = 0#usize
    · subst next
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact (equivalent .eq).mp (by simp [Ordered, value_zero])
    · have positive : 0 < next.val := by scalar_tac
      obtain ⟨previous, decremented, previous_value⟩ :=
        spec_imp_exists (Std.Usize.sub_spec (x := next) (y := 1#usize) (by scalar_tac))
      have previous_bound : previous.val < N.val := by scalar_tac
      have successor : next.val = previous.val + 1 := by scalar_tac
      let a := left.val[previous.val]!
      let b := right.val[previous.val]!
      have indexed_left : Array.index_usize left previous = ok a :=
        read_limb left previous previous_bound
      have indexed_right : Array.index_usize right previous = ok b :=
        read_limb right previous previous_bound
      have nonempty : (next != 0#usize) = true := by simp [empty]
      simp only [nonempty, ↓reduceIte, decremented,
        bind_tc_ok, indexed_left, indexed_right]
      by_cases less : a < b
      · simp only [less, ↓reduceIte, spec_ok]
        apply (equivalent .lt).mp
        simp only [Ordered, successor]
        apply value_lt
        exact (UScalar.lt_equiv a b).mp less
      · by_cases greater : a > b
        · simp only [less, greater, ↓reduceIte, spec_ok]
          apply (equivalent .gt).mp
          simp only [Ordered, successor]
          apply value_lt
          exact (UScalar.lt_equiv b a).mp greater
        · simp only [less, greater, ↓reduceIte, spec_ok]
          have digit : a.val = b.val := by
            have not_less := mt (UScalar.lt_equiv a b).mpr less
            have not_greater := mt (UScalar.lt_equiv b a).mpr greater
            omega
          refine ⟨⟨by omega, fun order => ?_⟩, by omega⟩
          rw [← equivalent, successor, value_equal_digit left right previous.val digit]
  · exact ⟨bound, fun _ => Iff.rfl⟩

theorem subtract_digit (a b : Std.U64) (borrow : Bool) :
    let first := core.num.U64.overflowing_sub a b
    let second := core.num.U64.overflowing_sub first.1
      (core.convert.num.FromU64Bool.from borrow)
    second.1.val + b.val + borrow.toNat =
      a.val + (first.2 || second.2).toNat * radix := by
  let first := core.num.U64.overflowing_sub a b
  let second := core.num.U64.overflowing_sub first.1
    (core.convert.num.FromU64Bool.from borrow)
  change second.1.val + b.val + borrow.toNat =
    a.val + (first.2 || second.2).toNat * radix
  have first_spec := core.num.U64.overflowing_sub_eq a b
  have second_spec := core.num.U64.overflowing_sub_eq first.1
    (core.convert.num.FromU64Bool.from borrow)
  simp only [UScalar.size_UScalarTyU64, U64.size, U64.numBits] at first_spec second_spec
  change (if a.val < b.val then first.1.val + b.val = a.val + radix ∧ first.2 = true
    else first.1.val = a.val - b.val ∧ first.2 = false) at first_spec
  change (if first.1.val < (core.convert.num.FromU64Bool.from borrow).val then
    second.1.val + (core.convert.num.FromU64Bool.from borrow).val = first.1.val + radix ∧
      second.2 = true
    else second.1.val = first.1.val - (core.convert.num.FromU64Bool.from borrow).val ∧
      second.2 = false) at second_spec
  have from_nat : (core.convert.num.FromU64Bool.from borrow).val = borrow.toNat := by
    cases borrow <;> simp [core.convert.num.FromU64Bool.from]
  rw [from_nat] at second_spec
  have b_bound : b.val < radix := b.bv.isLt
  have borrow_bound : borrow.toNat ≤ 1 := by cases borrow <;> decide
  split_ifs at first_spec <;> split_ifs at second_spec <;>
    obtain ⟨first_value, first_borrow⟩ := first_spec <;>
    obtain ⟨second_value, second_borrow⟩ := second_spec <;>
    simp only [first_borrow, second_borrow, Bool.or_true, Bool.or_false,
      Bool.toNat_true, Bool.toNat_false, zero_mul, one_mul] <;> omega

/-- A single digit equation advances the modular subtraction invariant, even
when the whole difference is negative. Only the final exactness lemma needs
an ordering hypothesis. -/
theorem subtract_step {N : Std.Usize} (left right current : Array Std.U64 N)
    (index : Std.Usize) (output : Std.U64) (borrow nextBorrow : Bool)
    (inside : index.val < N.val)
    (arithmetic : value current.val index.val + value right.val index.val =
      value left.val index.val + borrow.toNat * radix ^ index.val)
    (untouched : ∀ j, index.val ≤ j → j < N.val → current.val[j]!.val = left.val[j]!.val)
    (digit : output.val + right.val[index.val]!.val + borrow.toNat =
      current.val[index.val]!.val + nextBorrow.toNat * radix) :
    value (current.set index output).val (index.val + 1) + value right.val (index.val + 1) =
      value left.val (index.val + 1) + nextBorrow.toNat * radix ^ (index.val + 1) ∧
    ∀ j, index.val + 1 ≤ j → j < N.val →
      (current.set index output).val[j]!.val = left.val[j]!.val := by
  constructor
  · rw [value_set_next _ _ _ inside, value_succ, value_succ, pow_succ,
      ← untouched index.val (Nat.le_refl _) inside]
    exact extend_subtraction arithmetic digit
  · intro j after within
    have same : (current.set index output).val[j]! = current.val[j]! := by
      simpa only [Array.getElem!_Nat_eq] using
        Array.getElem!_Nat_set_ne current index j output (by omega)
    rw [same]
    exact untouched j (by omega) within

end Navier.SourceProofs.Inventory

/-- info: 'Navier.SourceProofs.Inventory.read_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.read_limb

/-- info: 'Navier.SourceProofs.Inventory.compareStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.compareStep

/-- info: 'Navier.SourceProofs.Inventory.compare_limbs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.compare_limbs_spec

/-- info: 'Navier.SourceProofs.Inventory.subtract_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.subtract_digit

/-- info: 'Navier.SourceProofs.Inventory.subtract_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Inventory.subtract_step
