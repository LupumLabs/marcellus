import Navier.XPatchNormalSampleBoundCapture.Funs
import Navier.PeriodicPatchTractionSource.SharedArithmetic

open Aeneas Aeneas.Std Result WP
open NavierXPatchNormalSampleBoundCapture
open Navier.SourceProofs.Inventory (radix)
open Navier.SourceProofs.Arithmetic (denote shifted_limb_spec)

namespace Navier.XPatchNormalSampleBoundCapture.Compare

open cartesian.stokes3.stress.patch.normal_sample_bound

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem low_digits (number index : Nat) :
    number % radix ^ (index + 1) =
      number % radix ^ index + radix ^ index * (number / radix ^ index % radix) := by
  rw [pow_succ]
  have split := Nat.mod_add_div (number % (radix ^ index * radix)) (radix ^ index)
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at split
  exact split.symm

private theorem low_lt (a b index : Nat)
    (less : a / radix ^ index % radix < b / radix ^ index % radix) :
    a % radix ^ (index + 1) < b % radix ^ (index + 1) := by
  let place := radix ^ index
  have positive : 0 < place := Nat.pow_pos (by decide)
  have lowA := Nat.mod_lt a positive
  rw [low_digits, low_digits]
  change a % place + place * (a / place % radix) < b % place + place * (b / place % radix)
  calc
    _ < place + place * (a / place % radix) := Nat.add_lt_add_right lowA _
    _ = place * ((a / place % radix) + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ place * (b / place % radix) := Nat.mul_le_mul_left _ less
    _ ≤ _ := Nat.le_add_left _ _

private theorem low_le_same (a b index : Nat)
    (same : a / radix ^ index % radix = b / radix ^ index % radix) :
    a % radix ^ (index + 1) ≤ b % radix ^ (index + 1) ↔
      a % radix ^ index ≤ b % radix ^ index := by
  rw [low_digits, low_digits, same]
  exact Nat.add_le_add_iff_right

private theorem low_le_ne (a b index : Nat)
    (ne : a / radix ^ index % radix ≠ b / radix ^ index % radix) :
    a % radix ^ (index + 1) ≤ b % radix ^ (index + 1) ↔
      a / radix ^ index % radix < b / radix ^ index % radix := by
  constructor
  · intro le
    by_contra notLess
    have greater : b / radix ^ index % radix < a / radix ^ index % radix := by omega
    exact (Nat.not_lt_of_ge le) (low_lt b a index greater)
  · intro lt
    exact Nat.le_of_lt (low_lt a b index lt)

theorem cap_shift_call : CAP_SHIFT = ok 4440#usize := by
  unfold CAP_SHIFT
  obtain ⟨total, called, _⟩ := spec_imp_exists
    (Usize.add_spec (x := 3366#usize) (y := 1074#usize) (by scalar_tac))
  have same : total = 4440#usize := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [same] using called

/-- The actual high-to-low comparison implements order on the low limb prefix
of the two shifted nonnegative integers, with equality accepted. -/
theorem loop0_spec (product : reference.Register 168#usize) (shift capShift : Usize)
    (bound : reference.Register 1#usize) (index totalCapShift : Usize)
    (shiftCall : 4440#usize + capShift = ok totalCapShift) :
    capped_product_loop0 product shift capShift bound index ⦃ returned =>
      returned = true ↔ denote product * 2 ^ shift.val % radix ^ index.val ≤
        denote bound * 2 ^ totalCapShift.val % radix ^ index.val ⦄ := by
  let lhs := denote product * 2 ^ shift.val
  let rhs := denote bound * 2 ^ totalCapShift.val
  let leLow := fun position : Nat => lhs % radix ^ position ≤ rhs % radix ^ position
  change capped_product_loop0 product shift capShift bound index ⦃ returned =>
    returned = true ↔ leLow index.val ⦄
  unfold capped_product_loop0
  apply loop.spec_decr_nat
    (measure := fun i : Usize => i.val)
    (inv := fun i => leLow i.val ↔ leLow index.val)
    (post := fun returned => returned = true ↔ leLow index.val)
    (body := capped_product_loop0.body product shift capShift bound)
    (x := index)
  · intro i same
    by_cases empty : i = 0#usize
    · subst i
      simp only [capped_product_loop0.body, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        spec_ok, true_iff]
      exact same.mp (by simp [leLow, Nat.mod_one])
    · have nonempty : (i != 0#usize) = true := by simp [empty]
      obtain ⟨j, decrement, jVal⟩ := spec_imp_exists
        (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
      have previous : i.val = j.val + 1 := by scalar_tac
      obtain ⟨left, leftCall, leftValue⟩ := spec_imp_exists (shifted_limb_spec product shift j)
      obtain ⟨right, rightCall, rightValue⟩ := spec_imp_exists (shifted_limb_spec bound totalCapShift j)
      have leftRead : reference.Register.shifted_limb product shift j = ok left := leftCall
      have rightRead : reference.Register.shifted_limb bound totalCapShift j = ok right := rightCall
      have leftDigit : left.val = lhs / radix ^ j.val % radix := leftValue
      have rightDigit : right.val = rhs / radix ^ j.val % radix := rightValue
      by_cases sameDigit : left = right
      · have equal : lhs / radix ^ j.val % radix = rhs / radix ^ j.val % radix := by
          rw [← leftDigit, ← rightDigit, sameDigit]
        simp only [capped_product_loop0.body, nonempty, ↓reduceIte, decrement, bind_tc_ok,
          leftRead, cap_shift_call, shiftCall, rightRead, sameDigit, bne_self_eq_false,
          Bool.false_eq_true, spec_ok]
        refine ⟨?_, by omega⟩
        rw [← same, previous]
        exact (low_le_same lhs rhs j.val equal).symm
      · have different : (left != right) = true := by simp [sameDigit]
        have ne : lhs / radix ^ j.val % radix ≠ rhs / radix ^ j.val % radix := by
          rw [← leftDigit, ← rightDigit]
          exact fun eq => sameDigit (UScalar.eq_of_val_eq eq)
        simp only [capped_product_loop0.body, nonempty, ↓reduceIte, decrement, bind_tc_ok,
          leftRead, cap_shift_call, shiftCall, rightRead, different, spec_ok, decide_eq_true_eq]
        rw [← same, previous]
        exact (UScalar.lt_equiv _ _).trans (by
          rw [leftDigit, rightDigit]
          exact (low_le_ne lhs rhs j.val ne).symm)
  · exact Iff.rfl

theorem loop1_spec (product : reference.Register 168#usize) (shift capShift : Usize)
    (bound : reference.Register 1#usize) (index totalCapShift : Usize)
    (shiftCall : 4440#usize + capShift = ok totalCapShift) :
    capped_product_loop1 product shift capShift bound index ⦃ returned =>
      returned = true ↔ denote product * 2 ^ shift.val % radix ^ index.val ≤
        denote bound * 2 ^ totalCapShift.val % radix ^ index.val ⦄ :=
  loop0_spec product shift capShift bound index totalCapShift shiftCall

end Navier.XPatchNormalSampleBoundCapture.Compare

/-- info: 'Navier.XPatchNormalSampleBoundCapture.Compare.loop0_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.Compare.loop0_spec
