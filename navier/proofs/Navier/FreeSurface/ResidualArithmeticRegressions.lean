import Navier.FreeSurface.ResidualArithmetic

/-! Exact source calls at signed-word, borrow, carry and register-capacity edges. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Accumulation
open Navier.FreeSurface.ResidualArithmetic

namespace Navier.FreeSurface.ResidualArithmeticRegressions

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

attribute [local irreducible] natValue

noncomputable def wordRegister (word : Std.U64) : Natural :=
  Classical.choose (spec_imp_exists (natural_spec word))

theorem wordRegister_source (word : Std.U64) :
    free_surface.residual.arithmetic.natural word = ok (wordRegister word) :=
  (Classical.choose_spec (spec_imp_exists (natural_spec word))).1

theorem wordRegister_value (word : Std.U64) : natValue (wordRegister word) = word.val :=
  (Classical.choose_spec (spec_imp_exists (natural_spec word))).2

private theorem radixRegister_exists :
    ∃ out, free_surface.residual.arithmetic.add
        (wordRegister core.num.U64.MAX) (wordRegister 1#u64) = ok (.Ok out) ∧
      natValue out = radix := by
  have exact_sum : natValue (wordRegister core.num.U64.MAX) + natValue (wordRegister 1#u64) = radix := by
    rw [wordRegister_value, wordRegister_value]
    decide
  have fits : natValue (wordRegister core.num.U64.MAX) + natValue (wordRegister 1#u64) < capacity := by
    rw [exact_sum]
    norm_num [radix, capacity]
  obtain ⟨out, called⟩ := (add_success_iff _ _).mpr fits
  have meaning := add_spec (wordRegister core.num.U64.MAX) (wordRegister 1#u64)
  rw [called] at meaning
  exact ⟨out, called, meaning.trans exact_sum⟩

noncomputable def radixRegister : Natural := Classical.choose radixRegister_exists

theorem radixRegister_source :
    free_surface.residual.arithmetic.add (wordRegister core.num.U64.MAX) (wordRegister 1#u64) =
      ok (.Ok radixRegister) := (Classical.choose_spec radixRegister_exists).1

theorem radixRegister_value : natValue radixRegister = radix :=
  (Classical.choose_spec radixRegister_exists).2

def maximumRegister : Natural := ⟨Array.repeat 64#usize core.num.U64.MAX⟩

private theorem maximum_prefix (count : Nat) (inside : count ≤ 64) :
    value maximumRegister.limbs.val count + 1 = radix ^ count := by
  induction count with
  | zero => rw [value_zero, pow_zero]; decide
  | succ count ih =>
    have previous := ih (by omega)
    have digit : maximumRegister.limbs.val[count]!.val = radix - 1 := by
      change ((List.replicate 64 core.num.U64.MAX)[count]!).val = radix - 1
      rw [List.getElem!_replicate _ (by omega : count < 64)]
      rfl
    rw [value_succ, digit, pow_succ]
    have positive : 0 < radix ^ count := Nat.pow_pos (by decide)
    have radix_positive : 0 < radix := by decide
    nlinarith only [previous, positive, Nat.sub_add_cancel (by omega : 1 ≤ radix)]

theorem maximumRegister_value : natValue maximumRegister + 1 = capacity := by
  rw [natValue_eq]
  exact maximum_prefix 64 (Nat.le_refl _)

def highRegister : Natural := ⟨(Array.repeat 64#usize 0#u64).set 63#usize 9223372036854775808#u64⟩

theorem highRegister_value : natValue highRegister = 2 ^ 63 * radix ^ 63 := by
  let empty := Array.repeat 64#usize 0#u64
  have weighted := value_set_weight empty 63#usize 9223372036854775808#u64 64 (by decide) (by decide)
  have empty_value : value empty.val 64 = 0 :=
    Navier.SourceProofs.Tolerance.value_repeat_zero 64 (by decide)
  have empty_word : empty.val[63]!.val = 0 := by simp [empty, Array.repeat]
  simp only [show (63#usize : Std.Usize).val = 63 from rfl, empty_word, zero_mul,
    Nat.add_zero, empty_value, Nat.zero_add,
    show (9223372036854775808#u64 : Std.U64).val = 2 ^ 63 from rfl] at weighted
  simpa only [natValue, highRegister, Navier.SourceProofs.Arithmetic.denote,
    show (64#usize : Std.Usize).val = 64 from rfl, empty] using weighted

theorem highRegister_double : natValue highRegister * 2 = capacity := by
  rw [highRegister_value]

  norm_num [capacity, radix]

def positiveSeven : Signed := ⟨false, wordRegister 7#u64⟩
def negativeSeven : Signed := ⟨true, wordRegister 7#u64⟩
def negativeZero : Signed := ⟨true, wordRegister 0#u64⟩
def negativeHigh : Signed := ⟨true, highRegister⟩

theorem negativeHigh_value : signedValue negativeHigh = -(natValue highRegister : Int) := rfl

theorem seven_values : signedValue positiveSeven = 7 ∧ signedValue negativeSeven = -7 := by
  simp only [positiveSeven, negativeSeven, signedValue, Bool.false_eq_true,
    ↓reduceIte, wordRegister_value]
  decide

theorem negativeZero_value : signedValue negativeZero = 0 := by
  simp [negativeZero, signedValue, wordRegister_value]

theorem negativeZero_not_canonical : ¬Canonical negativeZero := by
  intro canonical
  have zero : natValue negativeZero.magnitude = 0 := wordRegister_value 0#u64
  have impossible : true = false := canonical zero
  contradiction

attribute [local irreducible] signedValue wordRegister
  radixRegister maximumRegister highRegister positiveSeven negativeSeven negativeZero negativeHigh

private theorem multiply_when_fits (a b : Natural) (fits : natValue a * natValue b < capacity) :
    ∃ out, free_surface.residual.arithmetic.multiply a b = ok (.Ok out) ∧
      natValue out = natValue a * natValue b := by
  obtain ⟨out, called⟩ := (multiply_success_iff a b).mpr fits
  have meaning := multiply_spec a b
  rw [called] at meaning
  exact ⟨out, called, meaning⟩

private theorem subtract_when_ordered (a b : Natural) (ordered : natValue b ≤ natValue a) :
    ∃ out, free_surface.residual.arithmetic.subtract a b = ok (.Ok out) ∧
      natValue out + natValue b = natValue a := by
  obtain ⟨out, called⟩ := (subtract_characterization a b).1.mpr ordered
  have meaning := subtract_spec a b
  rw [called] at meaning
  exact ⟨out, called, meaning⟩

theorem minimum_i64_word_source :
    ∃ out, free_surface.residual.arithmetic.Signed.from_word 9223372036854775808#u64 = ok out ∧
      Canonical out ∧ signedValue out = -9223372036854775808 := by
  obtain ⟨out, called, canonical, meaning⟩ := spec_imp_exists
    (from_word_spec 9223372036854775808#u64)
  have decoded : wordValue 9223372036854775808#u64 = -9223372036854775808 := by
    norm_num [wordValue]
  exact ⟨out, called, canonical, meaning.trans decoded⟩

theorem clone_preserves_noncanonical_negative_zero :
    free_surface.residual.arithmetic.Signed.Insts.CoreCloneClone.clone negativeZero = ok negativeZero ∧
      ¬Canonical negativeZero :=
  ⟨signed_clone_spec negativeZero, negativeZero_not_canonical⟩

theorem negate_normalizes_negative_zero :
    ∃ out, free_surface.residual.arithmetic.Signed.negate negativeZero = ok out ∧
      Canonical out ∧ signedValue out = 0 ∧ out.negative = false := by
  obtain ⟨out, called, canonical, meaning⟩ := spec_imp_exists (negate_spec negativeZero)
  rw [negativeZero_value, neg_zero] at meaning
  have magnitude : natValue out.magnitude = 0 :=
    (signedValue_abs out).symm.trans (congrArg Int.natAbs meaning)
  exact ⟨out, called, canonical, meaning, canonical magnitude⟩

theorem signed_cancellation_source :
    ∃ out, free_surface.residual.arithmetic.Signed.add positiveSeven negativeSeven = ok (.Ok out) ∧
      Canonical out ∧ signedValue out = 0 := by
  have sum : signedValue positiveSeven + signedValue negativeSeven = 0 := by
    rw [seven_values.1, seven_values.2]
    decide
  have fits : (signedValue positiveSeven + signedValue negativeSeven).natAbs < capacity := by
    rw [sum]
    exact Nat.pow_pos (by decide)
  obtain ⟨out, called⟩ := (signed_add_success_iff positiveSeven negativeSeven).mpr fits
  have meaning := signed_add_spec positiveSeven negativeSeven
  rw [called] at meaning
  exact ⟨out, called, meaning.1, meaning.2.trans sum⟩

theorem borrow_through_zero_low_limb :
    ∃ out, free_surface.residual.arithmetic.subtract
        (radixRegister) (wordRegister 1#u64) = ok (.Ok out) ∧
      natValue out + 1 = radix := by
  have high := radixRegister_value
  have low : natValue (wordRegister 1#u64) = 1 := wordRegister_value _
  obtain ⟨out, called, meaning⟩ := subtract_when_ordered
    (radixRegister) (wordRegister 1#u64) (by rw [high, low]; decide)
  exact ⟨out, called, by simpa only [high, low] using meaning⟩

theorem unsigned_underflow_source :
    free_surface.residual.arithmetic.subtract (wordRegister 0#u64) (wordRegister 1#u64) =
      ok (.Err ()) := by
  apply (subtract_characterization _ _).2.mpr
  rw [wordRegister_value, wordRegister_value]
  decide

theorem maximum_register_add_refusal :
    free_surface.residual.arithmetic.add maximumRegister (wordRegister 1#u64) = ok (.Err ()) := by
  apply (add_refusal_iff _ _).mpr
  rw [wordRegister_value]
  exact Nat.le_of_eq maximumRegister_value.symm

theorem maximum_register_multiply_identity :
    ∃ out, free_surface.residual.arithmetic.multiply maximumRegister (wordRegister 1#u64) =
        ok (.Ok out) ∧ natValue out = natValue maximumRegister := by
  have one : natValue (wordRegister 1#u64) = 1 := wordRegister_value _
  obtain ⟨out, called, meaning⟩ := multiply_when_fits maximumRegister (wordRegister 1#u64)
    (by rw [one, Nat.mul_one]; exact natValue_bound _)
  exact ⟨out, called, by simpa only [one, Nat.mul_one] using meaning⟩

theorem full_product_high_limb_refusal :
    free_surface.residual.arithmetic.multiply highRegister (wordRegister 2#u64) = ok (.Err ()) := by
  apply (multiply_refusal_iff _ _).mpr
  rw [wordRegister_value]
  exact Nat.le_of_eq highRegister_double.symm

theorem signed_negative_high_capacity_refusal :
    free_surface.residual.arithmetic.Signed.scale negativeHigh (wordRegister 2#u64) = ok (.Err ()) := by
  apply (signed_scale_refusal_iff _ _).mpr
  rw [negativeHigh_value, wordRegister_value]
  simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  exact Nat.le_of_eq highRegister_double.symm

theorem maximum_word_square_carry :
    ∃ out, free_surface.residual.arithmetic.multiply
        (wordRegister core.num.U64.MAX) (wordRegister core.num.U64.MAX) = ok (.Ok out) ∧
      natValue out = (radix - 1) ^ 2 := by
  have word : natValue (wordRegister core.num.U64.MAX) = radix - 1 := by
    rw [wordRegister_value]
    rfl
  have fits : natValue (wordRegister core.num.U64.MAX) *
      natValue (wordRegister core.num.U64.MAX) < capacity := by
    rw [word]
    norm_num [capacity, radix]
  obtain ⟨out, called, meaning⟩ := multiply_when_fits _ _ fits
  exact ⟨out, called, by simpa only [word, pow_two] using meaning⟩

theorem zero_shortcut_with_high_operand :
    ∃ out, free_surface.residual.arithmetic.multiply (wordRegister 0#u64) maximumRegister =
        ok (.Ok out) ∧ natValue out = 0 := by
  have zero : natValue (wordRegister 0#u64) = 0 := wordRegister_value _
  obtain ⟨out, called, meaning⟩ := multiply_when_fits (wordRegister 0#u64) maximumRegister
    (by rw [zero, Nat.zero_mul]; exact Nat.pow_pos (by decide))
  exact ⟨out, called, by simpa only [zero, Nat.zero_mul] using meaning⟩

end

end Navier.FreeSurface.ResidualArithmeticRegressions
