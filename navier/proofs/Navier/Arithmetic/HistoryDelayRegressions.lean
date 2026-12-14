import Navier.Arithmetic.HistoryDelay

open Aeneas Aeneas.Std Result NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic.HistoryDelay

namespace Navier.SourceProofs.Arithmetic.HistoryDelayRegressions

set_option exponentiation.threshold 8192

private theorem width34 : (34#usize).val = 34 := rfl
private theorem width132 : (132#usize).val = 132 := rfl
private theorem zero_limb : (0#u64).val = 0 := rfl
private theorem one_limb : (1#u64).val = 1 := rfl
private theorem seven_limb : (7#u64).val = 7 := rfl
private theorem eleven_limb : (11#u64).val = 11 := rfl

private def small (N : Std.Usize) (positive : 0 < N.val) (word : Std.U64) : reference.Register N :=
  ⟨⟨word :: List.replicate (N.val - 1) 0#u64, by
    simp only [List.length_cons, List.length_replicate]
    omega⟩⟩

private def full (N : Std.Usize) : reference.Register N :=
  ⟨⟨List.replicate N.val 18446744073709551615#u64, by simp⟩⟩

private def almostFull (N : Std.Usize) (positive : 0 < N.val) : reference.Register N :=
  ⟨⟨18446744073709551614#u64 :: List.replicate (N.val - 1) 18446744073709551615#u64, by
    simp only [List.length_cons, List.length_replicate]
    omega⟩⟩

private theorem head_only_value (words : List Std.U64)
    (zero : ∀ index, 0 < index → words[index]!.val = 0) (count : Nat) :
    value words (count + 1) = words[0]!.val := by
  induction count with
  | zero => simp only [value_succ, value_zero, pow_zero, mul_one, zero_add]
  | succ count ih =>
    rw [value_succ, zero (count + 1) (by omega), zero_mul, Nat.add_zero]
    exact ih

private theorem small_value (N : Std.Usize) (positive : 0 < N.val) (word : Std.U64) :
    denote (small N positive word) = word.val := by
  have zero : ∀ index, 0 < index →
      (word :: List.replicate (N.val - 1) 0#u64)[index]!.val = 0 := by
    intro index pos
    cases index with
    | zero => omega
    | succ index =>
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
      split <;> rfl
  have numeral := head_only_value (word :: List.replicate (N.val - 1) 0#u64) zero (N.val - 1)
  have length : N.val - 1 + 1 = N.val := by omega
  simpa only [small, denote, length, List.getElem!_cons_zero] using numeral

private theorem maximum_prefix_value (words : List Std.U64) (count : Nat) :
    (∀ index < count, words[index]!.val + 1 = radix) →
      value words count + 1 = radix ^ count := by
  induction count with
  | zero => intro _; simp only [value_zero, pow_zero, Nat.zero_add]
  | succ count ih =>
    intro digits
    have before := ih (fun index inside => digits index (by omega))
    have last := digits count (Nat.lt_succ_self count)
    rw [value_succ]
    calc
      value words count + words[count]!.val * radix ^ count + 1 =
          (value words count + 1) + words[count]!.val * radix ^ count := by omega
      _ = radix ^ count + words[count]!.val * radix ^ count := by rw [before]
      _ = (words[count]!.val + 1) * radix ^ count := by rw [Nat.add_mul, one_mul, Nat.add_comm]
      _ = radix * radix ^ count := by rw [last]
      _ = radix ^ count * radix := Nat.mul_comm _ _
      _ = radix ^ (count + 1) := (pow_succ radix count).symm

private theorem full_value (N : Std.Usize) : denote (full N) + 1 = radix ^ N.val := by
  apply maximum_prefix_value
  intro index inside
  change (List.replicate N.val 18446744073709551615#u64)[index]!.val + 1 = radix
  rw [getElem!_pos _ _ (by simpa using inside)]
  simp only [List.getElem_replicate]
  rfl

private theorem near_prefix_value (words : List Std.U64) (delta : Nat)
    (head : words[0]!.val + delta = radix) (count : Nat) :
    (∀ index < count + 1, 0 < index → words[index]!.val + 1 = radix) →
      value words (count + 1) + delta = radix ^ (count + 1) := by
  induction count with
  | zero =>
    intro _
    simpa only [value_succ, value_zero, pow_zero, mul_one, zero_add, pow_one] using head
  | succ count ih =>
    intro digits
    have before := ih (fun index inside pos => digits index (by omega) pos)
    have last := digits (count + 1) (by omega) (by omega)
    rw [value_succ]
    calc
      value words (count + 1) + words[count + 1]!.val * radix ^ (count + 1) + delta =
          (value words (count + 1) + delta) + words[count + 1]!.val * radix ^ (count + 1) := by omega
      _ = radix ^ (count + 1) + words[count + 1]!.val * radix ^ (count + 1) := by rw [before]
      _ = (words[count + 1]!.val + 1) * radix ^ (count + 1) := by rw [Nat.add_mul, one_mul, Nat.add_comm]
      _ = radix * radix ^ (count + 1) := by rw [last]
      _ = radix ^ (count + 1) * radix := Nat.mul_comm _ _
      _ = radix ^ (count + 1 + 1) := (pow_succ radix (count + 1)).symm

private theorem almost_full_value (N : Std.Usize) (positive : 0 < N.val) :
    denote (almostFull N positive) + 2 = radix ^ N.val := by
  have length : N.val - 1 + 1 = N.val := by omega
  have arithmetic := near_prefix_value
    (18446744073709551614#u64 :: List.replicate (N.val - 1) 18446744073709551615#u64)
    2 (by norm_num [radix]) (N.val - 1)
  rw [length] at arithmetic
  apply arithmetic
  intro index inside pos
  cases index with
  | zero => omega
  | succ index =>
    simp only [List.getElem!_cons_succ]
    rw [getElem!_pos _ _ (by simp; omega)]
    simp only [List.getElem_replicate]
    rfl

private theorem first_limb_fits (N : Std.Usize) (positive : 0 < N.val)
    (number : Nat) (small : number < radix) : number < radix ^ N.val := by
  apply Nat.lt_of_lt_of_le small
  have power := Nat.pow_le_pow_right (by decide : 1 ≤ radix) (by omega : 1 ≤ N.val)
  simpa only [pow_one] using power

theorem amount_zero_charge :
    ∃ result, reference.history.delay.AmountRadius.after_delay
        (small 132#usize (by decide) 7#u64) (small 132#usize (by decide) 0#u64) =
        ok (.Ok result) ∧ denote result = 7 := by
  obtain ⟨result, called, arithmetic⟩ := amount_after_delay_success
    (small 132#usize (by decide) 7#u64) (small 132#usize (by decide) 0#u64) (by
      simp only [small_value, seven_limb, zero_limb, Nat.add_zero]
      exact first_limb_fits 132#usize (by decide) 7 (by decide))
  exact ⟨result, called, by simpa only [small_value, seven_limb, zero_limb, Nat.add_zero] using arithmetic⟩

theorem amount_nonzero_prefix :
    ∃ result, reference.history.delay.AmountRadius.after_delay
        (small 132#usize (by decide) 7#u64) (small 132#usize (by decide) 11#u64) = ok (.Ok result) ∧
      denote result = 18 := by
  obtain ⟨result, called, arithmetic⟩ := amount_after_delay_success
    (small 132#usize (by decide) 7#u64) (small 132#usize (by decide) 11#u64) (by
      simp only [small_value, seven_limb, eleven_limb]
      exact first_limb_fits 132#usize (by decide) 18 (by decide))
  exact ⟨result, called, by simpa only [small_value, seven_limb, eleven_limb] using arithmetic⟩

theorem elapsed_positive_zero :
    ∃ duration result, reference.duration.Duration.from_bits 0#u64 = ok (.Ok duration) ∧
      duration.bits = 0#u64 ∧
      reference.history.delay.ElapsedTime.after_delay (small 34#usize (by decide) 7#u64) duration =
        ok (.Ok result) ∧ denote result = 7 := by
  obtain ⟨duration, result, admitted, bits, called, arithmetic⟩ := elapsed_after_delay_admitted
    (small 34#usize (by decide) 7#u64) 0#u64 Word.signed_zeros_admitted.1 (by
      simp only [small_value, seven_limb, Word.signed_zeros_admitted.2.2.1, Nat.add_zero]
      exact first_limb_fits 34#usize (by decide) 7 (by decide))
  exact ⟨duration, result, admitted, bits, called, by
    simpa only [small_value, seven_limb, Word.signed_zeros_admitted.2.2.1, Nat.add_zero] using arithmetic⟩

theorem elapsed_negative_zero :
    ∃ duration result, reference.duration.Duration.from_bits 9223372036854775808#u64 = ok (.Ok duration) ∧
      duration.bits = 9223372036854775808#u64 ∧
      reference.history.delay.ElapsedTime.after_delay (small 34#usize (by decide) 7#u64) duration =
        ok (.Ok result) ∧ denote result = 7 := by
  obtain ⟨duration, result, admitted, bits, called, arithmetic⟩ := elapsed_after_delay_admitted
    (small 34#usize (by decide) 7#u64) 9223372036854775808#u64 Word.signed_zeros_admitted.2.1 (by
      simp only [small_value, seven_limb, Word.signed_zeros_admitted.2.2.2, Nat.add_zero]
      exact first_limb_fits 34#usize (by decide) 7 (by decide))
  exact ⟨duration, result, admitted, bits, called, by
    simpa only [small_value, seven_limb, Word.signed_zeros_admitted.2.2.2, Nat.add_zero] using arithmetic⟩

theorem elapsed_minimum_subnormal_nonzero_prefix :
    ∃ duration result, reference.duration.Duration.from_bits 1#u64 = ok (.Ok duration) ∧
      duration.bits = 1#u64 ∧
      reference.history.delay.ElapsedTime.after_delay (small 34#usize (by decide) 7#u64) duration =
        ok (.Ok result) ∧ denote result = 8 := by
  have magnitude : Word.magnitude 1#u64 = 1 := by
    norm_num [Word.magnitude, Word.exponent, Word.fraction]
  obtain ⟨duration, result, admitted, bits, called, arithmetic⟩ := elapsed_after_delay_admitted
    (small 34#usize (by decide) 7#u64) 1#u64
    (by norm_num [Word.Admitted, Word.exponent, Word.fraction]) (by
      simp only [small_value, seven_limb, magnitude]
      exact first_limb_fits 34#usize (by decide) 8 (by decide))
  exact ⟨duration, result, admitted, bits, called, by simpa only [small_value, seven_limb, magnitude] using arithmetic⟩

theorem elapsed_largest_finite_nonzero_prefix :
    ∃ duration result, reference.duration.Duration.from_bits 9218868437227405311#u64 = ok (.Ok duration) ∧
      duration.bits = 9218868437227405311#u64 ∧
      reference.history.delay.ElapsedTime.after_delay (small 34#usize (by decide) 7#u64) duration =
        ok (.Ok result) ∧ denote result = 7 + 9007199254740991 * 2 ^ 2045 := by
  have domain : Word.Admitted 9218868437227405311#u64 := by
    norm_num [Word.Admitted, Word.exponent, Word.fraction]
  have magnitude : Word.magnitude 9218868437227405311#u64 = 9007199254740991 * 2 ^ 2045 := by
    have exponent : Word.exponent 9218868437227405311#u64 = 2046 := by norm_num [Word.exponent]
    have fraction : Word.fraction 9218868437227405311#u64 = 4503599627370495 := by norm_num [Word.fraction]
    simp only [Word.magnitude, exponent]
    rw [if_neg (by decide), fraction, show 2046 - 1 = 2045 from rfl,
      show (2 : Nat) ^ 52 + 4503599627370495 = 9007199254740991 from by decide]
  have bound := Word.magnitude_bound 9218868437227405311#u64 domain.1
  have fits : 7 + Word.magnitude 9218868437227405311#u64 < radix ^ 34 := by
    calc
      7 + Word.magnitude 9218868437227405311#u64 < 2 ^ 2098 + 2 ^ 2098 :=
        Nat.add_lt_add (Nat.lt_trans (by decide : 7 < 2 ^ 3)
          (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 3 < 2098))) bound
      _ = 2 ^ 2099 := by rw [show 2099 = 2098 + 1 from rfl, pow_succ]; omega
      _ < radix ^ 34 := by
        change 2 ^ 2099 < (2 ^ 64) ^ 34
        rw [← pow_mul]
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
  obtain ⟨duration, result, admitted, bits, called, arithmetic⟩ := elapsed_after_delay_admitted
    (small 34#usize (by decide) 7#u64) 9218868437227405311#u64 domain (by
      simpa only [small_value, zero_limb, one_limb, seven_limb, eleven_limb] using fits)
  exact ⟨duration, result, admitted, bits, called, by simpa only [small_value, seven_limb, magnitude] using arithmetic⟩

theorem amount_at_capacity_refuses :
    reference.history.delay.AmountRadius.after_delay
      (full 132#usize) (small 132#usize (by decide) 1#u64) =
        ok (.Err (.Capacity .FieldAmount)) := by
  apply amount_after_delay_refusal
  have edge := full_value 132#usize
  simp only [width132] at edge
  simp only [small_value, one_limb]
  exact edge.ge

theorem amount_immediately_below_capacity_succeeds :
    ∃ result, reference.history.delay.AmountRadius.after_delay
        (almostFull 132#usize (by decide)) (small 132#usize (by decide) 1#u64) = ok (.Ok result) ∧
      denote result + 1 = radix ^ 132 := by
  have edge := almost_full_value 132#usize (by decide)
  simp only [width132] at edge
  obtain ⟨result, called, arithmetic⟩ := amount_after_delay_success
    (almostFull 132#usize (by decide)) (small 132#usize (by decide) 1#u64) (by
      simp only [small_value, one_limb]
      omega)
  refine ⟨result, called, ?_⟩
  simp only [small_value, one_limb] at arithmetic
  omega

theorem elapsed_at_capacity_refuses :
    ∃ duration, reference.duration.Duration.from_bits 1#u64 = ok (.Ok duration) ∧
      duration.bits = 1#u64 ∧
      reference.history.delay.ElapsedTime.after_delay (full 34#usize) duration =
        ok (.Err (.Capacity .ElapsedTime)) := by
  obtain ⟨duration, admitted, bits, valid⟩ := Duration.admitted 1#u64 (by
    norm_num [Word.Admitted, Word.exponent, Word.fraction])
  refine ⟨duration, admitted, bits, elapsed_after_delay_refusal _ _ valid ?_⟩
  have edge := full_value 34#usize
  simp only [width34] at edge
  simpa only [bits, show Word.magnitude 1#u64 = 1 from rfl] using edge.ge

theorem elapsed_immediately_below_capacity_succeeds :
    ∃ duration result, reference.duration.Duration.from_bits 1#u64 = ok (.Ok duration) ∧
      duration.bits = 1#u64 ∧
      reference.history.delay.ElapsedTime.after_delay (almostFull 34#usize (by decide)) duration =
        ok (.Ok result) ∧ denote result + 1 = radix ^ 34 := by
  have edge := almost_full_value 34#usize (by decide)
  simp only [width34] at edge
  obtain ⟨duration, result, admitted, bits, called, arithmetic⟩ := elapsed_after_delay_admitted
    (almostFull 34#usize (by decide)) 1#u64
    (by norm_num [Word.Admitted, Word.exponent, Word.fraction]) (by
      change denote (almostFull 34#usize (by decide)) + 1 < radix ^ 34
      omega)
  refine ⟨duration, result, admitted, bits, called, ?_⟩
  change denote result = denote (almostFull 34#usize (by decide)) + 1 at arithmetic
  omega

end Navier.SourceProofs.Arithmetic.HistoryDelayRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.amount_zero_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.amount_zero_charge

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.amount_nonzero_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.amount_nonzero_prefix

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.elapsed_positive_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.elapsed_positive_zero

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.elapsed_negative_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.elapsed_negative_zero

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.elapsed_minimum_subnormal_nonzero_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.elapsed_minimum_subnormal_nonzero_prefix

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.elapsed_largest_finite_nonzero_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.elapsed_largest_finite_nonzero_prefix

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.amount_at_capacity_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.amount_at_capacity_refuses

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.amount_immediately_below_capacity_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.amount_immediately_below_capacity_succeeds

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.elapsed_at_capacity_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.elapsed_at_capacity_refuses

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.elapsed_immediately_below_capacity_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelayRegressions.elapsed_immediately_below_capacity_succeeds
