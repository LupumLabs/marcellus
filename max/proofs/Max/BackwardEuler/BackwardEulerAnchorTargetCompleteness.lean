import Max.BackwardEuler.BackwardEulerWindowArithmetic

/-! Exact word sizes of the captured target `1 / (1 + gamma * degree)`. -/

namespace Max.BackwardEulerAnchorTargetCompleteness

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.BackwardEulerWindowArithmetic

set_option autoImplicit false

/-- The native target numerator after cancelling the degree against the input denominator. -/
def targetNumerator (gamma : Fraction) (degree : U64) : ℕ :=
  gamma.denominator.val / Nat.gcd degree.val gamma.denominator.val

/-- The sum checked before the native reciprocal. -/
def targetDenominator (gamma : Fraction) (degree : U64) : ℕ :=
  targetNumerator gamma degree + gamma.numerator.val * (degree.val / Nat.gcd degree.val gamma.denominator.val)

private theorem gcd_one_right (x : U128) : gcd x 1#u128 = ok 1#u128 := by
  obtain ⟨g, run, value⟩ := gcd_spec x 1#u128
  have eq : g = 1#u128 := UScalar.eq_of_val_eq (by simpa using value)
  exact eq ▸ run

private theorem gcd_one_left (x : U128) : gcd 1#u128 x = ok 1#u128 := by
  obtain ⟨g, run, value⟩ := gcd_spec 1#u128 x
  have eq : g = 1#u128 := UScalar.eq_of_val_eq (by simpa using value)
  exact eq ▸ run

private theorem divide_one (x : U128) : x / 1#u128 = ok x := by
  obtain ⟨q, run, value⟩ := spec_imp_exists (U128.div_spec x (y := 1#u128) (by decide))
  have eq : q = x := UScalar.eq_of_val_eq (by simpa using value)
  exact eq ▸ run

private theorem mul_one_right (x : U128) : U128.checked_mul x 1#u128 = some x := by
  have spec := U128.checked_mul_bv_spec x 1#u128
  cases run : U128.checked_mul x 1#u128 with
  | none =>
    rw [run] at spec
    have bound : x.val * (1#u128 : U128).val ≤ U128.max := by simpa [U128.max_eq] using U128.le_max x
    exact (not_le.mpr spec bound).elim
  | some y =>
    rw [run] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simpa using spec.2.1))

private theorem mul_one_left (x : U128) : U128.checked_mul 1#u128 x = some x := by
  have spec := U128.checked_mul_bv_spec 1#u128 x
  cases run : U128.checked_mul 1#u128 x with
  | none =>
    rw [run] at spec
    have bound : (1#u128 : U128).val * x.val ≤ U128.max := by simpa [U128.max_eq] using U128.le_max x
    exact (not_le.mpr spec bound).elim
  | some y =>
    rw [run] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simpa using spec.2.1))

private theorem add_one_formula (n d : U128) :
    Fraction.add ⟨1#u128, 1#u128⟩ ⟨n, d⟩ =
      match U128.checked_add d n with
      | none => ok none
      | some sum => ok (some ⟨sum, d⟩) := by
  cases h : U128.checked_add d n <;>
    simp only [Fraction.add, Fraction.combine, gcd_one_left, divide_one, mul_one_left,
      mul_one_right, lift, bind_tc_ok, Bool.false_eq_true, if_false, h, gcd_one_right]

private theorem reciprocal (n d : U128) (nz : n ≠ 0#u128) :
    Fraction.div ⟨1#u128, 1#u128⟩ ⟨n, d⟩ = ok (some ⟨d, n⟩) := by
  simp only [Fraction.div, Fraction.is_zero, nz, decide_false, bind_tc_ok, Bool.false_eq_true,
    if_false, Fraction.mul, gcd_one_left, gcd_one_right, divide_one, mul_one_left, lift]

/-- The initial product and the following sum are the only potential overflows.
The sum bounds both. For valid inputs the successful output words are explicit. -/
theorem target_execution (gamma : Fraction) (degree : U64) (valid : fractionValid gamma) :
    if targetDenominator gamma degree ≤ U128.max then
      ∃ out, anchors.target gamma degree = ok (some out) ∧
        out.numerator.val = targetNumerator gamma degree ∧ out.denominator.val = targetDenominator gamma degree
    else anchors.target gamma degree = ok none := by
  let word := UScalar.cast .U128 degree
  obtain ⟨g, gRun, gNat⟩ := gcd_spec word gamma.denominator
  have gValue : g.val = Nat.gcd degree.val gamma.denominator.val := by
    simpa only [word, U64.cast_U128_val_eq] using gNat
  have gPos : 0 < g.val := gValue ▸ Nat.gcd_pos_of_pos_right _ valid
  obtain ⟨e, divE, eVal⟩ := spec_imp_exists (U128.div_spec word gPos.ne')
  obtain ⟨d, divD, dVal⟩ := spec_imp_exists (U128.div_spec gamma.denominator gPos.ne')
  have numEq : d.val = targetNumerator gamma degree := by
    rw [dVal, gValue, targetNumerator]
  have sumEq : targetDenominator gamma degree = d.val + gamma.numerator.val * e.val := by
    rw [targetDenominator, ← numEq, eVal, gValue, show word.val = degree.val from U64.cast_U128_val_eq _]
  have dPos : 0 < d.val := dVal ▸ Nat.div_pos (gValue ▸ Nat.gcd_le_right _ valid) gPos
  have scaled : Fraction.mul gamma ⟨word, 1#u128⟩ =
      match U128.checked_mul gamma.numerator e with
      | none => ok none
      | some n => ok (some ⟨n, d⟩) := by
    cases prod : U128.checked_mul gamma.numerator e <;>
      simp only [Fraction.mul, gcd_one_right, gRun, divide_one, divE, prod, divD,
        mul_one_right, lift, bind_tc_ok]
  cases prodRun : U128.checked_mul gamma.numerator e with
  | none =>
    have overflow := U128.checked_mul_bv_spec gamma.numerator e
    rw [prodRun] at overflow
    have nf : ¬ targetDenominator gamma degree ≤ U128.max := by rw [sumEq]; omega
    rw [if_neg nf]
    simp only [anchors.target, Fraction.whole, lift, bind_tc_ok,
      show UScalar.cast .U128 degree = word from rfl, scaled, prodRun]
  | some n =>
    have product := checked_mul_of_some prodRun
    have sumVal : targetDenominator gamma degree = d.val + n.val := by rw [sumEq, product]
    have addCheck := U128.checked_add_bv_spec d n
    cases addRun : U128.checked_add d n with
    | none =>
      rw [addRun] at addCheck
      rw [if_neg (not_le.mpr (sumVal ▸ addCheck))]
      simp only [anchors.target, Fraction.whole, lift, bind_tc_ok,
        show UScalar.cast .U128 degree = word from rfl, scaled, prodRun, add_one_formula, addRun]
    | some sum =>
      rw [addRun] at addCheck
      have nz : sum ≠ 0#u128 := by
        intro zero
        have z : sum.val = 0 := by simp [zero]
        have sv := addCheck.2.1
        omega
      rw [if_pos (sumVal ▸ addCheck.1)]
      refine ⟨⟨d, sum⟩, ?_, numEq, addCheck.2.1.trans sumVal.symm⟩
      simp only [anchors.target, Fraction.whole, lift, bind_tc_ok,
        show UScalar.cast .U128 degree = word from rfl, scaled, prodRun, add_one_formula, addRun, reciprocal _ _ nz]

/-- Representability of the post-cancellation denominator suffices for every native target operation. -/
theorem target_complete {gamma : Fraction} {degree : U64} (valid : fractionValid gamma)
    (fits : targetDenominator gamma degree ≤ U128.max) :
    ∃ out, anchors.target gamma degree = ok (some out) ∧
      out.numerator.val = targetNumerator gamma degree ∧ out.denominator.val = targetDenominator gamma degree := by
  simpa only [if_pos fits] using target_execution gamma degree valid

/-- The denominator test characterizes exactly when the captured target succeeds. -/
theorem target_success_iff {gamma : Fraction} {degree : U64} (valid : fractionValid gamma) :
    (∃ out, anchors.target gamma degree = ok (some out)) ↔ targetDenominator gamma degree ≤ U128.max := by
  constructor
  · rintro ⟨out, run⟩
    by_contra nf
    have reject := target_execution gamma degree valid
    simp only [if_neg nf, run] at reject
    cases reject
  · intro fits
    obtain ⟨out, run, _⟩ := target_complete valid fits
    exact ⟨out, run⟩

/-- The target table completes when every post-cancellation denominator fits. -/
theorem euler_targets_complete {gamma : Fraction} {cert : anchors.AnchorCertificate}
    (valid : fractionValid gamma) (cap : cert.degrees.val.length ≤ 32)
    (fits : ∀ i : Fin cert.degrees.val.length,
      targetDenominator gamma cert.degrees.val[i.val] ≤ U128.max) :
    ∃ targets, anchors.euler_targets gamma cert = ok (.Ok targets) := by
  let body (state : Std.Array Fraction 33#usize × Usize) :=
    anchors.euler_targets_loop.body gamma cert.degrees state.1 state.2
  let initial := Std.Array.repeat 33#usize (⟨1#u128, 1#u128⟩ : Fraction)
  let count := cert.degrees.val.length
  have execution : loop body (initial, 0#usize) ⦃ out => ∃ values, out = .Ok values ⦄ := by
    apply loop.spec_decr_nat (fun s : Std.Array Fraction 33#usize × Usize => count - s.2.val)
      (fun s : Std.Array Fraction 33#usize × Usize => s.2.val ≤ count)
    · rintro ⟨values, j⟩ invariant
      change j.val ≤ count at invariant
      by_cases inside : j.val < count
      · have sliceInside : j.val < cert.degrees.length := inside
        obtain ⟨degree, read, rfl⟩ := spec_imp_exists (Slice.index_usize_spec cert.degrees j sliceInside)
        obtain ⟨value, ran, _⟩ := target_complete valid (fits ⟨j.val, inside⟩)
        have max : 32 ≤ Usize.max := by scalar_tac
        obtain ⟨next, advance, atNext⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize)
          (by change j.val + 1 ≤ Usize.max; exact (Nat.succ_le_of_lt inside).trans (cap.trans max)))
        have atNext : next.val = j.val + 1 := atNext
        have arrayInside : next.val < values.length := by
          rw [Std.Array.length, values.property, atNext]
          change j.val + 1 < 33
          exact Nat.lt_succ_of_le ((Nat.succ_le_of_lt inside).trans cap)
        obtain ⟨updated, write, _⟩ := spec_imp_exists (Std.Array.update_spec values next value arrayInside)
        have go : j < cert.degrees.len := (UScalar.lt_equiv _ _).mpr (by simpa [Slice.len_val] using inside)
        simp only [body, anchors.euler_targets_loop.body, if_pos go, read, bind_tc_ok, ran, advance,
          write, WP.spec_ok]
        change next.val ≤ count ∧ count - next.val < count - j.val
        omega
      · have stop : ¬ j < cert.degrees.len := by
          simpa [UScalar.lt_equiv, Slice.len_val] using inside
        simp only [body, anchors.euler_targets_loop.body, if_neg stop, WP.spec_ok]
        exact ⟨values, rfl⟩
    · exact Nat.zero_le _
  obtain ⟨_, run, targets, rfl⟩ := spec_imp_exists execution
  exact ⟨targets, by simpa only [anchors.euler_targets, anchors.euler_targets_loop,
    Fraction.whole, bind_tc_ok, initial, body] using run⟩

/-- info: 'Max.BackwardEulerAnchorTargetCompleteness.target_execution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms target_execution

/-- info: 'Max.BackwardEulerAnchorTargetCompleteness.target_success_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms target_success_iff

end Max.BackwardEulerAnchorTargetCompleteness
