import Navier.BarrierRationalSource.Funs

/-! Native wrapper accounting. Integer semantics remain explicit premises. -/

open Aeneas Aeneas.Std Result WP NavierBarrierRationalSource

namespace Navier.SourceProofs.Barrier.Rational

theorem charge_empty (budget : barrier.Budget) (empty : budget.operations = 0#u64) :
    barrier.Budget.operation budget = ok (.Err .Operations, budget) := by
  simp [barrier.Budget.operation, empty]

theorem charge_available (budget : barrier.Budget) (available : 0 < budget.operations.val) :
    ∃ next, barrier.Budget.operation budget = ok (.Ok (), next) ∧
      next.operations.val + 1 = budget.operations.val ∧ next.boxes = budget.boxes := by
  obtain ⟨remaining, sub_eq, sub_value, _⟩ := spec_imp_exists
    (Std.U64.sub_spec (x := budget.operations) (y := 1#u64) (by scalar_tac))
  have nonzero : budget.operations ≠ 0#u64 := by scalar_tac
  refine ⟨{ budget with operations := remaining }, ?_, ?_, rfl⟩
  · simp [barrier.Budget.operation, nonzero, sub_eq]
  · scalar_tac

variable [IntegerTypes] [ops : Operations]

abbrev Integer := num_bigint.bigint.BigInt
abbrev Value := num_rational.Ratio Integer
abbrev Outcome := core.result.Result Value barrier.CheckError
abbrev Return := Outcome × barrier.Budget × (barrier.Budget → barrier.Budget)

theorem comparison_default :
    num_bigint.bigint.BigInt.Insts.CoreCmpPartialOrdBigInt.lt =
      Aeneas.Std.core.cmp.PartialOrd.lt.default ops.partial_cmp := rfl

/-- Enough reports for native admission, including its numerator short circuit. -/
def Reportable (value : Value) : Prop :=
  ∃ numerator : Std.U64, ops.bits value.numer = ok numerator ∧
    (numerator.val ≤ 4096 → ∃ denominator : Std.U64, ops.bits value.denom = ok denominator)

def Widths (value : Value) : Prop :=
  ∃ numerator denominator : Std.U64,
    ops.bits value.numer = ok numerator ∧ ops.bits value.denom = ok denominator ∧
    numerator.val ≤ 4096 ∧ denominator.val ≤ 4096

theorem admit_success (value result : Value)
    (accepted : barrier.arithmetic.Arithmetic.admit value = ok (.Ok result)) :
    result = value ∧ Widths value := by
  unfold barrier.arithmetic.Arithmetic.admit at accepted
  simp only [num_rational.Ratio.impl.numer, num_rational.Ratio.impl.denom,
    num_bigint.bigint.BigInt.bits, bind_tc_ok] at accepted
  cases hn : ops.bits value.numer with
  | fail error => simp [hn] at accepted
  | div => simp [hn] at accepted
  | ok numerator =>
    simp only [hn, bind_tc_ok] at accepted
    split at accepted
    · simp at accepted
    · cases hd : ops.bits value.denom with
      | fail error => simp [hd] at accepted
      | div => simp [hd] at accepted
      | ok denominator =>
        simp only [hd, bind_tc_ok] at accepted
        split at accepted
        · simp at accepted
        · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at accepted
          refine ⟨accepted.symm, numerator, denominator, hn, hd, ?_, ?_⟩ <;>
            simp_all [barrier.arithmetic.MAX_BITS]

theorem admit_widths (value : Value) (widths : Widths value) :
    barrier.arithmetic.Arithmetic.admit value = ok (.Ok value) := by
  obtain ⟨numerator, denominator, hn, hd, nb, db⟩ := widths
  simp [barrier.arithmetic.Arithmetic.admit, num_rational.Ratio.impl.numer,
    num_rational.Ratio.impl.denom, num_bigint.bigint.BigInt.bits, hn, hd,
    barrier.arithmetic.MAX_BITS, not_lt.mpr nb, not_lt.mpr db]

theorem admit_wide_numerator (value : Value) (width : Std.U64)
    (reported : ops.bits value.numer = ok width) (wide : 4096 < width.val) :
    barrier.arithmetic.Arithmetic.admit value = ok (.Err .Arithmetic) := by
  simp [barrier.arithmetic.Arithmetic.admit, num_rational.Ratio.impl.numer,
    num_bigint.bigint.BigInt.bits, reported, barrier.arithmetic.MAX_BITS, wide]

/-- Relates the dependency's reported magnitude to an integer interpretation. -/
structure Interpretation where
  integer : Integer → ℤ
  bits : ∀ value width, ops.bits value = ok width → width.val = (integer value).natAbs.size

theorem admitted_magnitudes (meaning : Interpretation) (value result : Value)
    (accepted : barrier.arithmetic.Arithmetic.admit value = ok (.Ok result)) :
    (meaning.integer result.numer).natAbs.size ≤ 4096 ∧
    (meaning.integer result.denom).natAbs.size ≤ 4096 := by
  obtain ⟨rfl, n, d, hn, hd, nb, db⟩ := admit_success value result accepted
  rw [← meaning.bits _ _ hn, ← meaning.bits _ _ hd]
  exact ⟨nb, db⟩

inductive Binary where
  | add | sub | mul

def Binary.compute : Binary → Value → Value → Result Value
  | .add => SharedARatio.Insts.CoreOpsArithAddSharedBRatioRatio.add
      num_bigint.bigint.BigInt.Insts.CoreCloneClone
      num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError
  | .sub => SharedARatio.Insts.CoreOpsArithSubSharedBRatioRatio.sub
      num_bigint.bigint.BigInt.Insts.CoreCloneClone
      num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError
  | .mul => SharedARatio.Insts.CoreOpsArithMulSharedBRatioRatio.mul
      num_bigint.bigint.BigInt.Insts.CoreCloneClone
      num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError

def Binary.call : Binary → barrier.Budget → Value → Value → Result Return
  | .add => barrier.arithmetic.Arithmetic.add
  | .sub => barrier.arithmetic.Arithmetic.sub
  | .mul => barrier.arithmetic.Arithmetic.mul

theorem binary_empty (operation : Binary) (budget : barrier.Budget) (left right : Value)
    (empty : budget.operations = 0#u64) :
    operation.call budget left right = ok (.Err .Operations, budget, (fun b => b)) := by
  cases operation <;>
    simp [Binary.call, barrier.arithmetic.Arithmetic.add, barrier.arithmetic.Arithmetic.sub,
      barrier.arithmetic.Arithmetic.mul, charge_empty budget empty,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]

/-- A domain refusal retains the charge; a dependency failure remains an outer failure. -/
theorem binary_charged (operation : Binary) (budget : barrier.Budget) (left right : Value)
    (available : 0 < budget.operations.val) :
    ∃ next, next.operations.val + 1 = budget.operations.val ∧ next.boxes = budget.boxes ∧
      operation.call budget left right = (do
        let value ← operation.compute left right
        let result ← barrier.arithmetic.Arithmetic.admit value
        ok (result, next, (fun b => b))) := by
  obtain ⟨next, charge, count, boxes⟩ := charge_available budget available
  refine ⟨next, count, boxes, ?_⟩
  cases operation <;>
    simp [Binary.call, Binary.compute, barrier.arithmetic.Arithmetic.add,
      barrier.arithmetic.Arithmetic.sub, barrier.arithmetic.Arithmetic.mul,
      charge, core.result.Result.Insts.CoreOpsTry.branch]

def divide (left right : Value) : Result Value :=
  SharedARatio.Insts.CoreOpsArithDivSharedBRatioRatio.div
    num_bigint.bigint.BigInt.Insts.CoreCloneClone
    num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError left right

def equal (left right : Value) : Result Bool :=
  num_rational.Ratio.Insts.CoreCmpPartialEqRatio.eq
    num_bigint.bigint.BigInt.Insts.CoreCloneClone
    num_bigint.bigint.BigInt.Insts.Num_integerIntegerParseBigIntError left right

theorem div_empty (budget : barrier.Budget) (left right : Value)
    (empty : budget.operations = 0#u64) :
    barrier.arithmetic.Arithmetic.div budget left right = ok (.Err .Operations, budget, (fun b => b)) := by
  simp [barrier.arithmetic.Arithmetic.div, charge_empty budget empty,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem div_charged (budget : barrier.Budget) (left right : Value)
    (available : 0 < budget.operations.val) :
    ∃ next, next.operations.val + 1 = budget.operations.val ∧ next.boxes = budget.boxes ∧
      barrier.arithmetic.Arithmetic.div budget left right = (do
        let zero ← barrier.arithmetic.integer 0#i64
        let isZero ← equal right zero
        if isZero then ok (.Err .Arithmetic, next, (fun b => b)) else
          let value ← divide left right
          let result ← barrier.arithmetic.Arithmetic.admit value
          ok (result, next, (fun b => b))) := by
  obtain ⟨next, charge, count, boxes⟩ := charge_available budget available
  exact ⟨next, count, boxes, by simp [barrier.arithmetic.Arithmetic.div, charge,
    core.result.Result.Insts.CoreOpsTry.branch, equal, divide]⟩

theorem div_zero_refusal (budget : barrier.Budget) (left right zero : Value)
    (available : 0 < budget.operations.val)
    (initialized : barrier.arithmetic.integer 0#i64 = ok zero)
    (isZero : equal right zero = ok true) :
    ∃ next, barrier.arithmetic.Arithmetic.div budget left right =
      ok (.Err .Arithmetic, next, (fun b => b)) ∧
      next.operations.val + 1 = budget.operations.val ∧ next.boxes = budget.boxes := by
  obtain ⟨next, count, boxes, call⟩ := div_charged budget left right available
  exact ⟨next, by simpa [initialized, isZero] using call, count, boxes⟩

def Admitted (valid : Value → Prop) : Outcome → Prop
  | .Ok value => Widths value ∧ valid value
  | .Err error => error = .Arithmetic

theorem admit_total (valid : Value → Prop) (value : Value) (valid_value : valid value)
    (reported : Reportable value) :
    ∃ result, barrier.arithmetic.Arithmetic.admit value = ok result ∧ Admitted valid result := by
  obtain ⟨numerator, hn, denominator_report⟩ := reported
  by_cases nb : numerator.val ≤ 4096
  · obtain ⟨denominator, hd⟩ := denominator_report nb
    by_cases db : denominator.val ≤ 4096
    · exact ⟨.Ok value, admit_widths value ⟨_, _, hn, hd, nb, db⟩, ⟨_, _, hn, hd, nb, db⟩, valid_value⟩
    · refine ⟨.Err .Arithmetic, ?_, rfl⟩
      simp [barrier.arithmetic.Arithmetic.admit, num_rational.Ratio.impl.numer,
        num_rational.Ratio.impl.denom, num_bigint.bigint.BigInt.bits, hn, hd,
        barrier.arithmetic.MAX_BITS, lt_of_not_ge db]
  · refine ⟨.Err .Arithmetic, ?_, rfl⟩
    simp [barrier.arithmetic.Arithmetic.admit, num_rational.Ratio.impl.numer,
      num_bigint.bigint.BigInt.bits, hn, barrier.arithmetic.MAX_BITS, lt_of_not_ge nb]

theorem binary_attempt (valid : Value → Prop) (operation : Binary) (budget : barrier.Budget) (left right : Value)
    (available : 0 < budget.operations.val)
    (computed : ∃ value, operation.compute left right = ok value ∧ valid value ∧ Reportable value) :
    ∃ result next, operation.call budget left right = ok (result, next, (fun b => b)) ∧
      next.operations.val + 1 = budget.operations.val ∧ next.boxes = budget.boxes ∧
      Admitted valid result := by
  obtain ⟨next, count, boxes, call⟩ := binary_charged operation budget left right available
  obtain ⟨value, compute, valid_value, reported⟩ := computed
  obtain ⟨result, accepted, widths⟩ := admit_total valid value valid_value reported
  exact ⟨result, next, by simpa [compute, accepted] using call, count, boxes, widths⟩

def PowerPost (valid : Value → Prop) (budget : barrier.Budget) (exponent : ℕ) (result : Return) : Prop :=
  result.2.1.boxes = budget.boxes ∧ result.2.2 = (fun b => b) ∧
  match result.1 with
  | .Ok value => valid value ∧ result.2.1.operations.val + exponent = budget.operations.val ∧
      (0 < exponent → Widths value)
  | .Err .Operations => result.2.1.operations.val = 0 ∧ budget.operations.val < exponent
  | .Err .Arithmetic => result.2.1.operations.val < budget.operations.val ∧
      budget.operations.val ≤ result.2.1.operations.val + exponent
  | .Err _ => False

theorem power_loop_invariant (valid : ℕ → Value → Prop) (budget : barrier.Budget) (value initial : Value) (exponent : Std.Usize)
    (valid_initial : valid 0 initial)
    (computed : ∀ i left, i < exponent.val → valid i left → (i = 0 ∨ Widths left) →
      ∃ result, Binary.mul.compute left value = ok result ∧ valid (i + 1) result ∧ Reportable result) :
    barrier.arithmetic.Arithmetic.pow_loop ⟨0#usize, exponent⟩ (fun b => b) budget value initial
      ⦃ result => PowerPost (valid exponent.val) budget exponent.val result ⦄ := by
  unfold barrier.arithmetic.Arithmetic.pow_loop
  apply loop.spec_decr_nat
    (measure := fun (iter, _, _, _) => exponent.val - iter.start.val)
    (inv := fun (iter, back, state, accumulator) => iter.end = exponent ∧
      iter.start.val ≤ exponent.val ∧ state.operations.val + iter.start.val = budget.operations.val ∧
      state.boxes = budget.boxes ∧ back = (fun b => b) ∧ valid iter.start.val accumulator ∧
      (0 < iter.start.val → Widths accumulator))
    (post := PowerPost (valid exponent.val) budget exponent.val)
    (body := fun (iter, back, state, accumulator) =>
      barrier.arithmetic.Arithmetic.pow_loop.body value iter back state accumulator)
    (x := ((⟨0#usize, exponent⟩ : core.ops.range.Range Std.Usize), (fun b => b), budget, initial))
  · rintro ⟨iter, back, state, accumulator⟩ ⟨end_eq, count, charged, boxes, back_eq, valid_acc, widths⟩
    dsimp only at end_eq count charged boxes back_eq valid_acc widths ⊢
    rw [back_eq]
    by_cases inside : iter.start.val < exponent.val
    · obtain ⟨⟨option, next⟩, advanced, option_eq, next_count, next_end⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec iter (by simpa [end_eq] using inside))
      subst option
      by_cases available : 0 < state.operations.val
      · obtain ⟨result, updated, called, charge, same_boxes, admitted⟩ :=
          binary_attempt (valid (iter.start.val + 1)) .mul state accumulator value available
            (computed iter.start.val accumulator inside valid_acc (by
              by_cases first : iter.start.val = 0
              · exact .inl first
              · exact .inr (widths (by omega))))
        change barrier.arithmetic.Arithmetic.mul state accumulator value = _ at called
        cases result with
        | Ok output =>
          simp only [Admitted] at admitted
          simp! only [barrier.arithmetic.Arithmetic.pow_loop.body, advanced, called, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch, spec_ok]
          exact ⟨⟨next_end.trans end_eq, by omega, by omega, same_boxes.trans boxes, True.intro,
            by simpa only [next_count] using admitted.2,
            fun _ => admitted.1⟩, by omega⟩
        | Err error =>
          change error = .Arithmetic at admitted
          subst error
          simp! only [barrier.arithmetic.Arithmetic.pow_loop.body, advanced, called, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, spec_ok]
          dsimp only [PowerPost]
          exact ⟨same_boxes.trans boxes, rfl, by omega, by omega⟩
      · have empty : state.operations = 0#u64 := by scalar_tac
        have called := binary_empty .mul state accumulator value empty
        change barrier.arithmetic.Arithmetic.mul state accumulator value = _ at called
        simp! only [barrier.arithmetic.Arithmetic.pow_loop.body, advanced, called, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        dsimp only [PowerPost]
        exact ⟨boxes, rfl, by scalar_tac, by omega⟩
    · obtain ⟨⟨option, next⟩, finished, option_eq, next_eq⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_none_spec iter (by rw [end_eq]; omega))
      subst option next
      simp! only [barrier.arithmetic.Arithmetic.pow_loop.body, finished, bind_tc_ok, spec_ok]
      dsimp only [PowerPost]
      have at_end : iter.start.val = exponent.val := by omega
      exact ⟨boxes, rfl, at_end ▸ valid_acc, by omega, fun positive => widths (by omega)⟩
  · simp [valid_initial]

theorem power_loop (valid : Value → Prop) (budget : barrier.Budget) (value initial : Value) (exponent : Std.Usize)
    (valid_initial : valid initial)
    (computed : ∀ left, valid left →
      ∃ result, Binary.mul.compute left value = ok result ∧ valid result ∧ Reportable result) :
    barrier.arithmetic.Arithmetic.pow_loop ⟨0#usize, exponent⟩ (fun b => b) budget value initial
      ⦃ result => PowerPost valid budget exponent.val result ⦄ :=
  power_loop_invariant (fun _ => valid) budget value initial exponent valid_initial
    (fun _ left _ h _ => computed left h)

theorem power_spec (valid : Value → Prop) (budget : barrier.Budget) (value one : Value) (exponent : Std.Usize)
    (initialized : barrier.arithmetic.integer 1#i64 = ok one) (valid_one : valid one)
    (computed : ∀ left, valid left →
      ∃ result, Binary.mul.compute left value = ok result ∧ valid result ∧ Reportable result) :
    barrier.arithmetic.Arithmetic.pow budget value exponent
      ⦃ result => PowerPost valid budget exponent.val result ⦄ := by
  obtain ⟨⟨result, state, back⟩, ran, post⟩ := spec_imp_exists
    (power_loop valid budget value one exponent valid_one computed)
  simp only [barrier.arithmetic.Arithmetic.pow, initialized, ran, bind_tc_ok]
  exact post

theorem power_zero (budget : barrier.Budget) (value one : Value)
    (initialized : barrier.arithmetic.integer 1#i64 = ok one) :
    barrier.arithmetic.Arithmetic.pow budget value 0#usize =
      ok (.Ok one, budget, (fun b => b)) := by
  let iter : core.ops.range.Range Std.Usize := ⟨0#usize, 0#usize⟩
  obtain ⟨⟨option, next⟩, finished, option_eq, next_eq⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_none_spec iter (by simp [iter]))
  subst option next
  dsimp only [iter] at finished
  simp only [barrier.arithmetic.Arithmetic.pow, initialized, bind_tc_ok,
    barrier.arithmetic.Arithmetic.pow_loop]
  rw [loop]
  simp! only [barrier.arithmetic.Arithmetic.pow_loop.body, finished, bind_tc_ok]

end Navier.SourceProofs.Barrier.Rational

/-- info: 'Navier.SourceProofs.Barrier.Rational.charge_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.charge_empty
/-- info: 'Navier.SourceProofs.Barrier.Rational.charge_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.charge_available
/-- info: 'Navier.SourceProofs.Barrier.Rational.comparison_default' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.comparison_default
/-- info: 'Navier.SourceProofs.Barrier.Rational.admit_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.admit_success
/-- info: 'Navier.SourceProofs.Barrier.Rational.admit_widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.admit_widths
/-- info: 'Navier.SourceProofs.Barrier.Rational.admit_wide_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.admit_wide_numerator
/-- info: 'Navier.SourceProofs.Barrier.Rational.admitted_magnitudes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.admitted_magnitudes
/-- info: 'Navier.SourceProofs.Barrier.Rational.binary_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.binary_empty
/-- info: 'Navier.SourceProofs.Barrier.Rational.binary_charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.binary_charged
/-- info: 'Navier.SourceProofs.Barrier.Rational.div_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.div_empty
/-- info: 'Navier.SourceProofs.Barrier.Rational.div_charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.div_charged
/-- info: 'Navier.SourceProofs.Barrier.Rational.div_zero_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.div_zero_refusal
/-- info: 'Navier.SourceProofs.Barrier.Rational.admit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.admit_total
/-- info: 'Navier.SourceProofs.Barrier.Rational.binary_attempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.binary_attempt
/-- info: 'Navier.SourceProofs.Barrier.Rational.power_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.power_loop
/-- info: 'Navier.SourceProofs.Barrier.Rational.power_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.power_spec
/-- info: 'Navier.SourceProofs.Barrier.Rational.power_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.power_zero

/-- info: 'Navier.SourceProofs.Barrier.Rational.power_loop_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.power_loop_invariant
