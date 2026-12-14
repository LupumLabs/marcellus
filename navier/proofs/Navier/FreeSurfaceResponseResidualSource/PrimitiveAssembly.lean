import Navier.FreeSurfaceResponseResidualSource.FunsParts.Primitives
import Navier.FreeSurfaceResponseResidualSource.SignedArithmetic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases

/-! Exact integer equations of the actual stored-array coefficient and primitive
calls. Capacity refusal grants no value equation. The arrays need no physical
interpretation and no caller-supplied arithmetic fit premise. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.PrimitiveAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual

abbrev Integer64 := arithmetic.Integer 64#usize
abbrev Polynomial (N : Usize) := Array (Array Integer64 N) 3#usize

private def readAt {α : Type} {N : Usize} (words : Array α N) (index : Fin N.val) : α :=
  words.val[index.val]'(by rw [words.property]; exact index.isLt)

private theorem readAt_call {α : Type} {N : Usize} (words : Array α N) (index : Usize)
    (bound : index.val < N.val) :
    Array.index_usize words index = ok (readAt words ⟨index.val, bound⟩) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec words index (by simpa using bound))
  have exact_value : value = readAt words ⟨index.val, bound⟩ := same
  simpa only [exact_value] using called

/-- Integer coefficient after the requested time and vertical derivatives. -/
def coefficientValue {N : Usize} (polynomial : Polynomial N)
    (time depth derivative : Nat) (timeDerivative : Bool) : ℤ :=
  let t := time + timeDerivative.toNat
  let p := depth + derivative
  if ht : t < 3 then
    if hp : p < N.val then
      SignedArithmetic.denote (readAt (readAt polynomial ⟨t, ht⟩) ⟨p, hp⟩) *
        ((if timeDerivative then t else 1) : Nat) * (p.descFactorial derivative : Nat)
    else 0
  else 0

/-- The source integration scale. -/
def primitiveScale (twice : Bool) : Nat := if twice then 27720^2 else 27720

/-- The boundary row uses the next power for a double primitive. -/
def primitiveDenominator (depth : Nat) (twice : Bool) (index : Nat) : Nat :=
  if twice then if depth = 0 then index + 2 else index + 1 else index + 1

def primitiveTerm {N : Usize} (polynomial : Polynomial N)
    (time depth derivative : Nat) (timeDerivative twice : Bool) (index : Nat) : ℤ :=
  (primitiveScale twice / primitiveDenominator depth twice index : Nat) *
    coefficientValue polynomial time index derivative timeDerivative

def primitivePrefix {N : Usize} (polynomial : Polynomial N)
    (time depth derivative : Nat) (timeDerivative twice : Bool) (count : Nat) : ℤ :=
  ∑ index ∈ Finset.range count,
    primitiveTerm polynomial time depth derivative timeDerivative twice index

def primitiveSign (depth : Nat) (twice : Bool) (value : ℤ) : ℤ :=
  if twice then if depth = 1 then -value else value else value

/-- Complete source primitive, including both boundary rows of the double primitive. -/
def primitiveValue {N : Usize} (polynomial : Polynomial N)
    (time depth derivative : Nat) (timeDerivative twice : Bool) : ℤ :=
  if depth = 0 then
    ∑ index ∈ Finset.range N.val,
      ((if twice then 27720^2 / (index+2) else 27720 / (index+1)) : Nat) *
        coefficientValue polynomial time index derivative timeDerivative
  else if twice then
    if depth = 1 then
      -(∑ index ∈ Finset.range N.val,
        (27720^2 / (index+1) : Nat) *
          coefficientValue polynomial time index derivative timeDerivative)
    else
      (27720^2 / (depth * (depth-1)) : Nat) *
        coefficientValue polynomial time (depth-2) derivative timeDerivative
  else
    -((27720 / depth : Nat) *
      coefficientValue polynomial time (depth-1) derivative timeDerivative)

private theorem falling_bound (power count : Nat) (power_bound : power ≤ 9)
    (count_bound : count ≤ 2) : power.descFactorial count ≤ 81 := by
  interval_cases count
  · norm_num
  · simpa only [Nat.descFactorial_one] using (show power ≤ 81 by omega)
  · calc
      power.descFactorial 2 ≤ power^2 := Nat.descFactorial_le_pow _ _
      _ ≤ 9^2 := Nat.pow_le_pow_left power_bound 2
      _ = 81 := by norm_num

/-- The emitted derivative loop computes the whole falling factorial. -/
theorem coefficient_loop_spec (derivative power : Usize) (initial : U64)
    (derivative_bound : derivative.val ≤ 2) (power_bound : power.val ≤ 9)
    (ordered : derivative.val ≤ power.val) (initial_bound : initial.val ≤ 2) :
    assembly.coefficient_loop derivative power initial 0#usize ⦃ output =>
      output.val = initial.val * power.val.descFactorial derivative.val ⦄ := by
  unfold assembly.coefficient_loop
  apply loop.spec_decr_nat
    (measure := fun (_, count) => derivative.val - count.val)
    (inv := fun (factor, count) => count.val ≤ derivative.val ∧
      factor.val = initial.val * power.val.descFactorial count.val)
    (post := fun output => output.val = initial.val * power.val.descFactorial derivative.val)
    (body := fun (factor, count) => assembly.coefficient_loop.body derivative power factor count)
    (x := (initial, 0#usize))
  · rintro ⟨factor, count⟩ ⟨within, exact_factor⟩
    dsimp only
    unfold assembly.coefficient_loop.body
    by_cases active : count.val < derivative.val
    · have active' : count < derivative := by scalar_tac
      have factor_bound : factor.val ≤ 162 := by
        rw [exact_factor]
        exact Nat.mul_le_mul initial_bound (falling_bound _ _ power_bound (by omega))
      obtain ⟨difference, difference_call, difference_value⟩ := spec_imp_exists
        (Usize.sub_spec (x := power) (y := count) (by scalar_tac))
      have exact_difference : difference.val = power.val - count.val := by scalar_tac
      let multiplier := UScalar.cast .U64 difference
      have multiplier_value : multiplier.val = difference.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq .U64 difference (by scalar_tac)
      have multiplier_bound : multiplier.val ≤ 9 := by scalar_tac
      obtain ⟨next_factor, multiply_call, multiply_value⟩ := spec_imp_exists
        (U64.mul_spec (x := factor) (y := multiplier) (by scalar_tac))
      obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
        (Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
      have exact_next : next.val = count.val+1 := by scalar_tac
      rw [if_pos active', difference_call, bind_tc_ok]
      simp only [lift, bind_tc_ok]
      change (do let product ← factor * multiplier
                 let after ← count + 1#usize
                 ok (ControlFlow.cont (product, after))) ⦃ _ ⦄
      rw [multiply_call, bind_tc_ok, next_call, bind_tc_ok]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [multiply_value, multiplier_value, exact_difference, exact_factor, exact_next,
        Nat.descFactorial_succ]
      simp only [Nat.mul_assoc, Nat.mul_comm (power.val.descFactorial count.val)]
    · have inactive : ¬count < derivative := by scalar_tac
      have complete : count.val = derivative.val := by omega
      rw [if_neg inactive, spec_ok]
      simpa only [complete] using exact_factor
  · exact ⟨by scalar_tac, by simp⟩

set_option backward.isDefEq.respectTransparency false in
/-- Total actual-call coefficient specification; inner Capacity is allowed. -/
theorem coefficient_spec {N : Usize} (polynomial : Polynomial N)
    (time depth derivative : Usize) (timeDerivative : Bool)
    (width : N.val ≤ 10) (time_bound : time.val ≤ 2)
    (depth_bound : depth.val ≤ 11) (derivative_bound : derivative.val ≤ 2) :
    assembly.coefficient polynomial time depth derivative timeDerivative ⦃ returned =>
      SignedArithmetic.Meaning (fun output => SignedArithmetic.denote output =
        coefficientValue polynomial time.val depth.val derivative.val timeDerivative) returned ⦄ := by
  let delta := core.convert.num.FromUsizeBool.from timeDerivative
  have delta_value : delta.val = timeDerivative.toNat := by
    cases timeDerivative <;> rfl
  have delta_bound : delta.val ≤ 1 := by cases timeDerivative <;> decide
  obtain ⟨t, time_call, time_value⟩ := spec_imp_exists
    (Usize.add_spec (x := time) (y := delta) (by scalar_tac))
  obtain ⟨p, power_call, power_value⟩ := spec_imp_exists
    (Usize.add_spec (x := depth) (y := derivative) (by scalar_tac))
  have exact_time : t.val = time.val + timeDerivative.toNat := by scalar_tac
  have exact_power : p.val = depth.val + derivative.val := power_value
  unfold assembly.coefficient
  simp only [lift, bind_tc_ok]
  change (do let t ← time + delta
             let p ← depth + derivative
             if t >= 3#usize then ok (.Ok (arithmetic.Integer.ZERO 64#usize))
             else if p >= N then ok (.Ok (arithmetic.Integer.ZERO 64#usize))
             else do
               let scale ← if timeDerivative then ok (UScalar.cast .U64 t) else ok 1#u64
               let factor ← assembly.coefficient_loop derivative p scale 0#usize
               let row ← Array.index_usize polynomial t
               let stored ← Array.index_usize row p
               arithmetic.Integer.scale_word stored factor) ⦃ _ ⦄
  rw [time_call, bind_tc_ok, power_call, bind_tc_ok]
  by_cases ht : t.val < 3
  · have time_inside : ¬t >= 3#usize := by scalar_tac
    rw [if_neg time_inside]
    by_cases hp : p.val < N.val
    · have power_inside : ¬p >= N := by scalar_tac
      rw [if_neg power_inside]
      let initial : U64 := if timeDerivative then UScalar.cast .U64 t else 1#u64
      have initial_call : (if timeDerivative then ok (UScalar.cast .U64 t) else ok 1#u64) = ok initial := by
        cases timeDerivative <;> rfl
      have initial_value : initial.val = if timeDerivative then t.val else 1 := by
        have cast_value := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 t (by scalar_tac)
        cases timeDerivative <;> simp only [initial, Bool.false_eq_true, ↓reduceIte,
          show (1#u64 : U64).val = 1 from rfl, cast_value]
      have initial_bound : initial.val ≤ 2 := by rw [initial_value]; split_ifs <;> omega
      obtain ⟨factor, factor_call, factor_value⟩ := spec_imp_exists
        (coefficient_loop_spec derivative p initial derivative_bound (by omega) (by omega) initial_bound)
      rw [initial_call, bind_tc_ok, factor_call, bind_tc_ok,
        readAt_call polynomial t (by simpa using ht), bind_tc_ok,
        readAt_call _ p hp, bind_tc_ok]
      obtain ⟨returned, called, meaning⟩ := spec_imp_exists
        (SignedArithmetic.scale_word_spec (readAt (readAt polynomial ⟨t.val, by simpa using ht⟩)
          ⟨p.val, hp⟩) factor)
      rw [called, spec_ok]
      cases returned with
      | Err _ => trivial
      | Ok output =>
        change SignedArithmetic.denote output = _
        change SignedArithmetic.denote output = _ at meaning
        rw [meaning, factor_value, initial_value]
        simp only [coefficientValue, ← exact_time, ← exact_power, dif_pos ht, dif_pos hp, Nat.cast_mul]
        ring
    · have power_outside : p >= N := by scalar_tac
      rw [if_pos power_outside, spec_ok]
      change SignedArithmetic.denote (arithmetic.Integer.ZERO 64#usize) = _
      simp only [SignedArithmetic.zero_value, coefficientValue, ← exact_time, ← exact_power,
        dif_pos ht, dif_neg hp]
  · have time_outside : t >= 3#usize := by scalar_tac
    rw [if_pos time_outside, spec_ok]
    change SignedArithmetic.denote (arithmetic.Integer.ZERO 64#usize) = _
    simp only [SignedArithmetic.zero_value, coefficientValue, ← exact_time, dif_neg ht]

theorem coefficient_successful {N : Usize} (polynomial : Polynomial N)
    (time depth derivative : Usize) (timeDerivative : Bool) (output : Integer64)
    (width : N.val ≤ 10) (time_bound : time.val ≤ 2)
    (depth_bound : depth.val ≤ 11) (derivative_bound : derivative.val ≤ 2)
    (called : assembly.coefficient polynomial time depth derivative timeDerivative = ok (.Ok output)) :
    SignedArithmetic.denote output =
      coefficientValue polynomial time.val depth.val derivative.val timeDerivative := by
  have result := coefficient_spec polynomial time depth derivative timeDerivative
    width time_bound depth_bound derivative_bound
  simpa only [called, spec_ok, SignedArithmetic.Meaning] using result


/-- Every denominator reached by a boundary loop divides its actual scale. -/
theorem boundary_guard_divisible (depth index : Nat) (twice : Bool) (bound : index < 10) :
    primitiveDenominator depth twice index ∣ primitiveScale twice := by
  cases twice <;> by_cases zero : depth = 0 <;> interval_cases index <;>
    norm_num [primitiveDenominator, primitiveScale, zero]

/-- Every positive single-primitive denominator in the owner domain is exact. -/
theorem once_guard_divisible (depth : Nat) (positive : 0 < depth) (bound : depth ≤ 11) :
    depth ∣ 27720 := by
  interval_cases depth <;> norm_num at *

/-- Every interior double-primitive denominator in the owner domain is exact. -/
theorem twice_guard_divisible (depth : Nat) (positive : 2 ≤ depth) (bound : depth ≤ 11) :
    depth * (depth-1) ∣ 27720^2 := by
  interval_cases depth <;> norm_num at *

private theorem denominator_positive (depth index : Nat) (twice : Bool) :
    0 < primitiveDenominator depth twice index := by
  unfold primitiveDenominator
  split_ifs <;> omega

private theorem prefix_succ {N : Usize} (polynomial : Polynomial N)
    (time depth derivative : Nat) (timeDerivative twice : Bool) (index : Nat) :
    primitivePrefix polynomial time depth derivative timeDerivative twice (index+1) =
      primitivePrefix polynomial time depth derivative timeDerivative twice index +
      primitiveTerm polynomial time depth derivative timeDerivative twice index := by
  simp only [primitivePrefix, Finset.sum_range_succ]

private theorem scale_value : assembly.P.val = 27720 := by rw [assembly.P]; rfl

private theorem scale_spec (twice : Bool) :
    (if twice then assembly.P * assembly.P else ok assembly.P) ⦃ scale =>
      scale.val = primitiveScale twice ⦄ := by
  have pv := scale_value
  by_cases doubled : twice = true
  · obtain ⟨scale, called, value⟩ := spec_imp_exists
      (U64.mul_spec (x := assembly.P) (y := assembly.P) (by scalar_tac))
    rw [if_pos doubled, called, spec_ok]
    simpa only [primitiveScale, if_pos doubled, pow_two, pv] using value
  · rw [if_neg doubled, spec_ok]
    simp only [primitiveScale, if_neg doubled, pv]

/-- Continuation form of the emitted Capacity propagation. -/
private theorem branch_spec {β : Type}
    (first : Result (core.result.Result Integer64 arithmetic.Capacity))
    (next : core.ops.control_flow.ControlFlow
      (core.result.Result core.convert.Infallible arithmetic.Capacity) Integer64 → Result β)
    (P : Integer64 → Prop) (Q : Post β)
    (first_post : first ⦃ reply => SignedArithmetic.Meaning P reply ⦄)
    (refuses : ∀ error, next (.Break (.Err error)) ⦃ Q ⦄)
    (continues : ∀ value, P value → next (.Continue value) ⦃ Q ⦄) :
    (do let reply ← first
        let branch ← core.result.Result.Insts.CoreOpsTry.branch reply
        next branch) ⦃ Q ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists first_post
  rw [called, bind_tc_ok]
  cases reply with
  | Ok value =>
    simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using continues value meaning
  | Err error =>
    simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using refuses error


private theorem boundary_index_spec (index depth : Usize) (twice : Bool) (bound : index.val < 10) :
    (if twice then if depth = 0#usize then index + 2#usize else index + 1#usize
      else index + 1#usize) ⦃ denominator =>
        denominator.val = primitiveDenominator depth.val twice index.val ⦄ := by
  by_cases doubled : twice = true
  · rw [if_pos doubled]
    by_cases zero : depth = 0#usize
    · have zero_value : depth.val = 0 := by scalar_tac
      rw [if_pos zero]
      simpa only [primitiveDenominator, if_pos doubled, if_pos zero_value,
        show (2#usize : Usize).val = 2 from rfl] using
        (Usize.add_spec (x := index) (y := 2#usize) (by scalar_tac))
    · have nonzero : depth.val ≠ 0 := by scalar_tac
      rw [if_neg zero]
      simpa only [primitiveDenominator, if_pos doubled, if_neg nonzero,
        show (1#usize : Usize).val = 1 from rfl] using
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  · rw [if_neg doubled]
    simpa only [primitiveDenominator, if_neg doubled,
      show (1#usize : Usize).val = 1 from rfl] using
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))

set_option backward.isDefEq.respectTransparency false in
/-- The actual primitive loop accumulates the entire range, then applies the
source depth-one sign. Its early Capacity exits make no integer claim. -/
theorem primitive_loop_spec {N : Usize} (polynomial : Polynomial N)
    (time depth derivative : Usize) (timeDerivative twice : Bool)
    (initial : Integer64) (start : Usize) (base : ℤ)
    (width : N.val ≤ 10) (time_bound : time.val ≤ 2) (derivative_bound : derivative.val ≤ 2)
    (start_bound : start.val ≤ N.val)
    (initial_value : SignedArithmetic.denote initial = base +
      primitivePrefix polynomial time.val depth.val derivative.val timeDerivative twice start.val) :
    assembly.primitive_loop0 polynomial time depth derivative timeDerivative twice initial start
      ⦃ returned => SignedArithmetic.Meaning (fun output => SignedArithmetic.denote output =
        primitiveSign depth.val twice (base +
          primitivePrefix polynomial time.val depth.val derivative.val timeDerivative twice N.val)) returned ⦄ := by
  unfold assembly.primitive_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, index) => N.val - index.val)
    (inv := fun (value, index) => index.val ≤ N.val ∧ SignedArithmetic.denote value = base +
      primitivePrefix polynomial time.val depth.val derivative.val timeDerivative twice index.val)
    (post := fun returned => SignedArithmetic.Meaning (fun output => SignedArithmetic.denote output =
      primitiveSign depth.val twice (base +
        primitivePrefix polynomial time.val depth.val derivative.val timeDerivative twice N.val)) returned)
    (body := fun (value, index) => assembly.primitive_loop0.body polynomial time depth derivative
      timeDerivative twice value index)
    (x := (initial, start))
  · rintro ⟨current, index⟩ ⟨within, current_value⟩
    dsimp only
    unfold assembly.primitive_loop0.body
    by_cases active : index.val < N.val
    · have active' : index < N := by scalar_tac
      have index_bound : index.val < 10 := by omega
      obtain ⟨degree, degree_call, degree_value⟩ := spec_imp_exists
        (boundary_index_spec index depth twice index_bound)
      have degree_bound : degree.val ≤ 11 := by
        rw [degree_value]
        unfold primitiveDenominator
        split_ifs <;> omega
      let denominator := UScalar.cast .U64 degree
      have denominator_value : denominator.val = primitiveDenominator depth.val twice index.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U64 degree (by scalar_tac), degree_value]
      have positive : denominator.val ≠ 0 := by
        rw [denominator_value]
        exact Nat.ne_of_gt (denominator_positive _ _ _)
      obtain ⟨scale, scale_call, scale_equation⟩ := spec_imp_exists (scale_spec twice)
      obtain ⟨divisible, divisible_call, divisible_value⟩ := spec_imp_exists
        (core.num.U64.is_multiple_of.spec scale denominator)
      have exact_mod : scale.val % denominator.val = 0 := by
        rw [scale_equation, denominator_value]
        exact Nat.mod_eq_zero_of_dvd (boundary_guard_divisible _ _ _ index_bound)
      have checked : divisible = true := Eq.mpr divisible_value exact_mod
      obtain ⟨quotient, quotient_call, quotient_value⟩ := spec_imp_exists
        (U64.div_spec (x := scale) (y := denominator) positive)
      obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have exact_next : next.val = index.val+1 := by scalar_tac
      rw [if_pos active', degree_call, bind_tc_ok]
      simp only [lift, bind_tc_ok]
      rw [scale_call, bind_tc_ok, divisible_call, bind_tc_ok]
      simp only [checked, ↓reduceIte]
      refine branch_spec _ _ _ _
        (coefficient_spec polynomial time index derivative timeDerivative width time_bound (by omega) derivative_bound)
        (by intro error; change True; trivial) ?_
      intro coefficient coefficient_value
      dsimp only
      rw [quotient_call, bind_tc_ok]
      refine branch_spec _ _ _ _ (SignedArithmetic.scale_word_spec coefficient quotient)
        (by intro error; change True; trivial) ?_
      intro term term_value
      dsimp only
      refine branch_spec _ _ _ _ (SignedArithmetic.add_spec current term)
        (by intro error; change True; trivial) ?_
      intro accumulated accumulated_value
      dsimp only
      rw [next_call, bind_tc_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      change SignedArithmetic.denote coefficient = _ at coefficient_value
      change SignedArithmetic.denote term = _ at term_value
      change SignedArithmetic.denote accumulated = _ at accumulated_value
      rw [accumulated_value, term_value, coefficient_value, quotient_value, scale_equation,
        denominator_value, current_value, exact_next, prefix_succ]
      unfold primitiveTerm
      ring
    · have inactive : ¬index < N := by scalar_tac
      have complete : index.val = N.val := by omega
      rw [if_neg inactive]
      by_cases doubled : twice = true
      · rw [if_pos doubled]
        by_cases one : depth = 1#usize
        · have depth_value : depth.val = 1 := by scalar_tac
          rw [if_pos one]
          obtain ⟨negated, negate_call, negated_value⟩ := spec_imp_exists
            (SignedArithmetic.negate_value current)
          rw [negate_call, bind_tc_ok, spec_ok]
          change SignedArithmetic.denote negated = _
          rw [negated_value, current_value, complete]
          simp only [primitiveSign, if_pos doubled, if_pos depth_value]
        · have depth_value : depth.val ≠ 1 := by scalar_tac
          rw [if_neg one, spec_ok]
          change SignedArithmetic.denote current = _
          simpa only [primitiveSign, if_pos doubled, if_neg depth_value, complete] using current_value
      · rw [if_neg doubled, spec_ok]
        change SignedArithmetic.denote current = _
        simpa only [primitiveSign, if_neg doubled, complete] using current_value
  · exact ⟨start_bound, initial_value⟩

/-- The second emitted wrapper has the same actual body as the double loop. -/
theorem primitive_loop1_call {N : Usize} (polynomial : Polynomial N)
    (time depth derivative : Usize) (timeDerivative : Bool) (initial : Integer64) (start : Usize) :
    assembly.primitive_loop1 polynomial time depth derivative timeDerivative initial start =
      assembly.primitive_loop0 polynomial time depth derivative timeDerivative true initial start := by
  rfl

private theorem boundary_zero_value {N : Usize} (polynomial : Polynomial N)
    (time derivative : Nat) (timeDerivative twice : Bool) :
    primitiveSign 0 twice (0 + primitivePrefix polynomial time 0 derivative timeDerivative twice N.val) =
      primitiveValue polynomial time 0 derivative timeDerivative twice := by
  cases twice <;> simp [primitiveSign, primitivePrefix, primitiveTerm, primitiveScale,
    primitiveDenominator, primitiveValue]

private theorem boundary_one_value {N : Usize} (polynomial : Polynomial N)
    (time derivative : Nat) (timeDerivative : Bool) :
    primitiveSign 1 true (0 + primitivePrefix polynomial time 1 derivative timeDerivative true N.val) =
      primitiveValue polynomial time 1 derivative timeDerivative true := by
  simp [primitiveSign, primitivePrefix, primitiveTerm, primitiveScale,
    primitiveDenominator, primitiveValue]

set_option backward.isDefEq.respectTransparency false in
/-- Total actual-call primitive specification, for arbitrary stored coefficients. -/
theorem primitive_spec {N : Usize} (polynomial : Polynomial N)
    (time depth derivative : Usize) (timeDerivative twice : Bool)
    (width : N.val ≤ 10) (time_bound : time.val ≤ 2)
    (depth_bound : depth.val ≤ 11) (derivative_bound : derivative.val ≤ 2) :
    assembly.primitive polynomial time depth derivative timeDerivative twice ⦃ returned =>
      SignedArithmetic.Meaning (fun output => SignedArithmetic.denote output =
        primitiveValue polynomial time.val depth.val derivative.val timeDerivative twice) returned ⦄ := by
  unfold assembly.primitive
  by_cases zero : depth = 0#usize
  · have depth_value : depth.val = 0 := by scalar_tac
    rw [if_pos zero]
    have complete := primitive_loop_spec polynomial time depth derivative timeDerivative twice
      (arithmetic.Integer.ZERO 64#usize) 0#usize 0 width time_bound derivative_bound (by scalar_tac)
      (by simp [SignedArithmetic.zero_value, primitivePrefix])
    simpa only [depth_value, boundary_zero_value] using complete
  · have nonzero : depth.val ≠ 0 := by scalar_tac
    rw [if_neg zero]
    by_cases doubled : twice = true
    · rw [if_pos doubled]
      by_cases one : depth = 1#usize
      · have depth_value : depth.val = 1 := by scalar_tac
        rw [if_pos one, primitive_loop1_call]
        have complete := primitive_loop_spec polynomial time depth derivative timeDerivative true
          (arithmetic.Integer.ZERO 64#usize) 0#usize 0 width time_bound derivative_bound (by scalar_tac)
          (by simp [SignedArithmetic.zero_value, primitivePrefix])
        simpa only [depth_value, doubled, boundary_one_value] using complete
      · have not_one : depth.val ≠ 1 := by scalar_tac
        have interior : 2 ≤ depth.val := by omega
        rw [if_neg one]
        obtain ⟨previous, previous_call, previous_equation⟩ := spec_imp_exists
          (Usize.sub_spec (x := depth) (y := 1#usize) (by scalar_tac))
        have previous_value : previous.val = depth.val-1 := by scalar_tac
        have previous_bound : previous.val ≤ 10 := by omega
        have product_bound : depth.val * previous.val ≤ 110 :=
          Nat.mul_le_mul depth_bound previous_bound
        obtain ⟨degree, degree_call, degree_equation⟩ := spec_imp_exists
          (Usize.mul_spec (x := depth) (y := previous) (by scalar_tac))
        have degree_value : degree.val = depth.val * (depth.val-1) := by
          rw [degree_equation, previous_value]
        have degree_bound : degree.val ≤ 110 := by rw [degree_equation]; exact product_bound
        let denominator := UScalar.cast .U64 degree
        have denominator_value : denominator.val = depth.val * (depth.val-1) := by
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U64 degree (by scalar_tac), degree_value]
        have denominator_nonzero : denominator.val ≠ 0 := by
          rw [denominator_value]
          exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
        obtain ⟨scale, scale_call, scale_equation⟩ := spec_imp_exists (scale_spec true)
        change assembly.P * assembly.P = ok scale at scale_call
        have scale_value : scale.val = 27720^2 := by simpa only [primitiveScale, ↓reduceIte] using scale_equation
        obtain ⟨divisible, divisible_call, divisible_value⟩ := spec_imp_exists
          (core.num.U64.is_multiple_of.spec scale denominator)
        have exact_mod : scale.val % denominator.val = 0 := by
          rw [scale_value, denominator_value]
          exact Nat.mod_eq_zero_of_dvd (twice_guard_divisible _ interior depth_bound)
        have checked : divisible = true := Eq.mpr divisible_value exact_mod
        obtain ⟨coefficient_depth, depth_call, depth_equation⟩ := spec_imp_exists
          (Usize.sub_spec (x := depth) (y := 2#usize) (by scalar_tac))
        have coefficient_depth_value : coefficient_depth.val = depth.val-2 := by scalar_tac
        obtain ⟨quotient, quotient_call, quotient_value⟩ := spec_imp_exists
          (U64.div_spec (x := scale) (y := denominator) denominator_nonzero)
        rw [previous_call, bind_tc_ok, degree_call, bind_tc_ok]
        simp only [lift, bind_tc_ok]
        rw [scale_call, bind_tc_ok, divisible_call, bind_tc_ok]
        simp only [checked, ↓reduceIte]
        rw [depth_call, bind_tc_ok]
        refine branch_spec _ _ _ _
          (coefficient_spec polynomial time coefficient_depth derivative timeDerivative width time_bound (by omega) derivative_bound)
          (by intro error; change True; trivial) ?_
        intro coefficient coefficient_value
        dsimp only
        rw [quotient_call, bind_tc_ok]
        refine branch_spec _ _ _ _ (SignedArithmetic.scale_word_spec coefficient quotient)
          (by intro error; change True; trivial) ?_
        intro output output_value
        dsimp only
        change SignedArithmetic.denote output = _
        change SignedArithmetic.denote output = _ at output_value
        change SignedArithmetic.denote coefficient = _ at coefficient_value
        rw [output_value, coefficient_value, quotient_value, scale_value, denominator_value,
          coefficient_depth_value]
        simp only [primitiveValue, if_neg nonzero, if_pos doubled, if_neg not_one]
        ring
    · rw [if_neg doubled]
      let denominator := UScalar.cast .U64 depth
      have denominator_value : denominator.val = depth.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq .U64 depth (by scalar_tac)
      have denominator_nonzero : denominator.val ≠ 0 := by rw [denominator_value]; exact nonzero
      obtain ⟨divisible, divisible_call, divisible_value⟩ := spec_imp_exists
        (core.num.U64.is_multiple_of.spec assembly.P denominator)
      have exact_mod : assembly.P.val % denominator.val = 0 := by
        rw [scale_value, denominator_value]
        exact Nat.mod_eq_zero_of_dvd (once_guard_divisible _ (by omega) depth_bound)
      have checked : divisible = true := Eq.mpr divisible_value exact_mod
      obtain ⟨coefficient_depth, depth_call, depth_equation⟩ := spec_imp_exists
        (Usize.sub_spec (x := depth) (y := 1#usize) (by scalar_tac))
      have coefficient_depth_value : coefficient_depth.val = depth.val-1 := by scalar_tac
      obtain ⟨quotient, quotient_call, quotient_value⟩ := spec_imp_exists
        (U64.div_spec (x := assembly.P) (y := denominator) denominator_nonzero)
      simp only [lift, bind_tc_ok]
      rw [divisible_call, bind_tc_ok]
      simp only [checked, ↓reduceIte]
      rw [depth_call, bind_tc_ok]
      refine branch_spec _ _ _ _
        (coefficient_spec polynomial time coefficient_depth derivative timeDerivative width time_bound (by omega) derivative_bound)
        (by intro error; change True; trivial) ?_
      intro coefficient coefficient_value
      dsimp only
      rw [quotient_call, bind_tc_ok]
      refine branch_spec _ _ _ _ (SignedArithmetic.scale_word_spec coefficient quotient)
        (by intro error; change True; trivial) ?_
      intro scaled scaled_value
      dsimp only
      obtain ⟨output, output_call, output_value⟩ := spec_imp_exists (SignedArithmetic.negate_value scaled)
      rw [output_call, bind_tc_ok, spec_ok]
      change SignedArithmetic.denote output = _
      change SignedArithmetic.denote scaled = _ at scaled_value
      change SignedArithmetic.denote coefficient = _ at coefficient_value
      rw [output_value, scaled_value, coefficient_value, quotient_value, scale_value, denominator_value,
        coefficient_depth_value]
      simp only [primitiveValue, if_neg nonzero, if_neg doubled]
      ring

theorem primitive_successful {N : Usize} (polynomial : Polynomial N)
    (time depth derivative : Usize) (timeDerivative twice : Bool) (output : Integer64)
    (width : N.val ≤ 10) (time_bound : time.val ≤ 2)
    (depth_bound : depth.val ≤ 11) (derivative_bound : derivative.val ≤ 2)
    (called : assembly.primitive polynomial time depth derivative timeDerivative twice = ok (.Ok output)) :
    SignedArithmetic.denote output =
      primitiveValue polynomial time.val depth.val derivative.val timeDerivative twice := by
  have result := primitive_spec polynomial time depth derivative timeDerivative twice
    width time_bound depth_bound derivative_bound
  simpa only [called, spec_ok, SignedArithmetic.Meaning] using result

end
end Navier.FreeSurfaceResponseResidualSource.PrimitiveAssembly
