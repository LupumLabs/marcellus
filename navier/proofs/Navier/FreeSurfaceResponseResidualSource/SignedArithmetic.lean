import Navier.FreeSurfaceResponseResidualSource.RegisterOps
import Navier.FreeSurfaceResponseResidualSource.RegisterProduct

/-! Integer meaning of the actual residual arithmetic calls. Capacity refusal
grants no result. Successful subtraction retains the returned borrow equation;
the signed operations require no caller-supplied fit or ordering premise. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.FreeSurfaceResponseResidualSource.SignedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual.arithmetic

private def signedNat (negative : Bool) (magnitude : Nat) : ℤ :=
  if negative then -(magnitude : ℤ) else (magnitude : ℤ)

/-- Both possible stored signs of a zero magnitude denote the integer zero. -/
def denote {N : Usize} (value : Integer N) : ℤ :=
  signedNat value.negative (Navier.SourceProofs.Arithmetic.denote value.magnitude)

def Meaning {N : Usize} (property : Integer N → Prop)
    (returned : core.result.Result (Integer N) Capacity) : Prop :=
  match returned with
  | .Err _ => True
  | .Ok output => property output

/-- The low-word equation includes the outgoing borrow at its exact weight. -/
theorem unsigned_subtract_loop_spec {N : Usize} (left right : reference.Register N)
    (initial : Array U64 N) (borrow : Bool) (start : Usize)
    (bound : start.val ≤ N.val)
    (equation : value initial.val start.val + value right.limbs.val start.val =
      value left.limbs.val start.val + borrow.toNat * radix ^ start.val) :
    subtract_loop left right initial borrow start ⦃ returned =>
      value returned.1.val N.val + Navier.SourceProofs.Arithmetic.denote right =
        Navier.SourceProofs.Arithmetic.denote left + returned.2.toNat * radix ^ N.val ⦄ := by
  unfold subtract_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, index) => N.val - index.val)
    (inv := fun (words, carried, index) => index.val ≤ N.val ∧
      value words.val index.val + value right.limbs.val index.val =
        value left.limbs.val index.val + carried.toNat * radix ^ index.val)
    (post := fun returned => value returned.1.val N.val +
      Navier.SourceProofs.Arithmetic.denote right =
        Navier.SourceProofs.Arithmetic.denote left + returned.2.toNat * radix ^ N.val)
    (body := fun (words, carried, index) => subtract_loop.body left right words carried index)
    (x := (initial, borrow, start))
  · rintro ⟨words, carried, index⟩ ⟨within, arithmetic⟩
    dsimp only
    by_cases active : index.val < N.val
    · have active' : index < N := by scalar_tac
      obtain ⟨a, read_left, a_value⟩ := spec_imp_exists
        (Array.index_usize_spec left.limbs index (by simpa using active))
      obtain ⟨b, read_right, b_value⟩ := spec_imp_exists
        (Array.index_usize_spec right.limbs index (by simpa using active))
      have a_digit : left.limbs.val[index.val]!.val = a.val := by
        have h : index.val < left.limbs.val.length := by simpa using active
        simp only [getElem!_pos left.limbs.val index.val h, a_value]
      have b_digit : right.limbs.val[index.val]!.val = b.val := by
        have h : index.val < right.limbs.val.length := by simpa using active
        simp only [getElem!_pos right.limbs.val index.val h, b_value]
      rcases first_eq : core.num.U64.overflowing_sub a b with ⟨difference, first⟩
      rcases second_eq : core.num.U64.overflowing_sub difference
        (core.convert.num.FromU64Bool.from carried) with ⟨output, second⟩
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec words index output (by simpa using active))
      subst updated
      obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq : subtract_loop.body left right words carried index =
          ok (ControlFlow.cont (words.set index output, first || second, next)) := by
        unfold subtract_loop.body
        rw [if_pos active', reference.Register.impl.limbs, bind_tc_ok,
          read_left, bind_tc_ok, reference.Register.impl.limbs, bind_tc_ok,
          read_right, bind_tc_ok]
        simp! only [lift, bind_tc_ok, first_eq, second_eq]
        rw [update_eq, bind_tc_ok]
        cases first <;> simp [advanced]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      have digit_equation : output.val + b.val + carried.toNat =
          a.val + (first || second).toNat * radix := by
        simpa only [first_eq, second_eq] using subtract_digit a b carried
      rw [next_count, value_set_next _ _ _ (by simpa using active)]
      simp only [value_succ, a_digit, b_digit]
      rw [pow_succ]
      have scaled := congrArg (fun n => n * radix ^ index.val) digit_equation
      nlinarith only [arithmetic, scaled]
    · have final_count : index.val = N.val := by omega
      have finished : ¬index < N := by scalar_tac
      simp only [subtract_loop.body, if_neg finished, spec_ok]
      simpa only [final_count, Navier.SourceProofs.Arithmetic.denote] using arithmetic
  · exact ⟨bound, equation⟩

theorem unsigned_subtract_spec {N : Usize} (left right : reference.Register N) :
    free_surface.response.residual.arithmetic.subtract left right
      ⦃ returned => RegisterOps.Meaning (fun output =>
        Navier.SourceProofs.Arithmetic.denote output +
          Navier.SourceProofs.Arithmetic.denote right =
            Navier.SourceProofs.Arithmetic.denote left) returned ⦄ := by
  obtain ⟨⟨words, borrow⟩, called, equation⟩ := spec_imp_exists
    (unsigned_subtract_loop_spec left right (Array.repeat N 0#u64) false 0#usize
      (by simp) (by simp [value_zero]))
  rw [free_surface.response.residual.arithmetic.subtract, called, bind_tc_ok]
  cases borrow with
  | true => trivial
  | false =>
    change value words.val N.val + Navier.SourceProofs.Arithmetic.denote right =
      Navier.SourceProofs.Arithmetic.denote left
    simpa only [Bool.toNat_false, zero_mul, Nat.add_zero] using equation

theorem unsigned_subtract_successful {N : Usize}
    (left right output : reference.Register N)
    (called : free_surface.response.residual.arithmetic.subtract left right = ok (.Ok output)) :
    Navier.SourceProofs.Arithmetic.denote output +
      Navier.SourceProofs.Arithmetic.denote right =
        Navier.SourceProofs.Arithmetic.denote left := by
  have result := unsigned_subtract_spec left right
  simpa only [called, spec_ok, RegisterOps.Meaning] using result

theorem zero_value (N : Usize) : denote (Integer.ZERO N) = 0 := by
  have zero := Navier.SourceProofs.Tolerance.value_repeat_zero (N := N) N.val (Nat.le_refl _)
  simpa only [Integer.ZERO, reference.Register.ZERO, denote,
    Navier.SourceProofs.Arithmetic.denote, signedNat, Bool.false_eq_true, ↓reduceIte,
    Int.natCast_eq_zero] using zero

theorem clone_spec {N : Usize} (value : Integer N) :
    Integer.Insts.CoreCloneClone.clone value = ok value := by
  simp only [Integer.Insts.CoreCloneClone.clone, lift, core.clone.impls.CloneBool.clone,
    bind_tc_ok, RegisterOps.clone_call]

theorem signed_value {N : Usize} (magnitude : reference.Register N) (negative : Bool) :
    Integer.signed magnitude negative ⦃ output =>
      denote output = (if negative then -(Navier.SourceProofs.Arithmetic.denote magnitude : ℤ)
        else (Navier.SourceProofs.Arithmetic.denote magnitude : ℤ)) ∧
      output.magnitude = magnitude ∧
      (Navier.SourceProofs.Arithmetic.denote magnitude = 0 → output.negative = false) ⦄ := by
  obtain ⟨zero, called, correct⟩ := spec_imp_exists (RegisterOps.is_zero_spec magnitude)
  rw [Integer.signed, called, bind_tc_ok]
  by_cases sign : negative = true <;> by_cases iszero : zero = true <;>
    simp_all [denote, signedNat]

theorem negate_value {N : Usize} (value : Integer N) :
    Integer.negate value ⦃ output => denote output = -denote value ⦄ := by
  obtain ⟨output, called, equation, _, _⟩ := spec_imp_exists
    (signed_value value.magnitude (decide (¬ value.negative = true)))
  rw [Integer.negate, RegisterOps.clone_call, bind_tc_ok, called, spec_ok, equation]
  cases sign : value.negative <;> simp [denote, signedNat, sign]

/- This is a definitional spelling of the emitted Try/signed continuation.
Each public call proof below unfolds its actual source body to this expression. -/
private def finishSigned {N : Usize}
    (returned : core.result.Result (reference.Register N) Capacity) (negative : Bool) :
    Result (core.result.Result (Integer N) Capacity) := do
  let flow ← core.result.Result.Insts.CoreOpsTry.branch returned
  match flow with
  | core.ops.control_flow.ControlFlow.Continue magnitude =>
    let output ← Integer.signed magnitude negative
    ok (.Ok output)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Integer N) (core.convert.FromSame Capacity) residual

private theorem finishSigned_spec {N : Usize}
    (returned : core.result.Result (reference.Register N) Capacity) (negative : Bool)
    (target : ℤ) (equation : RegisterOps.Meaning (fun magnitude =>
      signedNat negative (Navier.SourceProofs.Arithmetic.denote magnitude) = target) returned) :
    finishSigned returned negative ⦃ result => Meaning (fun output => denote output = target) result ⦄ := by
  cases returned with
  | Err _ => trivial
  | Ok magnitude =>
    obtain ⟨output, called, correct, _, _⟩ := spec_imp_exists (signed_value magnitude negative)
    change (do let result ← Integer.signed magnitude negative; ok (core.result.Result.Ok result))
      ⦃ result => Meaning (fun value => denote value = target) result ⦄
    rw [called, bind_tc_ok, spec_ok]
    exact correct.trans equation

private theorem signed_difference (negative other_negative : Bool) (difference left right : Nat)
    (opposite : negative ≠ other_negative) (equation : difference + right = left) :
    signedNat negative difference = signedNat negative left + signedNat other_negative right := by
  have integer_equation : (difference : ℤ) + (right : ℤ) = (left : ℤ) := by exact_mod_cast equation
  cases negative <;> cases other_negative
  · exact False.elim (opposite rfl)
  · change (difference : ℤ) = (left : ℤ) + -(right : ℤ)
    omega
  · change -(difference : ℤ) = -(left : ℤ) + (right : ℤ)
    omega
  · exact False.elim (opposite rfl)

private theorem subtract_branch_spec {N : Usize} (left right : Integer N)
    (opposite : left.negative ≠ right.negative) :
    (do
      let returned ← free_surface.response.residual.arithmetic.subtract left.magnitude right.magnitude
      finishSigned returned left.negative)
      ⦃ result => Meaning (fun output => denote output = denote left + denote right) result ⦄ := by
  obtain ⟨returned, called, equation⟩ := spec_imp_exists
    (unsigned_subtract_spec left.magnitude right.magnitude)
  rw [called, bind_tc_ok]
  apply finishSigned_spec
  cases returned with
  | Err _ => trivial
  | Ok magnitude =>
    change Navier.SourceProofs.Arithmetic.denote magnitude +
      Navier.SourceProofs.Arithmetic.denote right.magnitude =
        Navier.SourceProofs.Arithmetic.denote left.magnitude at equation
    exact signed_difference left.negative right.negative _ _ _ opposite equation

theorem add_spec {N : Usize} (left right : Integer N) :
    Integer.add left right
      ⦃ returned => Meaning (fun output => denote output = denote left + denote right) returned ⦄ := by
  unfold Integer.add
  by_cases same : left.negative = right.negative
  · rw [if_pos same]
    obtain ⟨returned, called, equation⟩ := spec_imp_exists
      (RegisterOps.add_spec left.magnitude right.magnitude)
    rw [called, bind_tc_ok]
    apply finishSigned_spec
    cases returned with
    | Err _ => trivial
    | Ok magnitude =>
      change Navier.SourceProofs.Arithmetic.denote magnitude =
        Navier.SourceProofs.Arithmetic.denote left.magnitude +
          Navier.SourceProofs.Arithmetic.denote right.magnitude at equation
      change signedNat left.negative (Navier.SourceProofs.Arithmetic.denote magnitude) = _
      rw [equation]
      cases sign : left.negative <;> simp [denote, signedNat, ← same, sign, Nat.cast_add, add_comm]
  · rw [if_neg same]
    obtain ⟨order, called, _⟩ := spec_imp_exists
      (RegisterOps.compare_spec left.magnitude right.magnitude)
    rw [called, bind_tc_ok]
    cases order with
    | lt =>
      change (do
        let returned ← free_surface.response.residual.arithmetic.subtract right.magnitude left.magnitude
        finishSigned returned right.negative)
        ⦃ result => Meaning (fun output => denote output = denote left + denote right) result ⦄
      simpa only [add_comm] using subtract_branch_spec right left (Ne.symm same)
    | eq =>
      change (do
        let returned ← free_surface.response.residual.arithmetic.subtract left.magnitude right.magnitude
        finishSigned returned left.negative)
        ⦃ result => Meaning (fun output => denote output = denote left + denote right) result ⦄
      exact subtract_branch_spec left right same
    | gt =>
      change (do
        let returned ← free_surface.response.residual.arithmetic.subtract left.magnitude right.magnitude
        finishSigned returned left.negative)
        ⦃ result => Meaning (fun output => denote output = denote left + denote right) result ⦄
      exact subtract_branch_spec left right same

theorem add_successful {N : Usize} (left right output : Integer N)
    (called : Integer.add left right = ok (.Ok output)) :
    denote output = denote left + denote right := by
  have result := add_spec left right
  simpa only [called, spec_ok, Meaning] using result

theorem subtract_spec {N : Usize} (left right : Integer N) :
    Integer.subtract left right
      ⦃ returned => Meaning (fun output => denote output = denote left - denote right) returned ⦄ := by
  obtain ⟨negated, called, equation⟩ := spec_imp_exists (negate_value right)
  rw [Integer.subtract, called, bind_tc_ok]
  simpa only [equation, sub_eq_add_neg] using add_spec left negated

theorem subtract_successful {N : Usize} (left right output : Integer N)
    (called : Integer.subtract left right = ok (.Ok output)) :
    denote output = denote left - denote right := by
  have result := subtract_spec left right
  simpa only [called, spec_ok, Meaning] using result

theorem scale_word_spec {N : Usize} (input : Integer N) (factor : U64) :
    Integer.scale_word input factor ⦃ returned =>
      Meaning (fun output => denote output = denote input * (factor.val : ℤ)) returned ⦄ := by
  obtain ⟨returned, called, equation⟩ := spec_imp_exists
    (RegisterOps.mul_word_spec input.magnitude factor)
  rw [Integer.scale_word, called, bind_tc_ok]
  apply finishSigned_spec
  cases returned with
  | Err _ => trivial
  | Ok magnitude =>
    change Navier.SourceProofs.Arithmetic.denote magnitude =
      Navier.SourceProofs.Arithmetic.denote input.magnitude * factor.val at equation
    change signedNat input.negative (Navier.SourceProofs.Arithmetic.denote magnitude) = _
    rw [equation]
    cases sign : input.negative <;> simp [denote, signedNat, sign, Nat.cast_mul]

theorem scale_word_successful {N : Usize} (input output : Integer N) (factor : U64)
    (called : Integer.scale_word input factor = ok (.Ok output)) :
    denote output = denote input * (factor.val : ℤ) := by
  have result := scale_word_spec input factor
  simpa only [called, spec_ok, Meaning] using result

theorem scale_spec {N R : Usize} (O : Usize) (input : Integer N) (factor : reference.Register R) :
    Integer.scale O input factor ⦃ returned => Meaning (fun output =>
      denote output = denote input * (Navier.SourceProofs.Arithmetic.denote factor : ℤ)) returned ⦄ := by
  obtain ⟨returned, called, equation⟩ := spec_imp_exists
    (RegisterProduct.multiply_spec O input.magnitude factor)
  rw [Integer.scale, called, bind_tc_ok]
  apply finishSigned_spec
  cases returned with
  | Err _ => trivial
  | Ok magnitude =>
    change Navier.SourceProofs.Arithmetic.denote magnitude =
      Navier.SourceProofs.Arithmetic.denote input.magnitude *
        Navier.SourceProofs.Arithmetic.denote factor at equation
    change signedNat input.negative (Navier.SourceProofs.Arithmetic.denote magnitude) = _
    rw [equation]
    cases sign : input.negative <;> simp [denote, signedNat, sign, Nat.cast_mul]

theorem scale_successful {N R : Usize} (O : Usize) (input : Integer N)
    (factor : reference.Register R) (output : Integer O)
    (called : Integer.scale O input factor = ok (.Ok output)) :
    denote output = denote input * (Navier.SourceProofs.Arithmetic.denote factor : ℤ) := by
  have result := scale_spec O input factor
  simpa only [called, spec_ok, Meaning] using result

theorem multiply_spec {N R : Usize} (O : Usize) (left : Integer N) (right : Integer R) :
    Integer.multiply O left right
      ⦃ returned => Meaning (fun output => denote output = denote left * denote right) returned ⦄ := by
  obtain ⟨returned, called, equation⟩ := spec_imp_exists
    (RegisterProduct.multiply_spec O left.magnitude right.magnitude)
  rw [Integer.multiply, called, bind_tc_ok]
  apply finishSigned_spec
  cases returned with
  | Err _ => trivial
  | Ok magnitude =>
    change Navier.SourceProofs.Arithmetic.denote magnitude =
      Navier.SourceProofs.Arithmetic.denote left.magnitude *
        Navier.SourceProofs.Arithmetic.denote right.magnitude at equation
    change signedNat (left.negative != right.negative)
      (Navier.SourceProofs.Arithmetic.denote magnitude) = _
    rw [equation]
    cases left_sign : left.negative <;> cases right_sign : right.negative <;>
      simp [denote, signedNat, left_sign, right_sign, Nat.cast_mul]

theorem multiply_successful {N R : Usize} (O : Usize)
    (left : Integer N) (right : Integer R) (output : Integer O)
    (called : Integer.multiply O left right = ok (.Ok output)) :
    denote output = denote left * denote right := by
  have result := multiply_spec O left right
  simpa only [called, spec_ok, Meaning] using result

theorem widen_spec {N : Usize} (O : Usize) (input : Integer N) :
    Integer.widen O input ⦃ returned => Meaning (fun output => denote output = denote input) returned ⦄ := by
  obtain ⟨returned, called, equation⟩ := spec_imp_exists (RegisterProduct.widen_spec O input.magnitude)
  rw [Integer.widen, called, bind_tc_ok]
  apply finishSigned_spec
  cases returned with
  | Err _ => trivial
  | Ok magnitude =>
    change Navier.SourceProofs.Arithmetic.denote magnitude =
        Navier.SourceProofs.Arithmetic.denote input.magnitude ∧ _ at equation
    change signedNat input.negative (Navier.SourceProofs.Arithmetic.denote magnitude) = _
    exact congrArg (signedNat input.negative) equation.1

theorem widen_successful {N : Usize} (O : Usize) (input : Integer N) (output : Integer O)
    (called : Integer.widen O input = ok (.Ok output)) : denote output = denote input := by
  have result := widen_spec O input
  simpa only [called, spec_ok, Meaning] using result

end Navier.FreeSurfaceResponseResidualSource.SignedArithmetic
