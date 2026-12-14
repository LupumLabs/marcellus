import Navier.FreeSurfaceResidualSource.Funs
import Navier.Arithmetic.Addition
import Navier.Arithmetic.Product

/-! Exact denotation of the fixed residual integer kernel. Inner Rust capacity
refusals remain distinct from failure of the outer extracted computation. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Accumulation

namespace Navier.FreeSurface.ResidualArithmetic

abbrev Natural := NavierArithmeticSource.reference.Register 64#usize
abbrev Signed := free_surface.residual.arithmetic.Signed

def natValue (x : Natural) : Nat := Navier.SourceProofs.Arithmetic.denote x
def capacity : Nat := radix ^ 64

theorem source_capacity : radix ^ (64#usize : Std.Usize).val = capacity :=
  congrArg (fun n : Nat => radix ^ n) (show (64#usize : Std.Usize).val = 64 by decide)

def signedValue (x : Signed) : Int :=
  if x.negative then -(natValue x.magnitude : Int) else (natValue x.magnitude : Int)

def Canonical (x : Signed) : Prop := natValue x.magnitude = 0 → x.negative = false

def wordValue (word : Std.U64) : Int :=
  if word.val < 2 ^ 63 then (word.val : Int) else (word.val : Int) - 2 ^ 64

def NaturalReply (reply : core.result.Result Natural Unit) (wanted : Nat) : Prop :=
  match reply with
  | .Ok out => natValue out = wanted
  | .Err _ => capacity ≤ wanted

def SignedReply (reply : core.result.Result Signed Unit) (wanted : Int) : Prop :=
  match reply with
  | .Ok out => Canonical out ∧ signedValue out = wanted
  | .Err _ => capacity ≤ wanted.natAbs

theorem natValue_bound (x : Natural) : natValue x < capacity :=
  Navier.SourceProofs.Arithmetic.denote_bound x

theorem natValue_eq (x : Natural) : natValue x = value x.limbs.val 64 :=
  congrArg (value x.limbs.val) (show (64#usize : Std.Usize).val = 64 by decide)

theorem natural_spec (word : Std.U64) :
    free_surface.residual.arithmetic.natural word ⦃ out => natValue out = word.val ⦄ := by
  let empty := Array.repeat 64#usize 0#u64
  obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
    (Array.update_spec empty 0#usize word (by decide))
  subst updated
  have digits := value_set_weight empty 0#usize word (64#usize : Std.Usize).val
    (by decide) (Nat.le_refl _)
  have zero : value empty.val (64#usize : Std.Usize).val = 0 :=
    Navier.SourceProofs.Tolerance.value_repeat_zero _ (Nat.le_refl _)
  simp only [show (0#usize : Std.Usize).val = 0 by rfl, pow_zero, Nat.mul_one] at digits
  have old_zero : empty.val[0]!.val = 0 := by simp [empty, Array.repeat]
  rw [old_zero, zero] at digits
  unfold free_surface.residual.arithmetic.natural
  change (do
    let limbs ← Array.update empty 0#usize word
    NavierArithmeticSource.reference.Register.from_limbs limbs) ⦃ out => natValue out = word.val ⦄
  rw [update_eq, bind_tc_ok]
  rw [Navier.SourceProofs.Arithmetic.from_limbs_spec]
  simp only [spec_ok]
  change value (empty.set 0#usize word).val (64#usize : Std.Usize).val = word.val
  exact (Nat.add_zero _).symm.trans (digits.trans (Nat.zero_add _))

theorem compare_body_eq (a b : Natural) (index : Std.Usize) :
    free_surface.residual.arithmetic.compare_loop.body a b index =
      NavierArithmeticSource.reference.Register.compare_loop.body a b index := by
  unfold free_surface.residual.arithmetic.compare_loop.body
    NavierArithmeticSource.reference.Register.compare_loop.body
  simp only [NavierArithmeticSource.reference.Register.impl.limbs, bind_tc_ok]
  by_cases nonzero : index != 0#usize
  · rw [if_pos nonzero, if_pos nonzero]
    cases next_eq : index - 1#usize with
    | fail error => rfl
    | div => rfl
    | ok next =>
      simp only [bind_tc_ok]
      cases a_eq : Array.index_usize a.limbs next with
      | fail error => rfl
      | div => rfl
      | ok first =>
        simp only [bind_tc_ok]
        cases b_eq : Array.index_usize b.limbs next with
        | fail error => rfl
        | div => rfl
        | ok second => rfl
  · rw [if_neg nonzero, if_neg nonzero]

theorem compare_spec (a b : Natural) :
    free_surface.residual.arithmetic.compare a b ⦃ order =>
      Ordered (natValue a) (natValue b) order ⦄ := by
  have body_eq :
      (fun index => free_surface.residual.arithmetic.compare_loop.body a b index) =
        (fun index => NavierArithmeticSource.reference.Register.compare_loop.body a b index) :=
    funext (compare_body_eq a b)
  have called_eq : free_surface.residual.arithmetic.compare a b =
      NavierArithmeticSource.reference.Register.compare a b := by
    unfold free_surface.residual.arithmetic.compare
      free_surface.residual.arithmetic.compare_loop
      NavierArithmeticSource.reference.Register.compare
      NavierArithmeticSource.reference.Register.compare_loop
    rw [body_eq, free_surface.residual.arithmetic.LIMBS]
  rw [called_eq]
  exact Navier.SourceProofs.Arithmetic.compare_spec a b

private theorem no_carry_value (low bound wanted : Nat)
    (arithmetic : low + false.toNat * bound = wanted) : low = wanted := by
  simpa only [Bool.toNat_false, zero_mul, Nat.add_zero] using arithmetic

private theorem carry_refusal (low bound wanted : Nat)
    (arithmetic : low + true.toNat * bound = wanted) : bound ≤ wanted := by
  simp only [Bool.toNat_true, one_mul] at arithmetic
  omega

private theorem zero_high_value (low high bound wanted : Nat)
    (arithmetic : low + high * bound = wanted) (zero : high = 0) : low = wanted := by
  simpa only [zero, zero_mul, Nat.add_zero] using arithmetic

private theorem high_refusal (low high bound wanted : Nat)
    (arithmetic : low + high * bound = wanted) (positive : 0 < high) : bound ≤ wanted := by
  nlinarith only [arithmetic, Nat.mul_le_mul_right bound positive]

theorem add_spec (a b : Natural) :
    free_surface.residual.arithmetic.add a b ⦃ reply =>
      NaturalReply reply (natValue a + natValue b) ⦄ := by
  obtain ⟨⟨carry, out⟩, called, arithmetic⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.overflowing_add_spec a b)
  simp only [free_surface.residual.arithmetic.add,
    Navier.SourceProofs.Arithmetic.clone_spec a, called, bind_tc_ok]
  rw [source_capacity] at arithmetic
  change natValue out + carry.toNat * capacity = natValue a + natValue b at arithmetic
  cases carry
  · change natValue out = natValue a + natValue b
    exact no_carry_value _ _ _ arithmetic
  · change capacity ≤ natValue a + natValue b
    exact carry_refusal _ _ _ arithmetic

theorem mul_word_spec (a : Natural) (word : Std.U64) :
    free_surface.residual.arithmetic.mul_word a word ⦃ reply =>
      NaturalReply reply (natValue a * word.val) ⦄ := by
  obtain ⟨⟨out, carry⟩, called, arithmetic⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.mul_word_spec a word)
  simp only [free_surface.residual.arithmetic.mul_word, called, bind_tc_ok]
  rw [source_capacity] at arithmetic
  change natValue out + carry.val * capacity = natValue a * word.val at arithmetic
  change (if carry = 0#u64 then ok (core.result.Result.Ok out)
    else ok (core.result.Result.Err ())) ⦃ reply => NaturalReply reply (natValue a * word.val) ⦄
  by_cases zero : carry = 0#u64
  · rw [if_pos zero]
    change natValue out = natValue a * word.val
    exact zero_high_value _ _ _ _ arithmetic (by scalar_tac)
  · rw [if_neg zero]
    change capacity ≤ natValue a * word.val
    have positive : 0 < carry.val := by scalar_tac
    exact high_refusal _ _ _ _ arithmetic positive

set_option backward.isDefEq.respectTransparency false in
theorem subtract_loop_spec (a b : Natural) (initial : Array Std.U64 64#usize) :
    free_surface.residual.arithmetic.subtract_loop a b initial false 0#usize ⦃ returned =>
      value returned.1.val 64 + natValue b =
        natValue a + returned.2.toNat * capacity ⦄ := by
  unfold free_surface.residual.arithmetic.subtract_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, index) => 64 - index.val)
    (inv := fun (words, borrow, index) => index.val ≤ 64 ∧
      value words.val index.val + value b.limbs.val index.val =
        value a.limbs.val index.val + borrow.toNat * radix ^ index.val)
    (post := fun returned => value returned.1.val 64 + natValue b =
      natValue a + returned.2.toNat * capacity)
    (body := fun (words, borrow, index) =>
      free_surface.residual.arithmetic.subtract_loop.body a b words borrow index)
    (x := (initial, false, 0#usize))
  · rintro ⟨words, borrow, index⟩ ⟨bound, arithmetic⟩
    dsimp only
    by_cases inside : index.val < 64
    · have admitted : index < free_surface.residual.arithmetic.LIMBS := by
        rw [free_surface.residual.arithmetic.LIMBS]
        scalar_tac
      obtain ⟨first, first_read, first_value⟩ := spec_imp_exists
        (Array.index_usize_spec a.limbs index (by simpa using inside))
      obtain ⟨second, second_read, second_value⟩ := spec_imp_exists
        (Array.index_usize_spec b.limbs index (by simpa using inside))
      have first_digit : a.limbs.val[index.val]!.val = first.val := by
        have within : index.val < a.limbs.val.length := by simpa using inside
        simp only [getElem!_pos a.limbs.val index.val within, first_value]
      have second_digit : b.limbs.val[index.val]!.val = second.val := by
        have within : index.val < b.limbs.val.length := by simpa using inside
        simp only [getElem!_pos b.limbs.val index.val within, second_value]
      rcases first_eq : core.num.U64.overflowing_sub first second with ⟨difference, underflow⟩
      rcases second_eq : core.num.U64.overflowing_sub difference
        (core.convert.num.FromU64Bool.from borrow) with ⟨output, underflow1⟩
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec words index output (by simpa using inside))
      subst updated
      obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have body_eq :
          free_surface.residual.arithmetic.subtract_loop.body a b words borrow index =
            ok (.cont (words.set index output, underflow || underflow1, next)) := by
        unfold free_surface.residual.arithmetic.subtract_loop.body
        simp only [if_pos admitted, reference.Register.impl.limbs,
          NavierArithmeticSource.reference.Register.impl.limbs, bind_tc_ok,
          first_read, second_read]
        simp! only [lift, bind_tc_ok, first_eq, second_eq]
        rw [update_eq, bind_tc_ok]
        cases underflow <;> simp [advanced]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      have digit_eq : output.val + second.val + borrow.toNat =
          first.val + (underflow || underflow1).toNat * radix := by
        simpa only [first_eq, second_eq] using subtract_digit first second borrow
      rw [next_count, value_set_next _ _ _ (by simpa using inside),
        value_succ, value_succ, first_digit, second_digit, pow_succ]
      have scaled := congrArg (fun n => n * radix ^ index.val) digit_eq
      nlinarith only [arithmetic, scaled]
    · have finished : ¬index < free_surface.residual.arithmetic.LIMBS := by
        rw [free_surface.residual.arithmetic.LIMBS]
        scalar_tac
      have final_count : index.val = 64 := by omega
      simp only [free_surface.residual.arithmetic.subtract_loop.body, if_neg finished, spec_ok]
      rw [final_count] at arithmetic
      simpa only [natValue_eq, capacity] using arithmetic
  · simp [value_zero]

private theorem no_borrow_value (low larger smaller bound : Nat)
    (arithmetic : low + smaller = larger + false.toNat * bound) : low + smaller = larger := by
  simpa only [Bool.toNat_false, zero_mul, Nat.add_zero] using arithmetic

private theorem borrow_refusal (low larger smaller bound : Nat) (bounded : low < bound)
    (arithmetic : low + smaller = larger + true.toNat * bound) : larger < smaller := by
  simp only [Bool.toNat_true, one_mul] at arithmetic
  omega

set_option backward.isDefEq.respectTransparency false in
theorem subtract_spec (a b : Natural) :
    free_surface.residual.arithmetic.subtract a b ⦃ reply =>
      match reply with
      | .Ok out => natValue out + natValue b = natValue a
      | .Err _ => natValue a < natValue b ⦄ := by
  obtain ⟨⟨words, borrow⟩, called, arithmetic⟩ := spec_imp_exists
    (subtract_loop_spec a b (Array.repeat 64#usize 0#u64))
  have bound : value words.val 64 < capacity := value_bound _ _
  unfold free_surface.residual.arithmetic.subtract
  dsimp only
  rw [called, bind_tc_ok]
  cases borrow
  · change natValue (⟨words⟩ : Natural) + natValue b = natValue a
    simpa only [natValue_eq] using no_borrow_value _ _ _ _ arithmetic
  · change natValue a < natValue b
    exact borrow_refusal _ _ _ _ bound arithmetic

theorem signed_clone_spec (x : Signed) :
    free_surface.residual.arithmetic.Signed.Insts.CoreCloneClone.clone x = ok x := by
  simp only [free_surface.residual.arithmetic.Signed.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneBool.clone, lift, bind_tc_ok,
    Navier.SourceProofs.Arithmetic.clone_spec]

theorem positive_spec (a : Natural) :
    free_surface.residual.arithmetic.Signed.positive a ⦃ out =>
      Canonical out ∧ signedValue out = (natValue a : Int) ⦄ := by
  simp [free_surface.residual.arithmetic.Signed.positive, Canonical, signedValue, spec_ok]

theorem from_word_spec (word : Std.U64) :
    free_surface.residual.arithmetic.Signed.from_word word ⦃ out =>
      Canonical out ∧ signedValue out = wordValue word ⦄ := by
  obtain ⟨high, shift, shifted, _⟩ := spec_imp_exists
    (Std.U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide))
  have high_value : high.val = word.val / 2 ^ 63 := by
    simpa only [show (63#i32).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow] using shifted
  have word_bound : word.val < 2 ^ 64 := word.bv.isLt
  unfold free_surface.residual.arithmetic.Signed.from_word
  rw [shift, bind_tc_ok]
  by_cases clear : high = 0#u64
  · have small : word.val < 2 ^ 63 := by
      have zero : high.val = 0 := by scalar_tac
      rw [zero] at high_value
      have := Nat.div_eq_zero_iff.mp high_value.symm
      omega
    obtain ⟨magnitude, natural_eq, natural_value⟩ := spec_imp_exists (natural_spec word)
    rw [if_pos clear, natural_eq, bind_tc_ok]
    simpa only [wordValue, if_pos small, natural_value] using positive_spec magnitude
  · have large : 2 ^ 63 ≤ word.val := by
      by_contra h
      have zero : high.val = 0 := by rw [high_value]; exact Nat.div_eq_of_lt (by omega)
      have same : high = 0#u64 := by scalar_tac
      exact clear same
    have complement : (~~~word).val = 2 ^ 64 - 1 - word.val := by
      change (~~~word.bv).toNat = _
      exact BitVec.toNat_not
    obtain ⟨absolute, added, sum⟩ := spec_imp_exists
      (Std.U64.add_spec (x := ~~~word) (y := 1#u64) (by scalar_tac))
    have absolute_value : absolute.val = 2 ^ 64 - word.val := by
      have one : (1#u64).val = 1 := rfl
      rw [one, complement] at sum
      omega
    obtain ⟨magnitude, natural_eq, natural_value⟩ := spec_imp_exists (natural_spec absolute)
    simp only [if_neg clear, lift, bind_tc_ok, added, natural_eq, spec_ok]
    constructor
    · intro zero
      change natValue magnitude = 0 at zero
      omega
    · simp only [signedValue, ↓reduceIte, natural_value, wordValue,
        if_neg (by omega : ¬word.val < 2 ^ 63), absolute_value]
      rw [Int.natCast_sub (by omega)]
      norm_num

theorem magnitude_spec (x : Signed) :
    free_surface.residual.arithmetic.Signed.impl.magnitude x = ok x.magnitude := rfl

theorem is_negative_spec (x : Signed) :
    free_surface.residual.arithmetic.Signed.is_negative x = ok x.negative := rfl

theorem negate_spec (x : Signed) :
    free_surface.residual.arithmetic.Signed.negate x ⦃ out =>
      Canonical out ∧ signedValue out = -signedValue x ⦄ := by
  obtain ⟨zero, called, correct⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.is_zero_spec x.magnitude)
  change zero = true ↔ natValue x.magnitude = 0 at correct
  simp only [free_surface.residual.arithmetic.Signed.negate,
    Navier.SourceProofs.Arithmetic.clone_spec, called, bind_tc_ok]
  cases sign_eq : x.negative <;> cases zero <;>
    simp_all [Canonical, signedValue]

private def normalized (negative : Bool) (magnitude : Natural) (zero : Bool) : Signed :=
  ⟨negative && !zero, magnitude⟩

private theorem normalized_canonical (negative : Bool) (magnitude : Natural) (zero : Bool)
    (correct : zero = true ↔ natValue magnitude = 0) :
    Canonical (normalized negative magnitude zero) := by
  cases negative <;> cases zero <;> simp_all [Canonical, normalized]

private theorem normalized_value (negative : Bool) (magnitude : Natural) (zero : Bool)
    (correct : zero = true ↔ natValue magnitude = 0) :
    signedValue (normalized negative magnitude zero) =
      if negative then -(natValue magnitude : Int) else (natValue magnitude : Int) := by
  cases negative <;> cases zero <;> simp_all [normalized, signedValue]

theorem signedValue_abs (x : Signed) : (signedValue x).natAbs = natValue x.magnitude := by
  unfold signedValue
  split
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
  · exact Int.natAbs_natCast _

private def withSign (negative : Bool) (magnitude : Nat) : Int :=
  if negative then -(magnitude : Int) else (magnitude : Int)

private theorem withSign_sum (negative : Bool) (a b : Nat) :
    withSign negative (a + b) = withSign negative a + withSign negative b := by
  cases negative with
  | false => simp [withSign, Nat.cast_add]
  | true => simp [withSign, Nat.cast_add]; omega

private theorem withSign_product (negative : Bool) (a b : Nat) :
    withSign negative (a * b) = withSign negative a * (b : Int) := by
  cases negative <;> simp [withSign, Nat.cast_mul]

private theorem withSign_abs (negative : Bool) (a : Nat) :
    (withSign negative a).natAbs = a := by
  cases negative <;> simp [withSign]

private theorem withSign_difference (negative other : Bool) (a b c : Nat)
    (different : negative ≠ other) (difference : c + b = a) :
    withSign negative c = withSign negative a + withSign other b := by
  cases negative <;> cases other <;> simp_all [withSign] <;> omega

theorem signed_add_spec (x y : Signed) :
    free_surface.residual.arithmetic.Signed.add x y ⦃ reply =>
      SignedReply reply (signedValue x + signedValue y) ⦄ := by
  by_cases same : x.negative = y.negative
  · obtain ⟨reply, called, meaning⟩ := spec_imp_exists (add_spec x.magnitude y.magnitude)
    cases reply with
    | Err error =>
      cases error
      have actual : free_surface.residual.arithmetic.Signed.add x y = ok (.Err ()) := by
        simp! [free_surface.residual.arithmetic.Signed.add, same, called,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
      rw [actual]
      change capacity ≤ (signedValue x + signedValue y).natAbs
      have absolute : (signedValue x + signedValue y).natAbs =
          natValue x.magnitude + natValue y.magnitude := by
        change (withSign x.negative (natValue x.magnitude) +
          withSign y.negative (natValue y.magnitude)).natAbs = _
        rw [← same, ← withSign_sum, withSign_abs]
      rw [absolute]
      exact meaning
    | Ok magnitude =>
      change natValue magnitude = natValue x.magnitude + natValue y.magnitude at meaning
      obtain ⟨zero, zero_call, correct⟩ := spec_imp_exists
        (Navier.SourceProofs.Arithmetic.is_zero_spec magnitude)
      change zero = true ↔ natValue magnitude = 0 at correct
      have actual : free_surface.residual.arithmetic.Signed.add x y =
          ok (.Ok (normalized x.negative magnitude zero)) := by
        unfold free_surface.residual.arithmetic.Signed.add
        rw [if_pos same, called, bind_tc_ok]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, zero_call]
        cases flag : x.negative <;> cases zero <;> rfl
      rw [actual]
      change Canonical (normalized x.negative magnitude zero) ∧
        signedValue (normalized x.negative magnitude zero) = signedValue x + signedValue y
      refine ⟨normalized_canonical _ _ _ correct, ?_⟩
      rw [normalized_value _ _ _ correct, meaning]
      change withSign x.negative (natValue x.magnitude + natValue y.magnitude) =
        withSign x.negative (natValue x.magnitude) + withSign y.negative (natValue y.magnitude)
      rw [← same, withSign_sum]
  · obtain ⟨order, compare_call, order_meaning⟩ := spec_imp_exists (compare_spec x.magnitude y.magnitude)
    by_cases smaller : order = .lt
    · subst order
      change natValue x.magnitude < natValue y.magnitude at order_meaning
      obtain ⟨reply, called, meaning⟩ := spec_imp_exists (subtract_spec y.magnitude x.magnitude)
      cases reply with
      | Err error =>
        exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_lt order_meaning)) meaning)
      | Ok magnitude =>
        change natValue magnitude + natValue x.magnitude = natValue y.magnitude at meaning
        obtain ⟨zero, zero_call, correct⟩ := spec_imp_exists
          (Navier.SourceProofs.Arithmetic.is_zero_spec magnitude)
        change zero = true ↔ natValue magnitude = 0 at correct
        have actual : free_surface.residual.arithmetic.Signed.add x y =
            ok (.Ok (normalized y.negative magnitude zero)) := by
          unfold free_surface.residual.arithmetic.Signed.add
          rw [if_neg same, compare_call, bind_tc_ok]
          dsimp only
          rw [called, bind_tc_ok]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, zero_call]
          cases flag : y.negative <;> cases zero <;> rfl
        rw [actual]
        change Canonical (normalized y.negative magnitude zero) ∧
          signedValue (normalized y.negative magnitude zero) = signedValue x + signedValue y
        refine ⟨normalized_canonical _ _ _ correct, ?_⟩
        rw [normalized_value _ _ _ correct]
        change withSign y.negative (natValue magnitude) =
          withSign x.negative (natValue x.magnitude) + withSign y.negative (natValue y.magnitude)
        exact (withSign_difference y.negative x.negative _ _ _ (Ne.symm same) meaning).trans
          (Int.add_comm _ _)
    · have ordered : natValue y.magnitude ≤ natValue x.magnitude := by
        cases order with
        | lt => exact False.elim (smaller rfl)
        | eq => exact Nat.le_of_eq order_meaning.symm
        | gt => exact Nat.le_of_lt order_meaning
      obtain ⟨reply, called, meaning⟩ := spec_imp_exists (subtract_spec x.magnitude y.magnitude)
      cases reply with
      | Err error => exact False.elim ((Nat.not_lt_of_ge ordered) meaning)
      | Ok magnitude =>
        change natValue magnitude + natValue y.magnitude = natValue x.magnitude at meaning
        obtain ⟨zero, zero_call, correct⟩ := spec_imp_exists
          (Navier.SourceProofs.Arithmetic.is_zero_spec magnitude)
        change zero = true ↔ natValue magnitude = 0 at correct
        have actual : free_surface.residual.arithmetic.Signed.add x y =
            ok (.Ok (normalized x.negative magnitude zero)) := by
          cases order with
          | lt => exact False.elim (smaller rfl)
          | eq =>
            unfold free_surface.residual.arithmetic.Signed.add
            rw [if_neg same, compare_call, bind_tc_ok]
            dsimp only
            rw [called, bind_tc_ok]
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, zero_call]
            cases flag : x.negative <;> cases zero <;> rfl
          | gt =>
            unfold free_surface.residual.arithmetic.Signed.add
            rw [if_neg same, compare_call, bind_tc_ok]
            dsimp only
            rw [called, bind_tc_ok]
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, zero_call]
            cases flag : x.negative <;> cases zero <;> rfl
        rw [actual]
        change Canonical (normalized x.negative magnitude zero) ∧
          signedValue (normalized x.negative magnitude zero) = signedValue x + signedValue y
        refine ⟨normalized_canonical _ _ _ correct, ?_⟩
        rw [normalized_value _ _ _ correct]
        exact withSign_difference x.negative y.negative _ _ _ same meaning

theorem signed_subtract_spec (x y : Signed) :
    free_surface.residual.arithmetic.Signed.subtract x y ⦃ reply =>
      SignedReply reply (signedValue x - signedValue y) ⦄ := by
  obtain ⟨negative, negative_call, _, negative_value⟩ := spec_imp_exists (negate_spec y)
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (signed_add_spec x negative)
  rw [free_surface.residual.arithmetic.Signed.subtract, negative_call, bind_tc_ok, called]
  simpa only [spec_ok, negative_value, sub_eq_add_neg] using meaning

theorem signed_scale_word_spec (x : Signed) (word : Std.U64) :
    free_surface.residual.arithmetic.Signed.scale_word x word ⦃ reply =>
      SignedReply reply (signedValue x * (word.val : Int)) ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (mul_word_spec x.magnitude word)
  cases reply with
  | Err error =>
    cases error
    change capacity ≤ natValue x.magnitude * word.val at meaning
    have actual : free_surface.residual.arithmetic.Signed.scale_word x word = ok (.Err ()) := by
      simp! [free_surface.residual.arithmetic.Signed.scale_word, called,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
    rw [actual]
    change capacity ≤ (signedValue x * (word.val : Int)).natAbs
    simpa only [Int.natAbs_mul, signedValue_abs, Int.natAbs_natCast] using meaning
  | Ok magnitude =>
    change natValue magnitude = natValue x.magnitude * word.val at meaning
    obtain ⟨zero, zero_call, correct⟩ := spec_imp_exists
      (Navier.SourceProofs.Arithmetic.is_zero_spec magnitude)
    change zero = true ↔ natValue magnitude = 0 at correct
    have actual : free_surface.residual.arithmetic.Signed.scale_word x word =
        ok (.Ok (normalized x.negative magnitude zero)) := by
      cases flag : x.negative <;>
        simp [free_surface.residual.arithmetic.Signed.scale_word, called,
          core.result.Result.Insts.CoreOpsTry.branch, zero_call, normalized, flag]
    rw [actual]
    change Canonical (normalized x.negative magnitude zero) ∧
      signedValue (normalized x.negative magnitude zero) = signedValue x * (word.val : Int)
    refine ⟨normalized_canonical _ _ _ correct, ?_⟩
    rw [normalized_value _ _ _ correct, meaning]
    change withSign x.negative (natValue x.magnitude * word.val) =
      withSign x.negative (natValue x.magnitude) * (word.val : Int)
    exact withSign_product _ _ _

/-- A digit with its source array bound present in the type. -/
def arrayLimb {N : Std.Usize} (words : Array Std.U64 N) (index : Fin N.val) : Std.U64 :=
  words.val[index.val]'(by rw [words.property]; exact index.isLt)

/-- The words beyond this threshold are still the initial zero words. -/
def ZeroSuffix {N : Std.Usize} (words : Array Std.U64 N) (start : Nat) : Prop :=
  ∀ index : Fin N.val, start ≤ index.val → arrayLimb words index = 0#u64

theorem array_limb_read {N : Std.Usize} (words : Array Std.U64 N) (index : Std.Usize)
    (inside : index.val < N.val) :
    Array.index_usize words index = ok (arrayLimb words ⟨index.val, inside⟩) := by
  obtain ⟨read, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec words index (by simpa using inside))
  have exact_word : read = arrayLimb words ⟨index.val, inside⟩ := same
  simpa only [exact_word] using called

theorem array_limb_set_ne {N : Std.Usize} (words : Array Std.U64 N) (index : Std.Usize)
    (replacement : Std.U64) (position : Fin N.val) (distinct : index.val ≠ position.val) :
    arrayLimb (words.set index replacement) position = arrayLimb words position := by
  have before : position.val < words.val.length := by rw [words.property]; exact position.isLt
  have after : position.val < (words.set index replacement).val.length := by
    rw [(words.set index replacement).property]
    exact position.isLt
  have same := Array.getElem!_Nat_set_ne words index position.val replacement distinct
  simpa only [Array.getElem!_Nat_eq, getElem!_pos words.val position.val before,
    getElem!_pos (words.set index replacement).val position.val after, arrayLimb] using same

theorem array_set_value {N : Std.Usize} (words : Array Std.U64 N) (index : Std.Usize)
    (replacement : Std.U64) (inside : index.val < N.val) :
    value (words.set index replacement).val N.val +
      (arrayLimb words ⟨index.val, inside⟩).val * radix ^ index.val =
    value words.val N.val + replacement.val * radix ^ index.val := by
  have within : index.val < words.val.length := by rw [words.property]; exact inside
  simpa only [getElem!_pos words.val index.val within, arrayLimb] using
    (value_set_weight words index replacement N.val inside (Nat.le_refl _))

theorem array_value_succ {N : Std.Usize} (words : Array Std.U64 N) (index : Fin N.val) :
    value words.val (index.val + 1) = value words.val index.val +
      (arrayLimb words index).val * radix ^ index.val := by
  have within : index.val < words.val.length := by rw [words.property]; exact index.isLt
  simp only [value_succ, getElem!_pos words.val index.val within, arrayLimb]

theorem zero_suffix_set_before {N : Std.Usize} (words : Array Std.U64 N) (start : Nat)
    (zero : ZeroSuffix words start) (index : Std.Usize) (replacement : Std.U64)
    (before : index.val < start) : ZeroSuffix (words.set index replacement) start := by
  intro position after
  rw [array_limb_set_ne words index replacement position (by omega)]
  exact zero position after

theorem zero_suffix_set_next {N : Std.Usize} (words : Array Std.U64 N)
    (index : Std.Usize) (replacement : Std.U64) (zero : ZeroSuffix words index.val) :
    ZeroSuffix (words.set index replacement) (index.val + 1) := by
  intro position after
  rw [array_limb_set_ne words index replacement position (by omega)]
  exact zero position (by omega)

theorem zero_suffix_repeat {N : Std.Usize} : ZeroSuffix (Array.repeat N 0#u64) 0 := by
  intro position _
  simp [arrayLimb, Array.repeat]

theorem multiply_accumulate_bound (a b stored carry : Nat)
    (a_bound : a < radix) (b_bound : b < radix)
    (stored_bound : stored < radix) (carry_bound : carry < radix) :
    a * b + stored + carry < radix * radix := by
  have product_bound := Nat.mul_le_mul (show a ≤ radix - 1 by omega)
    (show b ≤ radix - 1 by omega)
  have stored_upper : stored ≤ radix - 1 := by omega
  have carry_upper : carry ≤ radix - 1 := by omega
  have predecessor : radix - 1 + 1 = radix := by decide
  nlinarith

/-- The actual three-addend u128 expression and its source shift keep one exact
base-2^64 digit and a carry which again fits one limb. -/
theorem multiply_accumulate_digit (first second stored : Std.U64) (carry : Std.U128)
    (small_carry : carry.val < radix) :
    ∃ wide next,
      (do
        let product ← core.convert.num.FromU128U64.from first *
          core.convert.num.FromU128U64.from second
        let subtotal ← product + core.convert.num.FromU128U64.from stored
        subtotal + carry) = ok wide ∧
      wide >>> 64#i32 = ok next ∧
      (UScalar.cast .U64 wide).val + next.val * radix =
        first.val * second.val + stored.val + carry.val ∧
      next.val < radix := by
  have bounded := multiply_accumulate_bound first.val second.val stored.val carry.val
    first.bv.isLt second.bv.isLt stored.bv.isLt small_carry
  have wide_bound : first.val * second.val + stored.val + carry.val < 2 ^ 128 := by
    simpa only [radix, ← pow_add] using bounded
  obtain ⟨product, product_eq, product_value⟩ := spec_imp_exists
    (Std.U128.mul_spec (x := core.convert.num.FromU128U64.from first)
      (y := core.convert.num.FromU128U64.from second) (by
        simp only [core.convert.num.FromU128U64.from_val_eq]
        scalar_tac))
  have product_nat : product.val = first.val * second.val := by
    simpa only [core.convert.num.FromU128U64.from_val_eq] using product_value
  obtain ⟨subtotal, subtotal_eq, subtotal_value⟩ := spec_imp_exists
    (Std.U128.add_spec (x := product) (y := core.convert.num.FromU128U64.from stored)
      (by simp only [core.convert.num.FromU128U64.from_val_eq]; scalar_tac))
  have subtotal_nat : subtotal.val = first.val * second.val + stored.val := by
    simpa only [core.convert.num.FromU128U64.from_val_eq, product_nat] using subtotal_value
  obtain ⟨wide, wide_eq, wide_value⟩ := spec_imp_exists
    (Std.U128.add_spec (x := subtotal) (y := carry) (by scalar_tac))
  obtain ⟨next, next_eq, next_value, _⟩ := spec_imp_exists
    (Std.U128.ShiftRight_IScalar_spec wide 64#i32 (by decide) (by decide))
  have next_nat : next.val = wide.val / radix := by
    simpa [Nat.shiftRight_eq_div_pow, radix] using next_value
  have low_nat : (UScalar.cast .U64 wide).val = wide.val % radix := by
    simp [UScalar.cast_val_eq, radix]
  refine ⟨wide, next, ?_, next_eq, ?_, ?_⟩
  · simp only [product_eq, bind_tc_ok, subtotal_eq, wide_eq]
  · rw [low_nat, next_nat, Nat.mul_comm (wide.val / radix), Nat.mod_add_div,
      wide_value, subtotal_nat]
  · rw [next_nat]
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < radix)).mpr
    simpa only [wide_value, subtotal_nat] using bounded


set_option backward.isDefEq.respectTransparency false in
theorem multiply_inner_spec (left right : Natural)
    (initial : Array Std.U64 128#usize) (first : Std.Usize) (first_bound : first.val < 64)
    (initial_zero : ZeroSuffix initial (first.val + 64)) :
    free_surface.residual.arithmetic.multiply_loop0_loop0 left right initial first 0#u128 0#usize
      ⦃ returned =>
      value returned.1.val 128 + returned.2.val * radix ^ (first.val + 64) =
        value initial.val 128 +
          (arrayLimb left.limbs ⟨first.val, first_bound⟩).val * natValue right * radix ^ first.val ∧
      returned.2.val < radix ∧ ZeroSuffix returned.1 (first.val + 64) ⦄ := by
  unfold free_surface.residual.arithmetic.multiply_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, _, second) => 64 - second.val)
    (inv := fun (words, carry, second) => second.val ≤ 64 ∧
      value words.val 128 + carry.val * radix ^ (first.val + second.val) =
        value initial.val 128 +
          (arrayLimb left.limbs ⟨first.val, first_bound⟩).val *
            value right.limbs.val second.val * radix ^ first.val ∧
      carry.val < radix ∧ ZeroSuffix words (first.val + 64))
    (post := fun returned =>
      value returned.1.val 128 + returned.2.val * radix ^ (first.val + 64) =
        value initial.val 128 +
          (arrayLimb left.limbs ⟨first.val, first_bound⟩).val * natValue right * radix ^ first.val ∧
      returned.2.val < radix ∧ ZeroSuffix returned.1 (first.val + 64))
    (body := fun (words, carry, second) =>
      free_surface.residual.arithmetic.multiply_loop0_loop0.body left right first words carry second)
    (x := (initial, 0#u128, 0#usize))
  · rintro ⟨words, carry, second⟩ ⟨second_bound, arithmetic, small_carry, high_zero⟩
    dsimp only
    by_cases inside : second.val < 64
    · have admitted : second < free_surface.residual.arithmetic.LIMBS := by
        rw [free_surface.residual.arithmetic.LIMBS]
        scalar_tac
      have first_read := array_limb_read left.limbs first first_bound
      have second_read := array_limb_read right.limbs second inside
      obtain ⟨position, position_eq, position_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := first) (y := second) (by scalar_tac))
      have position_count : position.val = first.val + second.val := by scalar_tac
      have position_bound : position.val < 128 := by omega
      have stored_read := array_limb_read words position position_bound
      obtain ⟨wide, next_carry, wide_eq, carry_eq, exact_digit, next_small⟩ :=
        multiply_accumulate_digit
          (arrayLimb left.limbs ⟨first.val, first_bound⟩)
          (arrayLimb right.limbs ⟨second.val, inside⟩)
          (arrayLimb words ⟨position.val, position_bound⟩) carry small_carry
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec words position (UScalar.cast .U64 wide) (by scalar_tac))
      subst updated
      obtain ⟨next, advance_eq, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := second) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = second.val + 1 := by scalar_tac
      have body_eq :
          free_surface.residual.arithmetic.multiply_loop0_loop0.body left right first words carry second =
            ok (.cont (words.set position (UScalar.cast .U64 wide), next_carry, next)) := by
        unfold free_surface.residual.arithmetic.multiply_loop0_loop0.body
        simp only [if_pos admitted, NavierArithmeticSource.reference.Register.impl.limbs,
          first_read, second_read, position_eq, stored_read, bind_tc_ok, lift]
        rw [← bind_assoc_eq] at wide_eq
        rw [← bind_assoc_eq, ← bind_assoc_eq, wide_eq, bind_tc_ok]
        simp only [update_eq, carry_eq, advance_eq, bind_tc_ok]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_, next_small, ?_⟩, by omega⟩
      · have updated_value := array_set_value words position (UScalar.cast .U64 wide) position_bound
        simp only [show (128#usize : Std.Usize).val = 128 by scalar_tac] at updated_value
        have scaled := congrArg (fun number => number * radix ^ position.val) exact_digit
        have shifted_power : radix ^ position.val = radix ^ first.val * radix ^ second.val := by
          rw [position_count, pow_add]
        rw [shifted_power] at updated_value scaled
        rw [pow_add] at arithmetic
        rw [next_count, pow_add, pow_succ, array_value_succ right.limbs ⟨second.val, inside⟩]
        nlinarith only [updated_value, scaled, arithmetic]
      · exact zero_suffix_set_before words (first.val + 64) high_zero position
          (UScalar.cast .U64 wide) (by omega)
    · have finished : ¬second < free_surface.residual.arithmetic.LIMBS := by
        rw [free_surface.residual.arithmetic.LIMBS]
        scalar_tac
      have final_count : second.val = 64 := by omega
      simp only [free_surface.residual.arithmetic.multiply_loop0_loop0.body, if_neg finished, spec_ok]
      exact ⟨by simpa [final_count, natValue, Navier.SourceProofs.Arithmetic.denote] using arithmetic,
        small_carry, high_zero⟩
  · refine ⟨by scalar_tac, ?_, by simp [radix], initial_zero⟩
    simp [value_zero]

theorem store_carry_value {N : Std.Usize} (digits : Array Std.U64 N) (carry : Std.U128)
    (position : Std.Usize) (position_bound : position.val < N.val)
    (fresh : arrayLimb digits ⟨position.val, position_bound⟩ = 0#u64)
    (small : carry.val < radix) :
    value (digits.set position (UScalar.cast .U64 carry)).val N.val =
      value digits.val N.val + carry.val * radix ^ position.val := by
  have cast_value : (UScalar.cast .U64 carry).val = carry.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    exact small
  have updated := array_set_value digits position (UScalar.cast .U64 carry) position_bound
  rw [fresh] at updated
  simpa only [show (0#u64 : Std.U64).val = 0 by rfl, Nat.zero_mul,
    Nat.add_zero, cast_value] using updated

set_option backward.isDefEq.respectTransparency false in
theorem multiply_outer_spec (left right : Natural)
    (initial : Array Std.U64 128#usize) (start : Std.Usize) (start_bound : start.val ≤ 64)
    (initial_exact : value initial.val 128 = natValue right * value left.limbs.val start.val)
    (initial_zero : ZeroSuffix initial (start.val + 64)) :
    free_surface.residual.arithmetic.multiply_loop0 left right initial start ⦃ out =>
      value out.val 128 = natValue left * natValue right ⦄ := by
  unfold free_surface.residual.arithmetic.multiply_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, first) => 64 - first.val)
    (inv := fun (words, first) => first.val ≤ 64 ∧
      value words.val 128 = natValue right * value left.limbs.val first.val ∧
      ZeroSuffix words (first.val + 64))
    (post := fun out => value out.val 128 = natValue left * natValue right)
    (body := fun (words, first) =>
      free_surface.residual.arithmetic.multiply_loop0.body left right words first)
    (x := (initial, start))
  · rintro ⟨words, first⟩ ⟨first_bound, arithmetic, high_zero⟩
    dsimp only
    by_cases inside : first.val < 64
    · have admitted : first < 64#usize := by scalar_tac
      obtain ⟨⟨digits, carry⟩, inner_eq, inner_exact, small_carry, inner_zero⟩ := spec_imp_exists
        (multiply_inner_spec left right words first inside high_zero)
      obtain ⟨position, position_eq, position_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := first) (y := 64#usize) (by scalar_tac))
      have position_count : position.val = first.val + 64 := by scalar_tac
      have position_bound : position.val < 128 := by omega
      obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
        (Array.update_spec digits position (UScalar.cast .U64 carry) (by scalar_tac))
      subst updated
      obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = first.val + 1 := by scalar_tac
      have actual : free_surface.residual.arithmetic.multiply_loop0.body left right words first =
          ok (.cont (digits.set position (UScalar.cast .U64 carry), next)) := by
        simp only [free_surface.residual.arithmetic.multiply_loop0.body,
          free_surface.residual.arithmetic.LIMBS, if_pos admitted, inner_eq, bind_tc_ok]
        change (do
          let position ← first + 64#usize
          let words ← Array.update digits position (UScalar.cast .U64 carry)
          let next ← first + 1#usize
          ok (ControlFlow.cont (words, next))) = _
        rw [position_eq, bind_tc_ok, update_eq, bind_tc_ok, advanced, bind_tc_ok]
      rw [actual]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · have fresh : arrayLimb digits ⟨position.val, position_bound⟩ = 0#u64 :=
          inner_zero ⟨position.val, position_bound⟩ (by
            change first.val + 64 ≤ position.val
            omega)
        have stored := store_carry_value digits carry position position_bound fresh small_carry
        simp only [show (128#usize : Std.Usize).val = 128 by scalar_tac] at stored
        rw [position_count] at stored
        rw [next_count, array_value_succ left.limbs ⟨first.val, inside⟩]
        dsimp only
        calc
          _ = value digits.val 128 + carry.val * radix ^ (first.val + 64) := stored
          _ = value words.val 128 +
              (arrayLimb left.limbs ⟨first.val, inside⟩).val * natValue right * radix ^ first.val :=
            inner_exact
          _ = natValue right * (value left.limbs.val first.val +
              (arrayLimb left.limbs ⟨first.val, inside⟩).val * radix ^ first.val) := by
            rw [arithmetic]
            ring
      · have zero_at : ZeroSuffix digits position.val := by
          simpa only [position_count] using inner_zero
        have preserved := zero_suffix_set_next digits position (UScalar.cast .U64 carry) zero_at
        simpa only [next_count, position_count, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using preserved
    · have finished : ¬first < 64#usize := by scalar_tac
      have final_count : first.val = 64 := by omega
      simp only [free_surface.residual.arithmetic.multiply_loop0.body,
        free_surface.residual.arithmetic.LIMBS, if_neg finished, spec_ok]
      calc
        _ = natValue right * value left.limbs.val 64 := by
          simpa only [final_count] using arithmetic
        _ = natValue right * natValue left :=
          congrArg (fun n => natValue right * n) (natValue_eq left).symm
        _ = _ := Nat.mul_comm _ _
  · exact ⟨start_bound, initial_exact, initial_zero⟩

theorem value_contains_digit (words : List Std.U64) (position count : Nat) (inside : position < count) :
    words[position]!.val * radix ^ position ≤ value words count := by
  induction count with
  | zero => omega
  | succ count ih =>
    by_cases last : position = count
    · subst position
      rw [value_succ]
      omega
    · have earlier : position < count := by omega
      have previous := ih earlier
      rw [value_succ]
      omega

theorem value_eq_of_zero_suffix (words : List Std.U64) (start finish : Nat)
    (bounded : start ≤ finish)
    (zero : ∀ index, start ≤ index → index < finish → words[index]!.val = 0) :
    value words finish = value words start := by
  induction finish with
  | zero =>
    have same : start = 0 := by omega
    rw [same]
  | succ finish ih =>
    by_cases same : start = finish + 1
    · rw [same]
    · have before : start ≤ finish := by omega
      have previous := ih before (fun index after within => zero index after (by omega))
      rw [value_succ, zero finish before (by omega), zero_mul, Nat.add_zero, previous]

set_option backward.isDefEq.respectTransparency false in
theorem multiply_narrow_spec (wide : Array Std.U64 128#usize)
    (initial : Array Std.U64 64#usize) :
    free_surface.residual.arithmetic.multiply_loop1 wide initial 0#usize ⦃ reply =>
      NaturalReply reply (value wide.val 128) ⦄ := by
  unfold free_surface.residual.arithmetic.multiply_loop1
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 64 - index.val)
    (inv := fun (words, index) => index.val ≤ 64 ∧
      value words.val index.val = value wide.val index.val ∧
      ∀ previous, previous < index.val → wide.val[previous + 64]!.val = 0)
    (post := fun reply => NaturalReply reply (value wide.val 128))
    (body := fun (words, index) =>
      free_surface.residual.arithmetic.multiply_loop1.body wide words index)
    (x := (initial, 0#usize))
  · rintro ⟨words, index⟩ ⟨index_bound, low_prefix, high_prefix⟩
    dsimp only
    by_cases inside : index.val < 64
    · have admitted : index < 64#usize := by scalar_tac
      obtain ⟨position, position_eq, position_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 64#usize) (by scalar_tac))
      have position_count : position.val = index.val + 64 := by scalar_tac
      have position_bound : position.val < 128 := by omega
      obtain ⟨high, high_read, high_value⟩ := spec_imp_exists
        (Array.index_usize_spec wide position (by scalar_tac))
      have high_digit : wide.val[position.val]!.val = high.val := by
        have within : position.val < wide.val.length := by simpa using position_bound
        simp only [getElem!_pos wide.val position.val within, high_value]
      by_cases high_zero : high = 0#u64
      · obtain ⟨low, low_read, low_value⟩ := spec_imp_exists
          (Array.index_usize_spec wide index (by scalar_tac))
        have low_digit : wide.val[index.val]!.val = low.val := by
          have within : index.val < wide.val.length := by scalar_tac
          simp only [getElem!_pos wide.val index.val within, low_value]
        obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
          (Array.update_spec words index low (by scalar_tac))
        subst updated
        obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have next_count : next.val = index.val + 1 := by scalar_tac
        have actual : free_surface.residual.arithmetic.multiply_loop1.body wide words index =
            ok (.cont (words.set index low, next)) := by
          simp only [free_surface.residual.arithmetic.multiply_loop1.body,
            free_surface.residual.arithmetic.LIMBS, if_pos admitted, position_eq,
            bind_tc_ok, high_read, high_zero, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte, low_read, update_eq, advanced]
        rw [actual]
        simp only [spec_ok]
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [next_count, value_set_next _ _ _ (by scalar_tac), value_succ,
            low_prefix, low_digit]
        · intro previous earlier
          by_cases before : previous < index.val
          · exact high_prefix previous before
          · have same : previous = index.val := by omega
            rw [same, ← position_count, high_digit, high_zero]
            rfl
      · have flag : (high != 0#u64) = true := by simp [high_zero]
        have actual : free_surface.residual.arithmetic.multiply_loop1.body wide words index =
            ok (.done (.Err ())) := by
          simp only [free_surface.residual.arithmetic.multiply_loop1.body,
            free_surface.residual.arithmetic.LIMBS, if_pos admitted, position_eq,
            bind_tc_ok, high_read, flag, ↓reduceIte]
        rw [actual]
        change capacity ≤ value wide.val 128
        have positive : 0 < high.val := by scalar_tac
        have contains := value_contains_digit wide.val position.val 128 position_bound
        rw [high_digit] at contains
        have power : capacity ≤ radix ^ position.val :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have nonzero_weight : radix ^ position.val ≤ high.val * radix ^ position.val := by
          have at_least_one : 1 ≤ high.val := by omega
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right (radix ^ position.val) at_least_one
        exact power.trans (nonzero_weight.trans contains)
    · have finished : ¬index < 64#usize := by scalar_tac
      have final_count : index.val = 64 := by omega
      have high_zero : ∀ previous, 64 ≤ previous → previous < 128 → wide.val[previous]!.val = 0 := by
        intro previous after before
        have earlier : previous - 64 < index.val := by omega
        have zero := high_prefix (previous - 64) earlier
        simpa only [Nat.sub_add_cancel after] using zero
      have total := value_eq_of_zero_suffix wide.val 64 128 (by decide) high_zero
      simp only [free_surface.residual.arithmetic.multiply_loop1.body,
        free_surface.residual.arithmetic.LIMBS, if_neg finished]
      simp only [reference.Register.from_limbs,
        NavierArithmeticSource.reference.Register.from_limbs, bind_tc_ok, spec_ok]
      change natValue (⟨words⟩ : Natural) = value wide.val 128
      calc
        _ = value words.val 64 := natValue_eq _
        _ = value wide.val 64 := by simpa only [final_count] using low_prefix
        _ = _ := total.symm
  · simp [value_zero]

theorem zero_value : natValue (NavierArithmeticSource.reference.Register.ZERO 64#usize) = 0 := by
  unfold natValue Navier.SourceProofs.Arithmetic.denote NavierArithmeticSource.reference.Register.ZERO
  exact Navier.SourceProofs.Tolerance.value_repeat_zero _ (Nat.le_refl _)

set_option backward.isDefEq.respectTransparency false in
theorem multiply_spec (left right : Natural) :
    free_surface.residual.arithmetic.multiply left right ⦃ reply =>
      NaturalReply reply (natValue left * natValue right) ⦄ := by
  obtain ⟨left_zero, left_call, left_correct⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.is_zero_spec left)
  change left_zero = true ↔ natValue left = 0 at left_correct
  by_cases zero_left : natValue left = 0
  · have flag := left_correct.mpr zero_left
    rw [flag] at left_call
    have actual : free_surface.residual.arithmetic.multiply left right =
        ok (.Ok (NavierArithmeticSource.reference.Register.ZERO 64#usize)) := by
      simp [free_surface.residual.arithmetic.multiply, left_call]
    rw [actual]
    change natValue (NavierArithmeticSource.reference.Register.ZERO 64#usize) =
      natValue left * natValue right
    calc
      _ = 0 := zero_value
      _ = 0 * natValue right := (Nat.zero_mul _).symm
      _ = _ := congrArg (fun n => n * natValue right) zero_left.symm
  · have flag : left_zero = false := by
      cases left_zero
      · rfl
      · exact False.elim (zero_left (left_correct.mp rfl))
    rw [flag] at left_call
    obtain ⟨right_zero, right_call, right_correct⟩ := spec_imp_exists
      (Navier.SourceProofs.Arithmetic.is_zero_spec right)
    change right_zero = true ↔ natValue right = 0 at right_correct
    by_cases zero_right : natValue right = 0
    · have right_flag := right_correct.mpr zero_right
      rw [right_flag] at right_call
      have actual : free_surface.residual.arithmetic.multiply left right =
          ok (.Ok (NavierArithmeticSource.reference.Register.ZERO 64#usize)) := by
        simp [free_surface.residual.arithmetic.multiply, left_call, right_call]
      rw [actual]
      change natValue (NavierArithmeticSource.reference.Register.ZERO 64#usize) =
        natValue left * natValue right
      calc
        _ = 0 := zero_value
        _ = natValue left * 0 := (Nat.mul_zero _).symm
        _ = _ := congrArg (fun n => natValue left * n) zero_right.symm
    · have right_flag : right_zero = false := by
        cases right_zero
        · rfl
        · exact False.elim (zero_right (right_correct.mp rfl))
      rw [right_flag] at right_call
      let initial := Array.repeat 128#usize 0#u64
      have empty_value : value initial.val 128 = 0 :=
        Navier.SourceProofs.Tolerance.value_repeat_zero _ (by decide)
      have initial_exact : value initial.val 128 =
          natValue right * value left.limbs.val (0#usize : Std.Usize).val := by
        change value initial.val 128 = natValue right * value left.limbs.val 0
        rw [value_zero]
        exact empty_value.trans (Nat.mul_zero _).symm
      have initial_zero : ZeroSuffix initial ((0#usize : Std.Usize).val + 64) := by
        intro position _
        exact zero_suffix_repeat position (by omega)
      obtain ⟨wide, outer_call, wide_value⟩ := spec_imp_exists
        (multiply_outer_spec left right initial 0#usize (by decide) initial_exact initial_zero)
      obtain ⟨reply, narrow_call, meaning⟩ := spec_imp_exists
        (multiply_narrow_spec wide (Array.repeat 64#usize 0#u64))
      have actual : free_surface.residual.arithmetic.multiply left right = ok reply := by
        simp only [free_surface.residual.arithmetic.multiply, left_call, right_call,
          bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
        change (do
          let wide ← free_surface.residual.arithmetic.multiply_loop0 left right initial 0#usize
          free_surface.residual.arithmetic.multiply_loop1 wide (Array.repeat 64#usize 0#u64) 0#usize) = ok reply
        rw [outer_call, bind_tc_ok, narrow_call]
      rw [actual]
      simpa only [spec_ok, wide_value] using meaning

private theorem signedValue_withSign (x : Signed) :
    signedValue x = withSign x.negative (natValue x.magnitude) := rfl

private theorem normalized_withSign_value (negative : Bool) (magnitude : Natural) (zero : Bool)
    (correct : zero = true ↔ natValue magnitude = 0) :
    signedValue (normalized negative magnitude zero) = withSign negative (natValue magnitude) :=
  normalized_value negative magnitude zero correct

theorem is_zero_spec (x : Natural) :
    NavierArithmeticSource.reference.Register.is_zero x ⦃ zero =>
      zero = true ↔ natValue x = 0 ⦄ :=
  Navier.SourceProofs.Arithmetic.is_zero_spec x

private theorem normalized_source_result (negative zero : Bool) (magnitude : Natural) :
    (if negative then
      ok (core.result.Result.Ok ({ negative := (¬zero), magnitude := magnitude } : Signed))
    else ok (core.result.Result.Ok ({ negative := false, magnitude := magnitude } : Signed))) =
      ok (.Ok (normalized negative magnitude zero) : core.result.Result Signed Unit) := by
  cases negative <;> cases zero <;> rfl

attribute [local irreducible] natValue signedValue

private def signed_finish (negative : Bool)
    (calculation : Result (core.result.Result Natural Unit)) :
    Result (core.result.Result Signed Unit) := do
  let r ← calculation
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue magnitude =>
    let zero ← NavierArithmeticSource.reference.Register.is_zero magnitude
    if negative then
      ok (.Ok { negative := (¬zero), magnitude := magnitude })
    else ok (.Ok { negative := false, magnitude := magnitude })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Signed (core.convert.FromSame Unit) residual

private theorem signed_finish_spec (negative : Bool)
    (calculation : Result (core.result.Result Natural Unit)) (wanted : Nat)
    (total : calculation ⦃ reply => NaturalReply reply wanted ⦄) :
    signed_finish negative calculation ⦃ reply => SignedReply reply (withSign negative wanted) ⦄ := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  cases reply with
  | Err error =>
    cases error
    have actual : signed_finish negative calculation = ok (.Err ()) := by
      simp! only [signed_finish, called, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
    rw [actual]
    change capacity ≤ (withSign negative wanted).natAbs
    rw [withSign_abs]
    exact meaning
  | Ok magnitude =>
    change natValue magnitude = wanted at meaning
    obtain ⟨zero, zero_call, correct⟩ := spec_imp_exists (is_zero_spec magnitude)
    have actual : signed_finish negative calculation =
        ok (.Ok (normalized negative magnitude zero)) := by
      unfold signed_finish
      rw [called, bind_tc_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, zero_call]
      exact normalized_source_result negative zero magnitude
    rw [actual]
    change Canonical (normalized negative magnitude zero) ∧
      signedValue (normalized negative magnitude zero) = withSign negative wanted
    exact ⟨normalized_canonical negative magnitude zero correct,
      (normalized_withSign_value negative magnitude zero correct).trans
        (congrArg (withSign negative) meaning)⟩

theorem signed_scale_spec (x : Signed) (factor : Natural) :
    free_surface.residual.arithmetic.Signed.scale x factor ⦃ reply =>
      SignedReply reply (signedValue x * (natValue factor : Int)) ⦄ := by
  have total := signed_finish_spec x.negative
    (free_surface.residual.arithmetic.multiply x.magnitude factor)
    (natValue x.magnitude * natValue factor) (multiply_spec x.magnitude factor)
  have arithmetic : withSign x.negative (natValue x.magnitude * natValue factor) =
      signedValue x * (natValue factor : Int) :=
    (withSign_product x.negative (natValue x.magnitude) (natValue factor)).trans
      (congrArg (fun n : Int => n * (natValue factor : Int)) (signedValue_withSign x).symm)
  rw [arithmetic] at total
  exact total

private theorem withSign_binary_product (negative other : Bool) (a b : Nat) :
    withSign (negative != other) (a * b) = withSign negative a * withSign other b := by
  cases negative <;> cases other <;> simp [withSign, Nat.cast_mul]

theorem signed_multiply_spec (x y : Signed) :
    free_surface.residual.arithmetic.Signed.multiply x y ⦃ reply =>
      SignedReply reply (signedValue x * signedValue y) ⦄ := by
  have total := signed_finish_spec (x.negative != y.negative)
    (free_surface.residual.arithmetic.multiply x.magnitude y.magnitude)
    (natValue x.magnitude * natValue y.magnitude) (multiply_spec x.magnitude y.magnitude)
  have arithmetic : withSign (x.negative != y.negative) (natValue x.magnitude * natValue y.magnitude) =
      signedValue x * signedValue y :=
    (withSign_binary_product x.negative y.negative (natValue x.magnitude) (natValue y.magnitude)).trans
      (congrArg₂ (fun a b : Int => a * b) (signedValue_withSign x).symm (signedValue_withSign y).symm)
  rw [arithmetic] at total
  exact total

private theorem natural_result_characterization
    (calculation : Result (core.result.Result Natural Unit)) (wanted : Nat)
    (total : calculation ⦃ reply => NaturalReply reply wanted ⦄) :
    ((∃ out, calculation = ok (.Ok out)) ↔ wanted < capacity) ∧
      (calculation = ok (.Err ()) ↔ capacity ≤ wanted) := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  rw [called]
  cases reply with
  | Ok out =>
    change natValue out = wanted at meaning
    have small : wanted < capacity := meaning ▸ natValue_bound out
    constructor
    · exact ⟨fun _ => small, fun _ => ⟨out, rfl⟩⟩
    · constructor
      · intro impossible
        cases impossible
      · intro impossible
        exact False.elim (Nat.not_le_of_lt small impossible)
  | Err error =>
    cases error
    change capacity ≤ wanted at meaning
    constructor
    · constructor
      · rintro ⟨out, impossible⟩
        cases impossible
      · intro impossible
        exact False.elim (Nat.not_lt_of_ge meaning impossible)
    · exact ⟨fun _ => meaning, fun _ => rfl⟩

private theorem signed_result_characterization
    (calculation : Result (core.result.Result Signed Unit)) (wanted : Int)
    (total : calculation ⦃ reply => SignedReply reply wanted ⦄) :
    ((∃ out, calculation = ok (.Ok out)) ↔ wanted.natAbs < capacity) ∧
      (calculation = ok (.Err ()) ↔ capacity ≤ wanted.natAbs) := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists total
  rw [called]
  cases reply with
  | Ok out =>
    change Canonical out ∧ signedValue out = wanted at meaning
    have small : wanted.natAbs < capacity := by
      rw [← meaning.2, signedValue_abs]
      exact natValue_bound out.magnitude
    constructor
    · exact ⟨fun _ => small, fun _ => ⟨out, rfl⟩⟩
    · constructor
      · intro impossible
        cases impossible
      · intro impossible
        exact False.elim (Nat.not_le_of_lt small impossible)
  | Err error =>
    cases error
    change capacity ≤ wanted.natAbs at meaning
    constructor
    · constructor
      · rintro ⟨out, impossible⟩
        cases impossible
      · intro impossible
        exact False.elim (Nat.not_lt_of_ge meaning impossible)
    · exact ⟨fun _ => meaning, fun _ => rfl⟩

theorem add_success_iff (a b : Natural) :
    (∃ out, free_surface.residual.arithmetic.add a b = ok (.Ok out)) ↔
      natValue a + natValue b < capacity :=
  (natural_result_characterization _ _ (add_spec a b)).1

theorem add_refusal_iff (a b : Natural) :
    free_surface.residual.arithmetic.add a b = ok (.Err ()) ↔
      capacity ≤ natValue a + natValue b :=
  (natural_result_characterization _ _ (add_spec a b)).2

theorem mul_word_success_iff (a : Natural) (word : Std.U64) :
    (∃ out, free_surface.residual.arithmetic.mul_word a word = ok (.Ok out)) ↔
      natValue a * word.val < capacity :=
  (natural_result_characterization _ _ (mul_word_spec a word)).1

theorem mul_word_refusal_iff (a : Natural) (word : Std.U64) :
    free_surface.residual.arithmetic.mul_word a word = ok (.Err ()) ↔
      capacity ≤ natValue a * word.val :=
  (natural_result_characterization _ _ (mul_word_spec a word)).2

theorem multiply_success_iff (a b : Natural) :
    (∃ out, free_surface.residual.arithmetic.multiply a b = ok (.Ok out)) ↔
      natValue a * natValue b < capacity :=
  (natural_result_characterization _ _ (multiply_spec a b)).1

theorem multiply_refusal_iff (a b : Natural) :
    free_surface.residual.arithmetic.multiply a b = ok (.Err ()) ↔
      capacity ≤ natValue a * natValue b :=
  (natural_result_characterization _ _ (multiply_spec a b)).2

theorem subtract_characterization (a b : Natural) :
    ((∃ out, free_surface.residual.arithmetic.subtract a b = ok (.Ok out)) ↔
      natValue b ≤ natValue a) ∧
    (free_surface.residual.arithmetic.subtract a b = ok (.Err ()) ↔ natValue a < natValue b) := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (subtract_spec a b)
  rw [called]
  cases reply with
  | Ok out =>
    change natValue out + natValue b = natValue a at meaning
    constructor
    · exact ⟨fun _ => by omega, fun _ => ⟨out, rfl⟩⟩
    · constructor
      · intro impossible
        cases impossible
      · intro impossible
        omega
  | Err error =>
    cases error
    change natValue a < natValue b at meaning
    constructor
    · constructor
      · rintro ⟨out, impossible⟩
        cases impossible
      · intro impossible
        omega
    · exact ⟨fun _ => meaning, fun _ => rfl⟩

theorem signed_add_success_iff (x y : Signed) :
    (∃ out, free_surface.residual.arithmetic.Signed.add x y = ok (.Ok out)) ↔
      (signedValue x + signedValue y).natAbs < capacity :=
  (signed_result_characterization _ _ (signed_add_spec x y)).1

theorem signed_add_refusal_iff (x y : Signed) :
    free_surface.residual.arithmetic.Signed.add x y = ok (.Err ()) ↔
      capacity ≤ (signedValue x + signedValue y).natAbs :=
  (signed_result_characterization _ _ (signed_add_spec x y)).2

theorem signed_subtract_success_iff (x y : Signed) :
    (∃ out, free_surface.residual.arithmetic.Signed.subtract x y = ok (.Ok out)) ↔
      (signedValue x - signedValue y).natAbs < capacity :=
  (signed_result_characterization _ _ (signed_subtract_spec x y)).1

theorem signed_subtract_refusal_iff (x y : Signed) :
    free_surface.residual.arithmetic.Signed.subtract x y = ok (.Err ()) ↔
      capacity ≤ (signedValue x - signedValue y).natAbs :=
  (signed_result_characterization _ _ (signed_subtract_spec x y)).2

theorem signed_scale_word_success_iff (x : Signed) (word : Std.U64) :
    (∃ out, free_surface.residual.arithmetic.Signed.scale_word x word = ok (.Ok out)) ↔
      (signedValue x * (word.val : Int)).natAbs < capacity :=
  (signed_result_characterization _ _ (signed_scale_word_spec x word)).1

theorem signed_scale_word_refusal_iff (x : Signed) (word : Std.U64) :
    free_surface.residual.arithmetic.Signed.scale_word x word = ok (.Err ()) ↔
      capacity ≤ (signedValue x * (word.val : Int)).natAbs :=
  (signed_result_characterization _ _ (signed_scale_word_spec x word)).2

theorem signed_scale_success_iff (x : Signed) (factor : Natural) :
    (∃ out, free_surface.residual.arithmetic.Signed.scale x factor = ok (.Ok out)) ↔
      (signedValue x * (natValue factor : Int)).natAbs < capacity :=
  (signed_result_characterization _ _ (signed_scale_spec x factor)).1

theorem signed_scale_refusal_iff (x : Signed) (factor : Natural) :
    free_surface.residual.arithmetic.Signed.scale x factor = ok (.Err ()) ↔
      capacity ≤ (signedValue x * (natValue factor : Int)).natAbs :=
  (signed_result_characterization _ _ (signed_scale_spec x factor)).2

theorem signed_multiply_success_iff (x y : Signed) :
    (∃ out, free_surface.residual.arithmetic.Signed.multiply x y = ok (.Ok out)) ↔
      (signedValue x * signedValue y).natAbs < capacity :=
  (signed_result_characterization _ _ (signed_multiply_spec x y)).1

theorem signed_multiply_refusal_iff (x y : Signed) :
    free_surface.residual.arithmetic.Signed.multiply x y = ok (.Err ()) ↔
      capacity ≤ (signedValue x * signedValue y).natAbs :=
  (signed_result_characterization _ _ (signed_multiply_spec x y)).2

end Navier.FreeSurface.ResidualArithmetic
