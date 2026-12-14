import Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionInterface
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts
import Navier.FreeSurfaceResponseResidualSource.WordAdmission
import Navier.Arithmetic.Magnitude
import Navier.Arithmetic.ShiftedLimb

/-! Exact meanings of successful emitted reconstruction operations. The
capacity and accounting guards may refuse; success preserves the full integer.
-/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Accumulation

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionOperations

open WordMeaning
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Emit

abbrev shift := @free_surface.response.piecewise_flow.charge.arithmetic.Context.shift
abbrev shift_loop := @free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0
abbrev shift_body := @free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body
abbrev divide := @free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word
abbrev divide_loop := @free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word_loop
abbrev divide_body := @free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word_loop.body
abbrev parts := free_surface.response.piecewise_flow.charge.arithmetic.parts
abbrev decoded := free_surface.response.piecewise_flow.charge.arithmetic.decoded

end Emit

private theorem shifted_limb_call {N : Usize} (input : Register N) (amount index : Usize) :
    reference.Register.shifted_limb input amount index =
      NavierArithmeticSource.reference.Register.shifted_limb input amount index := rfl

private theorem highest_bit_call {N : Usize} (input : Register N) :
    reference.Register.highest_bit input =
      NavierArithmeticSource.reference.Register.highest_bit input := rfl

private theorem shift_loops_same {N : Usize} (input : Register N) (amount : Usize)
    (words : Array U64 N) (index : Usize) :
    free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1 input amount words index =
      Emit.shift_loop input amount words index := rfl

theorem shift_loop_spec {N : Usize} (input : Register N) (amount : Usize)
    (initial : Array U64 N) :
    Emit.shift_loop input amount initial 0#usize ⦃ words =>
      value words.val N.val = natDenote input * 2^amount.val % radix^N.val ⦄ := by
  unfold Emit.shift_loop free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, index) => N.val - index.val)
    (inv := fun (words, index) => index.val ≤ N.val ∧
      value words.val index.val = natDenote input * 2^amount.val % radix^index.val)
    (post := fun words => value words.val N.val = natDenote input * 2^amount.val % radix^N.val)
    (body := fun (words, index) => Emit.shift_body input amount words index)
    (x := (initial, 0#usize))
  · rintro ⟨words, index⟩ ⟨bound, arithmetic⟩
    dsimp only
    by_cases inside : index < N
    · have within : index.val < N.val := by simpa using inside
      obtain ⟨digit, read, digit_value⟩ := spec_imp_exists (shifted_limb_spec input amount index)
      rw [← shifted_limb_call] at read
      obtain ⟨updated, update, same⟩ := spec_imp_exists
        (Array.update_spec words index digit (by simpa using within))
      subst updated
      obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have successor : next.val = index.val + 1 := by scalar_tac
      simp only [Emit.shift_body,
        free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body,
        if_pos inside, read, bind_tc_ok, update, advanced, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [successor, value_set_next _ _ _ within, arithmetic, digit_value, pow_succ]
      simpa only [Nat.mul_comm, Nat.add_comm] using
        (Nat.mod_mul (a := radix^index.val) (b := radix)
          (x := natDenote input * 2^amount.val)).symm
    · have last : index.val = N.val := by scalar_tac
      simp only [Emit.shift_body,
        free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body,
        if_neg inside, spec_ok]
      simpa only [last] using arithmetic
  · simp [value_zero, Nat.mod_one]

private theorem finish_shift {N : Usize} (ctx : Context) (words : Array U64 N)
    (output : Register N) (next : Context)
    (actual : (do
      let out ← reference.Register.from_limbs words
      let (noted, after) ← free_surface.response.piecewise_flow.charge.arithmetic.Context.note ctx out
      let branch ← core.result.Result.Insts.CoreOpsTry.branch noted
      match branch with
      | .Continue _ => ok (core.result.Result.Ok out, after)
      | .Break residual =>
        let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Register N) (core.convert.FromSame Refusal) residual
        ok (refused, after)) = ok (.Ok output, next)) :
    natDenote output = value words.val N.val := by
  simp only [reference.Register.from_limbs, bind_tc_ok] at actual
  obtain ⟨⟨noted, after⟩, _, tail⟩ := bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at tail
  cases noted with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
    have same : (⟨words⟩ : Register N) = output := by
      exact (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1)
    rw [← same]
    rfl

theorem shift_successful {N : Usize} (ctx : Context) (input : Register N) (amount : Usize)
    (output : Register N) (next : Context)
    (actual : Emit.shift ctx input amount = ok (.Ok output, next)) :
    natDenote output = natDenote input * 2^amount.val := by
  obtain ⟨position, scanned, classified⟩ := spec_imp_exists (highest_bit_spec input)
  rw [← highest_bit_call] at scanned
  unfold Emit.shift free_surface.response.piecewise_flow.charge.arithmetic.Context.shift at actual
  rw [scanned, bind_tc_ok] at actual
  cases position with
  | none =>
    dsimp only at actual
    obtain ⟨words, filled, arithmetic⟩ := spec_imp_exists
      (shift_loop_spec input amount (Array.repeat N 0#u64))
    dsimp only [Emit.shift_loop] at filled
    rw [filled, bind_tc_ok] at actual
    have fits : natDenote input * 2^amount.val < radix^N.val := by
      change natDenote input = 0 at classified
      rw [classified, zero_mul]
      positivity
    rw [Nat.mod_eq_of_lt fits] at arithmetic
    exact (finish_shift ctx words output next actual).trans arithmetic
  | some position =>
    obtain ⟨_, bit_bound, _, upper⟩ := classified
    simp only [reference.BitPosition.impl.limb, reference.BitPosition.impl.bit, lift, bind_tc_ok] at actual
    obtain ⟨limb, limb_call, tail⟩ := bind_success _ _ _ actual
    have limb_spec := UScalar.mul_equiv position.limb 64#usize
    change UScalar.mul position.limb 64#usize = ok limb at limb_call
    rw [limb_call] at limb_spec
    have limb_value : limb.val = position.limb.val * 64 := by simpa using limb_spec.2.1
    have cast_value : (UScalar.cast .Usize position.bit).val = position.bit.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      scalar_tac
    obtain ⟨top, top_call, tail⟩ := bind_success _ _ _ tail
    have top_spec := UScalar.add_equiv limb (UScalar.cast .Usize position.bit)
    rw [top_call] at top_spec
    have top_value : top.val = 64 * position.limb.val + position.bit.val := by
      rw [top_spec.2.1, cast_value, limb_value, Nat.mul_comm]
    obtain ⟨last, last_call, tail⟩ := bind_success _ _ _ tail
    have last_spec := UScalar.add_equiv top amount
    rw [last_call] at last_spec
    have last_value := last_spec.2.1
    obtain ⟨width, width_call, tail⟩ := bind_success _ _ _ tail
    have width_spec := UScalar.mul_equiv N 64#usize
    change UScalar.mul N 64#usize = ok width at width_call
    rw [width_call] at width_spec
    have width_value : width.val = N.val * 64 := by simpa using width_spec.2.1
    by_cases refused : last ≥ width
    · simp [refused] at tail
    · rw [if_neg refused] at tail
      have inside : 64 * position.limb.val + position.bit.val + amount.val < 64 * N.val := by
        scalar_tac
      have fits : natDenote input * 2^amount.val < radix^N.val := by
        calc
          _ < 2^(64 * position.limb.val + position.bit.val + 1) * 2^amount.val :=
            Nat.mul_lt_mul_of_pos_right upper (Nat.two_pow_pos _)
          _ = 2^(64 * position.limb.val + position.bit.val + 1 + amount.val) := (pow_add _ _ _).symm
          _ ≤ radix^N.val := by
            rw [radix, ← pow_mul]
            exact Nat.pow_le_pow_right (by decide) (by omega)
      obtain ⟨words, filled, arithmetic⟩ := spec_imp_exists
        (shift_loop_spec input amount (Array.repeat N 0#u64))
      rw [← shift_loops_same] at filled
      rw [filled, bind_tc_ok] at tail
      rw [Nat.mod_eq_of_lt fits] at arithmetic
      exact (finish_shift ctx words output next tail).trans arithmetic

private def partsResult (part : Option NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.Parts) :
    core.result.Result (U64 × I32 × Bool) Refusal :=
  match part with
  | none => .Err .Nonfinite
  | some part => .Ok (part.mantissa, part.exponent, part.negative)

private theorem parts_loop_call (mantissa : U64) (power : I32) :
    free_surface.response.piecewise_flow.charge.arithmetic.parts_loop mantissa power =
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.parts_loop mantissa power := rfl

/-- The exponent fits I32 before either decoder tests it. This bridges the
earlier cast in charge decoding rather than identifying the whole bodies. -/
theorem parts_call (word : U64) :
    free_surface.response.piecewise_flow.charge.arithmetic.parts word = (do
      let part ← NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.parts word
      ok (partsResult part)) := by
  obtain ⟨shifted, shifted_call, shifted_value, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec word 52#i32 (by decide) (by decide))
  have exp_value := Navier.SourceProofs.Word.exponent_value word shifted (by simpa using shifted_value)
  have exp_bound := Navier.SourceProofs.Word.exponent_bound word
  have cast_value : (UScalar.hcast .I32 (shifted &&& 2047#u64)).val =
      (shifted &&& 2047#u64).val := by
    have cast := UScalar.hcast_inBounds_spec .I32 (shifted &&& 2047#u64) (by scalar_tac)
    simpa only [lift, spec_ok] using cast
  unfold free_surface.response.piecewise_flow.charge.arithmetic.parts
    NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.parts
  simp only [shifted_call, lift, bind_tc_ok,
    Navier.SourceProofs.Word.hidden_bit, Navier.SourceProofs.Word.fraction_mask]
  by_cases nonfinite : shifted &&& 2047#u64 = 2047#u64
  · have cast_nonfinite : UScalar.hcast .I32 (shifted &&& 2047#u64) = 2047#i32 := by scalar_tac
    simp only [if_pos nonfinite, if_pos cast_nonfinite, bind_tc_ok, partsResult]
  · have cast_finite : UScalar.hcast .I32 (shifted &&& 2047#u64) ≠ 2047#i32 := by scalar_tac
    simp only [if_neg nonfinite, if_neg cast_finite]
    by_cases zero : shifted &&& 2047#u64 = 0#u64
    · have cast_zero : UScalar.hcast .I32 (shifted &&& 2047#u64) = 0#i32 := by scalar_tac
      simp only [cast_zero]
      simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
      dsimp! only
      split_ifs <;> simp only [parts_loop_call, bind_assoc_eq, bind_tc_ok, partsResult]
      congr 1
    · have flag : ((shifted &&& 2047#u64) != 0#u64) = true := by simp [zero]
      have cast_zero : UScalar.hcast .I32 (shifted &&& 2047#u64) ≠ 0#i32 := by scalar_tac
      have cast_flag : (UScalar.hcast .I32 (shifted &&& 2047#u64) != 0#i32) = true := by simp [cast_zero]
      simp only [flag, cast_flag, ↓reduceIte, bind_tc_ok, bind_assoc_eq]
      congr 1
      funext power
      dsimp! only
      split_ifs <;> simp only [parts_loop_call, bind_assoc_eq, bind_tc_ok, partsResult]
      congr 1

theorem decoded_successful (ctx : Context) (word : U64) (fractional : U32)
    (bounded : fractional.val ≤ 256) (output : Integer 16#usize) (next : Context)
    (actual : Emit.decoded ctx word fractional = ok (.Ok output, next)) :
    Navier.SourceProofs.Word.exponent word < 2047 ∧
      (intDenote output : ℚ) = (2 : ℚ)^fractional.val * OriginalWords.wordRational word := by
  obtain ⟨returned, decoded_call, meaning⟩ := spec_imp_exists
    (Navier.FreeSurfaceResponseResidualSource.WordAdmission.parts_spec word)
  unfold Emit.decoded free_surface.response.piecewise_flow.charge.arithmetic.decoded at actual
  rw [parts_call, decoded_call, bind_tc_ok] at actual
  cases returned with
  | none =>
    simp [partsResult, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | some part =>
    have decoded : Navier.FreeSurfaceResponseResidualSource.WordAdmission.Decoded word part := meaning.2
    simp! only [partsResult, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at actual
    refine ⟨decoded.finite, ?_⟩
    by_cases zero : part.mantissa = 0#u64
    · rw [if_pos zero] at actual
      have same : free_surface.response.residual.arithmetic.Integer.ZERO 16#usize = output ∧ ctx = next := by
        simpa only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] using actual
      rw [← same.1, ArithmeticFacts.zero_value]
      have zero_word : OriginalWords.wordRational word = 0 := by
        rw [OriginalWords.wordRational, ← decoded.exact,
          Navier.FreeSurfaceResponseResidualSource.WordAdmission.partsValue, zero]
        simp
      simp [zero_word]
    · rw [if_neg zero] at actual
      have cast_value : (UScalar.hcast .I32 fractional).val = fractional.val := by
        have cast := UScalar.hcast_inBounds_spec .I32 fractional (by scalar_tac)
        simpa only [lift, spec_ok] using cast
      simp only [lift, bind_tc_ok] at actual
      obtain ⟨shift, shift_call, tail⟩ := bind_success _ _ _ actual
      have shift_spec := IScalar.add_equiv part.exponent (UScalar.hcast .I32 fractional)
      rw [shift_call] at shift_spec
      have shift_value : shift.val = part.exponent.val + fractional.val := by
        simpa only [cast_value] using shift_spec.2.1
      by_cases negative : shift < 0#i32
      · simp [negative] at tail
      · rw [if_neg negative] at tail
        have nonnegative : 0 ≤ shift.val := by scalar_tac
        have cast_shift : ((IScalar.hcast .Usize shift).val : ℤ) = shift.val := by
          have upper := decoded.upper
          have cast := IScalar.hcast_inBounds_spec .Usize shift (by scalar_tac)
          simpa only [lift, spec_ok] using cast
        obtain ⟨⟨natural, after_natural⟩, natural_call, tail⟩ := bind_success _ _ _ tail
        simp only [uncurry_apply_pair] at tail
        cases natural with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
        | Ok magnitude =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, shift_call] at tail
          obtain ⟨⟨shifted, after_shift⟩, shifted_call, tail⟩ := bind_success _ _ _ tail
          simp only [uncurry_apply_pair] at tail
          cases shifted with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
          | Ok shifted =>
            simp only [bind_tc_ok] at tail
            obtain ⟨signed, signed_call, tail⟩ := bind_success _ _ _ tail
            have same : signed = output := by
              exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
            subst signed
            have natural_value := ArithmeticFacts.natural_successful 16#usize ctx part.mantissa
              magnitude after_natural natural_call
            have shifted_value := shift_successful after_natural magnitude
              (IScalar.hcast .Usize shift) shifted after_shift shifted_call
            have signed_value := ArithmeticFacts.signed_successful shifted part.negative output signed_call
            have magnitude_value : (natDenote shifted : ℚ) =
                (part.mantissa.val : ℚ) * (2 : ℚ)^(IScalar.hcast .Usize shift).val := by
              rw [shifted_value, natural_value]
              push_cast
              rfl
            have powers : (2 : ℚ)^(IScalar.hcast .Usize shift).val =
                (2 : ℚ)^part.exponent.val * (2 : ℚ)^fractional.val := by
              rw [← zpow_natCast, cast_shift, shift_value,
                zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
              norm_num
            rw [OriginalWords.wordRational, ← decoded.exact,
              Navier.FreeSurfaceResponseResidualSource.WordAdmission.partsValue, signed_value]
            cases part.negative <;>
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg,
                Int.cast_natCast, magnitude_value, powers] <;> ring

/-- A U128 step retains both the shifted remainder and the incoming U64 word.
The quotient fits U64 because the incoming remainder is reduced. -/
private theorem division_digit (remainder : U128) (word divisor : U64)
    (positive : 0 < divisor.val) (reduced : remainder.val < divisor.val) :
    ∃ high quotient rest,
      (remainder <<< 64#i32 : Result U128) = ok high ∧
      ((high ||| core.convert.num.FromU128U64.from word) /
        core.convert.num.FromU128U64.from divisor : Result U128) = ok quotient ∧
      ((high ||| core.convert.num.FromU128U64.from word) %
        core.convert.num.FromU128U64.from divisor : Result U128) = ok rest ∧
      remainder.val * radix + word.val = (UScalar.cast .U64 quotient).val * divisor.val + rest.val ∧
      rest.val < divisor.val := by
  have divisor_bound : divisor.val < radix := divisor.bv.isLt
  have word_bound : word.val < radix := word.bv.isLt
  have high_bound : remainder.val * radix < 2^128 := by
    have : remainder.val * radix < radix * radix := Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
    simpa only [radix, ← pow_add] using this
  obtain ⟨high, high_call, high_value, _⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec remainder 64#i32 (by decide) (by decide))
  have high_exact : high.val = remainder.val * radix := by
    have eq : high.val = (remainder.val * radix) % 2^128 := by
      simpa [Nat.shiftLeft_eq, U128.size, U128.numBits, radix] using high_value
    exact eq.trans (Nat.mod_eq_of_lt high_bound)
  let dividend := high ||| core.convert.num.FromU128U64.from word
  have dividend_value : dividend.val = remainder.val * radix + word.val := by
    simp only [dividend, UScalar.val_or, high_exact, core.convert.num.FromU128U64.from_val_eq]
    simpa only [radix, Nat.mul_comm] using
      (Nat.two_pow_add_eq_or_of_lt word_bound remainder.val).symm
  have divisor_nonzero : (core.convert.num.FromU128U64.from divisor).val ≠ 0 := by
    simpa only [core.convert.num.FromU128U64.from_val_eq] using Nat.ne_of_gt positive
  obtain ⟨quotient, quotient_call, quotient_value⟩ := spec_imp_exists
    (U128.div_spec dividend (y := core.convert.num.FromU128U64.from divisor) divisor_nonzero)
  obtain ⟨rest, rest_call, rest_value⟩ := spec_imp_exists
    (U128.rem_spec dividend (y := core.convert.num.FromU128U64.from divisor) divisor_nonzero)
  have quotient_nat : quotient.val = (remainder.val * radix + word.val) / divisor.val := by
    simpa only [dividend_value, core.convert.num.FromU128U64.from_val_eq] using quotient_value
  have rest_nat : rest.val = (remainder.val * radix + word.val) % divisor.val := by
    simpa only [dividend_value, core.convert.num.FromU128U64.from_val_eq] using rest_value
  have quotient_bound : quotient.val < radix := by
    rw [quotient_nat]
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    nlinarith
  have cast_exact : (UScalar.cast .U64 quotient).val = quotient.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    exact quotient_bound
  refine ⟨high, quotient, rest, high_call, quotient_call, rest_call, ?_, ?_⟩
  · rw [cast_exact, quotient_nat, rest_nat]
    exact (Nat.div_add_mod' _ _).symm
  · rw [rest_nat]
    exact Nat.mod_lt _ positive

theorem divide_loop_spec {N : Usize} (input : Integer N) (divisor : U64)
    (positive : 0 < divisor.val) :
    Emit.divide_loop input divisor (Array.repeat N 0#u64) 0#u128 N ⦃ returned =>
      returned.1 = input ∧
      natDenote input.magnitude = value returned.2.1.val N.val * divisor.val + returned.2.2.val ∧
      returned.2.2.val < divisor.val ⦄ := by
  unfold Emit.divide_loop free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, index) => index.val)
    (inv := fun (words, remainder, index) => index.val ≤ N.val ∧ remainder.val < divisor.val ∧
      value words.val index.val = 0 ∧ natDenote input.magnitude =
        value words.val N.val * divisor.val + remainder.val * radix^index.val +
          value input.magnitude.limbs.val index.val)
    (post := fun returned => returned.1 = input ∧
      natDenote input.magnitude = value returned.2.1.val N.val * divisor.val + returned.2.2.val ∧
      returned.2.2.val < divisor.val)
    (body := fun (words, remainder, index) => Emit.divide_body input divisor words remainder index)
    (x := (Array.repeat N 0#u64, 0#u128, N))
  · rintro ⟨words, remainder, index⟩ ⟨bound, reduced, clear, arithmetic⟩
    dsimp only
    by_cases empty : index = 0#usize
    · subst index
      simp only [Emit.divide_body,
        free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word_loop.body,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨trivial, ?_, reduced⟩
      simpa only [show (0#usize : Usize).val = 0 from rfl, pow_zero, Nat.mul_one,
        value_zero, Nat.add_zero] using arithmetic
    · obtain ⟨previous, previous_call, previous_value⟩ := spec_imp_exists
        (Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
      have successor : index.val = previous.val + 1 := by scalar_tac
      have inside : previous.val < N.val := by omega
      obtain ⟨word, read, word_value⟩ := spec_imp_exists
        (Array.index_usize_spec input.magnitude.limbs previous (by simpa using inside))
      have digit : input.magnitude.limbs.val[previous.val]!.val = word.val := by
        have within : previous.val < input.magnitude.limbs.val.length := by simpa using inside
        simp only [getElem!_pos input.magnitude.limbs.val previous.val within, word_value]
      obtain ⟨high, quotient, rest, high_call, quotient_call, rest_call, equation, rest_reduced⟩ :=
        division_digit remainder word divisor positive reduced
      obtain ⟨updated, update, same⟩ := spec_imp_exists
        (Array.update_spec words previous (UScalar.cast .U64 quotient) (by simpa using inside))
      subst updated
      have flag : (index != 0#usize) = true := by simp [empty]
      simp only [Emit.divide_body,
        free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word_loop.body,
        flag, ↓reduceIte, previous_call, bind_tc_ok, high_call, reference.Register.impl.limbs,
        read, lift, quotient_call, update, rest_call, spec_ok]
      have all_clear := (value_zero_iff words.val index.val).mp clear
      have old_digit : words.val[previous.val]!.val = 0 := all_clear previous.val (by omega)
      have earlier : value words.val previous.val = 0 :=
        (value_zero_iff _ _).mpr (fun k before => all_clear k (by omega))
      refine ⟨⟨by omega, rest_reduced, ?_, ?_⟩, by omega⟩
      · rw [value_set_prefix _ _ _ _ (Nat.le_refl _)]
        exact earlier
      · have weight := value_set_weight words previous (UScalar.cast .U64 quotient) N.val inside (Nat.le_refl _)
        rw [old_digit, zero_mul, Nat.add_zero] at weight
        rw [weight]
        rw [successor, value_succ, digit, pow_succ] at arithmetic
        have scaled := congrArg (fun n => n * radix^previous.val) equation
        nlinarith only [arithmetic, scaled]
  · have zero := Navier.SourceProofs.Tolerance.value_repeat_zero (N := N) N.val (Nat.le_refl _)
    simp only [zero, show (0#u128 : U128).val = 0 from rfl, zero_mul, zero_add,
      add_zero, le_refl, and_true, natDenote, Navier.SourceProofs.Arithmetic.denote]
    exact ⟨trivial, positive⟩

theorem divide_word_successful {N : Usize} (ctx : Context) (input : Integer N) (divisor : U64)
    (output : Integer N) (next : Context)
    (actual : Emit.divide ctx input divisor = ok (.Ok output, next)) :
    0 < divisor.val ∧ intDenote output * (divisor.val : ℤ) = intDenote input := by
  unfold Emit.divide free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word at actual
  by_cases zero : divisor = 0#u64
  · simp [zero] at actual
  · rw [if_neg zero] at actual
    have positive : 0 < divisor.val := by scalar_tac
    refine ⟨positive, ?_⟩
    obtain ⟨⟨same, words, remainder⟩, loop_call, same_input, equation, _⟩ := spec_imp_exists
      (divide_loop_spec input divisor positive)
    dsimp only at same_input equation
    subst same
    dsimp only [Emit.divide_loop] at loop_call
    dsimp only at actual
    rw [loop_call, bind_tc_ok] at actual
    simp only [uncurry_apply_pair] at actual
    by_cases nonzero : remainder != 0#u128
    · simp [nonzero] at actual
    · rw [if_neg nonzero] at actual
      have remainder_zero : remainder.val = 0 := by scalar_tac
      simp only [reference.Register.from_limbs, bind_tc_ok] at actual
      obtain ⟨signed, signed_call, tail⟩ := bind_success _ _ _ actual
      obtain ⟨⟨noted, after⟩, _, tail⟩ := bind_success _ _ _ tail
      simp only [uncurry_apply_pair] at tail
      cases noted with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
        have same : signed = output := by
          exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
        subst signed
        have signed_value := ArithmeticFacts.signed_successful (⟨words⟩ : Register N) input.negative output signed_call
        have natural_equation : value words.val N.val * divisor.val = natDenote input.magnitude := by
          simpa only [remainder_zero, Nat.add_zero] using equation.symm
        have integer_equation : (value words.val N.val : ℤ) * (divisor.val : ℤ) =
            (natDenote input.magnitude : ℤ) := by exact_mod_cast natural_equation
        rw [signed_value]
        change (if input.negative then -(value words.val N.val : ℤ) else (value words.val N.val : ℤ)) *
          (divisor.val : ℤ) =
            (if input.negative then -(natDenote input.magnitude : ℤ) else (natDenote input.magnitude : ℤ))
        cases input.negative <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, integer_equation]

/-- Every premise is an actual successful emitted call. Resource guards and
capacity guards contribute no caller-supplied arithmetic certificate. -/
theorem verified : ReconstructionInterface.Operations := {
  decoded := decoded_successful
  shift := shift_successful
  divide_word := divide_word_successful
}

end Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionOperations

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionOperations.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionOperations.verified
