import Navier.Stokes3RationalDecoderCapture.Funs
import Navier.Arithmetic.ShiftedLimb
import Navier.Arithmetic.Square
import Navier.Stokes3NarrowDotFixedPilot.NarrowParts

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Inventory
open Navier.SourceProofs.Arithmetic (denote)
open Navier.SourceProofs.Arithmetic.Limbs

namespace NavierStokes3RationalDecoderCapture.Shift

open cartesian.stokes3.certificate.arithmetic

set_option exponentiation.threshold 16384

abbrev Words := Array U64 160#usize
abbrev wordsValue (a : Words) : Nat := value a.val 160

private theorem width : LIMBS = 160#usize := by rw [LIMBS, CERTIFICATE_LIMBS]

private theorem shifted_limb_same {N : Usize} (a : reference.Register N) (shift index : Usize) :
    reference.Register.shifted_limb a shift index = NavierArithmeticSource.reference.Register.shifted_limb a shift index := rfl

private theorem length_same (a : Words) :
    length a = NavierStokes3NarrowDotFixedPilot.cartesian.stokes3.certificate.arithmetic.length a := by
  unfold length NavierStokes3NarrowDotFixedPilot.cartesian.stokes3.certificate.arithmetic.length
  rw [width, NavierStokes3NarrowDotFixedPilot.cartesian.stokes3.certificate.arithmetic.LIMBS,
    NavierStokes3NarrowDotFixedPilot.cartesian.stokes3.certificate.arithmetic.CERTIFICATE_LIMBS]
  rfl

private theorem shift_loop_spec (shift : U32) (a : reference.Register 160#usize) (initial : Words) :
    shift_left_loop shift a initial 0#usize ⦃ returned =>
      wordsValue returned = denote a * 2 ^ shift.val % radix ^ 160 ⦄ := by
  unfold shift_left_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 160 - index.val)
    (inv := fun (words, index) => index.val ≤ 160 ∧
      value words.val index.val = denote a * 2 ^ shift.val % radix ^ index.val)
    (post := fun returned => wordsValue returned = denote a * 2 ^ shift.val % radix ^ 160)
    (body := fun (words, index) => shift_left_loop.body shift a words index)
    (x := (initial, 0#usize))
  · rintro ⟨words, index⟩ ⟨bound, arithmetic⟩
    dsimp only
    by_cases inside : index.val < 160
    · have admitted : index < 160#usize := by simpa using inside
      obtain ⟨limb, read, digit⟩ := spec_imp_exists
        (Navier.SourceProofs.Arithmetic.shifted_limb_spec a (UScalar.cast .Usize shift) index)
      obtain ⟨updated, update, same⟩ := spec_imp_exists
        (Array.update_spec words index limb (by simpa using inside))
      subst updated
      obtain ⟨next, advance, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have count : next.val = index.val + 1 := by scalar_tac
      have body : shift_left_loop.body shift a words index = ok (.cont (words.set index limb, next)) := by
        simp only [shift_left_loop.body, width, if_pos admitted, lift, bind_tc_ok,
          shifted_limb_same, read, update, advance]
      rw [body]
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [count, value_set_next _ _ _ inside, arithmetic, digit,
        U32.cast_Usize_val_eq, pow_succ]
      simpa only [Nat.mul_comm, Nat.add_comm] using
        (Nat.mod_mul (a := radix ^ index.val) (b := radix) (x := denote a * 2 ^ shift.val)).symm
    · have finished : ¬ index < 160#usize := by simpa using inside
      have count : index.val = 160 := by omega
      simp only [shift_left_loop.body, width, if_neg finished, spec_ok]
      simpa only [count] using arithmetic
  · simp [value_zero, Nat.mod_one]

/-- For an admitted nonzero source, the emitted full-width output scan writes
exactly the low 160 limbs of the left shift. -/
private theorem shift_loop_exact (shift : U32) (a : reference.Register 160#usize)
    (fits : denote a * 2 ^ shift.val < radix ^ 160) :
    ∃ out, shift_left_loop shift a (Array.repeat 160#usize 0#u64) 0#usize = ok out ∧
      wordsValue out = denote a * 2 ^ shift.val := by
  obtain ⟨out, called, arithmetic⟩ := spec_imp_exists (shift_loop_spec shift a _)
  rw [Nat.mod_eq_of_lt fits] at arithmetic
  exact ⟨out, called, arithmetic⟩

private theorem prefix_eq_of_suffix (words : Words) (count : Nat) (hcount : count ≤ 160)
    (suffix : ZeroSuffix words count) : wordsValue words = value words.val count := by
  have stable (last : Nat) (h : count ≤ last) (small : last ≤ 160) :
      value words.val last = value words.val count := by
    induction last with
    | zero =>
      have eq : count = 0 := by omega
      rw [eq]
    | succ last ih =>
      by_cases exactCount : count = last + 1
      · rw [exactCount]
      · let j : Fin 160 := ⟨last, by omega⟩
        have split := array_value_succ words j
        change value words.val (last + 1) = value words.val last + (arrayLimb words j).val * radix ^ last at split
        rw [suffix j (by dsimp [j]; omega)] at split
        simpa [split] using ih (by omega) (by omega)
  exact stable 160 hcount le_rfl

private theorem length_zero_spec (a : Words) : is_zero a ⦃ zero => zero = true ↔ wordsValue a = 0 ⦄ := by
  obtain ⟨n, called, meaning⟩ := spec_imp_exists (Navier.Stokes3NarrowDotFixedPilot.NarrowParts.length_spec a)
  obtain ⟨bounded, suffix, last⟩ := meaning
  rw [← length_same] at called
  unfold is_zero
  rw [called, bind_tc_ok, spec_ok]
  change decide (n = 0#usize) = true ↔ wordsValue a = 0
  rw [decide_eq_true_iff]
  constructor
  · rintro rfl
    simpa [value_zero] using prefix_eq_of_suffix a 0 (by decide) suffix
  · intro zero
    by_contra nonzero
    have positive : 0 < n.val := by scalar_tac
    let i : Fin 160 := ⟨n.val - 1, by omega⟩
    have digit : arrayLimb a i = 0#u64 := by
      have gone := (Navier.SourceProofs.Arithmetic.value_zero_iff a.val 160).mp zero i.val i.isLt
      apply UScalar.eq_of_val_eq
      unfold arrayLimb
      have inside : i.val < a.val.length := by rw [a.property]; exact i.isLt
      change (a.val[i.val]'inside).val = 0
      simpa only [getElem!_pos a.val i.val inside] using gone
    exact last i (by dsimp [i]; omega) digit

private theorem clz_value (x : U64) (positive : 0 < x.val) :
    (core.num.U64.leading_zeros x).val = 64 - Nat.log 2 x.val - 1 := by
  have nz : x.bv ≠ 0 := by
    intro h
    have result : x.bv.toNat = 0 := congrArg BitVec.toNat h
    exact positive.ne' result
  simp only [core.num.U64.leading_zeros, Aeneas.Std.BitVec.leadingZeros, nz, if_false, UScalar.val]
  change (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  omega

/-- The actual highest-word scan and `leading_zeros` produce the exact bit count. -/
private theorem bits_spec (a : Words) : bits a ⦃ count =>
    count.val ≤ 10240 ∧ (0 < wordsValue a → 2 ^ (count.val - 1) ≤ wordsValue a ∧ wordsValue a < 2 ^ count.val) ⦄ := by
  obtain ⟨n, called, meaning⟩ := spec_imp_exists (Navier.Stokes3NarrowDotFixedPilot.NarrowParts.length_spec a)
  obtain ⟨bounded, suffix, last⟩ := meaning
  rw [← length_same] at called
  unfold bits
  rw [called, bind_tc_ok]
  cases countEq : n.val with
  | zero =>
    simp only [spec_ok]
    have zero := prefix_eq_of_suffix a 0 (by decide) (countEq ▸ suffix)
    simp [zero, value_zero]
  | succ k =>
    have pos : 0 < n.val := by omega
    obtain ⟨i, indexCall, indexValue⟩ := spec_imp_exists
      (Usize.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
    have indexNat : i.val = k := by scalar_tac
    have inside : i.val < 160 := by omega
    let j : Fin 160 := ⟨i.val, inside⟩
    let digit := arrayLimb a j
    have read : Array.index_usize a i = ok digit := array_limb_read a i inside
    have nonzero : digit ≠ 0#u64 := last j (by dsimp [j]; omega)
    have dpos : 0 < digit.val := by scalar_tac
    have logBound : Nat.log 2 digit.val < 64 := Nat.log_lt_of_lt_pow dpos.ne' digit.hBounds
    let msw := UScalar.cast .U32 n
    have mswNat : msw.val = n.val := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 n (by scalar_tac)
    obtain ⟨pre, pcall, pv⟩ := spec_imp_exists
      (U32.sub_spec (x := msw) (y := 1#u32) (by scalar_tac))
    have preNat : pre.val = k := by scalar_tac
    obtain ⟨scaled, scall, sv⟩ := spec_imp_exists
      (U32.mul_spec (x := pre) (y := 64#u32) (by scalar_tac))
    have scaleNat : scaled.val = k * 64 := by scalar_tac
    obtain ⟨upper, ucall, uv⟩ := spec_imp_exists
      (U32.add_spec (x := scaled) (y := 64#u32) (by scalar_tac))
    have upperNat : upper.val = k * 64 + 64 := by scalar_tac
    have clz := clz_value digit dpos
    obtain ⟨result, bcall, bv⟩ := spec_imp_exists
      (U32.sub_spec (x := upper) (y := core.num.U64.leading_zeros digit) (by scalar_tac))
    have resultNat : result.val = k * 64 + Nat.log 2 digit.val + 1 := by scalar_tac
    simp only [lift, bind_tc_ok, ← show msw = UScalar.cast .U32 n by rfl,
      pcall, scall, ucall, indexCall, read, bcall, spec_ok]
    refine ⟨by omega, fun _ => ?_⟩
    have parts := prefix_eq_of_suffix a n.val bounded suffix
    have split := array_value_succ a j
    change value a.val (i.val + 1) = value a.val i.val + digit.val * radix ^ i.val at split
    have kn : n.val = i.val + 1 := by omega
    rw [kn, split, indexNat] at parts
    have radixPow : radix ^ k = 2 ^ (k * 64) := by rw [radix, ← pow_mul, Nat.mul_comm]
    have dlo := Nat.pow_log_le_self 2 dpos.ne'
    have dhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) digit.val
    have lowPart := value_bound a.val k
    rw [parts, resultNat, Nat.add_sub_cancel, pow_add, add_assoc, pow_add, ← radixPow]
    constructor
    · calc
        _ ≤ digit.val * radix ^ k := by
          simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (radix ^ k) dlo
        _ ≤ _ := Nat.le_add_left _ _
    · have after : digit.val + 1 ≤ 2 ^ (Nat.log 2 digit.val + 1) := dhi
      calc
        _ < radix ^ k + digit.val * radix ^ k := Nat.add_lt_add_right lowPart _
        _ = (digit.val + 1) * radix ^ k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        _ ≤ radix ^ k * 2 ^ (Nat.log 2 digit.val + 1) := by
          simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (radix ^ k) after

private theorem radix_width : radix ^ 160 = 2 ^ 10240 := by
  change ((2 : Nat) ^ 64) ^ 160 = 2 ^ 10240
  rw [← pow_mul]

/-- The outer checked shift cannot refuse when both the scalar count and the shifted value fit. -/
theorem shift_left_fits (a : Words) (shift : U32) (small : shift.val ≤ 2045)
    (fits : wordsValue a * 2 ^ shift.val < radix ^ 160) :
    ∃ out, shift_left a shift = ok (.Ok out) ∧ wordsValue out = wordsValue a * 2 ^ shift.val := by
  obtain ⟨zero, zeroCall, isZero⟩ := spec_imp_exists (length_zero_spec a)
  cases zero
  · have nonzero : wordsValue a ≠ 0 := fun hz => by simpa using isZero.mpr hz
    obtain ⟨count, bitsCall, widthBound, bitBounds⟩ := spec_imp_exists (bits_spec a)
    obtain ⟨low, _⟩ := bitBounds (Nat.pos_of_ne_zero nonzero)
    have plusBound : count.val + shift.val ≤ 10240 := by
      by_contra! large
      have seq : 10240 ≤ count.val - 1 + shift.val := by omega
      have towards := Nat.pow_le_pow_right (by decide : 2 > 0) seq
      rw [pow_add] at towards
      have h := towards.trans (Nat.mul_le_mul_right (2 ^ shift.val) low)
      rw [radix_width] at fits
      exact (not_lt_of_ge h) fits
    have addFits : count.val + shift.val ≤ U32.max := by have := small; scalar_tac
    obtain ⟨sum, call, total⟩ := spec_imp_exists
      (U32.add_spec (x := count) (y := shift) addFits)
    have room : ¬ sum > 10240#u32 := by scalar_tac
    let register : reference.Register 160#usize := ⟨a⟩
    obtain ⟨out, outCall, exactValue⟩ := shift_loop_exact shift register fits
    refine ⟨out, ?_, exactValue⟩
    have castWidth : UScalar.cast .U32 160#usize = 160#u32 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]
      rfl
    have widthProduct : (160#u32 * 64#u32 : Result U32) = ok 10240#u32 := by rfl
    simp only [shift_left, zeroCall, bind_tc_ok, Bool.false_eq_true, if_false, bitsCall, call,
      width, lift, castWidth, widthProduct, if_neg room, reference.Register.from_limbs,
      ← show register = ⟨a⟩ from rfl, outCall]
  · have numZero : wordsValue a = 0 := isZero.mp rfl
    refine ⟨a, ?_, by rw [numZero, Nat.zero_mul]⟩
    simp only [shift_left, zeroCall, bind_tc_ok, if_true]

/-- The actual two stores contain the low and high parts of the original `u128`. -/
theorem from_u128_exact (x : U128) :
    ∃ words, from_u128 x = ok words ∧ wordsValue words = x.val := by
  let initial : Words := Array.repeat 160#usize 0#u64
  let low := UScalar.cast .U64 x
  obtain ⟨highWide, highCall, highValue, _⟩ := spec_imp_exists
    (U128.ShiftRight_IScalar_spec x 64#i32 (by decide) (by decide))
  let high := UScalar.cast .U64 highWide
  let firstWords := initial.set 0#usize low
  let final := firstWords.set 1#usize high
  have lowCall : Array.update initial 0#usize low = ok firstWords := rfl
  have updateHigh : Array.update firstWords 1#usize high = ok final := rfl
  refine ⟨final, ?_, ?_⟩
  · simp only [from_u128, lift, bind_tc_ok, ← show initial = Array.repeat 160#usize 0#u64 from rfl,
      ← show low = UScalar.cast .U64 x from rfl, lowCall, highCall,
      ← show high = UScalar.cast .U64 highWide from rfl, updateHigh]
  · have empty : Navier.SourceProofs.Arithmetic.Square.ZeroSuffix initial 0 :=
      Navier.SourceProofs.Arithmetic.Square.zero_suffix_repeat
    have tail0 := Navier.SourceProofs.Arithmetic.Square.zero_suffix_set_next initial 0#usize low empty
    have tail1 := Navier.SourceProofs.Arithmetic.Square.zero_suffix_set_next firstWords 1#usize high tail0
    have lowValue : low.val = x.val % radix := by
      change (UScalar.cast .U64 x).val = _
      rw [UScalar.cast_val_eq]
      rfl
    have highExact : highWide.val = x.val / radix := by
      simpa only [Nat.shiftRight_eq_div_pow, show (64#i32).toNat = 64 by rfl] using highValue
    have highFits : highWide.val < radix := by
      rw [highExact]
      exact (Nat.div_lt_iff_lt_mul (by decide)).2 x.hBounds
    have highC : high.val = x.val / radix := by
      change (UScalar.cast .U64 highWide).val = _
      rw [UScalar.cast_val_eq]
      change highWide.val % radix = x.val / radix
      rwa [Nat.mod_eq_of_lt highFits]
    have first := value_set_next initial 0#usize low (by decide)
    have second := value_set_next firstWords 1#usize high (by decide)
    change value firstWords.val 1 = value initial.val 0 + low.val * radix ^ 0 at first
    change value final.val 2 = value firstWords.val 1 + high.val * radix ^ 1 at second
    rw [prefix_eq_of_suffix final 2 (by decide) tail1, second, first, value_zero, lowValue, highC]
    simpa [Nat.mul_comm] using Nat.mod_add_div x.val radix

end NavierStokes3RationalDecoderCapture.Shift

/-- info: 'NavierStokes3RationalDecoderCapture.Shift.shift_left_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RationalDecoderCapture.Shift.shift_left_fits

/-- info: 'NavierStokes3RationalDecoderCapture.Shift.from_u128_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RationalDecoderCapture.Shift.from_u128_exact
