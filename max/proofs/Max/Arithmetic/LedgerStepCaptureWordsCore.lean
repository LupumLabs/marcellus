import Max.Arithmetic.LedgerStepCaptureIndex

/-!
# Signs, comparisons and conversions of captured words

Shared facts about sixteen-limb magnitudes, and specifications of the extracted word helpers that
involve no carry chain: the zero test, the magnitude comparison, sign normalization, the zero
word, conversion from `u64` and `i128`, negation, absolute value and the sign test.
-/

namespace Max.LedgerStepCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxLedgerStepSource
open RotationPolygonWords RotationPolygonWords.Digits

set_option autoImplicit false

/-- The extracted limb count. -/
theorem limbs_eq : ledger_step.word.LIMBS = 16#usize := by
  unfold ledger_step.word.LIMBS
  rfl

/-- The extracted radix. -/
theorem radix_eq : ledger_step.word.RADIX = 4294967296#u64 := by
  unfold ledger_step.word.RADIX
  rfl

/-- The model's word bound is `radix ^ 16`. -/
theorem wordBound_eq : Max.LedgerStepReplay.wordBound = radix ^ 16 := by
  unfold Max.LedgerStepReplay.wordBound
  rw [show (512 : ℕ) = 32 * 16 from rfl, Nat.pow_mul]

/-- Every magnitude is below `radix ^ 16`. -/
theorem magnitude_lt (a : Limbs) : magnitude a < radix ^ 16 := by
  have h := value_lt a.val
  rw [a.property] at h
  exact h

/-- A positive part above sixteen limbs puts the value at or above `radix ^ 16`. -/
theorem overflow_of_remaining {lo remaining value : Nat}
    (sum : lo + radix ^ 16 * remaining = value) (positive : 0 < remaining) :
    radix ^ 16 ≤ value := by
  rw [← sum]
  exact (Nat.le_mul_of_pos_right _ positive).trans (Nat.le_add_left _ _)

private theorem zero_loop (a : Limbs) (i : Usize) (h : i.val ≤ 16) :
    ledger_step.word.is_zero_loop a i = ok (decide (digitsValue (a.val.drop i.val) = 0)) := by
  by_cases more : i.val < 16
  · let d := digit a i.val
    have read := index a i more
    have step := drop_step a i.val more
    change digitsValue _ = d.val + radix * _ at step
    by_cases zero : d = 0#u32
    · obtain ⟨j, inc, jv⟩ := usize_succ i 16 (by omega)
      have body : ledger_step.word.is_zero_loop.body a i = ok (cont j) := by
        simp only [ledger_step.word.is_zero_loop.body, limbs_eq,
          if_pos (show i < 16#usize from more), read, bind_tc_ok,
          ← show d = digit a i.val from rfl, zero, bne_self_eq_false, Bool.false_eq_true,
          if_false, inc]
      change loop _ i = _
      rw [loop.eq_1]
      simp only [body]
      change ledger_step.word.is_zero_loop a j = _
      rw [zero_loop a j (by omega)]
      simp [step, zero, jv]
    · have nz : d.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      have nz' : digitsValue (a.val.drop i.val) ≠ 0 := by rw [step]; omega
      change loop _ i = _
      rw [loop.eq_1]
      simp only [ledger_step.word.is_zero_loop.body, limbs_eq, UScalar.lt_equiv,
        show (16#usize : Usize).val = 16 by simp, more, if_true, read, bind_tc_ok,
        ← show d = digit a i.val from rfl]
      simp [zero, nz']
  · have empty : a.val.drop i.val = [] :=
      List.drop_eq_nil_of_le (by simpa [a.property] using Nat.le_of_not_gt more)
    change loop _ i = _
    rw [loop.eq_1]
    simp [ledger_step.word.is_zero_loop.body, limbs_eq, UScalar.lt_equiv, more, empty,
      digitsValue]
termination_by 16 - i.val
decreasing_by omega

theorem is_zero_spec (a : Limbs) :
    ledger_step.word.is_zero a = ok (decide (magnitude a = 0)) := by
  simp [ledger_step.word.is_zero, zero_loop a 0#usize (by simp), magnitude]

private theorem extend_order {a b scale x y : Nat} (ha : a < scale) (hb : b < scale) :
    a + scale * x ≤ b + scale * y ↔ x < y ∨ x = y ∧ a ≤ b := by
  rcases lt_trichotomy x y with h | rfl | h
  · have step := Nat.mul_le_mul_left scale (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at step
    omega
  · simp
  · have step := Nat.mul_le_mul_left scale (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at step
    omega

private theorem compare_loop (x y : Limbs) (flag : Bool) (i : Usize) (h : i.val ≤ 16)
    (past : flag = decide (low x i.val ≤ low y i.val)) :
    ledger_step.word.at_most_loop x y flag i = ok (decide (magnitude x ≤ magnitude y)) := by
  by_cases more : i.val < 16
  · obtain ⟨j, inc, jv⟩ := usize_succ i 16 (by omega)
    let a := digit x i.val
    let b := digit y i.val
    let next := if a != b then decide (a < b) else flag
    have nextPast : next = decide (low x j.val ≤ low y j.val) := by
      simp only [jv, low_succ x i.val more, low_succ y i.val more,
        extend_order (low_lt x _ h) (low_lt y _ h)]
      change next = decide (a.val < b.val ∨ a.val = b.val ∧ _)
      by_cases same : a = b
      · simp [next, same, past]
      · have distinct : a.val ≠ b.val := fun hv => same (UScalar.eq_of_val_eq hv)
        simp [next, same, distinct, UScalar.lt_equiv]
    have body : ledger_step.word.at_most_loop.body x y flag i = ok (cont (next, j)) := by
      simp only [ledger_step.word.at_most_loop.body, limbs_eq, UScalar.lt_equiv,
        show (16#usize : Usize).val = 16 by simp, more, if_true, index x i more, index y i more,
        bind_tc_ok]
      by_cases same : a = b <;>
        simp [← show a = digit x i.val from rfl, ← show b = digit y i.val from rfl,
          next, same, inc, UScalar.lt_equiv]
    change loop _ (flag, i) = _
    rw [loop.eq_1]
    simp only [body]
    exact compare_loop x y next j (by omega) nextPast
  · have fin : i.val = (16#usize : Usize).val := by change i.val = 16; omega
    rw [fin, low_full, low_full] at past
    change loop _ (flag, i) = _
    rw [loop.eq_1]
    simp [ledger_step.word.at_most_loop.body, limbs_eq, UScalar.lt_equiv, more, past, magnitude]
termination_by 16 - i.val
decreasing_by omega

theorem at_most_spec (a b : Limbs) :
    ledger_step.word.at_most a b = ok (decide (magnitude a ≤ magnitude b)) :=
  compare_loop a b true 0#usize (by decide) (by simp)

theorem signed_spec (negative : Bool) (a : Limbs) :
    ∃ w, ledger_step.word.signed negative a = ok w ∧ w.limbs = a ∧
      Word.val w = (if negative then -(magnitude a : ℤ) else magnitude a) ∧ Word.Canonical w := by
  cases negative
  · refine ⟨{ negative := false, limbs := a }, ?_, rfl, ?_, ?_⟩
    · simp [ledger_step.word.signed]
    · simp [Word.val]
    · simp [Word.Canonical]
  · refine ⟨{ negative := !decide (magnitude a = 0), limbs := a }, ?_, rfl, ?_, ?_⟩
    · simp [ledger_step.word.signed, is_zero_spec]
    · by_cases z : magnitude a = 0 <;> simp [Word.val, z]
    · intro h
      simpa using h

theorem zero_spec :
    Word.val ledger_step.word.Word.ZERO = 0 ∧ Word.Canonical ledger_step.word.Word.ZERO := by
  unfold ledger_step.word.Word.ZERO
  simp [Word.val, Word.Canonical, magnitude, Std.Array.repeat_val]

/-- Division of a 64-bit word by the radix yields a low limb and a high part below the radix. -/
theorem split_word (s : U64) :
    ∃ r q : U64, s % ledger_step.word.RADIX = ok r ∧ s / ledger_step.word.RADIX = ok q ∧
      (UScalar.cast .U32 r).val + radix * q.val = s.val ∧ q.val < radix := by
  have radixVal : ledger_step.word.RADIX.val = radix := by rw [radix_eq]; rfl
  have nonzero : ledger_step.word.RADIX.val ≠ 0 := by rw [radixVal]; decide
  obtain ⟨r, remRun, rv⟩ := spec_imp_exists (U64.rem_spec s nonzero)
  obtain ⟨q, divRun, qv⟩ := spec_imp_exists (U64.div_spec s nonzero)
  rw [radixVal] at rv qv
  have small : r.val < radix := rv ▸ Nat.mod_lt _ (by decide)
  refine ⟨r, q, remRun, divRun, ?_, ?_⟩
  · rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 r small, rv, qv]
    exact Nat.mod_add_div _ _
  · rw [qv, Nat.div_lt_iff_lt_mul (by decide : 0 < radix)]
    exact s.bv.isLt

theorem from_u64_spec (x : U64) :
    ∃ w, ledger_step.word.Word.from_u64 x = ok w ∧ Word.val w = x.val ∧ Word.Canonical w := by
  obtain ⟨r, q, remRun, divRun, exactValue, small⟩ := split_word x
  let empty := Std.Array.repeat 16#usize 0#u32
  let a := empty.set 0#usize (UScalar.cast .U32 r)
  let b := a.set 1#usize (UScalar.cast .U32 q)
  have setLow := update empty 0#usize (UScalar.cast .U32 r) (by decide)
  have setHigh := update a 1#usize (UScalar.cast .U32 q) (by decide)
  have mag : magnitude b = x.val := by
    change (UScalar.cast .U32 r).val + radix * (UScalar.cast .U32 q).val = x.val
    rwa [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 q small]
  refine ⟨{ negative := false, limbs := b }, ?_, ?_, by simp [Word.Canonical]⟩
  · simp only [ledger_step.word.Word.from_u64, remRun, divRun, lift, bind_tc_ok, setLow, setHigh,
      ← show empty = Std.Array.repeat 16#usize 0#u32 from rfl,
      ← show a = empty.set 0#usize (UScalar.cast .U32 r) from rfl, b]
  · simp [Word.val, mag]

theorem neg_spec (w : ledger_step.word.Word) :
    ∃ v, ledger_step.word.Word.neg w = ok v ∧ Word.val v = -Word.val w ∧ Word.Canonical v := by
  obtain ⟨v, run, limbs, value, canonical⟩ := signed_spec (!w.negative) w.limbs
  refine ⟨v, by simpa [ledger_step.word.Word.neg] using run, ?_, canonical⟩
  rw [value]
  cases h : w.negative <;> simp [Word.val, h]

theorem abs_spec (w : ledger_step.word.Word) :
    ∃ v, ledger_step.word.Word.abs w = ok v ∧ Word.val v = |Word.val w| ∧ Word.Canonical v := by
  refine ⟨{ w with negative := false }, rfl, ?_, by simp [Word.Canonical]⟩
  cases h : w.negative <;> simp [Word.val, h]

theorem is_negative_spec (w : ledger_step.word.Word) (canonical : Word.Canonical w) :
    ledger_step.word.Word.is_negative w = ok (decide (Word.val w < 0)) := by
  simp only [ledger_step.word.Word.is_negative]
  cases h : w.negative
  · simp [Word.val, h]
  · have nz := canonical h
    simp [Word.val, h]
    omega

private theorem split_low (c i k : ℕ) :
    radix ^ i * (c % radix) + radix ^ (i + 1) * (c / radix % radix ^ k) =
      radix ^ i * (c % radix ^ (k + 1)) := by
  rw [pow_succ' radix k, Nat.mod_mul, pow_succ]
  ring

private theorem value_split (a : Limbs) (i : ℕ) (h : i ≤ 16) :
    digitsValue a.val = low a i + radix ^ i * digitsValue (a.val.drop i) := by
  have length : (a.val.take i).length = i := by simp [a.property, h]
  conv_lhs => rw [← List.take_append_drop i a.val]
  rw [value_append, length, low]

private theorem i128_loop (radixW : U128) (radixVal : radixW.val = radix) (cur : U128)
    (limbs : Limbs) (i : Usize) (h : i.val ≤ 4)
    (rest : digitsValue (limbs.val.drop i.val) = 0) :
    ∃ out, ledger_step.word.Word.from_i128_loop radixW cur limbs i = ok out ∧
      digitsValue out.val = low limbs i.val + radix ^ i.val * (cur.val % radix ^ (4 - i.val)) := by
  by_cases more : i.val < 4
  · have nonzero : radixW.val ≠ 0 := by rw [radixVal]; decide
    obtain ⟨x, remRun, xv⟩ := spec_imp_exists (U128.rem_spec cur nonzero)
    obtain ⟨c, divRun, cv⟩ := spec_imp_exists (U128.div_spec cur nonzero)
    rw [radixVal] at xv cv
    have small : x.val < 2 ^ 32 := xv ▸ Nat.mod_lt _ (by decide)
    have yv : (UScalar.cast .U32 x).val = cur.val % radix := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x small, xv]
    obtain ⟨j, inc, jv⟩ := usize_succ i 16 (by omega)
    have inside : i.val < (16#usize : Usize).val := by change i.val < 16; omega
    have write := update limbs i (UScalar.cast .U32 x) inside
    have step := drop_step limbs i.val inside
    have tail : digitsValue (limbs.val.drop (i.val + 1)) = 0 := by
      rw [rest] at step
      have positive : 0 < radix := by decide
      rcases Nat.eq_zero_of_add_eq_zero step.symm with ⟨_, high⟩
      exact (Nat.mul_eq_zero.mp high).resolve_left positive.ne'
    have rest' : digitsValue ((limbs.set i (UScalar.cast .U32 x)).val.drop j.val) = 0 := by
      rw [Std.Array.set_val_eq, List.drop_set, jv, if_pos (Nat.lt_succ_self _), tail]
    obtain ⟨out, run, value⟩ :=
      i128_loop radixW radixVal c (limbs.set i (UScalar.cast .U32 x)) j (by omega) rest'
    refine ⟨out, ?_, ?_⟩
    · have body : ledger_step.word.Word.from_i128_loop.body radixW cur limbs i =
          ok (cont (c, limbs.set i (UScalar.cast .U32 x), j)) := by
        simp only [ledger_step.word.Word.from_i128_loop.body, if_pos (show i < 4#usize from more),
          remRun, lift, bind_tc_ok, write, divRun, inc]
      change loop _ (cur, limbs, i) = _
      rw [loop.eq_1]
      simp only [body]
      exact run
    · rw [value, jv, low_set_succ limbs i _ inside, yv, cv, add_assoc,
        show 4 - i.val = (4 - (i.val + 1)) + 1 by omega, ← split_low]
  · have finish : i.val = 4 := by omega
    refine ⟨limbs, ?_, ?_⟩
    · change loop _ (cur, limbs, i) = _
      rw [loop.eq_1]
      simp [ledger_step.word.Word.from_i128_loop.body, UScalar.lt_equiv, more]
    · rw [value_split limbs i.val (by omega), rest, finish]
      simp [Nat.mod_one]
termination_by 4 - i.val
decreasing_by omega

private theorem i128_finish (x : I128) (m : U128) (mv : m.val = x.val.natAbs) :
    ∃ w, (do
          let limbs1 ← ledger_step.word.Word.from_i128_loop
            (UScalar.cast UScalarTy.U128 ledger_step.word.RADIX) m (Std.Array.repeat 16#usize 0#u32)
            0#usize
          ok ({ negative := decide (x < 0#i128), limbs := limbs1 } : ledger_step.word.Word)) =
        ok w ∧ Word.val w = x.val ∧ Word.Canonical w := by
  have radixVal : (UScalar.cast .U128 ledger_step.word.RADIX).val = radix := by
    rw [UScalar.cast_val_eq, radix_eq]
    rfl
  obtain ⟨out, run, value⟩ := i128_loop _ radixVal m (Std.Array.repeat 16#usize 0#u32) 0#usize
    (by decide) (by rw [Std.Array.repeat_val]; simpa using zeros 16)
  have small : m.val < radix ^ 4 := m.bv.isLt
  have mag : magnitude out = x.val.natAbs := by
    rw [magnitude, value, ← mv]
    simp [Nat.mod_eq_of_lt small, low, digitsValue]
  refine ⟨{ negative := decide (x < 0#i128), limbs := out }, by simp [run], ?_, ?_⟩
  · by_cases negative : x.val < 0
    · simp [Word.val, IScalar.lt_equiv, negative, mag, abs_of_neg negative]
    · simp [Word.val, IScalar.lt_equiv, negative, mag, abs_of_nonneg (not_lt.mp negative)]
  · intro h
    simp [IScalar.lt_equiv] at h
    rw [mag]
    omega

theorem from_i128_spec (x : I128) :
    ∃ w, ledger_step.word.Word.from_i128 x = ok w ∧ Word.val w = x.val ∧ Word.Canonical w := by
  simp only [ledger_step.word.Word.from_i128, lift, bind_tc_ok]
  have hi : x.val < 2 ^ 127 := by scalar_tac
  have lo : -2 ^ 127 ≤ x.val := by scalar_tac
  by_cases nonneg : 0 ≤ x.val
  · simp only [ge_iff_le, IScalar.le_equiv, show (0#i128 : I128).val = 0 by simp, nonneg, if_true,
      bind_tc_ok]
    apply i128_finish
    rw [IScalar.hcast_val_eq]
    simp only [UScalarTy.numBits]
    omega
  · simp only [ge_iff_le, IScalar.le_equiv, show (0#i128 : I128).val = 0 by simp, nonneg, if_false]
    obtain ⟨i, addRun, iv⟩ :=
      spec_imp_exists (I128.add_spec (x := x) (y := 1#i128) (by scalar_tac) (by scalar_tac))
    have notMin : i ≠ IScalar.min .I128 := by scalar_tac
    obtain ⟨j, negRun, jv⟩ := spec_imp_exists (HNeg.hNeg.step i notMin)
    have castVal : (IScalar.hcast .U128 j).val = (-(x.val + 1)).toNat := by
      rw [IScalar.hcast_val_eq]
      simp only [UScalarTy.numBits]
      simp at iv
      omega
    obtain ⟨m, mRun, mv⟩ := spec_imp_exists (U128.add_spec (x := IScalar.hcast .U128 j)
      (y := 1#u128) (by scalar_tac))
    have body : (do
        let i ← x + 1#i128
        let i1 ← -.i
        IScalar.hcast UScalarTy.U128 i1 + 1#u128) = ok m := by
      simp only [addRun, negRun, bind_tc_ok, mRun]
    rw [body, bind_tc_ok]
    apply i128_finish
    rw [mv, castVal]
    simp
    omega

end Max.LedgerStepCapture
