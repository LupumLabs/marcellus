import Max.Arithmetic.LedgerStepCaptureWordsCore
import Mathlib.Tactic.LinearCombination

/-!
# Addition and subtraction of ledger step words

The magnitude loops `add_magnitudes` and `sub_magnitudes` of `Max.LedgerStepSource` against
`magnitude`, and the signed `Word.add` and `Word.sub` against the model's `word`.
-/

namespace Max.LedgerStepCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxLedgerStepSource
open Max.RotationPolygonWords (radix)
open Max.RotationPolygonWords.Digits (low digit index update low_succ low_set_succ low_full
  value_lt)

set_option autoImplicit false

/-! ## Magnitudes -/

private theorem below (i : Usize) (h : i.val < 16) : i < ledger_step.word.LIMBS := by
  rw [ledger_step.word.LIMBS]
  exact h

private theorem not_below (i : Usize) (h : ¬ i.val < 16) : ¬ i < ledger_step.word.LIMBS := by
  rw [ledger_step.word.LIMBS]
  exact h

private theorem add_digits (x y : U32) (c : U64) (hc : c.val < radix) :
    ∃ t s : U64, UScalar.cast .U64 x + UScalar.cast .U64 y = ok t ∧ t + c = ok s ∧
      s.val = x.val + y.val + c.val := by
  have xBound := U32.lt_succ_max x
  have yBound := U32.lt_succ_max y
  have fit : (UScalar.cast .U64 x).val + (UScalar.cast .U64 y).val ≤ U64.max := by
    rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq, U64.max_eq]
    omega
  obtain ⟨t, tr, tv⟩ := spec_imp_exists (U64.add_spec fit)
  rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq] at tv
  have fit' : t.val + c.val ≤ U64.max := by
    change c.val < 4294967296 at hc
    rw [U64.max_eq]
    omega
  obtain ⟨s, sr, sv⟩ := spec_imp_exists (U64.add_spec fit')
  exact ⟨t, s, tr, sr, by rw [sv, tv]⟩

/-- Carry invariant: the digits written so far plus the pending carry at the current place add up
to the low digits of `x` and `y`. -/
private theorem add_loop (x y a : Limbs) (carry : U64) (i : Usize)
    (bound : i.val ≤ 16) (small : carry.val < radix)
    (past : low a i.val + radix ^ i.val * carry.val = low x i.val + low y i.val) :
    ∃ out c, ledger_step.word.add_magnitudes_loop x y a carry i = ok (out, c) ∧
      magnitude out + radix ^ 16 * c.val = magnitude x + magnitude y := by
  by_cases more : i.val < 16
  · let left := digit x i.val
    let right := digit y i.val
    obtain ⟨t, s, tr, sr, sv⟩ := add_digits left right carry small
    obtain ⟨r, q, remRun, divRun, split, qSmall⟩ := split_word s
    let v := UScalar.cast .U32 r
    obtain ⟨j, inc, jv⟩ := usize_succ i 16 more
    have body : ledger_step.word.add_magnitudes_loop.body x y a carry i =
        ok (cont (a.set i v, q, j)) := by
      simp only [ledger_step.word.add_magnitudes_loop.body, if_pos (below i more),
        index x i more, index y i more, lift, bind_tc_ok,
        ← show left = digit x i.val from rfl, ← show right = digit y i.val from rfl, tr, sr,
        remRun, ← show v = UScalar.cast .U32 r from rfl, update a i v more, divRun, inc]
    have limb : v.val + radix * q.val = left.val + right.val + carry.val := split.trans sv
    have nextPast : low (a.set i v) j.val + radix ^ j.val * q.val =
        low x j.val + low y j.val := by
      rw [jv, low_set_succ a i v more, low_succ x _ more, low_succ y _ more, pow_succ]
      change _ = (low x i.val + radix ^ i.val * left.val) +
        (low y i.val + radix ^ i.val * right.val)
      linear_combination past + radix ^ i.val * limb
    obtain ⟨out, c, run, exactValue⟩ := add_loop x y (a.set i v) q j (by omega) qSmall nextPast
    refine ⟨out, c, ?_, exactValue⟩
    change loop _ (a, carry, i) = _
    rw [loop.eq_1]
    simp only [body]
    exact run
  · have finish : i.val = (16#usize : Usize).val := by change i.val = 16; omega
    refine ⟨a, carry, ?_, ?_⟩
    · change loop _ (a, carry, i) = _
      rw [loop.eq_1]
      simp only [ledger_step.word.add_magnitudes_loop.body, if_neg (not_below i more)]
    · rw [finish, low_full, low_full, low_full] at past
      exact past
termination_by 16 - i.val
decreasing_by omega

/-- Magnitude addition returns the exact sum below `2 ^ 512` and `none` otherwise. -/
theorem add_magnitudes_spec (a b : Limbs) :
    MagChecked (ledger_step.word.add_magnitudes a b) (magnitude a + magnitude b) := by
  obtain ⟨out, c, run, conserved⟩ :=
    add_loop a b (Std.Array.repeat 16#usize 0#u32) 0#u64 0#usize (by decide) (by decide)
      (by simp)
  by_cases zero : c = 0#u64
  · subst zero
    have exactValue : magnitude out = magnitude a + magnitude b := by simpa using conserved
    refine ⟨some out, by simp [ledger_step.word.add_magnitudes, run], ?_⟩
    rw [Option.map_some, if_pos (by rw [wordBound_eq, ← exactValue]; exact magnitude_lt out),
      exactValue]
  · have big := overflow_of_remaining conserved
      (Nat.pos_of_ne_zero (fun h => zero (UScalar.eq_of_val_eq h)))
    refine ⟨none, by simp [ledger_step.word.add_magnitudes, run, zero], ?_⟩
    rw [Option.map_none, if_neg (by rw [wordBound_eq]; omega)]

/-- Borrow invariant: the digits written so far and the low digits of `y` add up to the low digits
of `x` plus the pending borrow at the current place. -/
private theorem sub_loop (x y a : Limbs) (borrow : U64) (i : Usize)
    (bound : i.val ≤ 16) (small : borrow.val ≤ 1)
    (past : low a i.val + low y i.val = low x i.val + radix ^ i.val * borrow.val) :
    ∃ out b, ledger_step.word.sub_magnitudes_loop x y a borrow i = ok out ∧ b ≤ 1 ∧
      magnitude out + magnitude y = magnitude x + radix ^ 16 * b := by
  by_cases more : i.val < 16
  · let left := digit x i.val
    let right := digit y i.val
    obtain ⟨j, inc, jv⟩ := usize_succ i 16 more
    have leftV := U32.cast_U64_val_eq left
    have leftBound := U32.lt_succ_max left
    have rightBound := U32.lt_succ_max right
    have fitS : (UScalar.cast .U64 right).val + borrow.val ≤ U64.max := by
      rw [U32.cast_U64_val_eq, U64.max_eq]
      omega
    obtain ⟨s, sr, sv⟩ := spec_imp_exists (U64.add_spec fitS)
    rw [U32.cast_U64_val_eq] at sv
    by_cases fits : s ≤ UScalar.cast .U64 left
    · have fitsV : s.val ≤ (UScalar.cast .U64 left).val := (UScalar.le_equiv _ _).mp fits
      obtain ⟨d, dr, dv, _⟩ := spec_imp_exists (U64.sub_spec fitsV)
      rw [leftV] at dv
      let v := UScalar.cast .U32 d
      have vv : v.val = d.val := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 d (by
        change d.val < 4294967296
        omega)
      have body : ledger_step.word.sub_magnitudes_loop.body x y a borrow i =
          ok (cont (a.set i v, 0#u64, j)) := by
        simp only [ledger_step.word.sub_magnitudes_loop.body, if_pos (below i more),
          index x i more, index y i more, lift, bind_tc_ok,
          ← show left = digit x i.val from rfl, ← show right = digit y i.val from rfl, sr,
          if_pos fits, dr, ← show v = UScalar.cast .U32 d from rfl, update a i v more, inc]
        rfl
      have limb : v.val + right.val + borrow.val = left.val := by
        rw [vv, dv]
        rw [leftV] at fitsV
        omega
      have nextPast : low (a.set i v) j.val + low y j.val =
          low x j.val + radix ^ j.val * (0#u64 : U64).val := by
        rw [jv, low_set_succ a i v more, low_succ x _ more, low_succ y _ more,
          show (0#u64 : U64).val = 0 by rfl, mul_zero, add_zero]
        change _ + (low y i.val + radix ^ i.val * right.val) =
          low x i.val + radix ^ i.val * left.val
        linear_combination past + radix ^ i.val * limb
      obtain ⟨out, b, run, bSmall, exactValue⟩ :=
        sub_loop x y (a.set i v) 0#u64 j (by omega) (by decide) nextPast
      refine ⟨out, b, ?_, bSmall, exactValue⟩
      change loop _ (a, borrow, i) = _
      rw [loop.eq_1]
      simp only [body]
      exact run
    · have fitsV : ¬ s.val ≤ left.val := by
        rw [← leftV]
        exact fun h => fits ((UScalar.le_equiv _ _).mpr h)
      have radixVal : ledger_step.word.RADIX.val = radix := by
        rw [ledger_step.word.RADIX]
        rfl
      have fitE : (UScalar.cast .U64 left).val + ledger_step.word.RADIX.val ≤ U64.max := by
        rw [leftV, radixVal, U64.max_eq]
        change _ + 4294967296 ≤ _
        omega
      obtain ⟨e, er, ev⟩ := spec_imp_exists (U64.add_spec fitE)
      rw [leftV, radixVal] at ev
      have fitD : s.val ≤ e.val := by
        rw [ev]
        change _ ≤ _ + 4294967296
        omega
      obtain ⟨d, dr, dv, _⟩ := spec_imp_exists (U64.sub_spec fitD)
      let v := UScalar.cast .U32 d
      have vv : v.val = d.val := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 d (by
        change d.val < 4294967296
        rw [dv, ev]
        change _ < 4294967296 at rightBound leftBound
        change left.val + 4294967296 - s.val < _
        omega)
      have body : ledger_step.word.sub_magnitudes_loop.body x y a borrow i =
          ok (cont (a.set i v, 1#u64, j)) := by
        simp only [ledger_step.word.sub_magnitudes_loop.body, if_pos (below i more),
          index x i more, index y i more, lift, bind_tc_ok,
          ← show left = digit x i.val from rfl, ← show right = digit y i.val from rfl, sr,
          if_neg fits, er, dr, ← show v = UScalar.cast .U32 d from rfl, update a i v more, inc]
        rfl
      have limb : v.val + right.val + borrow.val = left.val + radix := by
        rw [vv, dv, ev]
        change _ + _ + _ = _ + 4294967296
        change left.val + 4294967296 - s.val + _ + _ = _
        omega
      have nextPast : low (a.set i v) j.val + low y j.val =
          low x j.val + radix ^ j.val * (1#u64 : U64).val := by
        rw [jv, low_set_succ a i v more, low_succ x _ more, low_succ y _ more,
          show (1#u64 : U64).val = 1 by rfl, mul_one, pow_succ]
        change _ + (low y i.val + radix ^ i.val * right.val) =
          low x i.val + radix ^ i.val * left.val + _
        linear_combination past + radix ^ i.val * limb
      obtain ⟨out, b, run, bSmall, exactValue⟩ :=
        sub_loop x y (a.set i v) 1#u64 j (by omega) (by decide) nextPast
      refine ⟨out, b, ?_, bSmall, exactValue⟩
      change loop _ (a, borrow, i) = _
      rw [loop.eq_1]
      simp only [body]
      exact run
  · have finish : i.val = (16#usize : Usize).val := by change i.val = 16; omega
    refine ⟨a, borrow.val, ?_, small, ?_⟩
    · change loop _ (a, borrow, i) = _
      rw [loop.eq_1]
      simp only [ledger_step.word.sub_magnitudes_loop.body, if_neg (not_below i more)]
    · rw [finish, low_full, low_full, low_full] at past
      exact past
termination_by 16 - i.val
decreasing_by all_goals omega

/-- Magnitude subtraction is exact when the subtrahend is at most the minuend. -/
theorem sub_magnitudes_spec (a b : Limbs) (le : magnitude b ≤ magnitude a) :
    ∃ c, ledger_step.word.sub_magnitudes a b = ok c ∧
      magnitude c = magnitude a - magnitude b := by
  obtain ⟨out, borrow, run, small, conserved⟩ :=
    sub_loop a b (Std.Array.repeat 16#usize 0#u32) 0#u64 0#usize (by decide) (by decide)
      (by simp)
  have bound := magnitude_lt out
  generalize radix ^ 16 = capacity at bound conserved
  refine ⟨out, run, ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with zero | one
  · subst zero
    omega
  · subst one
    omega

/-! ## Signed words -/

private theorem word_signed (negative : Bool) (m : ℕ)
    (fits : m < Max.LedgerStepReplay.wordBound) :
    Max.LedgerStepReplay.word (if negative then -(m : ℤ) else m) =
      some (if negative then -(m : ℤ) else m) := by
  simp only [Max.LedgerStepReplay.word]
  rw [if_pos]
  cases negative <;> simpa using fits

private theorem word_signed_none (negative : Bool) (m : ℕ)
    (big : ¬ m < Max.LedgerStepReplay.wordBound) :
    Max.LedgerStepReplay.word (if negative then -(m : ℤ) else m) = none := by
  simp only [Max.LedgerStepReplay.word]
  rw [if_neg]
  cases negative <;> simpa using big

private theorem magnitude_lt_wordBound (a : Limbs) :
    magnitude a < Max.LedgerStepReplay.wordBound := by
  rw [wordBound_eq]
  exact magnitude_lt a

/-- Signed addition returns a canonical word for the model's `word` of the sum. -/
theorem add_spec (x y : ledger_step.word.Word) :
    WordChecked (ledger_step.word.Word.add x y) (Word.val x + Word.val y) := by
  by_cases same : x.negative = y.negative
  · have sum : Word.val x + Word.val y = if x.negative
        then -((magnitude x.limbs + magnitude y.limbs : ℕ) : ℤ)
        else ((magnitude x.limbs + magnitude y.limbs : ℕ) : ℤ) := by
      cases hx : x.negative
      · simp [Word.val, hx, ← same]
      · simp [Word.val, hx, ← same]
        ring
    obtain ⟨r, run, value⟩ := add_magnitudes_spec x.limbs y.limbs
    cases r with
    | none =>
      have big : ¬ magnitude x.limbs + magnitude y.limbs < Max.LedgerStepReplay.wordBound := by
        intro h
        rw [if_pos h] at value
        simp at value
      refine ⟨none, by simp [ledger_step.word.Word.add, same, run], ?_, by simp⟩
      rw [Option.map_none, sum, word_signed_none _ _ big]
    | some limbs =>
      have fits : magnitude x.limbs + magnitude y.limbs < Max.LedgerStepReplay.wordBound := by
        by_contra h
        rw [if_neg h] at value
        simp at value
      rw [if_pos fits, Option.map_some, Option.some_inj] at value
      obtain ⟨w, wr, _, wv, wc⟩ := signed_spec x.negative limbs
      have returned : ledger_step.word.Word.add x y = ok (some w) := by
        rw [ledger_step.word.Word.add, if_pos same, run]
        simp [wr]
      refine ⟨some w, returned, ?_, by simpa using wc⟩
      rw [Option.map_some, sum, word_signed _ _ fits, wv, value]
  · have flip : y.negative = !x.negative := by
      cases hx : x.negative <;> cases hy : y.negative <;> simp_all
    by_cases order : magnitude y.limbs ≤ magnitude x.limbs
    · obtain ⟨c, cr, cv⟩ := sub_magnitudes_spec x.limbs y.limbs order
      obtain ⟨w, wr, _, wv, wc⟩ := signed_spec x.negative c
      have sum : Word.val x + Word.val y = if x.negative
          then -((magnitude x.limbs - magnitude y.limbs : ℕ) : ℤ)
          else ((magnitude x.limbs - magnitude y.limbs : ℕ) : ℤ) := by
        cases hx : x.negative <;> simp [Word.val, hx, flip, Nat.cast_sub order] <;> ring
      have fits : magnitude x.limbs - magnitude y.limbs < Max.LedgerStepReplay.wordBound :=
        lt_of_le_of_lt (Nat.sub_le _ _) (magnitude_lt_wordBound x.limbs)
      have run : ledger_step.word.Word.add x y = ok (some w) := by
        rw [ledger_step.word.Word.add, if_neg same, at_most_spec]
        simp [order, cr, wr]
      refine ⟨some w, run, ?_, by simpa using wc⟩
      rw [Option.map_some, sum, word_signed _ _ fits, wv, cv]
    · have order' : magnitude x.limbs ≤ magnitude y.limbs := by omega
      obtain ⟨c, cr, cv⟩ := sub_magnitudes_spec y.limbs x.limbs order'
      obtain ⟨w, wr, _, wv, wc⟩ := signed_spec y.negative c
      have sum : Word.val x + Word.val y = if y.negative
          then -((magnitude y.limbs - magnitude x.limbs : ℕ) : ℤ)
          else ((magnitude y.limbs - magnitude x.limbs : ℕ) : ℤ) := by
        cases hx : x.negative <;> simp [Word.val, hx, flip, Nat.cast_sub order'] <;> ring
      have fits : magnitude y.limbs - magnitude x.limbs < Max.LedgerStepReplay.wordBound :=
        lt_of_le_of_lt (Nat.sub_le _ _) (magnitude_lt_wordBound y.limbs)
      have run : ledger_step.word.Word.add x y = ok (some w) := by
        rw [ledger_step.word.Word.add, if_neg same, at_most_spec]
        simp [order, cr, wr]
      refine ⟨some w, run, ?_, by simpa using wc⟩
      rw [Option.map_some, sum, word_signed _ _ fits, wv, cv]

/-- Signed subtraction returns a canonical word for the model's `word` of the difference. -/
theorem sub_spec (x y : ledger_step.word.Word) :
    WordChecked (ledger_step.word.Word.sub x y) (Word.val x - Word.val y) := by
  obtain ⟨v, run, value, _⟩ := neg_spec y
  have spec := add_spec x v
  rw [value, ← sub_eq_add_neg] at spec
  rw [ledger_step.word.Word.sub, run, bind_tc_ok]
  exact spec

end Max.LedgerStepCapture
