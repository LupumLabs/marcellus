import Max.Geometry.RotationPolygonWordsBase
import Mathlib.Tactic.LinearCombination

/-! Exact checked addition and conversion from native unsigned polygon inputs. -/

namespace Max.RotationPolygonWords

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxRotationPolygonSource.rotation_polygon.words
open Digits

set_option autoImplicit false

/-- Every arithmetic call returns either the exact representable value or an overflow. -/
def Checked (run : Result (Option Wide)) (value : Nat) : Prop :=
  (∃ out, run = ok (some out) ∧ wideValue out = value) ∨ (run = ok none ∧ capacity ≤ value)

namespace Checked

theorem sound {run : Result (Option Wide)} {value : Nat} (spec : Checked run value)
    {out : Wide} (success : run = ok (some out)) : wideValue out = value := by
  rcases spec with ⟨y, returned, exactValue⟩ | ⟨returned, _⟩
  · rw [success] at returned
    cases returned
    exact exactValue
  · simp [success] at returned

theorem complete {run : Result (Option Wide)} {value : Nat} (spec : Checked run value)
    (fits : value < capacity) : ∃ out, run = ok (some out) ∧ wideValue out = value := by
  rcases spec with result | ⟨_, overflow⟩
  · exact result
  · omega

theorem none_iff {run : Result (Option Wide)} {value : Nat} (spec : Checked run value) :
    run = ok none ↔ capacity ≤ value := by
  rcases spec with ⟨out, returned, exactValue⟩ | ⟨returned, overflow⟩
  · simp [returned, ← exactValue, Nat.not_le.mpr (wide_bound out)]
  · simp [returned, overflow]

end Checked

namespace Digits

/-- Division of a 64-bit partial sum yields a low digit and a carry, each below the radix. -/
theorem split_sum (s : U64) :
    ∃ r q : U64, s % RADIX = ok r ∧ s / RADIX = ok q ∧
      (UScalar.cast .U32 r).val + radix * q.val = s.val ∧ q.val < radix := by
  have radixVal : RADIX.val = radix := by rw [RADIX]; rfl
  have nonzero : RADIX.val ≠ 0 := by rw [radixVal]; decide
  obtain ⟨r, remRun, rv⟩ := spec_imp_exists (U64.rem_spec s nonzero)
  obtain ⟨q, divRun, qv⟩ := spec_imp_exists (U64.div_spec s nonzero)
  rw [radixVal] at rv qv
  have small : r.val < radix := rv ▸ Nat.mod_lt _ (by decide)
  refine ⟨r, q, remRun, divRun, ?_, ?_⟩
  · rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 r small, rv, qv]
    exact Nat.mod_add_div _ _
  · rw [qv, Nat.div_lt_iff_lt_mul (by decide : 0 < radix)]
    exact s.bv.isLt

theorem remaining_overflow {lo remaining value : Nat} (sum : lo + capacity * remaining = value)
    (positive : 0 < remaining) : capacity ≤ value := by
  rw [← sum]
  exact (Nat.le_mul_of_pos_right capacity positive).trans (Nat.le_add_left _ _)

end Digits

theorem from_u64_spec (x : U64) :
    ∃ w, PolygonWord.from_u64 x = ok w ∧ wordValue w = x.val := by
  obtain ⟨r, q, remRun, divRun, exactValue, small⟩ := split_sum x
  let empty := Std.Array.repeat 10#usize 0#u32
  let a := empty.set 0#usize (UScalar.cast .U32 r)
  let b := a.set 1#usize (UScalar.cast .U32 q)
  have setLow := update empty 0#usize (UScalar.cast .U32 r) (by decide)
  have setHigh := update a 1#usize (UScalar.cast .U32 q) (by decide)
  refine ⟨⟨b⟩, ?_, ?_⟩
  · simp only [PolygonWord.from_u64, remRun, divRun, lift, bind_tc_ok, setLow, setHigh,
      ← show empty = Std.Array.repeat 10#usize 0#u32 from rfl,
      ← show a = empty.set 0#usize (UScalar.cast .U32 r) from rfl, b]
  · change (UScalar.cast .U32 r).val + radix * (UScalar.cast .U32 q).val = x.val
    rwa [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 q small]

private theorem add_digits (x y : U32) (c : U64) (hc : c.val < radix) :
    ∃ t s : U64, UScalar.cast .U64 x + UScalar.cast .U64 y = ok t ∧ t + c = ok s ∧
      s.val = x.val + y.val + c.val := by
  have xBound := U32.lt_succ_max x
  have yBound := U32.lt_succ_max y
  have fit : (UScalar.cast .U64 x).val + (UScalar.cast .U64 y).val ≤ U64.max := by
    rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]
    rw [U64.max_eq]
    omega
  obtain ⟨t, tr, tv⟩ := spec_imp_exists (U64.add_spec fit)
  rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq] at tv
  have fit' : t.val + c.val ≤ U64.max := by
    change c.val < 4294967296 at hc
    rw [U64.max_eq]
    omega
  obtain ⟨s, sr, sv⟩ := spec_imp_exists (U64.add_spec fit')
  exact ⟨t, s, tr, sr, by rw [sv, tv]⟩

private theorem add_loop (x y : Wide) (a : Std.Array U32 28#usize) (carry : U64) (i : Usize)
    (bound : i.val ≤ 28) (small : carry.val < radix)
    (past : low a i.val + radix ^ i.val * carry.val = low x.limbs i.val + low y.limbs i.val) :
    ∃ out c, Wide.add_loop x y a carry i = ok (out, c) ∧
      digitsValue out.val + capacity * c.val = wideValue x + wideValue y := by
  by_cases more : i.val < 28
  · let left := digit x.limbs i.val
    let right := digit y.limbs i.val
    obtain ⟨t, s, tr, sr, sv⟩ := add_digits left right carry small
    obtain ⟨r, q, remRun, divRun, split, qSmall⟩ := split_sum s
    let v := UScalar.cast .U32 r
    obtain ⟨j, inc, jv⟩ := increment i more
    have body : Wide.add_loop.body x y a carry i = ok (cont (a.set i v, q, j)) := by
      simp only [Wide.add_loop.body, if_pos (show i < 28#usize from more), index x.limbs i more,
        index y.limbs i more, lift, bind_tc_ok, ← show left = digit x.limbs i.val from rfl,
        ← show right = digit y.limbs i.val from rfl, tr, sr, remRun,
        ← show v = UScalar.cast .U32 r from rfl, update a i v more, divRun, inc]
    have limb : v.val + radix * q.val = left.val + right.val + carry.val := split.trans sv
    have nextPast : low (a.set i v) j.val + radix ^ j.val * q.val =
        low x.limbs j.val + low y.limbs j.val := by
      rw [jv, low_set_succ a i v more, low_succ x.limbs _ more, low_succ y.limbs _ more, pow_succ]
      change _ = (low x.limbs i.val + radix ^ i.val * left.val) +
        (low y.limbs i.val + radix ^ i.val * right.val)
      linear_combination past + radix ^ i.val * limb
    obtain ⟨out, c, run, exactValue⟩ := add_loop x y (a.set i v) q j (by omega) qSmall nextPast
    refine ⟨out, c, ?_, exactValue⟩
    change loop _ (a, carry, i) = _
    rw [loop.eq_1]
    simp only [body]
    exact run
  · have finish : i.val = (28#usize : Usize).val := by change i.val = 28; omega
    refine ⟨a, carry, ?_, ?_⟩
    · change loop _ (a, carry, i) = _
      rw [loop.eq_1]
      simp [Wide.add_loop.body, UScalar.lt_equiv, more]
    · rw [finish, low_full, low_full, low_full] at past
      simpa [wideValue, capacity] using past
termination_by 28 - i.val
decreasing_by omega

/-- Checked addition preserves the exact sum through every low digit and the last carry. -/
theorem add_spec (x y : Wide) : Checked (x.add y) (wideValue x + wideValue y) := by
  obtain ⟨a, c, run, conserved⟩ := add_loop x y (Std.Array.repeat 28#usize 0#u32) 0#u64 0#usize
    (by decide) (by decide) (by simp)
  by_cases zero : c = 0#u64
  · exact Or.inl ⟨⟨a⟩, by simp [Wide.add, run, zero],
      by simpa [zero, wideValue] using conserved⟩
  · refine Or.inr ⟨by simp [Wide.add, run, zero], remaining_overflow conserved ?_⟩
    exact Nat.pos_of_ne_zero (fun h => zero (UScalar.eq_of_val_eq h))

theorem add_sound (x y out : Wide) (run : x.add y = ok (some out)) :
    wideValue out = wideValue x + wideValue y := (add_spec x y).sound run

/-- info: 'Max.RotationPolygonWords.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_spec

end Max.RotationPolygonWords
