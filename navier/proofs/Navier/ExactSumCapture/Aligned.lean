import Navier.ExactSumCapture.Placement

/-! Appending a signed high slice to untouched low words. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result NavierExactSumCapture
open Navier.UnitSignCapture (value radix value_succ value_agree)

set_option autoImplicit false

def unsigned (xs : List U64) : ℤ := value xs xs.length

def number (xs : List U64) (fill : U64) : ℤ := unsigned xs + sign fill * base ^ xs.length

theorem take_value (xs : List U64) {n : ℕ} (h : n ≤ xs.length) :
    unsigned (xs.take n) = value xs n := by
  unfold unsigned
  rw [List.length_take, min_eq_left h]
  congr 1
  apply value_agree
  intro i hi
  rw [getElem!_pos (xs.take n) i (by simp; omega), List.getElem_take,
    getElem!_pos xs i (by omega)]

theorem snoc (xs : List U64) (w : U64) :
    unsigned (xs ++ [w]) = unsigned xs + (w.val : ℤ) * base ^ xs.length := by
  have low := take_value (xs ++ [w]) (n := xs.length) (by simp)
  rw [List.take_left] at low
  unfold unsigned
  have last : (xs ++ [w])[xs.length]! = w := by
    rw [getElem!_pos _ xs.length (by simp), List.getElem_append_right (by omega)]
    simp
  rw [List.length_append, List.length_singleton, value_succ, last,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ← low]
  rfl

theorem unsigned_append (lo xs : List U64) :
    unsigned (lo ++ xs) = unsigned lo + unsigned xs * base ^ lo.length := by
  induction xs using List.reverseRecOn with
  | nil => simp [unsigned, value]
  | append_singleton xs w ih =>
    rw [← List.append_assoc, snoc, ih, snoc, List.length_append, pow_add]
    ring

theorem number_append (lo xs : List U64) (fill : U64) :
    number (lo ++ xs) fill = unsigned lo + number xs fill * base ^ lo.length := by
  simp only [number, unsigned_append, List.length_append, pow_add]
  ring

/-- Exact signed merge with an untouched low prefix, before trimming the high word. -/
theorem aligned_update (lo : List U64) (dst src : Words) (left right : U64) (sub : Bool)
    (hl : Extension left) (hr : Extension right) (width : src.val.length ≤ dst.val.length) :
    ∃ next carry word ext,
      kulisch.accumulate dst src right sub = ok (carry, next) ∧
      kulisch.extend left right carry sub = ok (word, ext) ∧
      next.val.length = dst.val.length ∧ Extension ext ∧
      number (lo ++ next.val ++ [word]) ext =
        number (lo ++ dst.val) left + direction sub * signed src right * base ^ lo.length := by
  obtain ⟨next, carry, w, ext, call, close, len, valid, eq⟩ :=
    exact_update dst src left right sub hl hr width
  refine ⟨next, carry, w, ext, call, close, len, valid, ?_⟩
  have one : number [w] ext = (w.val : ℤ) + sign ext * base := by simp [number, unsigned, value]
  rw [List.append_assoc, number_append lo, number_append lo dst.val, number_append, one]
  change unsigned next.val + _ = number dst.val left + _ at eq
  linear_combination base ^ lo.length * eq

def packet (words : Buffer) (len : Usize) : Words :=
  ⟨words.val.take len.val, by
    rw [List.length_take, words.length_eq]
    exact (min_le_right _ _).trans ((show 5 ≤ 4294967295 by decide).trans
      Usize.cMax_bound_concrete.1)⟩

theorem packet_value (words : Buffer) (len : Usize) (fits : len.val ≤ 5) :
    signed (packet words len) 0#u64 = value words.val len.val := by
  have width : len.val ≤ words.val.length := by rw [words.length_eq]; exact fits
  simpa [signed, sign, raw, packet, unsigned] using take_value words.val width

/-- Compose the two extracted kernels at the aligned slice boundary. The low
prefix has exactly `position / 64` words and the suffix has room for the shifted
significand. A zero input may also be skipped by the caller. -/
theorem add_finite (bits : U64) (finite : Navier.SourceProofs.Word.exponent bits < 2047) :
    ∃ m e words len, kulisch.unpack bits = ok (m, e) ∧
      kulisch.shift (singleton m) (offset e) = ok (words, len) ∧
      position e / 64 + len.val ≤ 135 ∧
      ∀ (lo : List U64) (dst : Words) (left : U64),
        lo.length = position e / 64 → len.val ≤ dst.val.length → Extension left →
        ∃ next carry word ext,
          kulisch.accumulate dst (packet words len) 0#u64 (negative bits) = ok (carry, next) ∧
          kulisch.extend left 0#u64 carry (negative bits) = ok (word, ext) ∧
          Extension ext ∧ next.val.length = dst.val.length ∧
          number (lo ++ next.val ++ [word]) ext = number (lo ++ dst.val) left + units bits := by
  obtain ⟨m, e, words, len, call, shift, fits, short, placed⟩ := placement bits finite
  refine ⟨m, e, words, len, call, shift, fits, ?_⟩
  intro lo dst left align cover hl
  have size : (packet words len).val.length ≤ dst.val.length :=
    (List.length_take_le _ _).trans cover
  obtain ⟨next, c, w, ext, update, finish, width, valid, eq⟩ :=
    aligned_update lo dst (packet words len) left 0#u64 (negative bits) hl (Or.inl rfl) size
  refine ⟨next, c, w, ext, update, finish, valid, width, ?_⟩
  rw [eq, packet_value words len (by omega), align, placed]

/-- info: 'Navier.ExactSumCapture.add_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_finite

end Navier.ExactSumCapture
