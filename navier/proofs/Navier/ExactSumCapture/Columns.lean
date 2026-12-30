import Navier.ExactSumCapture.Funs
import Navier.UnitSignCapture.Word.Magnitude

/-! Signed carry propagation for the actual slices of the Kulisch accumulator. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierExactSumCapture
open Navier.UnitSignCapture (value radix add_digit sub_digit value_set_balance)

set_option autoImplicit false

abbrev Words := Slice U64
abbrev base : ℤ := radix

def direction (subtract : Bool) : ℤ := if subtract then -1 else 1

/-- Carry for addition, borrow for subtraction. Both leave the column exact. -/
theorem digit_spec (x y : U64) (c sub : Bool) :
    ∃ w b, kulisch.digit x y c sub = ok (w, b) ∧
      (w.val : ℤ) + direction sub * b.toNat * base =
        x.val + direction sub * (y.val + (c.toNat : ℤ)) := by
  cases sub
  · have eq := add_digit x y c
    rcases h₁ : core.num.U64.overflowing_add x y with ⟨low, b₁⟩
    rcases h₂ : core.num.U64.overflowing_add low (UScalar.cast_fromBool .U64 c) with ⟨w, b₂⟩
    refine ⟨w, b₁ || b₂, ?_, ?_⟩
    · cases b₁ <;> simp [kulisch.digit, lift, h₁, h₂]
    · simp only [h₁, h₂] at eq
      simp only [direction, Bool.false_eq_true, ↓reduceIte, one_mul, base]
      exact_mod_cast eq.trans (Nat.add_assoc _ _ _)
  · have eq := sub_digit x y c
    rcases h₁ : core.num.U64.overflowing_sub x y with ⟨low, b₁⟩
    rcases h₂ : core.num.U64.overflowing_sub low (UScalar.cast_fromBool .U64 c) with ⟨w, b₂⟩
    refine ⟨w, b₁ || b₂, ?_, ?_⟩
    · cases b₁ <;> simp [kulisch.digit, lift, h₁, h₂]
    · simp only [h₁, h₂] at eq
      zify at eq
      simp only [direction, ↓reduceIte, neg_mul, one_mul, base]
      linear_combination eq

def sign (fill : U64) : ℤ := if fill = 0#u64 then 0 else -1

def Extension (w : U64) : Prop := w = 0#u64 ∨ w = core.num.U64.MAX

/-- One extra word suffices to close the infinite two's-complement tail. -/
theorem extend_spec (l r : U64) (c sub : Bool) (hl : Extension l) (hr : Extension r) :
    ∃ w ext, kulisch.extend l r c sub = ok (w, ext) ∧ Extension ext ∧
      (w.val : ℤ) + sign ext * base = sign l + direction sub * (sign r + c.toNat) := by
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;> cases c <;> cases sub <;>
    first | exact ⟨_, _, rfl, Or.inl rfl, by decide⟩ | exact ⟨_, _, rfl, Or.inr rfl, by decide⟩

def raw (xs : Words) : ℤ := value xs.val xs.val.length

def limb (xs : Words) (fill : U64) (i : ℕ) : U64 :=
  if i < xs.val.length then xs.val[i]! else fill

def lowWords (xs : Words) (fill : U64) : ℕ → ℤ
  | 0 => 0
  | i + 1 => lowWords xs fill i + (limb xs fill i).val * base ^ i

def current (xs : Words) (sub c : Bool) (i : ℕ) : ℤ :=
  raw xs + direction sub * c.toNat * base ^ i

private theorem read (v : Words) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok v.val[i.val]! := by
  obtain ⟨_, eq, rfl⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  rwa [getElem!_pos v.val i.val h]

private theorem propagate (dst src : Words) (fill : U64) (sub c : Bool) (i : Usize)
    (hi : i.val < dst.val.length) (run : i.val < src.val.length ∨ fill ≠ 0#u64 ∨ c = true) :
    ∃ next b j, kulisch.accumulate_loop.body src fill sub dst c i = ok (cont (next, b, j)) ∧
      next.val.length = dst.val.length ∧ j.val = i.val + 1 ∧
      current next sub b j.val = current dst sub c i.val +
        direction sub * (limb src fill i.val).val * base ^ i.val := by
  obtain ⟨w, b, column, balance⟩ := digit_spec dst.val[i.val]! (limb src fill i.val) c sub
  obtain ⟨_, write, rfl⟩ := spec_imp_exists (Slice.update_spec dst i w hi)
  obtain ⟨j, add, hj⟩ := spec_imp_exists
    (Usize.add_spec (x := i) (y := 1#usize) (hi.trans_le dst.length_ineq))
  change j.val = i.val + 1 at hj
  refine ⟨dst.set i w, b, j, ?_, ?_, hj, ?_⟩
  · have inside : i < dst.len := by scalar_tac
    rw [kulisch.accumulate_loop.body, if_pos inside]
    by_cases present : i.val < src.val.length
    · have inSrc : i < src.len := by scalar_tac
      rw [limb, if_pos present] at column
      simp! only [if_pos inSrc, read src i present, read dst i hi, column, write, add, bind_tc_ok]
    · have outside : ¬i < src.len := by scalar_tac
      rw [limb, if_neg present] at column
      rw [if_neg outside]
      rcases run.resolve_left present with nonzero | rfl
      · simp! only [if_neg nonzero, read dst i hi, column, write, add, bind_tc_ok]
      · split <;> simp! only [↓reduceIte, read dst i hi, column, write, add, bind_tc_ok]
  · simp [Slice.set_val_eq]
  · have update := value_set_balance dst.val i.val dst.val.length w hi le_rfl
    zify at update
    simp only [current, raw, hj, pow_succ, Slice.set_val_eq, List.length_set]
    linear_combination update + base ^ i.val * balance

/-- `fill` is the repeating high word of a signed integer. -/
def signed (xs : Words) (fill : U64) : ℤ :=
  raw xs + sign fill * base ^ xs.val.length

private theorem lowWords_in (src : Words) (fill : U64) (n : ℕ) (hn : n ≤ src.val.length) :
    lowWords src fill n = value src.val n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lowWords, limb, if_pos (show n < src.val.length from hn), ih (by omega),
      Navier.UnitSignCapture.value_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]

theorem extend_value (src : Words) (fill : U64) (valid : Extension fill)
    {n : ℕ} (hn : src.val.length ≤ n) :
    lowWords src fill n + sign fill * base ^ n = signed src fill := by
  induction n, hn using Nat.le_induction with
  | base => rw [lowWords_in src fill _ le_rfl]; rfl
  | succ n h ih =>
    have copyEq : (fill.val : ℤ) + sign fill * base = sign fill := by
      rcases valid with rfl | rfl <;> decide
    rw [lowWords, limb, if_neg (by omega), pow_succ]
    linear_combination ih + base ^ n * copyEq

private theorem lowWords_zero (src : Words) {i : ℕ} (hi : src.val.length ≤ i) :
    lowWords src 0#u64 i = raw src := by
  simpa [signed, sign] using extend_value src 0#u64 (Or.inl rfl) hi

/-- The unvisited suffix of `dst` retains its original weight. Early exit requires
both a zero source tail and no pending carry or borrow. -/
theorem accumulate_spec (dst src : Words) (fill : U64) (sub : Bool) :
    kulisch.accumulate dst src fill sub ⦃ r =>
      r.2.val.length = dst.val.length ∧
      current r.2 sub r.1 dst.val.length = raw dst + direction sub * lowWords src fill dst.val.length ⦄ := by
  unfold kulisch.accumulate kulisch.accumulate_loop
  apply loop.spec_decr_nat
    (measure := fun s : Words × Bool × Usize => dst.val.length - s.2.2.val)
    (inv := fun s : Words × Bool × Usize => s.1.val.length = dst.val.length ∧
      s.2.2.val ≤ dst.val.length ∧ current s.1 sub s.2.1 s.2.2.val =
        raw dst + direction sub * lowWords src fill s.2.2.val)
  · rintro ⟨xs, c, i⟩ ⟨len, le, eq⟩
    dsimp only at len le eq ⊢
    by_cases more : i.val < xs.val.length
    · by_cases run : i.val < src.val.length ∨ fill ≠ 0#u64 ∨ c = true
      · obtain ⟨next, b, j, step, length, index, change⟩ :=
          propagate xs src fill sub c i more run
        simp only [step, spec_ok]
        exact ⟨⟨length.trans len, by omega, by
          rw [change, eq, index, lowWords]
          ring⟩, by omega⟩
      · push Not at run
        obtain ⟨past, rfl, hc⟩ := run
        have carry : c = false := by simpa using hc
        subst c
        have inside : i < xs.len := by scalar_tac
        have outside : ¬i < src.len := by scalar_tac
        simp only [kulisch.accumulate_loop.body, if_pos inside, if_neg outside, ↓reduceIte,
          Bool.false_eq_true, spec_ok]
        rw [lowWords_zero src past] at eq
        rw [lowWords_zero src (past.trans le)]
        exact ⟨len, by simpa [current] using eq⟩
    · have closed : ¬i < xs.len := by scalar_tac
      simp only [kulisch.accumulate_loop.body, if_neg closed, spec_ok]
      exact ⟨len, by rwa [show dst.val.length = i.val by omega]⟩
  · simp [current, lowWords]

/-- The source and destination share a low exponent. The caller has already
extended the destination to cover the source. The extra word may equal the sign. -/
theorem exact_update (dst src : Words) (left right : U64) (sub : Bool)
    (hl : Extension left) (hr : Extension right) (width : src.val.length ≤ dst.val.length) :
    ∃ next carry word ext,
      kulisch.accumulate dst src right sub = ok (carry, next) ∧
      kulisch.extend left right carry sub = ok (word, ext) ∧
      next.val.length = dst.val.length ∧ Extension ext ∧
      raw next + ((word.val : ℤ) + sign ext * base) * base ^ next.val.length =
        signed dst left + direction sub * signed src right := by
  obtain ⟨⟨carry, next⟩, call, length, eq⟩ := spec_imp_exists (accumulate_spec dst src right sub)
  obtain ⟨word, ext, close, valid, tailEq⟩ := extend_spec left right carry sub hl hr
  refine ⟨next, carry, word, ext, call, close, length, valid, ?_⟩
  dsimp only [current] at eq
  have align := extend_value src right hr width
  change next.val.length = dst.val.length at length
  rw [length, signed]
  linear_combination eq + base ^ dst.val.length * tailEq + direction sub * align

/-- info: 'Navier.ExactSumCapture.exact_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_update

end Navier.ExactSumCapture
