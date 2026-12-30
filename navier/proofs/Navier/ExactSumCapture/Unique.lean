import Navier.ExactSumCapture.Update

/-! Integer equality forces equality of the full array and sparse window. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std NavierExactSumCapture
open Navier.UnitSignCapture (digit_lt radix)

set_option autoImplicit false

theorem small_low (xs : Words) (fill : U64) (n : ℕ) :
    0 ≤ lowWords xs fill n ∧ lowWords xs fill n < base ^ n := by
  induction n with
  | zero => simp [lowWords]
  | succ n ih =>
    have digit : ((limb xs fill n).val : ℤ) < base := by exact_mod_cast digit_lt _
    have pos : 0 < base ^ n := pow_pos (by decide) _
    have scale := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt digit) pos.le
    rw [lowWords, pow_succ]
    constructor
    · exact add_nonneg ih.1 (mul_nonneg (Int.natCast_nonneg _) pos.le)
    · rw [add_mul, one_mul, mul_comm base] at scale
      omega

private theorem split_unique {a b p q scale : ℤ} (ha : 0 ≤ a ∧ a < scale)
    (hb : 0 ≤ b ∧ b < scale) (same : a + p * scale = b + q * scale) :
    p = q ∧ a = b := by
  rcases lt_trichotomy p q with lt | eq | gt
  · have h := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt lt) (ha.1.trans ha.2.le)
    rw [add_mul, one_mul] at h
    omega
  · rw [eq] at same
    exact ⟨eq, by omega⟩
  · have h := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt gt) (ha.1.trans ha.2.le)
    rw [add_mul, one_mul] at h
    omega

private theorem limbs_unique (xs ys : Words) (left right : U64) (n : ℕ)
    (same : lowWords xs left n = lowWords ys right n) :
    ∀ i < n, limb xs left i = limb ys right i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [lowWords, lowWords] at same
    have parts := split_unique (small_low xs left n) (small_low ys right n) same
    intro i hi
    obtain lt | rfl := Nat.lt_succ_iff.mp hi |>.lt_or_eq
    · exact ih parts.2 i lt
    · exact UScalar.eq_of_val_eq (Int.ofNat_inj.mp parts.1)

def front (xs : Storage) (w : Window) : Words :=
  ⟨xs.val.take (w.hi.val + 1), by
    rw [List.length_take, store_size]
    exact (min_le_right _ _).trans ((show 136 ≤ 4294967295 by decide).trans
      Usize.cMax_bound_concrete.1)⟩

theorem front_size {xs : Storage} {w : Window} (hw : Canonical xs w) :
    (front xs w).val.length = w.hi.val + 1 := by
  have bound := hw.high
  simp [front, min_eq_left (show w.hi.val + 1 ≤ 136 by omega)]

theorem front_value {xs : Storage} {w : Window} (hw : Canonical xs w) :
    signed (front xs w) w.sign_ext = stored xs w := by
  have width : w.hi.val + 1 ≤ xs.val.length := by rw [store_size]; exact hw.high
  rw [signed, front_size hw, stored, atWidth, ← take_value _ width]
  rfl

def digit (xs : Storage) (w : Window) (i : ℕ) : U64 :=
  if i ≤ w.hi.val then xs.val[i]! else w.sign_ext

theorem front_digit {xs : Storage} {w : Window} (hw : Canonical xs w) (i : ℕ) :
    limb (front xs w) w.sign_ext i = digit xs w i := by
  simp only [limb, front_size hw, Nat.lt_succ_iff, digit]
  by_cases inside : i ≤ w.hi.val
  · have h : i < xs.val.length := by rw [store_size]; exact lt_of_le_of_lt inside hw.high
    rw [if_pos inside, if_pos inside]
    change (xs.val.take (w.hi.val + 1))[i]! = xs.val[i]!
    rw [getElem!_pos _ _ (by rw [List.length_take]; omega), List.getElem_take, getElem!_pos xs.val i h]
  · rw [if_neg inside, if_neg inside]

theorem dense_unique {xs ys : Storage} {w v : Window}
    (hw : Canonical xs w) (hv : Canonical ys v) (eq : stored xs w = stored ys v) :
    w.sign_ext = v.sign_ext ∧ ∀ i < 136, digit xs w i = digit ys v i := by
  have left := extend_value (front xs w) w.sign_ext hw.ext
    (show (front xs w).val.length ≤ 136 by rw [front_size hw]; exact hw.high)
  have right := extend_value (front ys v) v.sign_ext hv.ext
    (show (front ys v).val.length ≤ 136 by rw [front_size hv]; exact hv.high)
  rw [front_value hw, eq, ← front_value hv, ← right] at left
  have parts := split_unique (small_low _ _ _) (small_low _ _ _) left
  refine ⟨?_, ?_⟩
  · have same := parts.1
    rcases hw.ext with x | x <;> rcases hv.ext with y | y <;> rw [x, y] at same ⊢ <;>
      first | rfl | exact ((by decide : ¬ _) same).elim
  · intro i hi
    rw [← front_digit hw, ← front_digit hv]
    exact limbs_unique _ _ _ _ _ parts.2 i hi

theorem zero_below {xs : Storage} {w : Window} (hw : Canonical xs w)
    {i : ℕ} (hi : i < w.lo.val) : digit xs w i = 0#u64 := by
  rw [digit]
  split
  · exact hw.lowZeros i hi
  · rcases hw.active with rfl | live
    · rfl
    · have := live.1; omega

private theorem lo_le {xs ys : Storage} {w v : Window}
    (hw : Canonical xs w) (hv : Canonical ys v)
    (digits : ∀ i < 136, digit xs w i = digit ys v i) : w.lo.val ≤ v.lo.val := by
  by_contra! lt
  have isLive : v.lo.val ≤ v.hi.val ∧ ys.val[v.lo.val]! ≠ 0#u64 := by
    rcases hv.active with rfl | live
    · have bound : w.lo.val ≤ 136 := by
        rcases hw.active with rfl | used
        · exact le_rfl
        · exact used.1.trans hw.high.le
      exact (lt.not_ge bound).elim
    · exact ⟨live.1, live.2.1⟩
  have eq := digits v.lo.val (isLive.1.trans_lt hv.high)
  rw [zero_below hw lt, digit, if_pos isLive.1] at eq
  exact isLive.2 eq.symm

private theorem hi_le {xs ys : Storage} {w v : Window}
    (hw : Canonical xs w) (hv : Canonical ys v)
    (digits : ∀ i < 136, digit xs w i = digit ys v i)
    (ext : w.sign_ext = v.sign_ext) (lo : w.lo = v.lo) : v.hi.val ≤ w.hi.val := by
  by_contra! lt
  rcases hv.active with rfl | live
  · exact (Nat.not_lt_zero _ lt)
  have room : v.lo.val ≤ v.hi.val := live.1
  have first : v.lo.val ≤ w.hi.val := by
    rcases hw.active with rfl | used
    · rw [← lo] at room
      exact (hv.high.not_ge room).elim
    · rw [← lo]; exact used.1
  have eq := digits v.hi.val hv.high
  rw [digit, if_neg lt.not_ge, digit, if_pos le_rfl, ext] at eq
  exact live.2.2 (first.trans_lt lt) eq.symm

/-- Equality of the integer fixes all 136 physical words, including inactive
zeros. The downstream rounding path therefore sees identical operands. -/
theorem canonical_unique {xs ys : Storage} {w v : Window}
    (hw : Canonical xs w) (hv : Canonical ys v) (eq : stored xs w = stored ys v) :
    xs = ys ∧ w = v := by
  obtain ⟨ext, digits⟩ := dense_unique hw hv eq
  have rev := fun i hi => (digits i hi).symm
  have lo := UScalar.eq_of_val_eq (le_antisymm (lo_le hw hv digits) (lo_le hv hw rev))
  have hi := UScalar.eq_of_val_eq (le_antisymm (hi_le hv hw rev ext.symm lo.symm)
    (hi_le hw hv digits ext lo))
  have same : w = v := by cases w; cases v; congr
  subst v
  refine ⟨Subtype.ext ?_, rfl⟩
  apply List.ext_getElem (by rw [store_size, store_size])
  intro i ha hb
  rw [← getElem!_pos xs.val i ha, ← getElem!_pos ys.val i hb]
  rw [store_size] at ha
  by_cases within : i ≤ w.hi.val
  · simpa only [digit, if_pos within] using digits i ha
  · rw [hw.highZeros i (by omega) ha, hv.highZeros i (by omega) ha]

/-- info: 'Navier.ExactSumCapture.canonical_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical_unique

end Navier.ExactSumCapture
