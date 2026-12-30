import Navier.ExactSumCapture.Partition

/-! Read the sign and compare signed accumulators without ever
forming their difference. Implicit high limbs are copies of the sign. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open ControlFlow
open Navier.UnitSignCapture (read_limb)

theorem negative_iff {xs : Storage} {w : Window} (hw : Canonical xs w) :
    stored xs w < 0 ↔ w.sign_ext ≠ 0#u64 := by
  have bound := small_low (front xs w) w.sign_ext 136
  have eq := extend_value (front xs w) w.sign_ext hw.ext
    (show (front xs w).val.length ≤ 136 by rw [front_size hw]; exact hw.high)
  rw [front_value hw] at eq
  rw [← eq]
  by_cases zero : w.sign_ext = 0#u64
  · rw [sign, if_pos zero, zero_mul, add_zero]
    exact iff_of_false (not_lt.mpr bound.1) (not_not.mpr zero)
  · rw [sign, if_neg zero, neg_one_mul]
    exact iff_of_true (by omega) zero

theorem stored_zero {xs : Storage} {w : Window} (hw : Canonical xs w) :
    stored xs w = 0 ↔ w.lo > w.hi := by
  constructor
  · intro eq
    obtain ⟨_, same⟩ := canonical_unique hw initial.1 (eq.trans (empty_value initial.1).symm)
    rw [same]
    decide
  · intro h
    rcases hw.active with rfl | live
    · exact empty_value hw
    · have := live.1
      scalar_tac

theorem sign_spec (xs : Storage) (w : Window) (hw : Canonical xs w) :
    kulisch.sign w ⦃ s => s.val = Int.sign (stored xs w) ⦄ := by
  simp only [kulisch.sign, kulisch.Window.is_empty, bind_tc_ok, bne_iff_ne, decide_eq_true_eq]
  split
  next zero => rw [spec_ok, (stored_zero hw).mpr zero]; rfl
  next live =>
    have nz : stored xs w ≠ 0 := mt (stored_zero hw).mp live
    split
    next neg => rw [spec_ok, Int.sign_eq_neg_one_of_neg ((negative_iff hw).mpr neg)]; rfl
    next pos =>
      rw [spec_ok, Int.sign_eq_one_of_pos ((lt_of_le_of_ne (not_lt.mp
        (mt (negative_iff hw).mp pos)) (Ne.symm nz)))]
      rfl

namespace Order

def low (xs : Storage) (w : Window) : ℕ → ℤ := lowWords (front xs w) w.sign_ext

theorem step (xs : Storage) (w : Window) (hw : Canonical xs w) (n : ℕ) :
    low xs w (n+1) = low xs w n + (digit xs w n).val * base^n := by
  rw [low, lowWords, front_digit hw]

theorem below_first (xs : Storage) (w : Window) (hw : Canonical xs w)
    (n : ℕ) (h : n ≤ w.lo.val) : low xs w n = 0 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [step xs w hw, ih (by omega), zero_below hw h]
    simp

private theorem smaller {a b : U64} {x y scale : ℤ} (ha : 0 ≤ x ∧ x < scale)
    (hb : 0 ≤ y ∧ y < scale) (lt : a < b) :
    x + a.val * scale < y + b.val * scale := by
  have digits : (a.val : ℤ) + 1 ≤ (b.val : ℤ) := by scalar_tac
  have gap := mul_le_mul_of_nonneg_right digits (ha.1.trans ha.2.le)
  rw [add_mul, one_mul] at gap
  omega

theorem decisive (xs ys : Storage) (w v : Window)
    (hw : Canonical xs w) (hv : Canonical ys v) (n : ℕ)
    (ne : digit xs w n ≠ digit ys v n) :
    low xs w (n+1) < low ys v (n+1) ↔ digit xs w n < digit ys v n := by
  rw [step xs w hw, step ys v hv]
  have left := small_low (front xs w) w.sign_ext n
  have right := small_low (front ys v) v.sign_ext n
  constructor
  · intro h
    by_contra! le
    exact (not_lt_of_ge (smaller right left (lt_of_le_of_ne le ne.symm)).le) h
  · exact smaller left right

theorem read (xs : Storage) (w : Window) (i : Usize) (hi : i.val < 136) :
    kulisch.word_at xs w i = ok (digit xs w i.val) := by
  simp only [kulisch.word_at, lift, bind_tc_ok, digit]
  have eq := index_cast w.hi
  split
  next above => rw [if_neg (by scalar_tac)]
  next inside => rw [if_pos (by scalar_tac), read_limb xs i (by scalar_tac)]

theorem scan (xs ys : Storage) (w v : Window) (bottom : U16) (stop : Usize)
    (hw : Canonical xs w) (hv : Canonical ys v)
    (below : bottom.val ≤ w.lo.val ∧ bottom.val ≤ v.lo.val) (bound : stop.val ≤ 136) :
    kulisch.less_loop xs w.lo w.hi w.sign_ext ys v.lo v.hi v.sign_ext bottom stop
      ⦃ b => b = decide (low xs w stop.val < low ys v stop.val) ⦄ := by
  unfold kulisch.less_loop
  apply loop.spec_decr_nat (measure := fun i : Usize => i.val)
    (inv := fun i => i.val ≤ 136 ∧
      (low xs w stop.val < low ys v stop.val ↔ low xs w i.val < low ys v i.val))
  · rintro i ⟨hi, same⟩
    rw [kulisch.less_loop.body]
    have bot := index_cast bottom
    simp only [lift, bind_tc_ok]
    split
    next more =>
      obtain ⟨j, sub, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
      have next : i.val = j.val + 1 := by scalar_tac
      have inside : j.val < 136 := by omega
      simp only [sub, bind_tc_ok, read _ _ _ inside, bne_iff_ne]
      rw [next] at same
      split
      next diff =>
        simp only [spec_ok, decide_eq_decide]
        exact ((same.trans (decisive xs ys w v hw hv j.val diff))).symm
      next equal =>
        rw [not_not] at equal
        rw [step xs w hw, step ys v hv, equal, add_lt_add_iff_right] at same
        rw [spec_ok]
        exact ⟨⟨inside.le, same⟩, by omega⟩
    next done =>
      have small : i.val ≤ bottom.val := by scalar_tac
      simp only [spec_ok]
      rw [eq_comm, decide_eq_false_iff_not, same,
        below_first xs w hw _ (small.trans below.1), below_first ys v hv _ (small.trans below.2)]
      exact lt_irrefl _
  · exact ⟨bound, Iff.rfl⟩

theorem compare (xs ys : Storage) (w v : Window)
    (hw : Canonical xs w) (hv : Canonical ys v) :
    kulisch.less xs w ys v ⦃ b => b = decide (stored xs w < stored ys v) ⦄ := by
  simp only [kulisch.less, bne_iff_ne]
  split
  next diff =>
    rw [spec_ok, Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
    rcases hw.ext with a | a <;> rcases hv.ext with b | b
    · exact (diff (a.trans b.symm)).elim
    · have left := (negative_iff hw).not.mpr (not_not.mpr a)
      have right := (negative_iff hv).mpr (by rw [b]; decide)
      rw [a]
      simp [show ¬stored xs w < stored ys v by omega]
    · have left := (negative_iff hw).mpr (by rw [a]; decide)
      have right := (negative_iff hv).not.mpr (not_not.mpr b)
      exact iff_of_true (by rw [a]; decide) (by omega)
    · exact (diff (a.trans b.symm)).elim
  next same =>
    rw [not_not] at same
    let top := if w.hi > v.hi then w.hi else v.hi
    let bottom := if w.lo < v.lo then w.lo else v.lo
    have upper : w.hi.val ≤ top.val ∧ v.hi.val ≤ top.val ∧ top.val < 136 := by
      have := hw.high
      have := hv.high
      unfold top
      split <;> scalar_tac
    have lower : bottom.val ≤ w.lo.val ∧ bottom.val ≤ v.lo.val := by
      unfold bottom
      split <;> scalar_tac
    have cast := index_cast top
    obtain ⟨i, add, _⟩ := spec_imp_exists
      (Usize.add_spec (x := UScalar.cast .Usize top) (y := 1#usize) (by scalar_tac))
    have stop : i.val = top.val + 1 := by scalar_tac
    have left := extend_value (front xs w) w.sign_ext hw.ext
      (show (front xs w).val.length ≤ i.val by rw [front_size hw]; omega)
    have right := extend_value (front ys v) v.sign_ext hv.ext
      (show (front ys v).val.length ≤ i.val by rw [front_size hv]; omega)
    rw [front_value hw] at left
    rw [front_value hv] at right
    have run := scan xs ys w v bottom i hw hv lower (by omega)
    have result : decide (stored xs w < stored ys v) = decide (low xs w i.val < low ys v i.val) := by
      rw [decide_eq_decide, ← left, ← right, show sign w.sign_ext = sign v.sign_ext by rw [same],
        add_lt_add_iff_right]
      rfl
    rw [result, ← apply_ite ok, ← apply_ite ok]
    simp only [lift, bind_tc_ok]
    change (do
      let end1 ← UScalar.cast .Usize top + 1#usize
      kulisch.less_loop xs w.lo w.hi w.sign_ext ys v.lo v.hi v.sign_ext bottom end1) ⦃ _ ⦄
    simp only [add, bind_tc_ok]
    exact run

end Order

/-- info: 'Navier.ExactSumCapture.sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sign_spec

/-- info: 'Navier.ExactSumCapture.Order.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Order.scan

/-- info: 'Navier.ExactSumCapture.Order.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Order.compare

end
end Navier.ExactSumCapture
