import Navier.ExactSumCapture.ScaledLedger

/-! Recover the active words from the integer grid and magnitude.
Neither property needs a hypothesis about the order of summation. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (radix value digit_lt)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Worker

private theorem first_digit (xs : Storage) (w : Window) (hw : Canonical xs w)
    (live : w.lo.val ≤ w.hi.val) :
    digit xs w w.lo.val ≠ 0 ∧ |digit xs w w.lo.val| < base := by
  have nz : xs.val[w.lo.val]!.val ≠ 0 := fun hz =>
    nonzero_low xs w hw live (UScalar.eq_of_val_eq hz)
  have lt : (xs.val[w.lo.val]!.val : ℤ) < base := by exact_mod_cast digit_lt _
  simp only [digit, debit, first, decide_true, abs_lt]
  cases neg w <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem last_digit (xs : Storage) (w : Window) (hw : Canonical xs w)
    (live : w.lo.val ≤ w.hi.val) : digit xs w w.hi.val ≠ 0 := by
  rcases live.eq_or_lt with eq | lt
  · rw [← eq]
    exact (first_digit xs w hw eq.le).1
  have nz : xs.val[w.hi.val]! ≠ w.sign_ext := by
    rcases hw.active with blank | active
    · rw [blank] at lt
      exact False.elim ((by decide : ¬empty.lo.val < empty.hi.val) lt)
    exact active.2.2 lt
  simp only [digit, debit, first, lt.ne, decide_false, neg, bne_iff_ne]
  rcases hw.ext with pos | neg
  · rw [pos] at nz ⊢
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    intro h
    exact nz (UScalar.eq_of_val_eq (by change _ = 0; omega))
  · rw [neg] at nz ⊢
    change (xs.val[w.hi.val]!.val : ℤ) + 1 - base ≠ 0
    intro h
    apply nz
    apply UScalar.eq_of_val_eq
    change _ = 18446744073709551615
    have hb : base = 18446744073709551616 := by decide
    omega

/-- A canonical high digit contributes at least one whole word at its
position. Prefixes of the signed magnitude cannot cancel it. -/
theorem high_bound (xs : Storage) (w : Window) (hw : Canonical xs w)
    (live : w.lo.val ≤ w.hi.val) : base ^ w.hi.val ≤ |stored xs w| := by
  have nz := last_digit xs w hw live
  have nonneg : 0 ≤ direction (neg w) * prefixValue xs w w.hi.val := by
    rw [magnitude xs w hw live _ live]
    exact abs_nonneg _
  obtain ⟨m, _, he⟩ := spec_imp_exists (digit_spec xs w w.hi.val hw live)
  have one : 1 ≤ direction (neg w) * digit xs w w.hi.val := by
    rw [← he] at nz ⊢
    cases e : neg w <;> simp [e, direction] at nz ⊢ <;> omega
  rw [← finish xs w live, ← magnitude xs w hw live _ (by omega),
    advance xs w _ live, mul_add, ← mul_assoc]
  exact le_add_of_nonneg_of_le nonneg (le_mul_of_one_le_left (by unfold base; positivity) one)

private theorem prefix_divides (xs : Storage) (w : Window)
    (m n : ℕ) (low : w.lo.val ≤ m) (le : m ≤ n)
    (dvd : base^m ∣ prefixValue xs w n) : base^m ∣ prefixValue xs w m := by
  induction n, le using Nat.le_induction with
  | base => exact dvd
  | succ n h ih =>
    rw [advance xs w n (low.trans h)] at dvd
    exact ih ((dvd_add_left (dvd_mul_of_dvd_right (pow_dvd_pow base h) _)).mp dvd)

/-- Higher digits cannot clear the first active word. -/
theorem low_bound (xs : Storage) (w : Window) (hw : Canonical xs w)
    (live : w.lo.val ≤ w.hi.val) (k : ℕ) (grid : base ^ k ∣ stored xs w) :
    k ≤ w.lo.val := by
  by_contra! lt
  rw [← finish xs w live] at grid
  have dvd := prefix_divides xs w (w.lo.val+1) _ (by omega) (Nat.succ_le_succ live)
    (dvd_trans (pow_dvd_pow base lt) grid)
  rw [advance xs w _ le_rfl, start xs w hw, zero_add, pow_succ, mul_comm (digit _ _ _)] at dvd
  have divides := (mul_dvd_mul_iff_left (by unfold base; positivity : base^w.lo.val ≠ 0)).mp dvd
  obtain ⟨nz, small⟩ := first_digit xs w hw live
  apply nz
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divides
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos (by decide : 0 < base)]
  exact small

theorem interior_of_amount (x : Acc) (hx : Good x)
    (grid : base ^ 34 ∣ stored x.2 x.1) (small : (stored x.2 x.1).natAbs < 2 ^ 6464) :
    Interior x := by
  rcases hx.1.active with blank | live
  · rw [Interior, blank]
    decide
  refine ⟨low_bound _ _ hx.1 live.1 34 grid, ?_⟩
  have upper : |stored x.2 x.1| < base ^ 101 := by
    rw [← Int.natCast_natAbs]
    unfold base
    rw [← Nat.cast_pow, Int.ofNat_lt]
    exact small
  have tight := (high_bound _ _ hx.1 live.1).trans_lt upper
  by_contra! big
  exact (not_le_of_gt tight) (pow_le_pow_right₀ (by decide) big.le)

end Worker
end
/-- info: 'Navier.ExactSumCapture.Worker.low_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.low_bound

/-- info: 'Navier.ExactSumCapture.Worker.high_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.high_bound

/-- info: 'Navier.ExactSumCapture.Worker.interior_of_amount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.interior_of_amount

end Navier.ExactSumCapture
