import Max.Arithmetic.DyadicJetNumerator
import Max.Arithmetic.DyadicJetReciprocal
import Max.Arithmetic.DyadicJetPlateau

/-!. The exact first stable depth at slope nine. -/

namespace Max.Arithmetic.DyadicJetEndpoint

open DyadicPencil.Evaluation DyadicExchange DyadicFrontier DyadicBlock Polynomial

set_option autoImplicit false

/-- First allowed depth attaining the value-only determinant threshold, for positive order. -/
def onset (n : ℕ) : ℕ :=
  if n = 1 then 3 else 11 * n - 5 - (Nat.digits 2 (n - 1)).sum - 2 * (n % 2)

/-- Strict comparison without truncated subtraction of valuations. -/
theorem last_strict {m j : ℕ} (hj : j < m) :
    4 * j + padicValNat 2 (numerator m m) < 4 * m + padicValNat 2 (numerator m j) := by
  rw [last_valuation m (by omega)]
  have := carry_bound m j hj.le
  have := Nat.digit_sum_le 2 (m - j)
  omega

theorem middle_lt {n : ℕ} (hn : 2 ≤ n) : 9 * n - 3 < onset n := by
  rw [onset, if_neg (by omega), Nat.digits_def' (by decide : 1 < 2) (by omega), List.sum_cons]
  have := Nat.digit_sum_le 2 ((n - 1) / 2)
  omega

/-- An odd multiple of the last branch is interpolable exactly one bit
after the marked sum becomes integral. -/
theorem separator_iff {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    (∃ a : ℤ, Odd a ∧ ∃ P : ℤ[X],
      (X - C 80) ^ n ∣ X ^ n * (X - C 8) ^ n * P - C (2 ^ q * a)) ↔ onset n + 1 ≤ q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [reciprocal_iff]
  have top : 7 * (m+1) + 4*m = onset (m+1) + 1 + padicValNat 2 (numerator m m) := by
    rw [onset, if_neg (by omega), Nat.add_sub_cancel, last_valuation m (by omega)]
    have := Nat.digit_sum_le 2 m
    omega
  constructor
  · intro h
    have := h m le_rfl
    omega
  · intro h j hj
    rcases hj.eq_or_lt with rfl | lt
    · omega
    have := last_strict lt
    omega

private theorem order_one {V : ℕ} (hv : 3 ≤ V) : actualDepth 1 V = plateau 1 := by
  have base : actualDepth 1 3 = plateau 1 := by
    refine le_antisymm (actual_le_plateau (by decide) (by decide)) ?_
    rw [actualDepth, ← actual_threshold (by decide) (by decide) (scale_depth 3),
      absorbed_iff (by decide) (by decide) (by decide) (scale_depth 3)]
    simp [plateau, constantDepth, add_comm]
  induction V, hv using Nat.le_induction with
  | base => exact base
  | succ V hv ih => exact ((flat_iff (by decide) hv).mpr ih).trans ih

/-- Both sides of the breakpoint for the original determinant profile. -/
theorem stable_iff {n V : ℕ} (hn : 1 ≤ n) (hv : 3 ≤ V) :
    actualDepth n V = plateau n ↔ onset n ≤ V := by
  rcases hn.eq_or_lt with rfl | more
  · simpa [onset, order_one hv] using hv
  exact plateau_iff_of_separator more hv (middle_lt more) (separator_iff more)

/-- A depth comparison replaces the entire value-only divisibility test
for any common principal unit of the stated depth. -/
theorem bound_iff {n V : ℕ} {U : ℤ} (hn : 1 ≤ n) (hv : 3 ≤ V) (hu : depth (U - 1) = V) :
    Bound n (unit 9 U) (plateau n) ↔ onset n ≤ V := by
  rw [actual_threshold hn hv hu, ← actualDepth, ← stable_iff hn hv]
  exact ⟨(actual_le_plateau hn hv).antisymm, fun e => e.ge⟩

end Max.Arithmetic.DyadicJetEndpoint
