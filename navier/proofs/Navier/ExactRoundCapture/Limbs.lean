import Navier.ExactRoundCapture.Scan
import Navier.ExactRoundCapture.Spacing

/-! The entire magnitude in terms of its highest pair. A one-word
magnitude is extended by a virtual zero word below the original slice. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.UnitSignCapture (radix value prefix_bound value_succ)

/-- A division tail below the slice is smaller than one low-word unit.
If nonzero, the quotient must have at least two significant limbs. -/
structure Tail (xs : Words) (r : ℝ) (extra : Bool) : Prop where
  fractional : 0 ≤ r ∧ r < 1
  mark : extra = true ↔ 0 < r
  deep : 0 < r → radix ≤ magnitude xs

def amount (xs : Words) (base : ℤ) (r : ℝ) : ℝ :=
  ((magnitude xs : ℝ) + r) * 2^base

def previous (xs : Words) (i : ℕ) : U64 :=
  if i = 0 then 0#u64 else xs.val[i - 1]!

def below (xs : Words) (i : ℕ) (r : ℝ) : ℝ :=
  ((value xs.val (i - 1) : ℝ) + r) / (radix : ℝ)^(i - 1)

namespace Tail

variable {xs : Words} {r : ℝ} {extra : Bool} (t : Tail xs r extra)
include t

theorem shallow (small : magnitude xs < radix) : r = 0 :=
  le_antisymm (le_of_not_gt (fun pos => small.not_ge (t.deep pos))) t.fractional.1

theorem bounded (i : ℕ) : 0 ≤ below xs i r ∧ below xs i r < 1 := by
  have hi : (value xs.val (i - 1) : ℝ) + 1 ≤ (radix : ℝ)^(i - 1) := by
    exact_mod_cast prefix_bound xs.val (i - 1)
  unfold below
  refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) t.fractional.1) (by positivity), ?_⟩
  rw [div_lt_iff₀ (by positivity), one_mul]
  exact lt_of_lt_of_le (by linarith [t.fractional.2]) hi

theorem positive (i : ℕ) :
    0 < below xs i r ↔ extra = true ∨ 0 < value xs.val (i - 1) := by
  rw [below, lt_div_iff₀ (by positivity), zero_mul, t.mark,
    ← Nat.cast_pos (α := ℝ) (n := value xs.val (i - 1))]
  constructor
  · intro lt
    by_cases h : 0 < r
    · exact Or.inl h
    exact Or.inr (by linarith)
  · rintro (hr | hv)
    · exact add_pos_of_nonneg_of_pos (by positivity) hr
    exact add_pos_of_pos_of_nonneg hv t.fractional.1

omit t in
private theorem two_digits (xs : Words) (i : ℕ) :
    value xs.val (i + 1 + 1) =
      value xs.val i + pair xs.val[i + 1]! xs.val[i]! * radix^i := by
  rw [value_succ, value_succ, pair, pow_succ]
  unfold radix
  ring

omit t in
private theorem scaled (v n i : ℕ) (r : ℝ) (base : ℤ) :
    ((↑(v + n * radix^i) : ℝ) + r) * 2^base =
      ((n : ℝ) + ((v : ℝ) + r) / (radix : ℝ)^i) *
        2^(base + 64 * (↑(i+1) : ℤ) - 64) := by
  have power : (2 : ℝ)^(base + 64 * (↑(i+1) : ℤ) - 64) = (radix : ℝ)^i * 2^base := by
    rw [show base + 64 * (↑(i+1) : ℤ) - 64 = ↑(64 * i) + base by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, pow_mul, radix, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [power]
  conv_rhs => rw [← mul_assoc, add_mul, div_mul_cancel₀ _ (by positivity)]
  push_cast
  ring

theorem decompose (base : ℤ) (i : ℕ) (same : value xs.val (i + 1) = magnitude xs)
    (live : xs.val[i]! ≠ 0#u64) :
    Head xs.val[i]! (previous xs i) (base + 64 * i) (amount xs base r) (below xs i r) := by
  refine ⟨Nat.pos_of_ne_zero (fun h => live (UScalar.eq_of_val_eq h)), t.bounded i, ?_⟩
  cases i with
  | zero =>
    have small : magnitude xs < radix := by
      rw [← same]
      simpa using prefix_bound xs.val 1
    have eq := t.shallow small
    simp only [amount, ← same, value_succ, Navier.UnitSignCapture.value_zero, pow_zero,
      mul_one, zero_add, eq, add_zero, previous, ↓reduceIte, pair, below, Nat.zero_sub,
      Nat.cast_zero, zero_div, mul_zero]
    rw [show (0#u64).val = 0 by rfl, Nat.add_zero, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_assoc,
      ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (↑(64 : ℕ) : ℤ) + (base - 64) = base by omega]
  | succ i =>
    rw [amount, ← same, two_digits, previous, if_neg (Nat.succ_ne_zero i), below,
      Nat.succ_sub_one]
    exact scaled _ _ _ r base

end Tail

/-- info: 'Navier.ExactRoundCapture.Tail.decompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Tail.decompose

end
end Navier.ExactRoundCapture
