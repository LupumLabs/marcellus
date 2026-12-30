import Navier.ExactRoundCapture.Unique

/-! A total binary64 rounding map for the arithmetic of finite samples. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture (negative realValue)
open Navier.SourceProofs.Word (exponent)

/-- Choose the first spacing whose upper endpoint strictly exceeds the magnitude. -/
private theorem binade {x : ℝ} (small : x < 2^1024) :
    ∃ s : ℕ, s ≤ 2045 ∧ (s = 0 ∨ 2^52 * spacing s ≤ x) ∧ x < 2^53 * spacing s := by
  have top : x < 2^53 * spacing 2045 := by
    rw [spacing, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [← zpow_natCast] at small
    exact small
  have found : ∃ s, x < 2^53 * spacing s := ⟨2045, top⟩
  refine ⟨Nat.find found, Nat.find_min' found top, ?_, Nat.find_spec found⟩
  by_cases zero : Nat.find found = 0
  · exact Or.inl zero
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero zero
  have low := le_of_not_gt (Nat.find_min found (show s < Nat.find found by omega))
  rw [hs, spacing_succ, ← mul_assoc, ← pow_succ]
  exact Or.inr low

private theorem prefix_exists {x : ℝ} (lo : 0 ≤ x) (hi : x < 2^53) :
    ∃ (p : ℕ) (sticky : Bool), p < 2^54 ∧ Prefix x p sticky := by
  have found : ∃ p : ℕ, 2 * x < (p : ℝ) + 1 := by
    refine ⟨2^54, ?_⟩
    push_cast
    linarith
  have low : (Nat.find found : ℝ) ≤ 2 * x := by
    by_cases zero : Nat.find found = 0
    · rw [zero, Nat.cast_zero]
      positivity
    obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero zero
    have h := le_of_not_gt (Nat.find_min found (show p < Nat.find found by omega))
    rw [hp, Nat.cast_succ]
    exact h
  have bound : (Nat.find found : ℝ) < 2^54 := by linarith
  exact ⟨_, decide ((Nat.find found : ℝ) < 2 * x), by exact_mod_cast bound,
    low, Nat.find_spec found, by simp⟩

/-- Every nonnegative real has a rounded encoding. On the finite grid
the guard and sticky bits go through the captured packing routine. -/
theorem rounded_exists (x : ℝ) (neg : Bool) (pos : 0 ≤ x) :
    ∃ w : U64, Rounded x neg w := by
  by_cases small : x < 2^1024
  · obtain ⟨s, bound, low, high⟩ := binade small
    obtain ⟨p, sticky, width, split⟩ := prefix_exists (div_nonneg pos (spacing_pos s).le)
      ((div_lt_iff₀ (spacing_pos s)).mpr high)
    let scale : U64 := UScalar.ofNatCore s (show s < 2^64 by omega)
    let digits : U64 := UScalar.ofNatCore p (show p < 2^64 by omega)
    have hs : scale.val = s := UScalar.ofNatCore_val_eq _
    have hp : digits.val = p := UScalar.ofNatCore_val_eq _
    obtain ⟨word, _, packed⟩ := spec_imp_exists (pack_spec neg scale digits sticky
      (by rwa [hs]) (by rwa [hp]))
    rw [hs, hp] at packed
    refine ⟨word, .lattice s _ ?_ pos low high (nearest split) packed⟩
    have size := choice_bounds p sticky
    refine ⟨bound, ?_, ?_⟩
    · change choose p sticky ≤ 2 * 2^52
      omega
    rcases low with zero | large
    · exact Or.inl zero
    have ratio := (le_div_iff₀ (spacing_pos s)).mpr large
    have big : (2 : ℝ)^53 < (p : ℝ) + 1 := by linarith [split.upper]
    have enough : 2^53 < p + 1 := by exact_mod_cast big
    right
    change 2^52 ≤ choose p sticky
    omega
  cases neg
  · exact ⟨9218868437227405312#u64, .beyond (le_of_not_gt small) rfl⟩
  · exact ⟨18442240474082181120#u64, .beyond (le_of_not_gt small) rfl⟩

/-- Only an exactly zero result needs a sign supplied by the operation. -/
def resultSign (x : ℝ) (zero : Bool) : Bool :=
  if x = 0 then zero else decide (x < 0)

theorem restore (x : ℝ) (zero : Bool) : signedBy (resultSign x zero) |x| = x := by
  rcases lt_trichotomy x 0 with neg | rfl | pos
  · simp [signedBy, resultSign, neg, neg.ne, abs_of_neg neg]
  · simp [signedBy]
  · simp [signedBy, resultSign, pos.ne', not_lt.mpr pos.le, abs_of_pos pos]

/-- Word-level semantics for the finite operands of the captured
arithmetic traits. Also defined for an operation that overflows. -/
def nearestEven (x : ℝ) (zero : Bool) : U64 :=
  (rounded_exists |x| (resultSign x zero) (abs_nonneg x)).choose

theorem nearestEven_correct (x : ℝ) (zero : Bool) :
    Correct x (resultSign x zero) (nearestEven x zero) := by
  have h := (rounded_exists |x| (resultSign x zero) (abs_nonneg x)).choose_spec.correct
  rwa [restore] at h

theorem nearestEven_iff {x : ℝ} {zero : Bool} {w : U64} :
    nearestEven x zero = w ↔ Correct x (resultSign x zero) w := by
  constructor
  · rintro rfl
    exact nearestEven_correct x zero
  · exact (nearestEven_correct x zero).unique

/-- Read back the finite grid point picked for a nonnegative input.
The operation may specify either zero sign for a strictly positive input. -/
theorem grid_value {x : ℝ} {zero : Bool} (pos : 0 ≤ x) (sgn : resultSign x zero = false)
    (small : x < overflow) {s n : ℕ} (valid : Valid .binary64 s n)
    (low : s = 0 ∨ 2^52 * spacing s ≤ x) (high : x < 2^53 * spacing s)
    (near : Nearest (x / spacing s) n) :
    (nearestEven x zero).val = magnitudeBits .binary64 s n ∧
    exponent (nearestEven x zero) < 2047 ∧ realValue (nearestEven x zero) = n * spacing s := by
  let w : U64 := UScalar.ofNatCore (magnitudeBits .binary64 s n)
    ((magnitude_bound valid).trans_lt (by decide))
  have bitsW : w.val = magnitudeBits .binary64 s n := UScalar.ofNatCore_val_eq _
  have encoding : w.val = bits .binary64 false s n := by simpa [bits] using bitsW
  have r := (Rounded.lattice s n valid pos low high near encoding).correct
  change Correct x false w at r
  have finite := r.finite.mpr (by rwa [abs_of_nonneg pos])
  have eq : nearestEven x zero = w := nearestEven_iff.mpr (by rwa [sgn])
  rw [eq, encoded_value valid (raw_eq valid encoding) finite, r.sign]
  exact ⟨bitsW, finite, rfl⟩

/-- This covers all `From<u8>` conversions used by the stage shares. -/
theorem integer (n : ℕ) (fits : n < 2^53) :
    exponent (nearestEven n false) < 2047 ∧ realValue (nearestEven n false) = (n : ℝ) := by
  have bound : (n : ℝ) < 2^53 := by exact_mod_cast fits
  have nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have sign : resultSign n false = false := by simp [resultSign, not_lt.mpr nonneg]
  have room : (n : ℝ) < overflow := bound.trans (by norm_num [overflow_eq])
  obtain ⟨s, hs, low, high⟩ := binade (bound.trans (by norm_num))
  have le : s ≤ 1074 := by
    by_contra! large
    have floor := (low.resolve_left (by omega))
    have gap := spacing_mono (show 1075 ≤ s by omega)
    rw [show spacing 1075 = 2 by norm_num [spacing]] at gap
    linarith
  let k := n * 2^(1074 - s)
  have eq : (k : ℝ) * spacing s = n := by
    rw [show k = n * 2^(1074 - s) by rfl, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_assoc, ← spacing_mul s 1074 le]
    norm_num [spacing]
  have ratio : (n : ℝ) / spacing s = k := (div_eq_iff (spacing_pos s).ne').mpr eq.symm
  have valid : Valid .binary64 s k := by
    refine ⟨hs, ?_, ?_⟩
    · have lt := (div_lt_iff₀ (spacing_pos s)).mpr high
      rw [ratio] at lt
      change k ≤ 2^53
      exact_mod_cast lt.le
    · rcases low with z | l
      · exact Or.inl z
      have h := (le_div_iff₀ (spacing_pos s)).mpr l
      rw [ratio] at h
      right
      change 2^52 ≤ k
      exact_mod_cast h
  have near : Nearest ((n : ℝ) / spacing s) k := by
    rw [ratio]
    constructor <;> simp
  exact (grid_value nonneg sign room valid low high near).2.imp_right (·.trans eq)

/-- info: 'Navier.ExactRoundCapture.rounded_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rounded_exists

/-- info: 'Navier.ExactRoundCapture.nearestEven_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nearestEven_correct

/-- info: 'Navier.ExactRoundCapture.nearestEven_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nearestEven_iff

/-- info: 'Navier.ExactRoundCapture.grid_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms grid_value

/-- info: 'Navier.ExactRoundCapture.integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integer

end
end Navier.ExactRoundCapture
