import Max.Arithmetic.DyadicJetSpectrum

/-!. Compare two digit formulas. The last projector has n ranks,
with a special final rank at odd order. The signed model has 2n entries.
This comparison does not assume that either model computes joint loss. -/

namespace Max.Arithmetic.DyadicJetLastBranch

open DyadicJetEndpoint DyadicJetSpectrum Finset

set_option autoImplicit false

private def correction (n k : ℕ) : ℤ :=
  if n % 2 = 1 ∧ k % 2 = 1 ∧ k < n then 2 else 0

/-- Proposed normalized Smith valuation at one-based rank k, for 1 ≤ k ≤ n. -/
def smith (n k : ℕ) : ℤ :=
  8 * (k : ℤ) - 9 - bits (n-1) - bits (k-1) + bits (2*n-k) +
    correction n k - correction n (k-1)

/-- Denominator exponent after restoring the common scale. -/
def exponent (n k : ℕ) : ℤ := 11 * (n : ℤ) - 5 - bits (n-1) - smith n k

private theorem twice (i : ℕ) : bits (2*i) = bits i := bits_double i

private theorem odd (i : ℕ) : bits (2*i+1) = 1 + bits i := by
  unfold bits
  rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 2*i+1), List.sum_cons,
    show (2*i+1)%2 = 1 by omega, show (2*i+1)/2 = i by omega]

variable {n i : ℕ}

/-- A complete pair agrees exactly with the signed spectrum calculation. -/
theorem complete (hi : 2*i+2 ≤ n) :
    exponent n (2*i+1) = start n i ∧ exponent n (2*i+2) = start n i - spacing n := by
  have e : correction n (2*i+1) = 2 * (n % 2 : ℕ) := by
    unfold correction
    split <;> omega
  have z (j : ℕ) (h : j % 2 = 0) : correction n j = 0 := by simp [correction, h]
  unfold exponent smith start spacing
  rw [show 2*i+1-1 = 2*i by omega, show 2*i+2-1 = 2*i+1 by omega,
    show 2*n-(2*i+1) = 2*(n-1-i)+1 by omega, show 2*n-(2*i+2) = 2*(n-1-i) by omega,
    twice, odd, odd, twice, e, z (2*i) (by omega), z (2*i+2) (by omega)]
  omega

theorem terminal (hn : 2 ≤ n) :
    exponent n n = 3 * (n : ℤ) + 3 + padicValNat 2 n := by
  have h := bits_pred n (by omega)
  have z : correction n (n-1) = 0 := by unfold correction; split <;> omega
  rw [exponent, smith, z, show 2*n-n = n by omega, show correction n n = 0 by simp [correction]]
  unfold bits
  omega

/-- Continuing the complete pairs would understate this exponent by two. -/
theorem odd_terminal (hn : 2 ≤ n) (ho : n % 2 = 1) :
    exponent n n = start n (n/2) + 2 := by
  rw [terminal hn, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ n),
    start, show n-1-n/2 = n/2 by omega]
  omega

/-- Depth of the first four factors in the report's rank formula. -/
theorem four (hn : 4 ≤ n) :
    smith n 1 + smith n 2 + smith n 3 + smith n 4 = 40 + 2 * (padicValNat 2 (n-1) : ℤ) := by
  have a := complete (n := n) (i := 0) (by omega)
  have b := complete (n := n) (i := 1) (by omega)
  have d := drop (n := n) (i := 0) (by omega)
  norm_num [exponent, spacing, padicValNat_one_right] at a b d
  have top : start n 0 = 11 * (n : ℤ) - 5 - 2 * (n % 2 : ℕ) - bits (n-1) := by
    simp [start, show bits 0 = 0 by rfl]
  omega

def rankLoss (n : ℕ) (V : ℤ) : ℤ :=
  ∑ k ∈ range n, max 0 (exponent n (k+1) - V)

private def pairLoss (n : ℕ) (V : ℤ) (i : ℕ) : ℤ :=
  max 0 (start n i - V) + max 0 (start n i - spacing n - V)

private theorem pairs (V : ℤ) (hi : 2*i ≤ n) :
    ∑ k ∈ range (2*i), max 0 (exponent n (k+1) - V) =
      ∑ j ∈ range i, pairLoss n V j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      ih (by omega), complete hi |>.1, complete hi |>.2, add_assoc]
    rfl

/-- At these depths one implementation suffices for both formulas.
The bound includes the entire comparison region V ≥ 9n - 3. -/
theorem agree (hn : 2 ≤ n) {V : ℤ} (hv : 3 * (n : ℤ) + 3 ≤ V) :
    rankLoss n V = loss n V := by
  have small : start n (n/2) ≤ V := by
    by_cases ho : n % 2 = 1
    · have a := odd_terminal hn ho
      rw [terminal hn, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ n)] at a
      omega
    have h := bits_add (n/2-1) 1
    rw [show n/2-1+1 = n/2 by omega, show (Nat.digits 2 1).sum = 1 by decide] at h
    rw [start, show n-1-n/2 = n/2-1 by omega]
    unfold bits
    omega
  have tail : ∑ j ∈ Ico (n/2) n, pairLoss n V j = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨le, lt⟩ := mem_Ico.mp hj
    have h := (cutoff_spec n V).2
    have a := (h (n/2) (by omega)).not.mpr (not_lt.mpr small)
    have b := (h j lt).not.mp (by omega)
    unfold pairLoss spacing
    omega
  rw [loss_eq]
  change rankLoss n V = ∑ j ∈ range n, pairLoss n V j
  rw [← sum_range_add_sum_Ico _ (show n/2 ≤ n by omega), tail, add_zero, ← pairs V (by omega)]
  unfold rankLoss
  by_cases ho : n % 2 = 1
  · conv => lhs; arg 1; arg 1; rw [show n = 2*(n/2)+1 by omega]
    rw [sum_range_succ, show 2*(n/2)+1 = n by omega, terminal hn,
      padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ n), max_eq_left (by omega), add_zero]
  rw [show 2*(n/2) = n by omega]

/-- Vanishing depends only on the leading breakpoint. -/
theorem loss_zero (hn : 2 ≤ n) (V : ℕ) : loss n V = 0 ↔ onset n ≤ V := by
  have top := first hn
  constructor
  · intro h
    rw [loss_eq, sum_eq_zero_iff_of_nonneg (fun i _ => by omega)] at h
    have := h 0 (mem_range.mpr (by omega))
    omega
  intro h
  have zero (v : ℤ) (hv : start n 0 ≤ v) : channel n v = 0 := by
    have eq := (cutoff_spec n v).2 0 (by omega)
    have stop : cutoff n v = 0 := by omega
    rw [channel_eq]
    apply sum_eq_zero
    intro i hi
    have := (cutoff_spec n v).2 i (mem_range.mp hi)
    omega
  rw [loss, zero V (by omega), zero _ (by unfold spacing; omega), add_zero]

-- The last odd rank contributes two extra bits at the corresponding signed cutoff.
#guard (rankLoss 3 9, loss 3 9) == (33, 31)
#guard (rankLoss 5 16, loss 5 16) == (90, 88)

end Max.Arithmetic.DyadicJetLastBranch
