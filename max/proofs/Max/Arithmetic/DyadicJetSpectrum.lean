import Max.Arithmetic.DyadicJetEndpoint
import Max.Arithmetic.DyadicJetDifferences

/-!
# Arithmetic of the paired dyadic spectrum

DyadicJetMarked.spectrum identifies the cyclic factors of the marked
quotient. Its cardinality theorem uses the loss computed here.
Keep signed exponents until taking the positive part at the caller's
depth. Pair indices start at zero.
-/

namespace Max.Arithmetic.DyadicJetSpectrum

open DyadicJetEndpoint Finset

set_option autoImplicit false

def bits (i : ℕ) : ℕ := (Nat.digits 2 i).sum

/-- Signed scalar exponent before the two parity-dependent shifts. -/
def scalar (n i : ℕ) : ℤ :=
  6 * (↑(n / 2) : ℤ) + 4 + 7 * (n - 1 - 2 * (i : ℤ)) +
    padicValNat 2 (n-1-i).factorial - padicValNat 2 i.factorial

/-- Larger exponent of pair i, including the shift at even order. -/
def start (n i : ℕ) : ℤ :=
  11 * (n : ℤ) - 5 - 2 * (n % 2 : ℕ) - 16 * i + bits i - bits (n-1-i)

def spacing (n : ℕ) : ℤ := 6 - 4 * (n % 2 : ℕ)

theorem from_scalar {n i : ℕ} (hi : i < n) :
    (start n i, start n i - spacing n) =
      if n % 2 = 0 then (scalar n i - 1, scalar n i - 7)
      else (scalar n i, scalar n i - 2) := by
  have := factorial_bits (n-1-i)
  have := factorial_bits i
  unfold start bits spacing scalar
  split <;> apply Prod.ext <;> dsimp <;> omega

theorem first {n : ℕ} (hn : 2 ≤ n) : start n 0 = onset n := by
  have h := Nat.digit_sum_le 2 (n-1)
  simp only [start, bits, Nat.digits_zero, List.sum_nil, onset, if_neg (by omega : n ≠ 1),
    Nat.sub_zero]
  omega

/-- The carries at the two ends of the row control the next drop. -/
theorem drop {n i : ℕ} (hi : i+1 < n) :
    start n i - start n (i+1) =
      14 + (padicValNat 2 (i+1) : ℤ) + padicValNat 2 (n-1-i) := by
  have right := bits_pred (n-1-i) (by omega)
  have left := bits_pred (i+1) (by omega)
  rw [Nat.add_sub_cancel] at left
  simp only [start, bits, ← Nat.sub_sub]
  omega

theorem interlace {n i : ℕ} (hi : i+1 < n) :
    start n (i+1) < start n i - spacing n ∧ start n i - spacing n < start n i := by
  have := drop hi
  unfold spacing
  omega

private theorem decreasing {n i j : ℕ} (le : i ≤ j) (hj : j < n) : start n j ≤ start n i := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := drop hj
    have := ih (by omega)
    omega

private theorem bits_half (n : ℕ) : bits n = n % 2 + bits (n/2) := by
  by_cases zero : n = 0
  · simp [zero]
  unfold bits
  rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < n), List.sum_cons]

/-- Sum of binary digit counts strictly below n. -/
def total (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    2 * total (n/2) + n/2 + n%2 * bits (n/2)
termination_by n
decreasing_by omega

theorem total_succ (n : ℕ) : total (n+1) = total n + bits n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · subst n
      simp [total, bits]
    rw [total.eq_1 (n+1), total.eq_1 n, if_neg (by omega : n+1 ≠ 0), if_neg zero, bits_half n]
    by_cases even : n % 2 = 0
    · rw [show (n+1)/2 = n/2 by omega, show (n+1)%2 = 1 by omega, even, zero_mul, one_mul]
      omega
    rw [show (n+1)%2 = 0 by omega, show n%2 = 1 by omega, zero_mul, one_mul,
      show (n+1)/2 = n/2+1 by omega, ih (n/2) (by omega)]
    omega

/-- Binary search for the number of pair starts strictly above V. -/
private def search (n : ℕ) (V : ℤ) (lo hi : ℕ) : ℕ :=
  if lo < hi then
    let mid := (lo+hi)/2
    if V < start n mid then search n V (mid+1) hi else search n V lo mid
  else lo
termination_by hi-lo
decreasing_by all_goals omega

def cutoff (n : ℕ) (V : ℤ) : ℕ := search n V 0 n

private theorem bracket (n : ℕ) (V : ℤ) (lo hi : ℕ) (le : lo ≤ hi) (bound : hi ≤ n)
    (left : lo = 0 ∨ V < start n (lo-1)) (right : hi = n ∨ start n hi ≤ V) :
    let j := search n V lo hi
    j ≤ n ∧ (j = 0 ∨ V < start n (j-1)) ∧ (j = n ∨ start n j ≤ V) := by
  rw [search]
  split
  · dsimp only
    split
    · exact bracket n V _ _ (by omega) bound (.inr (by simpa)) right
    exact bracket n V _ _ (by omega) (by omega) left (.inr (by omega))
  obtain rfl : lo = hi := by omega
  exact ⟨bound, left, right⟩
termination_by hi-lo
decreasing_by all_goals omega

theorem cutoff_spec (n : ℕ) (V : ℤ) :
    cutoff n V ≤ n ∧ ∀ i < n, (i < cutoff n V ↔ V < start n i) := by
  obtain ⟨le, left, right⟩ := bracket n V 0 n (by omega) le_rfl (.inl rfl) (.inl rfl)
  unfold cutoff
  refine ⟨le, fun i hi => ⟨fun lt => ?_, fun gt => ?_⟩⟩
  · exact lt_of_lt_of_le (left.resolve_left (by omega)) (decreasing (by omega) (by omega))
  by_contra! bad
  exact gt.not_ge ((decreasing bad hi).trans (right.resolve_left (by omega)))

/-- Positive truncation can leave only the final pair incomplete. -/
theorem paired_cutoffs (n : ℕ) (V : ℤ) :
    cutoff n (V + spacing n) ≤ cutoff n V ∧
      cutoff n V ≤ cutoff n (V + spacing n) + 1 := by
  obtain ⟨ha, a⟩ := cutoff_spec n V
  obtain ⟨hb, b⟩ := cutoff_spec n (V + spacing n)
  constructor
  · by_contra! lt
    have yes := (b _ (lt.trans_le hb)).mp lt
    have no := (a _ (lt.trans_le hb)).not.mp (lt_irrefl _)
    unfold spacing at *
    omega
  by_contra! lt
  have yes := (a _ (lt.trans_le ha)).mp lt
  have no := (b (cutoff n (V + spacing n)) (by omega)).not.mp (lt_irrefl _)
  have := interlace (lt.trans_le ha)
  omega

private def partialSum (n : ℕ) (V : ℤ) (j : ℕ) : ℤ :=
  (j : ℤ) * (11 * n - 5 - 2 * (n % 2 : ℕ) - V) - 8 * j * (j-1 : ℤ) +
    total j + total (n-j) - total n

private theorem partial_eq (n : ℕ) (V : ℤ) (j : ℕ) (hj : j ≤ n) :
    partialSum n V j = ∑ i ∈ range j, (start n i - V) := by
  induction j with
  | zero => simp [partialSum, total.eq_1 0]
  | succ j ih =>
    rw [sum_range_succ, ← ih (by omega)]
    unfold partialSum start
    rw [total_succ, show n-j = n-(j+1)+1 by omega, total_succ (n-(j+1)),
      show n-1-j = n-(j+1) by omega]
    push_cast
    ring

def channel (n : ℕ) (V : ℤ) : ℤ := partialSum n V (cutoff n V)

theorem channel_eq (n : ℕ) (V : ℤ) :
    channel n V = ∑ i ∈ range n, max 0 (start n i - V) := by
  obtain ⟨le, spec⟩ := cutoff_spec n V
  rw [channel, partial_eq n V _ le, ← sum_range_add_sum_Ico _ le]
  have zero : ∑ i ∈ Ico (cutoff n V) n, max 0 (start n i - V) = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨ge, lt⟩ := mem_Ico.mp hi
    have := (spec i lt).not.mp ge.not_gt
    omega
  rw [zero, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have := (spec i (lt_of_lt_of_le (mem_range.mp hi) le)).mp (mem_range.mp hi)
  omega

/-- Loss for the paired model, with no assertion about the quadratic generator. -/
def loss (n : ℕ) (V : ℤ) : ℤ := channel n V + channel n (V + spacing n)

theorem loss_eq (n : ℕ) (V : ℤ) :
    loss n V = ∑ i ∈ range n, (max 0 (start n i - V) + max 0 (start n i - spacing n - V)) := by
  simp only [loss, channel_eq, sub_add_eq_sub_sub, sub_right_comm (start n _) V (spacing n),
    sum_add_distrib]

/-- Evaluation contract in terms of the signed scalar pivots. -/
theorem scalar_loss (n : ℕ) (V : ℤ) :
    loss n V = ∑ i ∈ range n,
      if n % 2 = 0 then max 0 (scalar n i - 1 - V) + max 0 (scalar n i - 7 - V)
      else max 0 (scalar n i - V) + max 0 (scalar n i - 2 - V) := by
  rw [loss_eq]
  apply sum_congr rfl
  intro i hi
  have pair := from_scalar (mem_range.mp hi)
  split <;> rename_i h <;> simp [h] at pair <;> rw [pair.2, pair.1]

-- At order three the second pair is split at depth nine.
#guard (cutoff 3 9, cutoff 3 11, loss 3 9) == (2, 1, 31)
#guard loss 11 96 == 31 && loss 13 118 == 30
-- The sum can exceed 128 bits even with a 64-bit order.
#guard loss (2^64-1) (6*(2^64-1)) == 531691198313966349080818318789658542084

end Max.Arithmetic.DyadicJetSpectrum
