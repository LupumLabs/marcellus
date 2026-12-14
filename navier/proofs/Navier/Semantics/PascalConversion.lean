import Navier.Semantics.BernsteinEnclosure
import Mathlib.Data.Nat.Choose.Sum

/-! Successful-arithmetic semantics of the descending conversion schedule.

Only a finite prefix is read or updated. Rational arithmetic and refusal
correspondence are separate from this real recurrence.
-/

namespace Navier.Semantics.PascalConversion

open Finset BernsteinEnclosure

noncomputable section

def descend (low : ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, values => values
  | count + 1, values =>
      let k := low + count
      descend low count (Function.update values k (values k + values (k - 1)))

theorem skip_zero_add (value previous : ℝ) :
    (if previous = 0 then value else value + previous) = value + previous := by
  split_ifs with h
  · simp [h]
  · rfl

theorem skip_zero_normalize (value divisor : ℝ) :
    (if value = 0 then value else value / divisor) = value / divisor := by
  split_ifs with h
  · simp [h]
  · rfl

theorem descend_value (low count : ℕ) (hl : 0 < low) (values : ℕ → ℝ) (k : ℕ) :
    descend low count values k =
      if low ≤ k ∧ k < low + count then values k + values (k - 1) else values k := by
  induction count generalizing values with
  | zero => simp [descend]
  | succ count ih =>
    rw [descend, ih]
    by_cases hk : k = low + count
    · subst k
      simp [show low + count < low + (count + 1) by omega]
    · by_cases hb : low ≤ k ∧ k < low + count
      · have hp : k - 1 ≠ low + count := by omega
        simp [hb, hk, hp, show low ≤ k ∧ k < low + (count + 1) by omega]
      · have hc : ¬ (low ≤ k ∧ k < low + (count + 1)) := by omega
        simp [hb, hc, hk]

def rounds (degree : ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, values => values
  | level + 1, values => descend (level + 1) (degree - level) (rounds degree level values)

def window (values : ℕ → ℝ) (start count : ℕ) : ℝ :=
  ∑ i ∈ range (count + 1), (count.choose i : ℝ) * values (start + i)

theorem window_succ (values : ℕ → ℝ) (start count : ℕ) :
    window values start (count + 1) =
      window values start count + window values (start + 1) count := by
  simpa [window, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
    sum_choose_succ_mul (fun i _ => values (start + i)) count

theorem rounds_value (degree level : ℕ) (values : ℕ → ℝ)
    (hl : level ≤ degree) (k : ℕ) (hk : k ≤ degree) :
    rounds degree level values k = window values (k - min level k) (min level k) := by
  induction level generalizing k with
  | zero => simp [rounds, window]
  | succ level ih =>
    rw [rounds, descend_value _ _ (by omega)]
    by_cases h : level < k
    · have hb : level + 1 ≤ k ∧ k < level + 1 + (degree - level) := by omega
      rw [if_pos hb, ih (by omega) k hk, ih (by omega) (k - 1) (by omega)]
      rw [Nat.min_eq_left (by omega : level ≤ k), Nat.min_eq_left (by omega : level ≤ k - 1),
        Nat.min_eq_left (by omega : level + 1 ≤ k), window_succ]
      have hstart : k - (level + 1) = k - 1 - level := by omega
      have hnext : k - (level + 1) + 1 = k - level := by omega
      rw [hnext, hstart, add_comm]
    · have hb : ¬ (level + 1 ≤ k ∧ k < level + 1 + (degree - level)) := by omega
      rw [if_neg hb, ih (by omega) k hk, Nat.min_eq_right (by omega : k ≤ level),
        Nat.min_eq_right (by omega : k ≤ level + 1)]

def padded {n : ℕ} (values : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  if h : k < n + 1 then values ⟨k, h⟩ else 0

def convert {n : ℕ} (values : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  rounds n n (fun i => padded values i / (n.choose i : ℝ)) k

theorem convert_eq_controls {n : ℕ} (values : Fin (n + 1) → ℝ) :
    convert values = controls values := by
  funext k
  rw [convert, rounds_value n n _ le_rfl k (Nat.le_of_lt_succ k.isLt),
    Nat.min_eq_right (Nat.le_of_lt_succ k.isLt), Nat.sub_self]
  unfold window
  simp only [zero_add]
  calc
    _ = ∑ i ∈ range (n + 1), (k.val.choose i : ℝ) * (padded values i / (n.choose i : ℝ)) := by
      apply sum_subset (range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)))
      intro i _ hi
      have hki : k.val < i := by simp only [mem_range] at hi; omega
      simp [Nat.choose_eq_zero_of_lt hki]
    _ = ∑ i : Fin (n + 1), (k.val.choose i.val : ℝ) *
        (padded values i.val / (n.choose i.val : ℝ)) := by rw [sum_range]
    _ = _ := by
      unfold controls
      apply sum_congr rfl
      intro i _
      simp only [padded, dif_pos i.isLt]
      ring

def convertTensor {n m : ℕ} (a : Grid n m) (k : Fin (n + 1)) (l : Fin (m + 1)) : ℝ :=
  convert (fun j => convert (fun i => a i j) k) l

theorem convertTensor_eq_controls {n m : ℕ} (a : Grid n m) :
    convertTensor a = tensorControls a := by
  funext k l
  simp only [convertTensor, convert_eq_controls, tensorControls]

theorem convertTensor_value {n m : ℕ} (a : Grid n m) (z eta : ℝ) :
    tensorValue (convertTensor a) z eta = powerValue a z eta := by
  rw [convertTensor_eq_controls, tensor_controls_value]

end
end Navier.Semantics.PascalConversion

/-- info: 'Navier.Semantics.PascalConversion.descend_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PascalConversion.descend_value

/-- info: 'Navier.Semantics.PascalConversion.rounds_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PascalConversion.rounds_value

/-- info: 'Navier.Semantics.PascalConversion.convert_eq_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PascalConversion.convert_eq_controls

/-- info: 'Navier.Semantics.PascalConversion.convertTensor_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PascalConversion.convertTensor_value
