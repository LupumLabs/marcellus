import Navier.Arithmetic.PackedConvolution

/-! Each proposed row has 97 offset-binary digits starting at its diagonal.
A single product of two widened rows recovers their entire signed dot.
No triangularity or bandwidth assumption on the true form is needed. -/

namespace Navier.CyclicTail.Lattice.Five

open Finset Navier.Arithmetic.PackedConvolution

set_option autoImplicit false

private def bias : ℕ := 2 ^ 41

private def digit (raw : ℕ → ℕ) (i d : ℕ) : ℕ :=
  if d ≤ i then (raw i >>> (42 * d)) % 2 ^ 42 else bias

private def slot (raw : ℕ → ℕ) (i d : ℕ) : ℤ :=
  (digit raw i d : ℤ) - bias

def factor (raw : ℕ → ℕ) (i k : ℕ) : ℤ :=
  if k ≤ i ∧ i ≤ k + 96 then slot raw i (i-k) else 0

private def spread (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun d acc => acc + (f d <<< (96 * d))) n

private def packed (f : ℕ → ℕ) : ℤ :=
  (spread f 97 : ℤ) - (spread (fun _ => bias) 97 : ℤ)

/-- For i ≥ j the common columns lie on antidiagonal 96 - (i - j). -/
private def lowerDot (raw : ℕ → ℕ) (i j : ℕ) : ℤ :=
  if i - j ≤ 96 then
    center 96 (96 - (i - j)) (packed (fun d => digit raw i (96-d))) (packed (digit raw j))
  else 0

def dot (raw : ℕ → ℕ) (i j : ℕ) : ℤ :=
  if j ≤ i then lowerDot raw i j else lowerDot raw j i

private theorem spread_eq (f : ℕ → ℕ) (n : ℕ) :
    (spread f n : ℤ) = ∑ d ∈ range n, (f d : ℤ) * ((2 : ℤ)^96)^d := by
  induction n with
  | zero => simp [spread]
  | succ n ih =>
    change ((spread f n + (f n <<< (96 * n)) : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, sum_range_succ, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_mul]

private theorem packed_eq (f : ℕ → ℕ) :
    packed f = ∑ d ∈ range 97, ((f d : ℤ) - ↑bias) * ((2 : ℤ)^96)^d := by
  unfold packed
  rw [spread_eq, spread_eq, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (sub_mul _ _ _).symm

private theorem slot_bound (raw : ℕ → ℕ) (i d : ℕ) :
    (slot raw i d).natAbs ≤ bias := by
  unfold slot digit bias
  split
  · have := Nat.mod_lt (raw i >>> (42 * d)) (by decide : 0 < 2 ^ 42)
    omega
  · decide

private theorem overlap {n : ℕ} (raw : ℕ → ℕ) (i j : ℕ)
    (hi : i < n) (h : j ≤ i) (hb : i - j ≤ 96) :
    ∑ d ∈ range (96 - (i - j) + 1), slot raw i (96-d) * slot raw j (96 - (i - j) - d) =
      ∑ k ∈ range n, factor raw i k * factor raw j k := by
  let m := 96 - (i - j)
  let S := (range (m + 1)).filter (fun d => 96 - d ≤ i)
  let T := (range n).filter (fun k => k ≤ j ∧ i ≤ k + 96)
  have left : ∑ d ∈ S, slot raw i (96-d) * slot raw j (m-d) =
      ∑ d ∈ range (m+1), slot raw i (96-d) * slot raw j (m-d) := by
    apply sum_subset (filter_subset _ _)
    intro d hd hs
    have he : ¬96 - d ≤ i := fun e => hs (mem_filter.mpr ⟨hd, e⟩)
    simp [slot, digit, he]
  have right : ∑ k ∈ T, factor raw i k * factor raw j k =
      ∑ k ∈ range n, factor raw i k * factor raw j k := by
    apply sum_subset (filter_subset _ _)
    intro k hk hs
    have he : ¬(k ≤ j ∧ i ≤ k + 96) := fun e => hs (mem_filter.mpr ⟨hk, e⟩)
    unfold factor
    split_ifs <;> omega
  refine left.symm.trans (Eq.trans ?_ right)
  refine sum_bij (fun d _ => i - (96-d)) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [S, T, mem_filter, mem_range, m] at *
    omega
  · intro d hd e he eq
    simp only [S, mem_filter, mem_range, m] at hd he
    omega
  · intro k hk
    refine ⟨96 - (i-k), ?_, ?_⟩ <;>
      simp only [S, T, mem_filter, mem_range, m] at * <;> omega
  · intro d hd
    simp only [S, mem_filter, mem_range, m] at hd
    rw [factor, factor, if_pos (by omega), if_pos (by omega),
      show i - (i - (96-d)) = 96-d by omega,
      show j - (i - (96-d)) = m-d by unfold m; omega]

private theorem lower_eq {n : ℕ} (raw : ℕ → ℕ) (i j : Fin n) (h : j.val ≤ i.val) :
    lowerDot raw i.val j.val = ∑ k : Fin n, factor raw i.val k.val * factor raw j.val k.val := by
  rw [Fin.sum_univ_eq_sum_range (fun k => factor raw i.val k * factor raw j.val k)]
  unfold lowerDot
  split
  next hb =>
    rw [packed_eq, packed_eq]
    exact (coefficient (by decide : 0 < 96) (show 96 - (i.val-j.val) < 97 by omega)
      (fun d => slot raw i.val (96-d)) (slot raw j.val)
      (fun d _ => slot_bound raw _ _) (fun d _ => slot_bound raw _ _)
      (by decide)).trans (overlap raw _ _ i.isLt h hb)
  next hb =>
    symm
    refine sum_eq_zero fun k _ => ?_
    unfold factor
    split_ifs <;> omega

theorem dot_eq {n : ℕ} (raw : ℕ → ℕ) (i j : Fin n) :
    dot raw i.val j.val = ∑ k : Fin n, factor raw i.val k.val * factor raw j.val k.val := by
  unfold dot
  split
  next h => exact lower_eq raw i j h
  next h =>
    rw [lower_eq raw j i (le_of_not_ge h)]
    exact sum_congr rfl fun _ _ => mul_comm _ _

-- The last overlapping column has opposite signs. The next shift has no overlap.
private def extreme (i : ℕ) : ℕ := if i = 0 then 2 ^ 42 - 1 else 0

example : dot extreme 0 96 = -(2 ^ 41 - 1) * 2 ^ 41 := by decide +kernel
example : dot extreme 97 0 = 0 := by decide +kernel
example : dot extreme 120 120 = 97 * 2 ^ 82 := by decide +kernel

end Navier.CyclicTail.Lattice.Five

/-- info: 'Navier.CyclicTail.Lattice.Five.dot_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Five.dot_eq
