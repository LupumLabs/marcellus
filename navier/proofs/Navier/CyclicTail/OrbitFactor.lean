import Navier.Arithmetic.PackedConvolution

/-! Dense lower triangular factors for sectors of size at most 459.
Column zero occupies the low 43 bits. Each subsequent lane stores the signed
entry plus 2^42. Bits above the diagonal are ignored. -/

namespace Navier.CyclicTail.Lattice.Relaxation.OrbitFactor

open Finset Navier.Arithmetic.PackedConvolution

set_option autoImplicit false

private def bias : ℕ := 2 ^ 42

private def digit (row k : ℕ) : ℕ :=
  (row >>> (43 * k)) &&& (2 ^ 43 - 1)

def factor (raw : ℕ → ℕ) (i k : ℕ) : ℤ :=
  if k ≤ i then (digit (raw i) k : ℤ) - bias else 0

private def spread (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => acc + (f k <<< (96 * k))) n

private def packed (f : ℕ → ℕ) (n : ℕ) : ℤ :=
  (spread f n : ℤ) - (spread (fun _ => bias) n : ℤ)

def left (raw : ℕ → ℕ) (i : ℕ) : ℤ :=
  packed (digit (raw i)) (i + 1)

def right (raw : ℕ → ℕ) (j : ℕ) : ℤ :=
  packed (fun k => digit (raw j) (j - k)) (j + 1)

/-- Reverse the second row around its diagonal. Coefficient j pairs equal columns.
The zero padding out to the full sector width is implicit. -/
def dot (raw : ℕ → ℕ) (i j : ℕ) : ℤ :=
  center 96 j (left raw i) (right raw j)

private theorem spread_eq (f : ℕ → ℕ) (n : ℕ) :
    (spread f n : ℤ) = ∑ k ∈ range n, (f k : ℤ) * ((2 : ℤ)^96)^k := by
  induction n with
  | zero => simp [spread]
  | succ n ih =>
    change ((spread f n + (f n <<< (96 * n)) : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, sum_range_succ, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_mul]

private theorem packed_eq {m n : ℕ} (h : m ≤ n) (f : ℕ → ℕ) (g : ℕ → ℤ)
    (hlo : ∀ k < m, g k = (f k : ℤ) - bias) (hhi : ∀ k, m ≤ k → g k = 0) :
    packed f m = ∑ k ∈ range n, g k * ((2 : ℤ)^96)^k := by
  unfold packed
  rw [spread_eq, spread_eq, ← sum_sub_distrib]
  refine Eq.trans ?_ (sum_subset (range_subset_range.mpr h) ?_)
  · refine sum_congr rfl fun k hk => ?_
    rw [hlo k (mem_range.mp hk), sub_mul]
  · intro k _ hk
    rw [hhi k (le_of_not_gt (mt mem_range.mpr hk)), zero_mul]

private theorem factor_bound (raw : ℕ → ℕ) (i k : ℕ) :
    (factor raw i k).natAbs ≤ bias := by
  unfold factor digit bias
  rw [Nat.and_two_pow_sub_one_eq_mod]
  split
  · have := Nat.mod_lt (raw i >>> (43 * k)) (by decide : 0 < 2 ^ 43)
    omega
  · decide

theorem dot_eq {n : ℕ} (raw : ℕ → ℕ) (hn : n ≤ 459) (i j : Fin n) :
    dot raw i.val j.val = ∑ k : Fin n, factor raw i.val k.val * factor raw j.val k.val := by
  let rev := fun k => if k ≤ j.val then factor raw j.val (j.val-k) else 0
  have hb (k : ℕ) (_ : k < n) : (rev k).natAbs ≤ bias := by
    unfold rev
    split
    · exact factor_bound _ _ _
    · decide
  have hw : n * bias * bias < 2 ^ (96 - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)) (by decide)
  rw [Fin.sum_univ_eq_sum_range (fun k => factor raw i.val k * factor raw j.val k),
    dot, left, right, packed_eq i.isLt _ (factor raw i.val) (fun k hk => if_pos (by omega))
      (fun k hk => if_neg (by omega)),
    packed_eq j.isLt _ rev (fun k hk => by simp [rev, factor, show k ≤ j.val by omega])
      (fun k hk => by simp [rev, show ¬k ≤ j.val by omega]),
    coefficient (by decide : 0 < 96) j.isLt _ _ (fun k _ => factor_bound _ _ _) hb hw]
  refine Eq.trans ?_ (sum_subset (range_subset_range.mpr j.isLt) ?_)
  · refine sum_congr rfl fun k hk => ?_
    have h := mem_range.mp hk
    simp [rev, show j.val - (j.val - k) = k by omega]
  · intro k _ hk
    simp only [mem_range] at hk
    simp [factor, show ¬k ≤ j.val by omega]

private def signedRows (i : ℕ) : ℕ :=
  if i = 1 then (bias - 5) + ((bias + 2) <<< 43)
  else (bias + 3) + ((bias - 7) <<< 43) + ((bias + 11) <<< 86)

theorem signed_example : dot signedRows 1 2 = -29 ∧ dot signedRows 2 2 = 179 := by
  decide +kernel

/-- The two signed endpoints occur in adjacent lanes and in both dot orders. -/
private def extremes (i : ℕ) : ℕ :=
  if i = 0 then 2 ^ 43 - 1 else (2 ^ 43 - 1) <<< 43

example :
    factor extremes 1 0 = -(2 ^ 42) ∧ factor extremes 1 1 = 2 ^ 42 - 1 ∧
    dot extremes 0 1 = -(2 ^ 42) * (2 ^ 42 - 1) ∧
    dot extremes 1 0 = -(2 ^ 42) * (2 ^ 42 - 1) ∧
    dot extremes 1 1 = 2 ^ 84 + (2 ^ 42 - 1) ^ 2 := by
  decide +kernel

end Navier.CyclicTail.Lattice.Relaxation.OrbitFactor

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.OrbitFactor.dot_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.OrbitFactor.dot_eq
