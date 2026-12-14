import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Ring

/-!
. Locate the integer boundary of a quadratic sublevel set.

For positive leading coefficient, completing the square gives a closed
integer interval. For negative leading coefficient, apply the same test to
`1 - Q` and take the points just outside the interval where `Q > 0`.
-/

namespace Max.Arithmetic.QuadraticCrossings

set_option autoImplicit false

private lemma square_iff (x d : ℤ) :
    x ^ 2 ≤ d ↔ 0 ≤ d ∧ -Int.sqrt d ≤ x ∧ x ≤ Int.sqrt d := by
  by_cases hd : 0 ≤ d
  · have hs : x.natAbs ≤ d.toNat.sqrt ↔ x ^ 2 ≤ d := by
      rw [Nat.le_sqrt, Int.le_toNat hd, Int.natAbs_mul_self, sq]
    rw [← hs, Int.sqrt]
    omega
  · have := sq_nonneg x
    omega

private lemma band_iff {a : ℤ} (ha : 0 < a) (b c k : ℤ) :
    let d := b ^ 2 - 4 * a * c
    let r := Int.sqrt d
    a * k ^ 2 + b * k + c ≤ 0 ↔
      0 ≤ d ∧ -((r + b) / (2 * a)) ≤ k ∧ k ≤ (r - b) / (2 * a) := by
  intro d r
  have hs : a * k ^ 2 + b * k + c ≤ 0 ↔ (2 * a * k + b) ^ 2 ≤ d := by
    have he : (2 * a * k + b) ^ 2 - d = 4 * a * (a * k ^ 2 + b * k + c) := by
      unfold d
      ring
    rw [← sub_nonpos (b := d), he, Int.mul_nonpos_iff]
    omega
  have hd : 0 < 2 * a := by omega
  rw [hs, square_iff, Int.neg_le_iff (y := k), Int.le_ediv_iff_mul_le hd,
    Int.le_ediv_iff_mul_le hd, neg_mul, mul_comm k]
  omega

private def bandCuts (a b c : ℤ) (outside : Bool) : List ℤ :=
  let d := b ^ 2 - 4 * a * c
  let r := Int.sqrt d
  let lo := -((r + b) / (2 * a))
  let hi := (r - b) / (2 * a)
  if d < 0 ∨ hi < lo then [] else
    if outside then [lo - 1, hi + 1] else if lo = hi then [lo] else [lo, hi]

private lemma mem_bandCuts {a : ℤ} (ha : 0 < a) (b c k : ℤ) (outside : Bool) :
    let p := fun j : ℤ => a * j ^ 2 + b * j + c ≤ 0
    k ∈ bandCuts a b c outside ↔
      if outside then ¬ p k ∧ (p (k - 1) ∨ p (k + 1))
      else p k ∧ (¬ p (k - 1) ∨ ¬ p (k + 1)) := by
  simp only [bandCuts, band_iff ha]
  split_ifs <;> simp only [List.not_mem_nil, List.mem_cons, or_false, false_iff] <;> omega

/-- The nonpositive side of every crossing, in increasing order. -/
def cuts (a b c : ℤ) : List ℤ :=
  if 0 < a then bandCuts a b c false else
    if a < 0 then bandCuts (-a) (-b) (1 - c) true else
      if 0 < b then [-c / b] else if b < 0 then [-(-c / -b)] else []

theorem cuts_length (a b c : ℤ) : (cuts a b c).length ≤ 2 := by
  simp only [cuts, bandCuts]
  split_ifs <;> simp

theorem cuts_pairwise (a b c : ℤ) : (cuts a b c).Pairwise (· < ·) := by
  simp only [cuts, bandCuts]
  split_ifs <;> simp only [List.Pairwise.nil, List.pairwise_singleton, List.pairwise_pair] <;>
    omega

theorem mem_cuts_iff (a b c k : ℤ) :
    k ∈ cuts a b c ↔ a * k ^ 2 + b * k + c ≤ 0 ∧
      (0 < a * (k - 1) ^ 2 + b * (k - 1) + c ∨ 0 < a * (k + 1) ^ 2 + b * (k + 1) + c) := by
  unfold cuts
  split_ifs with ha ha' hb hb'
  · simpa only [Bool.false_eq_true, if_false, not_le] using mem_bandCuts ha b c k false
  · have h : 0 < -a := by omega
    apply (mem_bandCuts h (-b) (1 - c) k true).trans
    simp only [if_true, neg_mul]
    omega
  all_goals
    have hz : a = 0 := by omega
    simp only [hz, zero_mul, zero_add, List.mem_singleton, List.not_mem_nil, false_iff,
      ← not_le]
  · have hh (j : ℤ) : b * j + c ≤ 0 ↔ j ≤ -c / b := by
      rw [Int.le_ediv_iff_mul_le hb, mul_comm j]
      omega
    simp only [hh]
    omega
  · have hh (j : ℤ) : b * j + c ≤ 0 ↔ -(-c / -b) ≤ j := by
      rw [Int.neg_le_iff, Int.le_ediv_iff_mul_le (show 0 < -b by omega), neg_mul_neg, mul_comm j]
      omega
    simp only [hh]
    omega
  · simp [show b = 0 by omega]

theorem mem_cuts (a b c k : ℤ) (ok : a * k ^ 2 + b * k + c ≤ 0)
    (bad : 0 < a * (k - 1) ^ 2 + b * (k - 1) + c ∨ 0 < a * (k + 1) ^ 2 + b * (k + 1) + c) :
    k ∈ cuts a b c :=
  (mem_cuts_iff a b c k).mpr ⟨ok, bad⟩

#guard
  cuts 0 0 0 == [] && cuts 0 0 7 == [] && cuts 0 0 (-7) == [] &&
    cuts 0 3 6 == [-2] && cuts 0 (-3) 6 == [2] &&
    cuts 0 3 7 == [-3] && cuts 0 3 (-7) == [2] &&
    cuts 0 (-3) 7 == [3] && cuts 0 (-3) (-7) == [-2]

-- Double roots and intervals missing the integer lattice.
#guard
  cuts 1 0 1 == [] && cuts 1 1 0 == [-1, 0] &&
    cuts 1 4 4 == [-2] && cuts (-1) (-4) (-4) == [] &&
    cuts 4 4 1 == [] && cuts 9 9 2 == [] && cuts (-9) (-9) (-2) == [] &&
    cuts (-1) (-4) (-3) == [-3, -1] && cuts (-1) 1 0 == []

-- The signed 128-bit endpoints differ for twice a square.
#guard
  let n : ℤ := 2 ^ 127
  let m : ℤ := 2 ^ 63
  let r : ℤ := 13043817825332782211
  cuts 2 0 (1 - n) == [-m + 1, m - 1] && cuts 2 0 (-n) == [-m, m] &&
    cuts 1 1 (1 - n) == [-r - 1, r] && cuts 1 1 (-n) == [-r - 1, r]

-- Near squares and cancellation after translating by 10^100.
#guard
  let n : ℤ := 10 ^ 100
  cuts 1 0 (1 - n ^ 2) == [-n + 1, n - 1] &&
    cuts (-1) 0 (n ^ 2) == [-n, n] && cuts (-1) 0 (n ^ 2 + 1) == [-n - 1, n + 1] &&
    cuts 9 (18 * n + 3) (9 * n ^ 2 + 3 * n - 1) == [-n] &&
    cuts (-9) (-(18 * n + 3)) (1 - 9 * n ^ 2 - 3 * n) == [-n - 1, -n + 1]

end Max.Arithmetic.QuadraticCrossings
