import Max.Heat.PrefixDesignCost
import Mathlib.Tactic.Ring

/-! Exact enumeration with a prescribed distance to the nearest leaf. -/

namespace Max.PrefixDesign

open Design

set_option autoImplicit false

variable {n d m : ℕ}

/-- Counts at odd distance. The second entry permits two long children. -/
def oddCounts : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n+1 =>
    let (p, u) := oddCounts n
    (2*p*u, 2*p*u + u*u)

theorem oddCounts_pos (n : ℕ) : 0 < (oddCounts n).1 ∧ 0 < (oddCounts n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) ih.1) ih.2
    exact ⟨h, Nat.add_pos_left h _⟩

/-- The ratio of the two odd counts is 2 − 2⁻ⁿ. -/
theorem oddCounts_ratio (n : ℕ) :
    2^n * (oddCounts n).2 + (oddCounts n).1 = 2 * 2^n * (oddCounts n).1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let p := (oddCounts n).1
    let u := (oddCounts n).2
    change 2^n * u + p = 2 * 2^n * p at ih
    change 2^(n+1) * (2*p*u + u*u) + 2*p*u = 2 * 2^(n+1) * (2*p*u)
    calc
      _ = 2*u * (2^n * u + p) + 2^(n+1) * (2*p*u) := by ring
      _ = _ := by rw [ih]; ring

def ways (n d m : ℕ) :=
  if d % 2 = 0 then
    if m < d/2 then 2^n else 1
  else
    if m ≤ d/2 then (oddCounts n).1 else (oddCounts n).2

theorem ways_pos (n d m : ℕ) : 0 < ways n d m := by
  unfold ways
  split
  · split
    · exact Nat.pow_pos (by decide)
    decide
  split
  · exact (oddCounts_pos n).1
  exact (oddCounts_pos n).2

private theorem ways_step {i j : ℕ} (hi : i = min m (d/2)) (hj : j = d-i) :
    ways (n+1) d m =
      if i = j then ways n d i * ways n d i
      else 2 * ways n d i * ways n d j +
        if j ≤ m then ways n d j * ways n d j else 0 := by
  by_cases even : d % 2 = 0
  · by_cases small : m < d/2
    · simp [ways, even, small, show i ≠ j by omega, show i < d/2 by omega,
        show ¬ j < d/2 by omega, show ¬ j ≤ m by omega, pow_succ']
    simp [ways, even, small, show i = j by omega, show ¬ j < d/2 by omega]
  have hi' : i ≤ d/2 := by omega
  have hj' : ¬ j ≤ d/2 := by omega
  have hm : j ≤ m ↔ ¬m ≤ d/2 := by omega
  simp [ways, even, hi', hj', show i ≠ j by omega, hm, oddCounts]
  split
  · rw [if_neg (by omega), Nat.add_zero]
  rw [if_pos (by omega)]

theorem tight_count (n d m : ℕ) : (tight n d m).encard = ways n d m := by
  induction n generalizing m with
  | zero =>
    have one : tight 0 d m = {leaf m} := by
      ext t
      cases t
      simp [tight, Separated, near, cost, price]
    rw [one, Set.encard_singleton]
    simp [ways, oddCounts]
  | succ n ih =>
    rw [tight_step (i := min m (d/2)) rfl rfl, ways_step (i := min m (d/2)) rfl rfl]
    simp only [ih, Nat.cast_ite, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero]

/-- Every distance to the nearest leaf is attainable at the quoted price. -/
theorem tight_nonempty (n d m : ℕ) : (tight n d m).Nonempty := by
  rw [← Set.encard_ne_zero, tight_count]
  exact_mod_cast (ways_pos n d m).ne'

end Max.PrefixDesign
