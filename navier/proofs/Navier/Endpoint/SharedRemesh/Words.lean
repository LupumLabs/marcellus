import Navier.Endpoint.SharedRemesh.Basic

/-! Integer hinge comparisons for nonnegative amount words. -/

namespace Navier.Endpoint.SharedRemesh

open JointProbeBudget
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

/-- The hinge at `ka / (ka + kr)`, scaled by `ka + kr`. Natural subtraction
implements the positive part. -/
def scaledHinge {n : ℕ} (a r : Fin (n + 1) → ℕ) (ka kr : ℕ) : ℕ :=
  ∑ i, (kr * a i - ka * r i)

/-- Direct finite specification of the paired word checker. -/
def checkWords {n m : ℕ} (a r : Fin (n + 1) → ℕ) (A R : Fin (m + 1) → ℕ) : Bool :=
  decide ((∑ i, a i) = ∑ i, A i ∧ (∑ i, r i) = ∑ i, R i ∧
    ∀ i, 0 < a i → 0 < r i → scaledHinge A R (a i) (r i) ≤ scaledHinge a r (a i) (r i))

private theorem cast_sub_eq_max (x y : ℕ) : ((x - y : ℕ) : ℝ) = max ((x : ℝ) - y) 0 := by
  rcases le_total y x with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

theorem cast_scaledHinge {n : ℕ} (a r : Fin (n + 1) → ℕ) {ka kr : ℕ} (hk : 0 < ka + kr) :
    (scaledHinge a r ka kr : ℝ) =
      ((ka : ℝ) + kr) * hinge (fun i => a i) (fun i => r i) ((ka : ℝ) / (ka + kr)) := by
  have hpos : 0 < (ka : ℝ) + kr := by exact_mod_cast hk
  rw [scaledHinge, Nat.cast_sum, hinge, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cast_sub_eq_max, Nat.cast_mul, Nat.cast_mul, mul_max_of_nonneg _ _ hpos.le, mul_zero]
  congr 1
  field_simp [hpos.ne']
  ring

/-- Positive denominators cancel in the ratio ordering. -/
theorem knot_lt_iff_products {a r ka kr : ℕ} (hk : 0 < ka + kr) (h : 0 < a + r) :
    (ka : ℝ) / (ka + kr) < (a : ℝ) / (a + r) ↔ ka * r < kr * a := by
  have hk' : 0 < (ka : ℝ) + kr := by exact_mod_cast hk
  have h' : 0 < (a : ℝ) + r := by exact_mod_cast h
  rw [div_lt_div_iff₀ hk' h', mul_add, mul_add, mul_comm (a : ℝ) (ka : ℝ),
    add_lt_add_iff_left, mul_comm (a : ℝ) (kr : ℝ), ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_lt]

/-- A sorted prefix contains every cell above the knot and may include ties,
which contribute zero. Its two totals determine the scaled hinge. -/
theorem scaledHinge_eq_active {n : ℕ} (a r : Fin (n + 1) → ℕ) (ka kr : ℕ)
    (active : Finset (Fin (n + 1))) (includes : ∀ i, ka * r i < kr * a i → i ∈ active)
    (nonnegative : ∀ i ∈ active, ka * r i ≤ kr * a i) :
    (scaledHinge a r ka kr : ℤ) =
      (kr : ℤ) * (∑ i ∈ active, (a i : ℤ)) - (ka : ℤ) * (∑ i ∈ active, (r i : ℤ)) := by
  have hfilter : scaledHinge a r ka kr = ∑ i ∈ active, (kr * a i - ka * r i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ active)
    intro i _ hi
    exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun h => hi (includes i h)))
  rw [hfilter, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_sub (nonnegative i hi), Nat.cast_mul, Nat.cast_mul]

end Navier.Endpoint.SharedRemesh
