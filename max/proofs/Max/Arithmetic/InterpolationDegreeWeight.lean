import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card

/-! Cumulative rank bounds as lower bounds on the weight of independent columns. -/

namespace Max.Arithmetic.InterpolationDegreeWeight

open scoped BigOperators
open Finset

set_option autoImplicit false

/-- Sum the rank deficits at all integer thresholds up to `D`. When `rank` counts
a prescribed degree list and its first `j` degrees are at most `D`, this is their sum. -/
def weight (rank : ℕ → ℕ) (D j : ℕ) : ℕ :=
  ∑ d ∈ range D, (j - rank (d + 1))

private theorem card_tail {ι : Type*} [Fintype ι] (degree : ι → ℕ) (d : ℕ) :
    Fintype.card ι - ({i | degree i < d + 1} : Finset ι).card =
      ({i | d < degree i} : Finset ι).card := by
  classical
  have h := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (p := fun i => degree i < d + 1)
  simp only [Nat.not_lt, Nat.add_one_le_iff, card_univ] at h
  omega

theorem weight_le_sum {ι : Type*} [Fintype ι] (r : ℕ → ℕ) (D : ℕ)
    (degree : ι → ℕ) (hcount : ∀ d, ({i | degree i < d} : Finset ι).card ≤ r d) :
    weight r D (Fintype.card ι) ≤ ∑ i, degree i := by
  classical
  unfold weight
  calc
    ∑ d ∈ range D, (Fintype.card ι - r (d + 1))
      ≤ ∑ d ∈ range D, ({i | d < degree i} : Finset ι).card := by
        apply sum_le_sum
        intro d _
        rw [← card_tail]
        exact Nat.sub_le_sub_left (hcount (d + 1)) _
    _ = ∑ i : ι, ∑ d ∈ range D, (if d < degree i then 1 else 0) := by
        simp only [card_eq_sum_ones, sum_filter]
        rw [sum_comm]
    _ ≤ ∑ i, degree i := by
        apply sum_le_sum
        intro i _
        rw [← sum_filter, ← card_eq_sum_ones]
        calc
          ({d ∈ range D | d < degree i}).card ≤ (range (degree i)).card :=
            card_le_card (fun _ hd => mem_range.mpr (mem_filter.mp hd).2)
          _ = degree i := card_range _

theorem weight_eq_sum_of_count {ι : Type*} [Fintype ι] (D : ℕ)
    (degree : ι → ℕ) (hD : ∀ i, degree i ≤ D) :
    weight (fun d => ({i | degree i < d} : Finset ι).card) D (Fintype.card ι) =
      ∑ i, degree i := by
  classical
  simp_rw [weight, card_tail, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, ← card_eq_sum_ones]
  have hfilter : {d ∈ range D | d < degree i} = range (degree i) := by
    ext d
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun hd => ⟨hd.trans_le (hD i), hd⟩⟩
  rw [hfilter, card_range]

/-- A perturbation at depth `V ≥ D` can supply each missing column's full weight. -/
theorem weight_cutoff (rank : ℕ → ℕ) (D V n j : ℕ) (hj : j ≤ n) (hV : D ≤ V) :
    weight rank D n ≤ weight rank D j + (n - j) * V := by
  unfold weight
  calc
    ∑ d ∈ range D, (n - rank (d + 1))
      ≤ ∑ d ∈ range D, ((j - rank (d + 1)) + (n - j)) := by
        exact sum_le_sum (fun d _ => by omega)
    _ ≤ _ := by
        rw [sum_add_distrib, sum_const, card_range]
        simpa [nsmul_eq_mul, mul_comm] using
          (Nat.add_le_add_left (Nat.mul_le_mul_right (n - j) hV) (weight rank D j))

end Max.Arithmetic.InterpolationDegreeWeight
