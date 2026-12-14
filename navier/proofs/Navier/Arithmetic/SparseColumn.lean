import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Navier.SparseColumn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A list containing each nonzero entry of a column once gives its full dot product. -/
theorem contract_eq_sum (xs : List (ι × ℤ)) (row column : ι → ℤ)
    (unique : (xs.map Prod.fst).Nodup)
    (support : ∀ i x, (i, x) ∈ xs ↔ column i = x ∧ x ≠ 0) :
    (xs.map (fun e => row e.1 * e.2)).sum = ∑ i, row i * column i := by
  calc
    _ = ∑ i ∈ (xs.map Prod.fst).toFinset, row i * column i := by
      rw [List.sum_toFinset _ unique, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨i, x⟩ hx
      exact congrArg (row i * ·) ((support i x).mp hx).1.symm
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ absent
      have zero : column i = 0 := by
        by_contra h
        exact absent (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨(i, column i), (support i _).mpr ⟨rfl, h⟩, rfl⟩))
      rw [zero, Int.mul_zero]

end Navier.SparseColumn
