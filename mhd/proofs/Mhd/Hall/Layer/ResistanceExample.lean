import Mhd.Hall.Layer.Resistance
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Equal total resistance can conceal an inverse energy gap

Moving the high resistance onto the edge between two loaded nodes changes
their potential difference even though every resistance value is retained.
-/

namespace Mhd.HallLayer.Resistance

open Finset

/-- The chains [1, 1, 2] and [2, 1, 1] have the same total and the same
multiset. The common load [4, -4, 0] gives inverse energies 12 and 16. -/
theorem equal_total_energy_gap :
    ∃ r s f u q v p : ℕ → ℝ,
      (∀ i < 3, 0 < r i) ∧ (∀ i < 3, 0 < s i) ∧
      (List.range 3).map r = ((List.range 3).map s).reverse ∧
      (∑ i ∈ range 3, (r i - s i)) = 0 ∧ (∑ i ∈ range 3, f i) = 0 ∧
      Solution 3 r f u q ∧ Solution 3 s f v p ∧
      (∑ i ∈ range 3, f i * u i) = 12 ∧ (∑ i ∈ range 3, f i * v i) = 16 := by
  let r (i : ℕ) : ℝ := if i = 2 then 2 else 1
  let s (i : ℕ) : ℝ := if i = 0 then 2 else 1
  let f (i : ℕ) : ℝ := if i = 0 then 4 else if i = 1 then -4 else 0
  let u (i : ℕ) : ℝ := if i = 1 then -3 else if i = 2 then -2 else 0
  let q (i : ℕ) : ℝ := if i = 1 then -3 else 1
  let v (i : ℕ) : ℝ := if i = 1 then -4 else if i = 2 then -2 else 0
  let p (i : ℕ) : ℝ := if i = 1 then -2 else 2
  have hu : Solution 3 r f u q := by
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> intro i hi <;> interval_cases i <;>
      norm_num [r, f, u, q]
  have hv : Solution 3 s f v p := by
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> intro i hi <;> interval_cases i <;>
      norm_num [s, f, v, p]
  refine ⟨r, s, f, u, q, v, p, ?_, ?_, rfl, ?_, hu.sum_load, hu, hv, ?_, ?_⟩
  · intro i _
    unfold r
    split <;> norm_num
  · intro i _
    unfold s
    split <;> norm_num
  all_goals norm_num [sum_range_succ, r, s, f, u, v]

end Mhd.HallLayer.Resistance
