import Max.Heat.TreeLies

/-!
# First moves in the fragmented one-lie game

The suffix is relative to the height-r ancestor on the zero path.
A plan records sufficient conditions for a move, so filling is still
legal when the cheaper policy would work.
-/

namespace Max.FragmentPlan

open TreeLies

set_option autoImplicit false

/-- For triangular overhead e, the budget and the actual query suffix. -/
inductive Plan (m r s a e : ℕ) : ℕ → List Bool → Prop
  | low : r+e ≤ m+1 → Plan m r s a e (m+1) []
  | fill : m+2 ≤ r+e → Plan m r s a e (r+e) [true]
  | peel : r ≤ capacity (e-1) →
      (m+2 ≤ a+e ∨ (a+1 < r ∧ a+e = m+1 ∧ m+4 ≤ capacity (e-1)+e ∧ s+e ≤ capacity (e-1))) →
      Plan m r s a e (r-1+e) [true]
  | localize : r ≤ capacity (e-1) → a+1 = r → a+e = m+1 →
      m+4 ≤ capacity (e-1)+e → s+e ≤ capacity (e-1) → Plan m r s a e (r-1+e) []
  | halve : capacity (e-1) < r → a+1 = r → m+3 ≤ capacity (e-1)+e →
      s+2 ≤ capacity (e-1) → Plan m r s a e (r-1+e) [true,false]

/-- The report's two threshold regions. Empty intervals stay empty. -/
def saves (m r s a e : ℕ) : Prop :=
  let b := capacity (e-1)
  let c := capacity (e-2)
  let u := m-b
  let r₀ := m+2-e
  if r ≤ b then r₀ ≤ a ∨ (a+1 = r₀ ∧ u+4 ≤ e ∧ s+2 ≤ c)
  else a+1 = r ∧ u+3 ≤ e ∧ s+2 ≤ b

/-- The lower and upper mixed budgets can coincide. -/
noncomputable def budget (m r s a e : ℕ) : ℕ := by
  classical
  exact if saves m r s a e then max (m+1) (r-1+e) else max (m+1) (r+e)

variable {m r s a e : ℕ}

/-- Every case of the threshold test supplies a physical suffix. -/
theorem exists_plan (ar : a < r) (prev : capacity (e-1) < m) (room : m ≤ capacity e) :
    ∃ suffix, Plan m r s a e (budget m r s a e) suffix := by
  have pos : 2 ≤ e := by
    by_contra! small
    have : e = 0 ∨ e = 1 := by omega
    rcases this with rfl | rfl <;> simp [capacity] at room prev <;> omega
  have edge : capacity (e-1) = capacity (e-2)+(e-2) := by
    conv => lhs; rw [show e-1 = e-2+1 by omega, capacity]
  by_cases low : r+e ≤ m+1
  · have eq : budget m r s a e = m+1 := by unfold budget; split <;> omega
    exact eq.symm ▸ ⟨_, .low low⟩
  unfold budget
  split
  · rename_i save
    rw [max_eq_right (by omega : m+1 ≤ r-1+e)]
    simp only [saves] at save
    split at save
    · rename_i le
      by_cases last : a+1 = r
      · by_cases easy : m+2 ≤ a+e
        · exact ⟨_, .peel le (.inl easy)⟩
        exact ⟨_, .localize le last (by omega) (by omega) (by omega)⟩
      exact ⟨_, .peel le (by omega)⟩
    exact ⟨_, .halve (by omega) (by omega) (by omega) (by omega)⟩
  rw [max_eq_right (by omega : m+1 ≤ r+e)]
  exact ⟨_, .fill (by omega)⟩

end Max.FragmentPlan
