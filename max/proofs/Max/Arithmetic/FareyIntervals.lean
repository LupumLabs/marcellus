import Max.Arithmetic.Farey

/-!. A finite edge list bounds the number of closed feasible segments. -/

namespace Max.Arithmetic.Farey

set_option autoImplicit false

/-- Every maximal run starts at an edge. Map each such start to its last
feasible integer before the first gap. Repeated edges are harmless. -/
theorem intervals {P : ℤ → Prop} {edges : List ℤ}
    (bounded : ∃ lo hi : ℤ, ∀ k, P k → lo ≤ k ∧ k ≤ hi)
    (inside : ∀ k, P k → k ∉ edges → P (k - 1) ∧ P (k + 1)) :
    ∃ segments : List (ℤ × ℤ), segments.length ≤ edges.length ∧
      (∀ z ∈ segments, z.1 ≤ z.2) ∧ ∀ k, P k ↔ ∃ z ∈ segments, z.1 ≤ k ∧ k ≤ z.2 := by
  classical
  obtain ⟨lo, hi, bound⟩ := bounded
  let full (a b : ℤ) := a ≤ b ∧ ∀ k, a ≤ k → k ≤ b → P k
  have point (k) (hk : P k) : full k k :=
    ⟨le_rfl, fun _ h₁ h₂ => h₁.antisymm h₂ ▸ hk⟩
  have longest (a) (ha : P a) : ∃ b, full a b ∧ ∀ k, full a k → k ≤ b :=
    Int.exists_greatest_of_bdd ⟨hi, fun k hk => (bound k (hk.2 k hk.1 le_rfl)).2⟩
      ⟨a, point a ha⟩
  choose! last spec using longest
  let starts := edges.filter fun a => decide (P a ∧ ¬ P (a - 1))
  have mem (a) : a ∈ starts ↔ a ∈ edges ∧ P a ∧ ¬ P (a - 1) := by simp [starts]
  refine ⟨starts.map fun a => (a, last a), ?_, ?_, ?_⟩
  · rw [List.length_map]
    exact List.length_filter_le _ _
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact (spec a ((mem a).mp ha).2.1).1.1
  intro k
  constructor
  · intro hk
    obtain ⟨a, run, first⟩ := Int.exists_least_of_bdd (P := fun a => full a k)
      ⟨lo, fun a h => (bound a (h.2 a le_rfl h.1)).1⟩ ⟨k, point k hk⟩
    have ha := run.2 a le_rfl run.1
    have gap : ¬ P (a - 1) := by
      intro prev
      have earlier : full (a - 1) k := by
        refine ⟨(sub_le_self a zero_le_one).trans run.1, ?_⟩
        intro j hj hj'
        rcases hj.eq_or_lt with rfl | lt
        · exact prev
        · exact run.2 j (by omega) hj'
      have := first _ earlier
      omega
    have edge : a ∈ edges := by
      by_contra out
      exact gap (inside a ha out).1
    have start := (mem a).mpr ⟨edge, ha, gap⟩
    exact ⟨_, List.mem_map_of_mem start, run.1, (spec a ha).2 k run⟩
  · rintro ⟨z, hz, h₁, h₂⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact (spec a ((mem a).mp ha).2.1).1.2 k h₁ h₂

end Max.Arithmetic.Farey
