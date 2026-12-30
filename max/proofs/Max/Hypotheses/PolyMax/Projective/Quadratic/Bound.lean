import Max.Hypotheses.PolyMax.Projective.Quadratic.Count
import Mathlib.Data.Finset.Sort

/-! # Two moment equations on a finite set of active nodes -/

namespace Max.Hypotheses.PolyMax.Projective.Quadratic

open Set Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

/-- Only the sampled values need to be positive. -/
def solutions (s : Finset ℝ) (c : ℝ → ℝ) (α : ℝ) : Set (ℝ × ℝ) :=
  {q | (∀ u ∈ s, 0 < value q u) ∧
    ∑ u ∈ s, c u / value q u ^ α = 0 ∧
    ∑ u ∈ s, u * (c u / value q u ^ α) = 0}

private theorem enumerate {s : Finset ℝ} {n : ℕ} (size : s.card = n+1)
    (f : ℝ → ℝ) : ∑ i, f (s.orderIsoOfFin size i) = ∑ u ∈ s, f u := by
  rw [Finset.sum_subtype s (fun _ => Iff.rfl) f]
  exact Equiv.sum_comp (s.orderIsoOfFin size).toEquiv fun u => f ↑u

/-- The factor two counts possible orders, with the diagonal charged separately. -/
theorem bound {s : Finset ℝ} {c : ℝ → ℝ} {α : ℝ}
    (active : ∃ u ∈ s, c u ≠ 0) (ha : 1 ≤ α) :
    2 * (solutions s c α).encard ≤ (s.card * (s.card-1) : ℕ) := by
  let t := s.filter (fun u => c u ≠ 0)
  obtain ⟨x,hx,nz⟩ := active
  have pos : 0 < t.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,nz⟩⟩
  obtain ⟨n,size⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let u (i : Fin (n+1)) := (t.orderIsoOfFin size i : ℝ)
  have nonzero i : c (u i) ≠ 0 := (Finset.mem_filter.mp (t.orderIsoOfFin size i).property).2
  have sum (f : ℝ → ℝ) (kill : ∀ x, c x = 0 → f x = 0) :
      ∑ i, f (u i) = ∑ x ∈ s, f x := by
    refine (enumerate size f).trans (Finset.sum_subset (filter_subset ..) ?_)
    intro x hx hu
    exact kill x (by by_contra ne; exact hu (mem_filter.mpr ⟨hx,ne⟩))
  have le : n+1 ≤ s.card := size.symm.le.trans (card_filter_le _ _)
  refine le_trans ?_ (Nat.cast_le.mpr (Nat.mul_le_mul le (show n ≤ s.card-1 by omega)))
  apply paired_bound (t := u) (c := c ∘ u) (t.orderIsoOfFin size).strictMono nonzero
    (sub_nonneg.mpr ha)
  · intro q hq i
    exact hq.1 _ (mem_filter.mp (t.orderIsoOfFin size i).property).1
  · intro q hq
    simp only [Function.comp_apply,show 1 + (α - 1) = α by ring]
    exact (sum (fun x => c x / value q x ^ α) (fun x e => by simp [e])).trans hq.2.1
  · intro q hq
    simp only [Function.comp_apply,show 1 + (α - 1) = α by ring]
    exact (sum (fun x => x * (c x / value q x ^ α))
      (fun x e => by simp [e])).trans hq.2.2

end
end Max.Hypotheses.PolyMax.Projective.Quadratic
