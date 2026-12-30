import Max.Hypotheses.PolyMax.Annulus.Count

/-! # Retaining the order through regularization -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Path
open scoped Classical

variable {n m k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e : Equiv.Perm (Fin m)}
  {M : ℝ} {u : Fin m ↪ Fin n}

/-- Only the first edge can change at a fixed cutoff. -/
private theorem first {s t : Set (Fin m)}
    (agree : ∀ i : Fin m, 0 < i.val → (i ∈ s ↔ i ∈ t)) :
    crossings s ≤ crossings t + 1 := by
  let changed (S : Set (Fin m)) := Finset.univ.filter fun i => ¬ (src i ∈ S ↔ dst i ∈ S)
  let zero := Finset.univ.filter fun i : Fin (m-1) => i.val = 0
  have le : zero.card ≤ 1 := Finset.card_le_one.mpr fun _ hi _ hj =>
    Fin.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have sub : changed s ⊆ changed t ∪ zero := by
    intro i hi
    by_cases h : i.val = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
    rw [← agree (src i) (Nat.pos_of_ne_zero h),← agree (dst i) (Nat.succ_pos _)]
    exact (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_left le _))

private theorem moved (hm : 0 < m) (h : Ordered (p ∘ u) e k) (d : Space) :
    Ordered (OneSite.move p (u (e ⟨0,hm⟩)) d ∘ u) e (k+1) := by
  rintro _ ⟨x,t,rfl⟩
  let old := {i | ‖quad x ((p ∘ u) i)‖ ≤ t}
  refine le_trans (first (t := e ⁻¹' old) ?_) (Nat.add_le_add_right (h old ⟨x,t,rfl⟩) 1)
  intro i hi
  have diff : u (e i) ≠ u (e ⟨0,hm⟩) := fun eq =>
    hi.ne' (congrArg Fin.val (e.injective (u.injective eq)))
  simp only [old,mem_preimage,mem_setOf_eq,Function.comp_apply,OneSite.move_other _ _ diff]

/-- Reusing a prescribed order costs at most one extra crossing, even
for singular isolated equilibria. -/
theorem Ordered.count (ord : Ordered (p ∘ u) e k) (hm : 0 < m)
    (hp : Function.Injective p) (h : Controlled p q u M) :
    ((isolatedLocus p q).ncard : ℝ) ≤ budget n m (k+1) M := by
  obtain ⟨d,upper⟩ := h.displaced hp (e ⟨0,hm⟩)
  exact upper e _ (moved hm ord d)

end
end Max.Hypotheses.PolyMax.Annulus
