import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventBarrier
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Spatial

/-! # Remove all starts with an affordable terminal event

Fix the original starting sample and every label. Retain whole rows.
For each label the number of removed starts is at most twice the
number of reached positions with a physical certificate at the
specified precision. Positions off the selected trajectories cost nothing.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventTrim

open Finset Cube EventBarrier EndMap FoldCap

set_option autoImplicit false
noncomputable section

variable {n B : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {L : Vertex n}
  {T : Finset Space} {i : Fin n}

def Easy (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (B : ℕ) (x : Space) :=
  ∃ t z, Ends p q i x t z ∧ Resolved p q i B z

theorem charge (data : Prepared.Data p q) (all : ∀ x ∈ T, Easy p q i B x) :
    T.card ≤ 2 * (factor*n*(B+1)^3) := by
  classical
  choose! t f e paid using all
  have mem (x) (hx : x ∈ T) : f x ∈ T.image f := mem_image_of_mem _ hx
  have bd : (T.image f).card ≤ factor*n*(B+1)^3 := by
    apply EventBarrier.count (data.active i)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact paid x hx
  refine le_trans ?_ (Nat.mul_le_mul_left 2 bd)
  rw [Nat.mul_comm]
  by_contra! small
  obtain ⟨z,hz,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to mem small
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  apply large.not_ge
  apply capacity (i := i) (t := t x) data
  intro y hy
  obtain ⟨inside,eq⟩ := mem_filter.mp hy
  have same := (from_end data (show Ends p q i y (t y) (f x) from eq ▸ e y inside) (e x hx)).2
  exact same ▸ hit (e y inside)

open scoped Classical

theorem discard (data : Prepared.Data p q) (L : Vertex n) (T : Finset Space) (B : ℕ) :
    ∃ U ⊆ T, T.card ≤ U.card + 2*factor*n*(B+1)^3 * L.card ∧
      ∀ x ∈ U, ∀ i ∈ L, ¬Easy p q i B x := by
  let bad (i : Fin n) := T.filter (Easy p q i B)
  let E := L.biUnion bad
  have bound : E.card ≤ 2*factor*n*(B+1)^3 * L.card := by
    calc
      _ ≤ ∑ i ∈ L, (bad i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ L, 2 * (factor*n*(B+1)^3) := sum_le_sum fun _ _ =>
        charge data (fun _ hx => (mem_filter.mp hx).2)
      _ = _ := by rw [sum_const,smul_eq_mul]; ring
  refine ⟨T \ E,sdiff_subset,?_,?_⟩
  · have lo := card_le_card_sdiff_add_card (s := T) (t := E)
    omega
  intro x hx i hi h
  obtain ⟨mem,avoid⟩ := mem_sdiff.mp hx
  exact avoid (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem,h⟩⟩)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventTrim
