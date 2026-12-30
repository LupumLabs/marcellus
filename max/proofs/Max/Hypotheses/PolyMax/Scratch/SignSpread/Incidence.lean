import Max.Hypotheses.PolyMax.Scratch.SignSpread.Terminal
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Trim
import Mathlib.Combinatorics.Pigeonhole

/-! # A count of distinct interior events

For each label the endpoint is a well-defined function on surviving
starts. Its fibers have size at most two. The image consists of
interior, nonneutral, active simple folds. No condition on the cubic
at the beginning of a reversal is used at its terminal fold.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Incidence

open Finset Electrostatics Cube Transport FoldCap FoldWindow Challenge Folds

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {t : unitInterval} {T : Finset Space}

def InteriorFold (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (t : unitInterval) :=
  t ∈ Set.Ioo (0 : unitInterval) 1 ∧ (t : ℝ) ≠ 1/2 ∧ (∑ j, move q i t j) ≠ 0 ∧
    ∃ x v, Critical (Prepared.line p q i (Prepared.time q i t)) x v ∧
      Fold (Prepared.line p q i) (Prepared.time q i t) x v

theorem event (data : Prepared.Data p q) {y : Space} (a : Hits p q i t y) :
    InteriorFold p q i t := by
  obtain ⟨lo,hi,ne⟩ := Terminal.interior data a
  obtain ⟨_,x,h,_⟩ := a
  obtain ⟨v,crit⟩ := FoldWindow.critical h
  exact ⟨lo,hi,ne,x,v,crit,(data.simple i _).fold x v crit⟩

theorem column (data : Prepared.Data p q) (all : ∀ x ∈ T, ∃ t, Hits p q i t x) :
    ∃ S : Finset unitInterval, T.card ≤ S.card * 2 ∧
      (∀ t ∈ S, InteriorFold p q i t) ∧ ∀ t, t ∈ S ↔ ∃ x ∈ T, Hits p q i t x := by
  classical
  choose! f h using all
  let S := T.image f
  have mem (x) (hx : x ∈ T) : f x ∈ S := mem_image_of_mem f hx
  have iff (t) : t ∈ S ↔ ∃ x ∈ T, Hits p q i t x := by
    constructor
    · intro ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact ⟨x,hx,h x hx⟩
    rintro ⟨x,hx,hit⟩
    rw [Terminal.unique hit (h x hx)]
    exact mem x hx
  refine ⟨S,?_,?_,iff⟩
  · by_contra! few
    obtain ⟨t,_,big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to mem few
    apply big.not_ge
    apply capacity (t := t) (i := i) data
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    rw [← b]
    exact h x a
  intro t ht
  obtain ⟨_,_,hit⟩ := (iff t).mp ht
  exact event data hit

theorem count (data : Prepared.Data p q) {L : Vertex n} (block : Many.Block p q L T) :
    ∃ U ⊆ T, ∃ S : Fin n → Finset unitInterval, T.card ≤ U.card + 2*L.card ∧
      (∀ i ∈ L, (∀ t ∈ S i, InteriorFold p q i t) ∧
        ∀ t, t ∈ S i ↔ ∃ x ∈ U, Hits p q i t x) ∧
      U.card * L.card ≤ (∑ i ∈ L, (S i).card) * 2 := by
  obtain ⟨U,sub,loss,all⟩ := Trim.rectangle data block
  choose! S size props using fun i hi => column data (fun x hx => all x hx i hi)
  refine ⟨U,sub,S,loss,props,?_⟩
  rw [sum_mul, Nat.mul_comm U.card]
  exact (by simpa using (sum_le_sum size))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Incidence
