import Max.Hypotheses.PolyMax.Scratch.SignSpread.Spatial

/-! # Keep the original starts through all boundary deletions

Each reversal may lose a different pair of starts. Charge only those
pairs to that reversal. Among the original |T| |L| start-label pairs
at least (|T|−2) |L| reach singular events. These pairs require at least
half as many distinct spatial positions, globally across all labels.
The separate rectangular extraction keeps a common subfamily of starts.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FullIncidence

open Finset Electrostatics Cube EndMap FoldCap

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {T : Finset Space} {L : Vertex n}

def Arrives (p : Fin n → Space) (q : Fin n → ℝ) (a : Space × Fin n) (z : Space) :=
  ∃ t, Ends p q a.2 a.1 t z

open scoped Classical

def rows (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) (i : Fin n) :=
  T.filter fun x => ∃ z, Arrives p q (x,i) z

def pairs (p : Fin n → Space) (q : Fin n → ℝ) (T : Finset Space) (L : Vertex n) :=
  L.biUnion fun i => rows p q T i ×ˢ {i}

theorem mem {a : Space × Fin n} :
    a ∈ pairs p q T L ↔ a.1 ∈ T ∧ a.2 ∈ L ∧ ∃ z, Arrives p q a z := by
  rcases a with ⟨x,i⟩
  simp [pairs,rows,and_assoc,and_left_comm]

theorem column (data : Prepared.Data p q) (block : Many.Block p q L T) (hi : i ∈ L) :
    T.card - 2 ≤ (rows p q T i).card := by
  have single : Many.Block p q {i} T := by
    intro x hx
    refine ⟨(block x hx).1,?_⟩
    simpa using (block x hx).2 i hi
  obtain ⟨U,sub,size,h⟩ := Trim.rectangle data single
  simp only [card_singleton,mul_one] at size
  refine le_trans (show T.card - 2 ≤ U.card by omega) (card_le_card ?_)
  intro x hx
  obtain ⟨t,ht⟩ := h x hx i (mem_singleton_self _)
  obtain ⟨z,hz⟩ := lift ht
  exact mem_filter.mpr ⟨sub hx,z,t,hz⟩

theorem lower (data : Prepared.Data p q) (block : Many.Block p q L T) :
    (T.card - 2) * L.card ≤ (pairs p q T L).card := by
  unfold pairs
  rw [card_biUnion]
  · simp only [card_product,card_singleton,mul_one]
    simpa [Nat.mul_comm] using sum_le_sum (s := L) (fun i hi => column data block hi)
  intro i _ j _ ne
  refine disjoint_left.mpr fun a hi hj => ne ?_
  exact (mem_singleton.mp (mem_product.mp hi).2).symm.trans
    (mem_singleton.mp (mem_product.mp hj).2)

theorem count (data : Prepared.Data p q) (block : Many.Block p q L T) :
    ∃ P : Finset Space, (T.card - 2) * L.card ≤ (pairs p q T L).card ∧
      (pairs p q T L).card ≤ 2 * P.card ∧ Disjoint P T ∧
      ∀ z, z ∈ P ↔ ∃ x ∈ T, ∃ i ∈ L, ∃ t, Ends p q i x t z := by
  let D := pairs p q T L
  choose! f e using fun a (ha : a ∈ D) => (mem.mp ha).2.2
  let P := D.image f
  have seen (a) (ha : a ∈ D) : f a ∈ P := mem_image_of_mem f ha
  have exactP (z) : z ∈ P ↔ ∃ x ∈ T, ∃ i ∈ L, ∃ t, Ends p q i x t z := by
    constructor
    · intro hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact ⟨_,(mem.mp ha).1,_,(mem.mp ha).2.1,e a ha⟩
    rintro ⟨x,hx,i,hi,t,h⟩
    have a : (x,i) ∈ D := mem.mpr ⟨hx,hi,z,t,h⟩
    obtain ⟨s,hs⟩ := e _ a
    rw [(from_start data h hs).2]
    exact seen _ a
  refine ⟨P,lower data block,?_,?_,exactP⟩
  · rw [Nat.mul_comm]
    by_contra! bad
    obtain ⟨z,_,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to seen bad
    apply large.not_ge
    apply Spatial.fiber (z := z) data
    intro a ha
    obtain ⟨inside,eq⟩ := mem_filter.mp ha
    exact eq ▸ e a inside
  apply disjoint_left.mpr
  intro z hz ht
  obtain ⟨_,_,_,_,_,endpt⟩ := (exactP z).mp hz
  exact Polar.nonzero data endpt.1 (block z ht).1.1.2

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FullIncidence
