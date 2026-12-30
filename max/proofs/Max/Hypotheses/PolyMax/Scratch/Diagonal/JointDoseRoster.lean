import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRows

/-! # A capacity bound on repeated rows suffices

Remove a fixed exceptional set E of candidate donors. On each
remaining row one may keep up to three senders for free, including
invisible ones. Test any visible subset at a single anchor point
and charge the remaining senders at their actual number.
The exceptional rows may include the triggering pair.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRoster

open JointWeakDeleteGeneric JointMixedStar JointMixedNetwork JointMixedMate JointMixedColumns
open JointMixedGroup JointMixedGroupPrice JointOrderStar JointOrderReuse JointOrderFour
open JointOrderRows JointOrderCapacity JointDoseSender Finset
open JointDoseRows
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {T U : Finset Space} {F : Finset (Edge n)} {x y z : Space} {d : Donors n}

def remainingSenders (p : Fin n → Space) (q : Fin n → ℝ) (j i : Fin n)
    (L : ℕ) (E : Finset (Fin n)) (z : Space) :=
  (sendersFor p q j i L z (mate p q i j z)).filter fun l => l = i ∨ l ∉ E

theorem thin (hi : i ∈ users p q j T F x y) {E : Finset (Fin n)} (small : E.card ≤ H)
    {Z : Finset Space} (few : Z.card ≤ R*n^32)
    (cost : ∀ z ∈ anchors p q j i T F x y, z ∉ Z →
      (remainingSenders p q j i L E z).card ≤ 3) :
    Thin p q j T F L R H x y := by
  refine ⟨i,hi,E,small,?_⟩
  intro a e inj _ outside
  apply le_trans (card_le_card ?_) few
  intro z hz
  obtain ⟨row,_,active⟩ := mem_filter.mp hz
  by_contra out
  rw [e] at row active
  have four : univ.image a ⊆ remainingSenders p q j i L E z := by
    intro l hl
    obtain ⟨t,_,rfl⟩ := mem_image.mp hl
    exact mem_filter.mpr ⟨active t,outside t⟩
  have le := (card_le_card four).trans (cost z row out)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at le
  omega

theorem three {E V : Finset (Fin n)} {k : SignSpread.EventModel.Axis}
    {w : JointMixedSliceMap.Point} (vis : JointOrderScale.Visible p q
      (JointWeakDeleteMerge.merge q i j) k L z)
    (hw : w ∈ JointMixedLocus.component p q i j z)
    (showing : ∀ l ∈ V, JointOrderScale.Visible p q
      (JointWeakDeleteMerge.merge q l j) k L z)
    (pay : JointDoseColumn.Affordable V (fun l => JointDoseForce.capacity p q l j k w.2)
      (JointDoseForce.demand p q k w.2) H)
    (sparse : (remainingSenders p q j i L E z \ V).card + H ≤ 3) :
    (remainingSenders p q j i L E z).card ≤ 3 := by
  have cap := capacity_count (y := mate p q i j z) vis hw showing pay
  have count : (remainingSenders p q j i L E z ∩ V).card ≤ H :=
    (card_le_card (inter_subset_inter (filter_subset ..) Subset.rfl)).trans cap
  rw [← card_sdiff_add_card_inter (remainingSenders p q j i L E z) V]
  exact (Nat.add_le_add_left count _).trans sparse

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRoster
