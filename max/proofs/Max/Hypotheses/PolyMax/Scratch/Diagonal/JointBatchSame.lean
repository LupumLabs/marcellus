import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRemainder

/-! # Every additional unpaid user can be fixed in the first slot

For a shared pair there are disjoint copies of the very same
four physical returns. The additional-user charge, the absence
of receipts at both ends and the original angular tests hold
at each copy.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSame

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointMixedStar
open JointMixedNetwork JointMixedMate JointMixedColumns JointMixedGroup JointMixedGroupPrice
open JointOrderFour JointOrderRows JointOrderStar
open JointOrderReuse JointOrderCapacity JointDoseUncovered JointDoseNet
open JointBatchTrace JointBatchRemainder JointBatchNet
open JointBatchMenu JointBatchReason JointBatchTrio Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R h H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {T U : Finset Space} {F : Finset (Edge n)} {x y : Space} {d : Donors n} {k : Axis}
  {D : Labels n} {i : Fin n} {z : Space}

theorem select (high : 3 < (rest p q j T F (2*n^17) H x y).card)
    (hi : i ∈ rest p q j T F (2*n^17) H x y) :
    ∃ d : Donors n, d 0 = i ∧ Shared p q j T F d x y ∧
      ∀ a, d a ∈ rest p q j T F (2*n^17) H x y := by
  let S := rest p q j T F (2*n^17) H x y
  have le : Fintype.card (Fin 4) ≤ Fintype.card S := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact high
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le le
  let e := Equiv.swap (v 0) (⟨i,hi⟩ : S)
  let d (a) := (e (v a)).val
  have use (a) := mem_filter.mp (JointDoseUncovered.mem.mp (e (v a)).property).1
  exact ⟨d,by simp [d,e],⟨⟨fun _ _ h => v.injective (e.injective (Subtype.ext h)),
    fun a => (use a).1⟩,fun a => (use a).2⟩,fun a => (e (v a)).property⟩

theorem alive (t : Trace p q j T F R h H d x k D U) (pair : Shared p q j T F d x y)
    (extra : 0 < excessAt p q j T F R h H x y) (hz : z ∈ U) :
    let w := mate p q (d 0) j z
    Shared p q j T F d z w ∧ (∀ a, d a ∈ rest p q j T F (2*n^17) H z w) ∧
      0 < excessAt p q j T F R h H z w := by
  let w := mate p q (d 0) j z
  have leg := JointOrderRows.copies pair t.rows hz
  have live (a) : d a ∈ rest p q j T F (2*n^17) H z w := by
    have hit := ((t.unpaid z hz).2 a).1
    rwa [leg.2 a] at hit
  refine ⟨leg,live,?_⟩
  have eq := congrArg (fun u : Marks => u.2.1 0) (t.same z hz)
  simp only [mark,pair.2,Prod.mk.injEq,decide_eq_decide] at eq
  have many : 3 < (rest p q j T F (2*n^17) H z w).card := by
    have sub : univ.image d ⊆ rest p q j T F (2*n^17) H z w := by
      rintro _ ha
      obtain ⟨a,_,rfl⟩ := mem_image.mp ha
      exact live a
    have high := card_le_card sub
    rw [card_image_of_injective _ leg.1.1,card_univ,Fintype.card_fin] at high
    exact high
  unfold excessAt at extra ⊢
  rw [if_neg (by
    intro ok
    rw [if_pos ⟨eq.1.mp ok.1,eq.2.mp ok.2⟩] at extra
    exact (Nat.lt_irrefl _) extra)]
  exact Nat.sub_pos_of_lt many

theorem repeated (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
    (good : Good p q j T (2*n^17) F)
    (hx : x ∈ kept p q j T F R h H) (hy : y ∈ kept p q j T F R h H)
    (extra : 0 < excessAt p q j T F R h H x y)
    (hi : i ∈ rest p q j T F (2*n^17) H x y) (k : Axis) :
    ∃ d D U, d 0 = i ∧ Shared p q j T F d x y ∧ Trace p q j T F R h H d x k D U ∧
      ∀ z ∈ U, ∃ w ∈ T, Shared p q j T F d z w ∧ Tested p q j d (2*n^17) z w ∧
        (∀ a, d a ∈ rest p q j T F (2*n^17) H z w) ∧ 0 < excessAt p q j T F R h H z w := by
  have high : 3 < (rest p q j T F (2*n^17) H x y).card := by
    unfold excessAt at extra
    split at extra <;> omega
  obtain ⟨d,first,pair,all⟩ := select high hi
  obtain ⟨D,U,t⟩ := JointBatchRemainder.copies r big rich hx pair.1.1
    (fun s => by dsimp only; rw [pair.2]; exact ⟨hy,all s⟩) k
  refine ⟨d,D,U,first,pair,t,?_⟩
  intro z hz
  obtain ⟨leg,live,pos⟩ := alive t pair extra hz
  exact ⟨_,(leg.physical r big rich.family.mixed 0).2.2.2.1,leg,
    fun _ => necessary r big rich.family.mixed good leg,live,pos⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSame
