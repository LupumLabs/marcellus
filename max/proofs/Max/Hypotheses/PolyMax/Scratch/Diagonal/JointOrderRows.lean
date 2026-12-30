import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderReuse

/-! # Every charged common mate repeats on disjoint original pairs

Any specified four users of the pair recur together, with the same
coincidence pattern. At every copy the same derivative alternatives
hold at both ends. The ambient set of edges never changes.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderRows

open JointWeakDeleteGeneric JointMixedNetwork JointMixedStar JointMixedMate
open JointMixedColumns JointMixedGroup JointMixedGroupPrice JointOrderStar
open JointOrderReuse JointOrderFour Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j i : Fin n}
  {T U : Finset Space} {F : Finset (Edge n)} {x y : Space} {d : Donors n}

theorem select (high : 3 < (users p q j T F x y).card) (hi : i ∈ users p q j T F x y) :
    ∃ d, d 0 = i ∧ Shared p q j T F d x y := by
  let S := users p q j T F x y
  have le : Fintype.card (Fin 4) ≤ Fintype.card S := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact high
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le le
  let e := Equiv.swap (v 0) (⟨i,hi⟩ : S)
  let f (s) := e (v s)
  refine ⟨fun s => (f s).val,?_,⟨fun _ _ h => v.injective (e.injective (Subtype.ext h)),
    fun s => (mem_filter.mp (f s).property).1⟩,fun s => (mem_filter.mp (f s).property).2⟩
  simp [f,e]

theorem four (h : Shared p q j T F d x y) : 3 < (users p q j T F x y).card := by
  have inc : univ.image d ⊆ users p q j T F x y := by
    rintro _ ha
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨h.1.2 a,h.2 a⟩
  apply lt_of_lt_of_le _ (card_le_card inc)
  rw [card_image_of_injective _ h.1.1,card_univ,Fintype.card_fin]
  decide

theorem iff_four : 3 < (users p q j T F x y).card ↔ ∃ d, Shared p q j T F d x y := by
  constructor
  · intro high
    obtain ⟨i,hi⟩ := card_pos.mp (lt_trans (by decide) high)
    obtain ⟨d,_,h⟩ := select high hi
    exact ⟨d,h⟩
  rintro ⟨_,h⟩
  exact four h

variable [NeZero n]

/-- A row names only two roots here, even though there are five slots. -/
theorem copies (h : Shared p q j T F d x y) (row : Rows p q j T F d x U)
    {z : Space} (hz : z ∈ U) :
    Shared p q j T F d z (mate p q (d 0) j z) := by
  refine ⟨row.active z hz,fun a => ?_⟩
  exact (row.pattern z hz (some a) (some 0)).mpr ((h.2 a).trans (h.2 0).symm)

def Tested (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (d : Donors n)
    (l : ℕ) (x y : Space) :=
  ∀ B, (Covers p q j d x y B → Flat p q x l B) ∧ (Covers p q j d y x B → Flat p q y l B)

theorem repeated (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 m R F)
    (good : Good p q j T l F) (h : Shared p q j T F d x y) :
    ∃ U, R*n^32 < U.card ∧ Rows p q j T F d x U ∧
      ∀ z ∈ U, ∃ w ∈ T, Shared p q j T F d z w ∧ Tested p q j d l z w := by
  obtain ⟨V,high,row⟩ := rich.abundant x d h.1
  refine ⟨V,high,row,?_⟩
  intro z hz
  have leg := copies h row hz
  exact ⟨_,(leg.physical r big rich.family.mixed 0).2.2.2.1,leg,
    fun _ => necessary r big rich.family.mixed good leg⟩

/-- A whole group of any size is cheap if every four among it
would break a directional test on at least one of the two roots. -/
theorem at_most_three (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T l F) {I : Finset (Fin n)}
    (no : ∀ d : Donors n, Function.Injective d → (∀ a, d a ∈ I) → ¬Tested p q j d l x y) :
    (users p q j T F x y ∩ I).card ≤ 3 := by
  by_contra! high
  let S := users p q j T F x y ∩ I
  have le : Fintype.card (Fin 4) ≤ Fintype.card S := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact high
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le le
  let f (a) := (v a).val
  have act (a) := mem_filter.mp (mem_inter.mp (v a).property).1
  have s : Shared p q j T F f x y :=
    ⟨⟨fun _ _ e => v.injective (Subtype.ext e),fun a => (act a).1⟩,fun a => (act a).2⟩
  exact no f s.1.1 (fun a => (mem_inter.mp (v a).property).2)
    (fun _ => necessary r big sub good s)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderRows
