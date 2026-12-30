import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPatterns

/-! # Disjoint copies from an injective family of observations

If each observation separately recovers the input, one selected
copy can block at most the square of the number of observations.
This includes overlaps at different positions in the two copies.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSeparate

open Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {α β ι : Type*} [Fintype ι] {f : ι → α → β}

def Apart (f : ι → α → β) (U : Finset α) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ a b, f a x = f b y → x = y

def clashes (f : ι → α → β) (T : Finset α) (x : α) :=
  T.filter fun y => ∃ a b, f a x = f b y

theorem few (inj : ∀ i, Function.Injective (f i)) (T : Finset α) (x : α) :
    (clashes f T x).card ≤ Fintype.card ι ^ 2 := by
  let box (t : ι × ι) := T.filter fun y => f t.1 x = f t.2 y
  have sub : clashes f T x ⊆ univ.biUnion box := by
    intro y hy
    obtain ⟨ht,a,b,eq⟩ := mem_filter.mp hy
    exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨ht,eq⟩⟩
  have one (t : ι × ι) (_ : t ∈ univ) : (box t).card ≤ 1 := by
    apply card_le_one.mpr
    exact fun _ h _ g => inj t.2 ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum one).trans_eq (by simp [sq])))

theorem extend [Nonempty ι] (inj : ∀ i, Function.Injective (f i)) (T V : Finset α)
    (initial : V ⊆ T) (free : Apart f V) :
    ∃ U ⊆ T, V ⊆ U ∧ Apart f U ∧ T.card ≤ U.card * Fintype.card ι ^ 2 := by
  let P := T.powerset.filter (fun W => V ⊆ W ∧ Apart f W)
  have ne : P.Nonempty :=
    ⟨V,mem_filter.mpr ⟨mem_powerset.mpr initial,Subset.rfl,free⟩⟩
  obtain ⟨U,hu,high⟩ := P.exists_max_image card ne
  obtain ⟨inside,keep,apart⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp inside
  have cover : T ⊆ U.biUnion (clashes f T) := by
    intro y hy
    by_contra miss
    have separate (x) (hx : x ∈ U) (a b : ι) (eq : f a x = f b y) : False := by
      exact miss (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,a,b,eq⟩⟩)
    have out : y ∉ U := by
      obtain ⟨a⟩ := ‹Nonempty ι›
      exact fun h => separate y h a a rfl
    have more : Apart f (insert y U) := by
      intro x hx z hz a b eq
      rcases mem_insert.mp hx with rfl|h
      · rcases mem_insert.mp hz with rfl|g
        · rfl
        exact (separate z g b a eq.symm).elim
      rcases mem_insert.mp hz with rfl|g
      · exact (separate x h a b eq).elim
      exact apart x h z g a b eq
    have le := high (insert y U) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hy sub),keep.trans (subset_insert _ _),more⟩)
    rw [card_insert_of_notMem out] at le
    omega
  refine ⟨U,sub,keep,apart,(card_le_card cover).trans (card_biUnion_le.trans ?_)⟩
  exact (sum_le_sum (fun x _ => few inj T x)).trans_eq (by rw [sum_const,smul_eq_mul])

theorem pack [Nonempty ι] (inj : ∀ i, Function.Injective (f i)) (T : Finset α) :
    ∃ U ⊆ T, Apart f U ∧ T.card ≤ U.card * Fintype.card ι ^ 2 := by
  obtain ⟨U,sub,_,free,le⟩ := extend inj T ∅ (empty_subset _) (by simp [Apart])
  exact ⟨U,sub,free,le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSeparate
