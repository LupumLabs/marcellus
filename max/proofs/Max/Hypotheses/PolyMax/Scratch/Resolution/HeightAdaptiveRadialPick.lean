import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialSplit
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialAtom

/-! # Selecting one admissible annular chart

Retain the larger side of the mass comparison at each moving radius.
On the light interior side, take one quarter of the least selected
axial radius as the new interior scale. On the heavy side, take four
times the greatest selected axial radius as the exterior scale. Both
changes preserve all source clearances and the common frame.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialPick

open HeightAdaptiveRadialSplit HeightAdaptiveRadialStrong HeightLaurentCount
open HeightLaurentWeight Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {U T : ℝ} {x : ι → Space}

/-- Physical coordinates and scale checks, before using the root equations. -/
def Chart (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (x : ι → Space) :=
  ∃ (a b : ℝ) (v : ι → Space) (z : ι → ℝ), HeightLaurentPoint.Cone v z a b ∧
    HeightLaurentPoint.point c b v = x ∧
    (∀ i, max |z i| |v i 0| ≤ 1/4) ∧ Clear p c a b ∧ Ready p q c a b v

theorem tighten [Fintype ι] [Nonempty ι] (up : 0 < U) (tp : 0 < T)
    (clear : Clear p c U T) (rows : ∀ i, Region c U T 2 (x i))
    (same : (∀ i, upper p q c U (x i)) ∨ ∀ i, ¬upper p q c U (x i)) :
    Chart p q c x := by
  rcases same with weak|strong
  · obtain ⟨a,_,least⟩ := exists_min_image univ (fun i => radius c (x i)) univ_nonempty
    let u := radius c (x a)/4
    obtain ⟨pos,lo,hi⟩ := range (rows a)
    have hp : 0 < u := by unfold u; positivity
    have ge : U ≤ u := by unfold u; linarith
    have le : u ≤ T := by unfold u; linarith
    have band (i) : Region c u T 2 (x i) :=
      move (rows i) (by unfold u; linarith only [least i (mem_univ i)]) (range (rows i)).2.2
    obtain ⟨v,z,h,eq,bd⟩ := coordinates hp tp band
    have guard := shrink clear ge le_rfl
    refine ⟨u,T,v,z,h,eq,?_,guard,Or.inl ⟨guard,light clear tp hp ge le
      (weak a) (by unfold u; ring)⟩⟩
    intro i
    exact (bd i).trans (by norm_num)
  obtain ⟨a,_,most⟩ := exists_max_image univ (fun i => radius c (x i)) univ_nonempty
  let t := 4*radius c (x a)
  obtain ⟨pos,_,hi⟩ := range (rows a)
  have hp : 0 < t := by unfold t; positivity
  have le : t ≤ T := hi
  have band (i) : Region c U t 2 (x i) :=
    move (rows i) (range (rows i)).2.1 (by unfold t; linarith only [most i (mem_univ i)])
  obtain ⟨v,z,h,eq,bd⟩ := coordinates up hp band
  refine ⟨U,t,v,z,h,eq,fun i => (bd i).trans (by norm_num),shrink clear le_rfl le,
    Or.inr ⟨inside p q c U,outside p q c U,sum p q c U,near p q c U,far clear le q,
      below p q c U,heavy (strong a) rfl,a,?_⟩⟩
  have eqt : radius c (x a) = HeightLaurentPoint.time t v a := by
    rw [radius,← eq,HeightLaurentPoint.axial,add_sub_cancel_left]
  exact le_of_eq (congrArg ((4:ℝ) * ·) eqt)

theorem select {S : Finset ι} (up : 0 < U) (tp : 0 < T)
    (clear : Clear p c U T) (ne : S.Nonempty) (rows : ∀ i ∈ S, Region c U T 2 (x i))
    (q : Fin n → ℝ) :
    ∃ A ⊆ S, A.Nonempty ∧ S.card ≤ 2*A.card ∧ Chart p q c (fun i : A => x i.val) := by
  classical
  let P := fun i => upper p q c U (x i)
  let A := S.filter P
  let B := S.filter fun i => ¬P i
  have both : A.card+B.card = S.card := card_filter_add_card_filter_not ..
  have pos := card_pos.mpr ne
  rcases le_total B.card A.card with large|large
  · have na : A.Nonempty := card_pos.mp (by omega)
    haveI : Nonempty A := na.to_subtype
    exact ⟨A,filter_subset ..,na,by omega,tighten up tp clear
      (fun i => rows _ (mem_filter.mp i.property).1)
      (Or.inl fun i => (mem_filter.mp i.property).2)⟩
  have nb : B.Nonempty := card_pos.mp (by omega)
  haveI : Nonempty B := nb.to_subtype
  exact ⟨B,filter_subset ..,nb,by omega,tighten up tp clear
    (fun i => rows _ (mem_filter.mp i.property).1)
    (Or.inr fun i => (mem_filter.mp i.property).2)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRadialPick
