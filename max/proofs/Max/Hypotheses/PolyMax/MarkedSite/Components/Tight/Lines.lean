import Max.Hypotheses.PolyMax.MarkedSite.Components.Tight.Maximal

/-! # Two distinct lines at the same nonzero potential level

A single line, however rich, cannot account for a noncircular infinite
remainder. When every line has at most three sites, two distinct
three-site lines must both pass the cubic test at the same level.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Electrostatics Electrostatics.Kelvin Resonance Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}
  {A B : Finset ι} {L : ℝ}

/-- A maximal line with at least three sites. Exactly three sites
require the cubic charge test. For longer lines this predicate records
only the geometry. See `obstruction_maximal` for the full balance. -/
structure CandidateLine (p : ι → Space) (q : ι → ℝ) (L : ℝ) (A : Finset ι) : Prop where
  three : 3 ≤ A.card
  line : Collinear ℝ (p '' (A : Set ι))
  maximal : ∀ B : Finset ι, A ⊆ B → Collinear ℝ (p '' (B : Set ι)) → B = A
  triple : A.card = 3 → Triple p q L A

theorem MaximalSection.line_at_infinity {A : Finset (Option ι)}
    (s : MaximalSection p q L A) (ha : none ∈ A) :
    CandidateLine p q L A.eraseNone := by
  classical
  refine ⟨?_,s.line ha,fun B sub line => ?_,s.toSection.triple ha⟩
  · rw [Finset.card_eraseNone_of_mem ha]
    have := s.four
    omega
  have eq := s.maximal B.insertNone (by
    rintro (_|i) hi
    · exact Finset.none_mem_insertNone
    exact Finset.some_mem_insertNone.mpr (sub (Finset.mem_eraseNone.mpr hi)))
    ⟨fun _ => by simpa using line,fun h => False.elim (h Finset.none_mem_insertNone)⟩
  exact (Finset.eraseNone_insertNone B).symm.trans (congrArg Finset.eraseNone eq)

theorem Obstruction.lines (obs : Obstruction (MaximalSection p q L)) :
    ∃ A B, CandidateLine p q L A ∧ CandidateLine p q L B ∧
      ¬Collinear ℝ ((p '' (A : Set ι)) ∪ (p '' (B : Set ι))) := by
  classical
  obtain ⟨A,B,a,b,ha,hb,ab⟩ := obs.two (fun _ h => le_trans (by decide) h.four) none
  have left := a.1.line_at_infinity ha
  have right := b.1.line_at_infinity hb
  refine ⟨_,_,left,right,fun line => ?_⟩
  have all : Collinear ℝ (p '' ((A.eraseNone ∪ B.eraseNone : Finset ι) : Set ι)) :=
    by rwa [Finset.coe_union,image_union]
  have eq := (left.maximal _ Finset.subset_union_left all).symm.trans
    (right.maximal _ Finset.subset_union_right all)
  have same := congrArg Finset.insertNone eq
  rw [Finset.insertNone_eraseNone,Finset.insertNone_eraseNone,
    Finset.insert_eq_of_mem ha,Finset.insert_eq_of_mem hb] at same
  exact ab same

/-- Distinct geometric lines are required even when a line carries
more than three sites. -/
theorem two_lines (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ne : L ≠ 0) (inf : (residual p q L).Infinite) :
    ∃ A B, CandidateLine p q L A ∧ CandidateLine p q L B ∧
      ¬Collinear ℝ ((p '' (A : Set ι)) ∪ (p '' (B : Set ι))) :=
  (obstruction_maximal hp hq ne inf).lines

theorem CandidateLine.of_no_four (a : CandidateLine p q L A)
    (few : ∀ B : Finset ι, B.card = 4 → ¬Collinear ℝ (p '' (B : Set ι))) :
    A.card = 3 ∧ Triple p q L A := by
  have size : A.card = 3 := by
    by_contra bad
    have := a.three
    obtain ⟨B,sub,card⟩ := Finset.le_card_iff_exists_subset_card.mp (show 4 ≤ A.card by omega)
    exact few B card (a.line.subset (image_mono sub))
  exact ⟨size,a.triple size⟩

/-- With no four collinear, two different collinear triples must
resonate at the very same level. -/
theorem two_triples (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (few : ∀ A : Finset ι, A.card = 4 → ¬Collinear ℝ (p '' (A : Set ι)))
    (ne : L ≠ 0) (inf : (residual p q L).Infinite) :
    ∃ A B : Finset ι, A.card = 3 ∧ B.card = 3 ∧ A ≠ B ∧
      Collinear ℝ (p '' (A : Set ι)) ∧ Collinear ℝ (p '' (B : Set ι)) ∧
      Triple p q L A ∧ Triple p q L B := by
  obtain ⟨A,B,a,b,diff⟩ := two_lines hp hq ne inf
  obtain ⟨sa,ta⟩ := a.of_no_four few
  obtain ⟨sb,tb⟩ := b.of_no_four few
  refine ⟨A,B,sa,sb,?_,a.line,b.line,ta,tb⟩
  rintro rfl
  exact diff (by rw [union_self]; exact a.line)

end
end Max.Hypotheses.PolyMax.MarkedSite.Components
