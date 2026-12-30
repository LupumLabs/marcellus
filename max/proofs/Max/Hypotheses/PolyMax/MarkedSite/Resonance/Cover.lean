import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Cover
import Max.Hypotheses.PolyMax.MarkedSite.Resonance.Transport

/-! # Nonzero potential levels give a cover after adding infinity

Add a zero charge at an arbitrary free center, then invert. The level
correction becomes a nonzero charge and the new level is zero. The
center is a distinguished vertex of the fractional exact cover.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Set

set_option autoImplicit false
noncomputable section

/-- A positive-weight section at a marked vertex can miss a site
only if some other section covers that site and misses the mark. -/
theorem FractionalCover.split {ι : Type*} {P : Finset ι → Prop}
    (h : FractionalCover P) (j : ι) :
    ∃ A, P A ∧ j ∈ A ∧ ∀ i ∉ A, ∃ B, P B ∧ i ∈ B ∧ j ∉ B := by
  classical
  obtain ⟨s,w,pos,eq⟩ := h
  have ex : ∃ A ∈ s, j ∈ A.val ∧ 0 < w A := by
    by_contra! no
    have le : ∑ A ∈ s, (if j ∈ A.val then w A else 0) ≤ 0 :=
      Finset.sum_nonpos fun A hA => by
        split
        next hj => exact no A hA hj
        exact le_rfl
    rw [eq] at le
    exact one_pos.not_ge le
  obtain ⟨A,hA,hit,yes⟩ := ex
  refine ⟨A.val,A.property,hit,fun i miss => ?_⟩
  by_contra! no
  have strict : ∑ B ∈ s, (if i ∈ B.val then w B else 0) <
      ∑ B ∈ s, (if j ∈ B.val then w B else 0) := by
    refine Finset.sum_lt_sum ?_ ⟨A,hA,by simpa [hit,miss] using yes⟩
    intro B hB
    by_cases hi : i ∈ B.val
    · simp [hi,no B.val B.property hi]
    simp only [if_neg hi]
    exact ite_nonneg (pos B hB) le_rfl
  rw [eq,eq] at strict
  exact lt_irrefl _ strict

namespace Resonance

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}
  {c : Space} {L : ℝ}

/-- A temporary zero charge makes it possible to invert a level at any free center. -/
theorem transfer_at_center (hp : Function.Injective p) (off : c ∉ range p) {x : Space}
    (away : x ≠ c) (hx : Exceptional p q x) (eq : potential p q x = L) :
    Exceptional (correctedSites (addCenter c p)) (correctedCharges (addCenter c p) (addZero q) L)
        (inversion c 1 x) ∧
      potential (correctedSites (addCenter c p)) (correctedCharges (addCenter c p) (addZero q) L)
        (inversion c 1 x) = 0 := by
  have ext : Exceptional (addCenter c p) (addZero q) x := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro (_|i)
      · exact away
      exact hx.1.1 i
    · simpa [field,Fintype.sum_option,weight,addCenter,addZero] using hx.1.2
    · simpa [Fintype.sum_option,weight,addCenter,addZero] using hx.2
  have val : potential (addCenter c p) (addZero q) x = L := by
    simpa [potential,Fintype.sum_option,addCenter,addZero] using eq
  obtain ⟨he,hv⟩ := transfer_corrected (injective hp off) ext val
  exact ⟨he,by simpa only [addCenter,addZero,Option.elim_none,neg_zero] using hv⟩

/-- Every free inversion center gives an exact cover with correcting
charge `-L`. The original sites need not span space. -/
theorem nonzero_cover (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ne : L ≠ 0) (inf : {x | Equilibrium p q x ∧ potential p q x = L}.Infinite)
    (off : c ∉ range p) : FractionalCover (ChargedRound (correctedSites (addCenter c p))
      (correctedCharges (addCenter c p) (addZero q) L)) := by
  refine fractional_cover (correctedSites_injective (injective hp off)) ?_ ?_
  · rintro (_|i)
    · exact neg_ne_zero.mpr ne
    exact div_ne_zero (hq i) (dist_ne_zero.mpr (show p i ≠ c from fun h => off ⟨i,h⟩))
  have many := (inf.sdiff (finite_nonexceptional hp hq)).sdiff (finite_singleton c)
  apply (Set.Infinite.image (inversion_injective c (one_ne_zero : (1:ℝ) ≠ 0)).injOn many).mono
  rintro _ ⟨x,⟨⟨⟨hx,eq⟩,bad⟩,away⟩,rfl⟩
  obtain ⟨he,hv⟩ := transfer_at_center hp off away ⟨hx,by_contra fun nz => bad ⟨hx,nz⟩⟩ eq
  exact ⟨he.1,hv⟩

end Resonance
end
end Max.Hypotheses.PolyMax.MarkedSite
