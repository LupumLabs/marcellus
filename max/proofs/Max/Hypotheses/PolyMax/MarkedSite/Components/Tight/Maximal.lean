import Max.Hypotheses.PolyMax.MarkedSite.Components.Tight.Levels

/-! # Maximality of sections through infinity

Before inversion, the sections through infinity are lines. Since the
sections used after inversion are maximal, each such line carries all
the sites on it. The analogous assertion holds for circles off infinity.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Resonance Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {q : ι → ℝ}
  {A B : Finset (Option ι)} {c : Space} {L : ℝ}

/-- In the chart augmented by infinity, generalized circles split
according to whether or not they contain the distinguished label. -/
def Shape (p : ι → Space) (A : Finset (Option ι)) : Prop :=
  (none ∈ A → Collinear ℝ (p '' (A.eraseNone : Set ι))) ∧
  (none ∉ A → Concyclic (p '' (A.eraseNone : Set ι)))

theorem Shape.round (h : Shape p A) (hp : Function.Injective p)
    (off : c ∉ range p) (large : 4 ≤ A.card) :
    Round (correctedSites (addCenter c p)) A := by
  classical
  let X := addCenter c p
  let Y := correctedSites X
  let s := Y '' ((A.erase none : Finset _) : Set (Option ι))
  have yc : Y none = c := inversion_self c 1
  have inj := correctedSites_injective (Resonance.injective hp off)
  have back : correctedSites Y = X := by
    funext i
    change inversion (Y none) 1 (inversion c 1 (X i)) = X i
    rw [yc,inversion_inversion _ one_ne_zero]
  have out : c ∉ s := by
    rintro ⟨i,hi,eq⟩
    exact (Finset.mem_erase.mp hi).1 (inj (eq.trans yc.symm))
  have inv : inversion c 1 '' s = p '' (A.eraseNone : Set ι) := by
    unfold s
    rw [image_image,← yc]
    change correctedSites Y '' _ = _
    rw [back,← Finset.map_some_eraseNone,Finset.coe_map,image_image]
    rfl
  have all : Y '' ((insert none A : Finset _) : Set (Option ι)) = insert c s := by
    unfold s
    have add : insert none A = insert none (A.erase none) := by ext; simp; tauto
    rw [add,Finset.coe_insert,image_insert_eq,yc]
  have pre : correctedSites Y '' ((insert none A : Finset _) : Set (Option ι)) =
      insert c (inversion c 1 '' s) := by
    refine (image_image (inversion (Y none) 1) Y _).symm.trans ?_
    rw [all,yc,image_insert_eq,inversion_self]
  by_cases mark : none ∈ A
  · rw [Finset.insert_eq_of_mem mark] at all pre
    by_cases line : Collinear ℝ (insert c (inversion c 1 '' s))
    · exact .inl (line_pullback (p := Y) mark (pre.symm ▸ line))
    right
    change Concyclic (Y '' _)
    rw [all]
    exact line_off_center out (by rw [inv]; exact h.1 mark) line
  have eq : s = Y '' A := by unfold s; rw [Finset.erase_eq_of_notMem mark]
  by_cases arc : Concyclic (insert c (inversion c 1 '' s))
  · left
    have line := circle_pullback (p := Y) (A := insert none A) inj (Finset.mem_insert_self ..)
      (by rw [Finset.erase_insert mark]; exact Finset.card_pos.mp (by omega)) (pre.symm ▸ arc)
    rwa [Finset.erase_insert mark] at line
  right
  change Concyclic (Y '' _)
  rw [← eq]
  exact circle_off out (by rw [inv]; exact h.2 mark) arc

variable [Fintype ι]

/-- A charge-compatible section containing every site on its carrier. -/
structure MaximalSection (p : ι → Space) (q : ι → ℝ) (L : ℝ)
    (A : Finset (Option ι)) : Prop extends Section p q L A where
  maximal : ∀ B, A ⊆ B → Shape p B → B = A

theorem obstruction_maximal (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ne : L ≠ 0) (inf : (residual p q L).Infinite) :
    Obstruction (MaximalSection p q L) := by
  obtain ⟨c,off⟩ := (finite_range p).exists_notMem
  apply obstruction_lift hp hq off ne inf _
    (fun _ h => Finset.card_pos.mp (lt_of_lt_of_le (by decide) h.four))
  intro A h
  exact ⟨Section.of_corrected hp off h,fun B sub shape => h.maximal B sub
    (shape.round hp off (h.four.trans (Finset.card_le_card sub)))⟩

end
end Max.Hypotheses.PolyMax.MarkedSite.Components
