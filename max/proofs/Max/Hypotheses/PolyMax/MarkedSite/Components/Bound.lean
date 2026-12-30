import Max.Hypotheses.PolyMax.MarkedSite.Components.Counting

/-! # A global count of distinct equilibrium lines and circles

The count concerns actual point sets, including curves in different
planes, at different potential levels and with different axes.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Electrostatics Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {S : Set Space}

/-- No connectedness or isolation hypothesis is imposed on the full zero set. -/
def curves (p : ι → Space) (q : ι → ℝ) : Set (Set Space) :=
  {S | (IsLine S ∨ IsCircle S) ∧ {x | x ∈ S ∧ Equilibrium p q x}.Infinite}

private theorem exceptional_many (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : S ∈ curves p q) : {x | x ∈ S ∧ Exceptional p q x}.Infinite := by
  apply (h.2.sdiff (finite_nonexceptional hp hq)).mono
  rintro x ⟨⟨hx,ex⟩,out⟩
  exact ⟨hx,ex,by_contra fun nz => out ⟨ex,nz⟩⟩

/-- Infinite intersection, whole-curve equilibrium and whole-curve
exceptionality are equivalent for lines and circles. -/
theorem mem_curves (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    S ∈ curves p q ↔ (IsLine S ∨ IsCircle S) ∧ ∀ x ∈ S, Exceptional p q x := by
  constructor
  · intro h
    have many := exceptional_many hp hq h
    refine ⟨h.1,?_⟩
    rcases h.1 with line|circle
    · exact fun x hx => (line.whole hp hq many x hx).1
    exact circle.whole hp hq many
  rintro ⟨shape,all⟩
  exact ⟨shape,(shape.elim IsLine.infinite circle_infinite).mono fun x hx => ⟨hx,(all x hx).1⟩⟩

private theorem relabel {α : Type*} [Fintype α] (e : Option α ≃ ι)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (hit : S ∈ curves p q) :
    {x | x ∈ S ∧ Exceptional (p ∘ e) (q ∘ e) x}.Infinite := by
  refine (exceptional_many hp hq hit).mono ?_
  rintro x ⟨hs,hx⟩
  exact ⟨hs,⟨fun j => hx.1.1 (e j),
    (e.sum_comp (fun j => weight p q x j • (x - p j))).trans hx.1.2⟩,
    (e.sum_comp (weight p q x)).trans hx.2⟩

/-- A linear bound on all components on which distance to one prescribed
site takes finitely many values. -/
theorem linear (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : ι)
    (C : Finset (Set Space)) (hits : ∀ S ∈ C, S ∈ curves p q)
    (fin : ∀ S ∈ C, ((fun x => dist x (p i)^2) '' S).Finite) :
    2 * C.card ≤ Fintype.card ι - 1 := by
  classical
  let e := Equiv.optionSubtypeNe i
  have card := Fintype.card_congr e
  rw [Fintype.card_option] at card
  have raw := marked_linear (hp.comp e.injective) (fun j => hq (e j)) (X := fun S : C => S.val)
    Subtype.val_injective (fun S => group (hp.comp e.injective) (fun j => hq (e j))
      (hits _ S.property).1 (relabel e hp hq (hits _ S.property))) (fun S => fin _ S.property)
  rw [Fintype.card_coe] at raw
  rw [← card,Nat.add_sub_cancel]
  exact raw

variable [Nonempty ι]

/-- For n distinct active sites the combined number of lines and
circles containing infinitely many equilibria is at most n(n−1)/6. -/
theorem bound (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (C : Finset (Set Space)) (hits : ∀ S ∈ C, (IsLine S ∨ IsCircle S) ∧
      {x | x ∈ S ∧ Equilibrium p q x}.Infinite) :
    6 * C.card ≤ Fintype.card ι * (Fintype.card ι - 1) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let e := Equiv.optionSubtypeNe i
  have card := Fintype.card_congr e
  rw [Fintype.card_option] at card
  have raw := marked (hp.comp e.injective) (fun j => hq (e j)) (X := fun S : C => S.val)
    Subtype.val_injective (fun S => group (hp.comp e.injective) (fun j => hq (e j))
      (hits _ S.property).1 (relabel e hp hq (hits _ S.property)))
  rw [Fintype.card_coe] at raw
  rw [← card,Nat.add_sub_cancel]
  exact raw

/-- The finite-sample bound controls the entire family. -/
theorem finite_curves (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    (curves p q).Finite ∧
      6 * (curves p q).ncard ≤ Fintype.card ι * (Fintype.card ι - 1) := by
  have fin : (curves p q).Finite := by
    by_contra inf
    obtain ⟨C,sub,card⟩ := Set.Infinite.exists_subset_card_eq inf
      (Fintype.card ι * (Fintype.card ι - 1) + 1)
    have b := bound hp hq C (fun _ h => sub h)
    omega
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact bound hp hq fin.toFinset fun S h => fin.mem_toFinset.mp h

omit [Nonempty ι] in
/-- One site on no compatible circle gives a linear global count. -/
theorem outside_linear (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {i : ι} (out : Resonance.Outside p q i) :
    2 * (curves p q).ncard ≤ Fintype.card ι - 1 := by
  haveI : Nonempty ι := ⟨i⟩
  have fin := (finite_curves hp hq).1
  rw [Set.ncard_eq_toFinset_card _ fin]
  apply linear hp hq i fin.toFinset (fun _ h => fin.mem_toFinset.mp h)
  intro S h
  have ex := ((mem_curves hp hq).mp (fin.mem_toFinset.mp h)).2
  exact (finite_distance hp hq out).subset (image_mono fun x hx => (ex x hx).1)

end
end Max.Hypotheses.PolyMax.MarkedSite.Components
