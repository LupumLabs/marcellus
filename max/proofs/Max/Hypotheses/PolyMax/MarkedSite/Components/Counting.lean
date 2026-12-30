import Max.Hypotheses.PolyMax.MarkedSite.Components.Meridian
import Max.Hypotheses.PolyMax.MarkedSite.Components.Orbit

/-! # A quadratic budget from one marked charge

Each group with m companions supplies at most m/2 distinct curves.
For m ≥ 3, six times this count fits within the m(m−1) ordered pairs
of companions. Two-companion groups use four additional units each,
and their companion pairs are disjoint.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components

open Electrostatics Electrostatics.Kelvin Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : Option ι → Space} {q : Option ι → ℝ}
  {A : Finset ι}

private theorem cost (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {J : Type*} [Fintype J] [Nonempty J] {X : J → Set Space} (inj : Function.Injective X)
    (h : ∀ j, ProfileGroup p q (X j) A) :
    2 * Fintype.card J ≤ A.card ∧
      (A.card = 2 → Collinear ℝ (Set.range (keep A p))) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have inj' := keep_injective hp A
  have act (i) : keep A q i ≠ 0 := hq _
  by_cases line : Collinear ℝ (Set.range (keep A p))
  · have bound := count_axial inj' act line X (fun i => (h i).infinite)
      (fun i => (h i).balanced) (fun i k _ hx _ hy dist =>
        inj ((h i).separate hp (h k) hx hy dist))
    rw [Fintype.card_option,Fintype.card_coe] at bound
    exact ⟨by omega,fun _ => line⟩
  haveI : Nonempty A := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (h j).size) |>.to_subtype
  have col : Collinear ℝ (Set.range (sites (keep A p))) := by
    rw [group_sites]
    exact (h j).collinear hp
  have bound := count_axial (sites_injective inj') (charges_ne_zero inj' act) col
    (fun k => inverted p (X k)) (fun k => (h k).many)
    (fun k _ hy => (h k).image_exceptional hp line hy)
    (fun i k _ hx _ hy dist => inj ((h i).separate_inverted hp (h k) hx hy dist))
  rw [Fintype.card_coe] at bound
  have pos : 0 < Fintype.card J := Fintype.card_pos
  exact ⟨bound.le,fun _ => False.elim (by omega)⟩

private theorem pair_budget {m k : ℕ} (size : 2 ≤ m) (low : 2*k ≤ m) :
    6*k ≤ m*m-m + 2*(if m = 2 then m else 0) := by
  split
  next eq => subst m; omega
  next ne =>
    by_cases three : m = 3
    · subst m
      omega
    have le := Nat.mul_le_mul_left m (show 4 ≤ m by omega)
    omega

variable [Fintype ι]

private theorem straight_budget (hp : Function.Injective p) (B : Finset (Finset ι))
    (rep : ∀ A ∈ B, (∃ S, ProfileGroup p q S A) ∧ Collinear ℝ (Set.range (keep A p))) :
    ∑ A ∈ B, A.card ≤ Fintype.card ι := by
  classical
  have apart : (B : Set (Finset ι)).PairwiseDisjoint id := by
    intro A hA C hC ne
    obtain ⟨⟨_,hi⟩,sa⟩ := rep A hA
    obtain ⟨⟨_,hj⟩,sc⟩ := rep C hC
    exact disjoint_left.mpr fun _ a c => ne (hi.straight_determined hp hj sa sc a c)
  simpa only [card_biUnion apart,id_eq] using card_le_univ (B.biUnion id)

/-- If distance to the marked site has finite image on each curve,
individual companion labels already suffice for the count. -/
theorem marked_linear (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {J : Type*} [Fintype J] {X : J → Set Space} (inj : Function.Injective X)
    (h : ∀ j, ∃ A, ProfileGroup p q (X j) A)
    (fin : ∀ j, ((fun x => dist x (p none)^2) '' X j).Finite) :
    2 * Fintype.card J ≤ Fintype.card ι := by
  classical
  choose G good using h
  have flat (j) : Collinear ℝ (Set.range (keep (G j) p)) := by
    by_contra non
    apply (good j).infinite
    apply Resonance.finite_of_distances (S := Set.univ) (p := keep (G j) p)
      (by simpa using non)
    rintro (_|i) _
    · exact fin j
    obtain ⟨a,ratio⟩ := ((good j).companions i.val).mp i.property
    exact ((fin j).image (fun z => a*z)).subset (by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,Set.mem_image_of_mem _ hx,(ratio x hx).symm⟩)
  rw [← card_univ,card_eq_sum_card_image G,Finset.mul_sum]
  refine le_trans ?_ (straight_budget (q := q) hp (univ.image G) ?_)
  · apply sum_le_sum
    intro A hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hA
    let B := univ.filter fun k => G k = G j
    haveI : Nonempty B := ⟨⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
    have inc (k : B) : ProfileGroup p q (X k) (G j) := by
      simpa only [(mem_filter.mp k.property).2] using good k
    simpa only [Fintype.card_coe] using (cost hp hq (X := fun k : B => X k)
      (inj.comp Subtype.val_injective) inc).1
  intro A hA
  obtain ⟨j,_,rfl⟩ := mem_image.mp hA
  exact ⟨⟨_,good j⟩,flat j⟩

/-- The count with a fixed marked charge indexed by `none`. -/
theorem marked (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {J : Type*} [Fintype J] {X : J → Set Space} (inj : Function.Injective X)
    (h : ∀ j, ∃ A, ProfileGroup p q (X j) A) :
    6 * Fintype.card J ≤ (Fintype.card ι + 1) * Fintype.card ι := by
  classical
  choose G good using h
  let D := univ.image G
  let fiber A := univ.filter fun j => G j = A
  have rep (A) (hA : A ∈ D) : ∃ j, ProfileGroup p q (X j) A := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hA
    exact ⟨j,good j⟩
  have per (A) (hA : A ∈ D) :
      2 * (fiber A).card ≤ A.card ∧ (A.card = 2 → Collinear ℝ (Set.range (keep A p))) := by
    haveI : Nonempty (fiber A) := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hA
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have inc (j : fiber A) : ProfileGroup p q (X j) A :=
      by simpa only [(mem_filter.mp j.property).2] using good j
    simpa only [Fintype.card_coe] using cost hp hq (X := fun j : fiber A => X j)
      (inj.comp Subtype.val_injective) inc
  have dis : (D : Set (Finset ι)).PairwiseDisjoint offDiag := by
    intro A hA B hB ne
    obtain ⟨i,hi⟩ := rep A hA
    obtain ⟨j,hj⟩ := rep B hB
    rw [Function.onFun,disjoint_left]
    intro u ua ub
    obtain ⟨a,b,neq⟩ := mem_offDiag.mp ua
    obtain ⟨c,d,_⟩ := mem_offDiag.mp ub
    exact ne (hi.determined hp hj neq a b c d)
  have pairs : ∑ A ∈ D, (A.card*A.card - A.card) ≤
      Fintype.card ι * Fintype.card ι - Fintype.card ι := by
    have sub : D.biUnion offDiag ⊆ (univ : Finset ι).offDiag := by
      intro i hi
      obtain ⟨A,_,mem⟩ := mem_biUnion.mp hi
      exact offDiag_mono (subset_univ A) mem
    simpa only [card_biUnion dis,offDiag_card,card_univ] using card_le_card sub
  let B := D.filter fun A => A.card = 2
  have small : ∑ A ∈ D, (if A.card = 2 then A.card else 0) ≤ Fintype.card ι := by
    rw [← sum_filter]
    apply straight_budget (q := q) hp B
    intro A hA
    obtain ⟨ha,sa⟩ := mem_filter.mp hA
    obtain ⟨_,hi⟩ := rep A ha
    exact ⟨⟨_,hi⟩,(per A ha).2 sa⟩
  have fit : 6 * Fintype.card J ≤
      ∑ A ∈ D, (A.card * A.card - A.card + 2*(if A.card = 2 then A.card else 0)) := by
    rw [← card_univ,card_eq_sum_card_image G,Finset.mul_sum]
    apply sum_le_sum
    intro A hA
    obtain ⟨j,hj⟩ := rep A hA
    exact pair_budget hj.size (per A hA).1
  rw [sum_add_distrib,← Finset.mul_sum] at fit
  have le : Fintype.card ι ≤ Fintype.card ι * Fintype.card ι := Nat.le_mul_self _
  rw [Nat.add_mul,one_mul]
  omega

end
end Max.Hypotheses.PolyMax.MarkedSite.Components
