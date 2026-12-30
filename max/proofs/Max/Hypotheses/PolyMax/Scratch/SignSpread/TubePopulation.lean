import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventTube
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EndMap
import Mathlib.Combinatorics.Pigeonhole

/-! # Count only the singular positions reached by a selected sample

For a fixed reversal, labels for the occupied components of the
physical tube have a bounded total cost. Within each label at least
half the number of starts is needed in distinct physical positions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TubePopulation

open Finset Set Electrostatics EndMap FoldCap EventTube

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {T : Finset Space} {f : Space → Space}

open scoped Classical

def EndsAt (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x z : Space) :=
  ∃ t, Ends p q i x t z

theorem image :
    ∃ C : ℕ, ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {B : ℕ},
      q i ≠ 0 → ∀ {T : Finset Space} {f : Space → Space},
      (∀ x ∈ T, EndsAt p q i x (f x)) →
      (T.image (fun x => cell p q i B (f x))).card ≤ C*n*(B+1)^3 := by
  obtain ⟨C,bd⟩ := separated
  refine ⟨C,?_⟩
  intro n p q i B live T f all
  let A := T.image (fun x => cell p q i B (f x))
  have witness (a) (ha : a ∈ A) :
      ∃ z, EventZeros.Vanishing p q i z ∧ cell p q i B z = a := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp ha
    obtain ⟨t,h⟩ := all x hx
    exact ⟨f x,(EventZeros.event.mp h.1).1,eq⟩
  choose! g zero eq using witness
  have inj : Set.InjOn g (A : Set (Set Space)) := fun a ha b hb e =>
    (eq a ha).symm.trans ((congrArg (cell p q i B) e).trans (eq b hb))
  change A.card ≤ _
  rw [← card_image_of_injOn inj]
  apply bd (p := p) live
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact zero a ha
  intro x hx y hy e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [eq a ha,eq b hb] at e
  exact congrArg g e

theorem distinct (data : Prepared.Data p q) (all : ∀ x ∈ T, EndsAt p q i x (f x)) :
    T.card ≤ 2*(T.image f).card := by
  rw [Nat.mul_comm]
  have mem (x) (hx : x ∈ T) : f x ∈ T.image f := mem_image_of_mem _ hx
  by_contra! small
  obtain ⟨z,hz,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to mem small
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨t,ht⟩ := all x hx
  apply large.not_ge
  apply capacity (i := i) (t := t) data
  intro y hy
  obtain ⟨inside,eq⟩ := mem_filter.mp hy
  obtain ⟨s,hs⟩ := all y inside
  have same := (from_end data (show Ends p q i y s (f x) from eq ▸ hs) ht).2
  exact same ▸ hit hs

def Crowd (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (B k : ℕ)
    (T : Finset Space) (z : Space) :=
  ∃ P : Finset Space, k < P.card ∧ ∀ w ∈ P,
    w ∈ cell p q i B z ∧ ∃ y ∈ T, EndsAt p q i y w

theorem crowd (data : Prepared.Data p q) {B : ℕ} {z : Space}
    (all : ∀ x ∈ T, EndsAt p q i x (f x))
    (large : 2*k < (T.filter fun x => cell p q i B (f x) = cell p q i B z).card) :
    Crowd p q i B k T z := by
  let D := T.filter fun x => cell p q i B (f x) = cell p q i B z
  have ends (x) (hx : x ∈ D) := all x (mem_filter.mp hx).1
  have bound := distinct data ends
  refine ⟨D.image f,Nat.lt_of_mul_lt_mul_left (large.trans_le bound),?_⟩
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  refine ⟨?_,x,(mem_filter.mp hx).1,ends x hx⟩
  obtain ⟨t,h⟩ := ends x hx
  rw [← (mem_filter.mp hx).2]
  exact mem_connectedComponentIn (inside (EventZeros.event.mp h.1).1 B)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TubePopulation
