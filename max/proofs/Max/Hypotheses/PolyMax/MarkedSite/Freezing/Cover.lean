import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Alternative
import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Dual

/-! # A fractional exact cover is necessary for infinitude

The charge test is independent of each choice of sign. The same
combinatorial certificate therefore works for every signing.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics Freezing

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}

theorem fractional_cover [Nonempty ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inf : {x | Equilibrium p q x ∧ Kelvin.potential p q x = 0}.Infinite) :
    FractionalCover (ChargedRound p q) :=
  FractionalCover.of_no_deficit (fun A hA => Finset.card_pos.mp (by have := hA.four; omega))
    fun _ _ dom less => inf (finite_of_deficit hp hq dom less)

/-- Every prescribed site belongs to a maximal compatible section. -/
theorem charged_round (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inf : {x | Equilibrium p q x ∧ Kelvin.potential p q x = 0}.Infinite) (j : ι) :
    ∃ A, ChargedRound p q A ∧ j ∈ A := by
  classical
  haveI : Nonempty ι := ⟨j⟩
  obtain ⟨s,w,_,eq⟩ := fractional_cover hp hq inf
  by_contra! miss
  have no (A : {A // ChargedRound p q A}) := miss A.val A.property
  simpa [no] using eq j

/-- A single inclusion of incidence lists freezes a physical distance ratio. -/
theorem finite_ratio (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) {i j : ι}
    (forced : ∀ A, ChargedRound p q A → j ∈ A → i ∈ A) :
    ((fun x => dist x (p i) ^ 2 / dist x (p j) ^ 2) ''
      {x | Exceptional p q x ∧ Kelvin.potential p q x = 0}).Finite := by
  classical
  haveI : Nonempty ι := ⟨j⟩
  let one (a b : ι) : ℕ := if b = a then 1 else 0
  have dom : Dominates p q (one i) (one j) := by
    intro A hA
    by_cases hj : j ∈ A
    · simp [one,hj,forced A hA hj]
    simp [one,hj]
  have fin := finite_product hp hq dom (by simp [one])
  have eq (x : Space) (t : ι) : (∏ i, (dist x (p i) ^ 2) ^ one t i) = dist x (p t) ^ 2 := by
    rw [Finset.prod_eq_single t]
    · simp [one]
    · exact fun i _ ne => by simp [one,ne]
    · simp
  simpa only [eq] using fin

end
end Max.Hypotheses.PolyMax.MarkedSite
