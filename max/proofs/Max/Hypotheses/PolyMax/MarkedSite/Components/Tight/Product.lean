import Max.Hypotheses.PolyMax.MarkedSite.Components.Tight.Support
import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Cover

/-! # Recovering ratios from tight sections

Equal-total exponents on tight sections yield the quotient of two
products to which the original finite-image theorem applies. Both are
nonzero on physical samples. Any family containing all charge-compatible
sections is allowed, so one may discard tests on the geometry or charges.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.Tight

open Electrostatics Electrostatics.Kelvin Freezing Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}
  {P : Finset ι → Prop}

/-- Deleting the nontight sections leaves a fractional exact cover
whenever the physical zero level is infinite. -/
theorem cover [Nonempty ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (incl : ∀ A, ChargedRound p q A → P A) (ne : ∀ A, P A → A.Nonempty)
    (inf : {x | Equilibrium p q x ∧ potential p q x = 0}.Infinite) :
    FractionalCover (Tight P) := by
  apply FractionalCover.of_no_deficit (fun A h => ne _ h.1)
  intro a b dom lt
  obtain ⟨α,β,_,eq,all⟩ := extend dom
  exact inf (finite_of_deficit hp hq (α := α+a) (β := β+b)
    (fun A h => all _ (incl A h)) (by simp only [Pi.add_apply,Finset.sum_add_distrib,eq]; omega))

/-- A product quotient need only pass the inequalities on tight sections. -/
theorem product [Nonempty ι] (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (incl : ∀ A, ChargedRound p q A → P A) {a b : ι → ℕ}
    (dom : ∀ A, Tight P A → ∑ i ∈ A, b i ≤ ∑ i ∈ A, a i)
    (same : ∑ i, a i = ∑ i, b i) :
    ((fun x => (∏ i, (dist x (p i) ^ 2) ^ a i) / ∏ i, (dist x (p i) ^ 2) ^ b i) ''
      {x | Exceptional p q x ∧ potential p q x = 0}).Finite := by
  obtain ⟨α,β,good,eq,all⟩ := extend dom
  have aux := finite_product hp hq (α := α) (β := β) (fun A h => good A (incl A h)) eq
  have full := finite_product hp hq (α := α+a) (β := β+b) (fun A h => all A (incl A h))
    (by simp only [Pi.add_apply,Finset.sum_add_distrib,eq,same])
  apply (full.image2 (· / ·) aux).subset
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hx,?_⟩
  have nz (u : ι → ℕ) : ∏ i, (dist x (p i)^2)^u i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (pow_ne_zero _ (dist_ne_zero.mpr (hx.1.1.1 i)))
  simp only [Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  field_simp [nz]

/-- Inclusion of two incidence lists on just the tight sections is enough. -/
theorem ratio (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (incl : ∀ A, ChargedRound p q A → P A) {i j : ι}
    (inc : ∀ A, Tight P A → j ∈ A → i ∈ A) :
    ((fun x => dist x (p i)^2 / dist x (p j)^2) ''
      {x | Exceptional p q x ∧ potential p q x = 0}).Finite := by
  classical
  haveI : Nonempty ι := ⟨j⟩
  let one (a b : ι) : ℕ := if b = a then 1 else 0
  have dom (A) (h : Tight P A) : ∑ k ∈ A, one j k ≤ ∑ k ∈ A, one i k := by
    by_cases hj : j ∈ A
    · simp [one,hj,inc A h hj]
    simp [one,hj]
  have fin := product hp hq incl dom (by simp [one])
  have eq (x : Space) (t : ι) : (∏ i, (dist x (p i)^2)^one t i) = dist x (p t)^2 := by
    rw [Finset.prod_eq_single t]
    · simp [one]
    · exact fun i _ ne => by simp [one,ne]
    · simp
  simpa only [eq] using fin

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.Tight
