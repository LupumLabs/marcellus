import Max.Hypotheses.PolyMax.Curve.Rational
import Max.Hypotheses.PolyMax.Annulus.Cuts

/-! # Pulling polynomial tests back to a rational parametrization -/

namespace Max.Hypotheses.PolyMax.Annulus.Carriers

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Polynomial Finset

variable {d D : ℕ} {a : Curve.Coordinates} {b : ℝ[X]}
  {f : MvPolynomial (Fin 3) ℝ}

private def size (s : Fin 3 →₀ ℕ) := ∑ j ∈ s.support, s j

private def term (a : Curve.Coordinates) (b : ℝ[X]) (D : ℕ)
    (s : Fin 3 →₀ ℕ) (c : ℝ) : ℝ[X] :=
  C c * (b^(D - size s) * ∏ j ∈ s.support, (a j)^(s j))

private theorem degree (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    {s : Fin 3 →₀ ℕ} (hs : size s ≤ D) (c : ℝ) :
    (term a b D s c).natDegree ≤ D*d := by
  have bound : (∏ j ∈ s.support, (a j)^(s j)).natDegree ≤ size s*d := by
    refine (natDegree_prod_le _ _).trans ?_
    rw [size,Finset.sum_mul]
    exact sum_le_sum fun j _ => by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ (ha j)
  refine (natDegree_C_mul_le ..).trans ((natDegree_mul_le ..).trans ?_)
  rw [natDegree_pow]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ hb) bound).trans_eq ?_
  rw [← Nat.add_mul,Nat.sub_add_cancel hs]

private theorem evaluate {t : ℝ} (ht : b.eval t ≠ 0) {s : Fin 3 →₀ ℕ} (hs : size s ≤ D)
    (c : ℝ) :
    (term a b D s c).eval t = b.eval t ^ D *
      (c * ∏ j ∈ s.support, (Curve.rational a b t j)^(s j)) := by
  have h (j) : (a j).eval t = b.eval t * Curve.rational a b t j := by
    simp [Curve.rational,ht]
  simp only [term,eval_mul,eval_C,eval_pow,eval_prod,h,mul_pow,prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc (b.eval t ^ _),← pow_add,show D - size s + ∑ j ∈ s.support, s j = D
    from Nat.sub_add_cancel hs]
  ring

/-- Clearing all monomials to the same degree leaves a common factor.
An even degree preserves strict signs also for negative denominators. -/
theorem pullback (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (hf : f.totalDegree ≤ D) :
    ∃ P : ℝ[X], P.natDegree ≤ D*d ∧ ∀ t, b.eval t ≠ 0 →
      P.eval t = b.eval t ^ D * MvPolynomial.eval (fun j => Curve.rational a b t j) f := by
  have le (s) (hs : s ∈ f.support) : size s ≤ D := (MvPolynomial.le_totalDegree hs).trans hf
  refine ⟨∑ s ∈ f.support, term a b D s (f.coeff s),?_,?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun s hs => degree ha hb (le s hs) _
  intro t ht
  rw [eval_finsetSum,MvPolynomial.eval_eq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => evaluate ht (le s hs) _

end
end Max.Hypotheses.PolyMax.Annulus.Carriers
