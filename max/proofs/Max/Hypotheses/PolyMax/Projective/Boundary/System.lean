import Max.Hypotheses.PolyMax.Projective.Boundary.Cut
import Max.Hypotheses.PolyMax.Projective.Boundary.Pair
import Max.Hypotheses.PolyMax.Projective.Moments.Generic

/-! # Turning a real boundary root into an ordered solution -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Boundary

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α x : ℝ} {Q : ℝ[X]}
    {y : Fin (a+1) → ℂ}

private theorem safe (fac : Q.map Complex.ofRealHom = reconstruct (t 0) y)
    (pos : ∀ j, 0 < Q.eval (t j)) :
    (∀ i, y i ≠ 0) ∧ NoPole (offsets t) y := by
  have nz (j i) : (t j : ℂ) - root (t 0) (y i) ≠ 0 := by
    have h := (pos j).ne'
    rw [eval_eq_prod fac] at h
    intro eq
    exact prod_ne_zero_iff.mp h i (mem_univ _) (by simp [eq])
  have ne (i) : y i ≠ 0 := fun h => nz 0 i (by simp [root,h])
  refine ⟨ne,fun i j eq => nz j i ?_⟩
  rw [← form_mul_inv (ne i),show form (t j-t 0) (y i) = 0 from eq,zero_mul]

/-- Use the conjugate copy of the mark. Both factors are available
even if the slot being tested is the mark itself. -/
private theorem divides (fac : Q.map Complex.ofRealHom = reconstruct x y)
    (real : conj (y 0) = y 0) (i : Fin (a+1)) :
    (X - C (root x (y 0))) * (X - C (root x (y i))) ∣ Q.map Complex.ofRealHom := by
  have fixed : conj (root x (y 0)) = root x (y 0) := by simp [root,real]
  rw [fac,reconstruct,prod_mul_distrib,mul_comm]
  apply mul_dvd_mul
  · exact dvd_prod_of_mem _ (mem_univ i)
  · simpa only [fixed] using
      (dvd_prod_of_mem (fun j => X - C (conj (root x (y j)))) (mem_univ (0 : Fin (a+1))))

theorem ordered (ht : StrictMono t) (monic : Q.Monic) (size : Q.natDegree = 2*(a+1))
    (pos : ∀ j, 0 < Q.eval (t j)) (fac : Q.map Complex.ofRealHom = reconstruct (t 0) y)
    (real : conj (y 0) = y 0)
    (mom : ∀ k < 2*a+1, ∑ j, c j * t j^k / Q.eval (t j)^α = 0) :
    NoPole (offsets t) y ∧
      ∃ k, system (offsets t) (cut c k) (exponents a α) y = 0 := by
  obtain ⟨ne,pole⟩ := safe fac pos
  obtain ⟨k,hk⟩ := signed (offsets_strict ht) (offsets_zero t) real pole c α
  refine ⟨pole,k,funext fun i => ?_⟩
  obtain ⟨P,hP⟩ := divides fac real i
  have nz := (monic.map Complex.ofRealHom).ne_zero
  rw [hP,mul_ne_zero_iff,mul_ne_zero_iff] at nz
  have deg : 1 + 1 + P.natDegree = 2*(a+1) := by
    have eq : (Q.map Complex.ofRealHom).natDegree = 2*(a+1) := (natDegree_map _).trans size
    rwa [hP,natDegree_mul (mul_ne_zero nz.1.1 nz.1.2) nz.2,natDegree_mul nz.1.1 nz.1.2,
      natDegree_X_sub_C,natDegree_X_sub_C] at eq
  have vanish := test_poly mom (P := P) (by omega)
  simp only [system,row,Pi.zero_apply]
  calc
    _ = ((↑(Q.eval (t 0) ^ (α-1)) : ℂ) * (y 0)⁻¹ * (y i)⁻¹) *
        ∑ j, (↑(c j / Q.eval (t j)^α) : ℂ) * P.eval (t j : ℂ) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have ev := eval_map_apply (p := Q) Complex.ofRealHom (t j)
      rw [hP,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C] at ev
      change ((t j : ℂ) - root (t 0) (y 0)) * ((t j : ℂ) - root (t 0) (y i)) *
        P.eval (t j : ℂ) = ↑(Q.eval (t j)) at ev
      rw [hk]
      unfold offsets
      rw [weights_at_nodes fac ne (pos 0) α t c j (pos j),Complex.ofReal_mul,
        Complex.ofReal_mul,← ev,← form_mul_inv (ne 0),← form_mul_inv (ne i)]
      have h₀ : form (t j-t 0) (y 0) ≠ 0 := pole 0 j
      have hi : form (t j-t 0) (y i) ≠ 0 := pole i j
      field_simp
    _ = 0 := by rw [vanish,mul_zero]

end
end Max.Hypotheses.PolyMax.Projective.Moments.Boundary
