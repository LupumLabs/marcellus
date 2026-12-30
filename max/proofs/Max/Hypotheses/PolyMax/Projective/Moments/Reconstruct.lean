import Max.Hypotheses.PolyMax.Projective.Moments.Generic

/-! # Reconstruction from an arbitrary ordered tuple of upper slots -/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Polynomial Finset
open scoped Classical

variable {a : ℕ} {x : ℝ} {y v : Fin a → ℂ}

private def pair (z : ℂ) : ℝ[X] := X^2 - C (2*z.re)*X + C (Complex.normSq z)

theorem root_im {z : ℂ} (up : 0 < z.im) (x : ℝ) : 0 < (root x z).im := by
  simp only [root,Complex.sub_im,Complex.inv_im,Complex.ofReal_im,zero_sub,neg_div,neg_neg]
  exact div_pos up (Complex.normSq_pos.mpr (coordinate_ne up))

def polynomial (x : ℝ) (y : Fin a → ℂ) : ℝ[X] := ∏ i, pair (root x (y i))

theorem polynomial_map (x : ℝ) (y : Fin a → ℂ) :
    (polynomial x y).map Complex.ofRealHom = reconstruct x y := by
  rw [polynomial,Polynomial.map_prod]
  refine prod_congr rfl fun i _ => ?_
  simp only [pair,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_mul,map_C,Complex.ofRealHom_eq_coe,← Complex.add_conj,← Complex.mul_conj]
  rw [map_add,map_mul]
  ring

theorem shape (x : ℝ) (up : Upper y) :
    (polynomial x y).Monic ∧ (polynomial x y).natDegree = 2*a ∧
    (∀ t, 0 < (polynomial x y).eval t) := by
  have h (i : Fin a) := (monic_X_sub_C (root x (y i))).mul
    (monic_X_sub_C (conj (root x (y i))))
  refine ⟨(monic_map_iff (f := Complex.ofRealHom)).mp ?_,?_,?_⟩
  · rw [polynomial_map]
    exact monic_prod_of_monic _ _ (fun i _ => h i)
  · rw [← natDegree_map Complex.ofRealHom,polynomial_map,reconstruct,
      natDegree_prod_of_monic _ _ (fun i _ => h i)]
    simp [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),Nat.mul_comm]
  intro t
  rw [eval_eq_prod (polynomial_map x y)]
  apply Finset.prod_pos
  intro i _
  rw [← form_mul_inv (coordinate_ne (up i))]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (mul_ne_zero (form_ne (up i) _)
    (inv_ne_zero (coordinate_ne (up i)))))

theorem root_injective (x : ℝ) : Function.Injective (root x) :=
  fun _ _ h => inv_injective (sub_right_injective h)

theorem range_eq (up : Upper y) (vp : Upper v) (eq : polynomial x y = polynomial x v) :
    Finset.univ.image y = Finset.univ.image v := by
  suffices sub : ∀ (p q : Fin a → ℂ), Upper p → Upper q →
      polynomial x p = polynomial x q → Finset.univ.image p ⊆ Finset.univ.image q from
    Subset.antisymm (sub y v up vp eq) (sub v y vp up eq.symm)
  intro p q hp hq same u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  have zero : (reconstruct x q).eval (root x (p i)) = 0 := by
    rw [← polynomial_map,← same,polynomial_map,reconstruct,eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  rw [reconstruct,eval_prod] at zero
  obtain ⟨j,_,hit⟩ := prod_eq_zero_iff.mp zero
  simp only [eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at hit
  rcases hit with hit|hit
  · exact mem_image.mpr ⟨j,mem_univ _,root_injective x hit.symm⟩
  have pos := root_im (hp i) x
  rw [hit,Complex.conj_im] at pos
  exact False.elim ((neg_neg_of_pos (root_im (hq j) x)).not_gt pos)

end
end Max.Hypotheses.PolyMax.Projective.Moments
