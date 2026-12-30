import Max.Hypotheses.PolyMax.Projective.Moments.Factor
import Max.Hypotheses.PolyMax.Projective.Factors

/-! # Recovering a monic polynomial from its normalized slots -/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Finset Polynomial
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {a : ℕ} {Q R : ℝ[X]} {x : ℝ} {y v : Fin a → ℂ}

/-- Upper root in the chart normalized at x. -/
def root (x : ℝ) (z : ℂ) := (x : ℂ) - z⁻¹

/-- The product uses both halves of each conjugate pair. -/
def reconstruct (x : ℝ) (y : Fin a → ℂ) : ℂ[X] :=
  ∏ i, (X - C (root x (y i))) * (X - C (conj (root x (y i))))

theorem reconstruct_perm (x : ℝ) (y : Fin a → ℂ) (e : Equiv.Perm (Fin a)) :
    reconstruct x (y ∘ e) = reconstruct x y :=
  Equiv.prod_comp e (fun i => (X - C (root x (y i))) * (X - C (conj (root x (y i)))))

theorem eq_of_perm (hq : Q.map Complex.ofRealHom = reconstruct x y)
    (hr : R.map Complex.ofRealHom = reconstruct x v) (e : Equiv.Perm (Fin a))
    (eq : ∀ i, y i = v (e i)) : Q = R := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [hq,hr,show y = v ∘ e from funext eq,reconstruct_perm]

theorem coordinate_ne {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by
  rintro rfl
  exact lt_irrefl _ hz

theorem form_ne {z : ℂ} (hz : 0 < z.im) (t : ℝ) : form t z ≠ 0 := by
  intro eq
  have h := congrArg Complex.im eq
  simp [form] at h
  have ht : t = 0 := h.resolve_right hz.ne'
  simp [ht,form] at eq

theorem coordinates (x : ℝ) (monic : Q.Monic) (size : Q.natDegree = 2*a)
    (pos : ∀ t, 0 < Q.eval t) :
    ∃ y : Fin a → ℂ, (∀ i, 0 < (y i).im) ∧
      Q.map Complex.ofRealHom = reconstruct x y ∧ (Q.Separable → Function.Injective y) := by
  obtain ⟨u,hu,fac,inj⟩ := factorization monic size pos
  let y (i) := ((x : ℂ) - u i)⁻¹
  have eq (i) : root x (y i) = u i := by simp [root,y]
  refine ⟨y,?_,?_,?_⟩
  · intro i
    have ne : (x : ℂ) - u i ≠ 0 := by
      intro h
      have im := congrArg Complex.im h
      simp at im
      exact (hu i).ne' im
    simp only [y,Complex.inv_im,Complex.sub_im,Complex.ofReal_im,zero_sub,neg_neg]
    exact div_pos (hu i) (Complex.normSq_pos.mpr ne)
  · simp only [reconstruct,eq,fac]
  intro sep i j h
  apply inj sep
  rw [← eq i,← eq j,h]

theorem form_mul_inv {z : ℂ} (nz : z ≠ 0) (x t : ℝ) :
    form (t-x) z * z⁻¹ = (t : ℂ) - root x z := by
  simp only [form,root,Complex.ofReal_sub]
  field_simp
  ring

theorem eval_eq_prod (hq : Q.map Complex.ofRealHom = reconstruct x y) (t : ℝ) :
    Q.eval t = ∏ i, ‖(t : ℂ) - root x (y i)‖^2 := by
  apply Complex.ofReal_injective
  have eq := eval_map_apply (p := Q) Complex.ofRealHom t
  rw [hq] at eq
  rw [Complex.ofReal_prod]
  refine eq.symm.trans ?_
  rw [reconstruct,eval_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  simp

/-- Common normalization at a real point x. The formula remains valid
when the same upper root occurs several times. -/
theorem eval_scale_of_ne (hq : Q.map Complex.ofRealHom = reconstruct x y)
    (ne : ∀ i, y i ≠ 0) (t : ℝ) :
    Q.eval t = (∏ i, ‖form (t-x) (y i)‖^2) * Q.eval x := by
  rw [eval_eq_prod hq,eval_eq_prod hq,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← form_mul_inv (ne i) x t,norm_mul,mul_pow]
  simp [root]

theorem eval_scale (hq : Q.map Complex.ofRealHom = reconstruct x y)
    (upper : ∀ i, 0 < (y i).im) (t : ℝ) :
    Q.eval t = (∏ i, ‖form (t-x) (y i)‖^2) * Q.eval x :=
  eval_scale_of_ne hq (fun i => coordinate_ne (upper i)) t

end
end Max.Hypotheses.PolyMax.Projective.Moments
