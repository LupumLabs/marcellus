import Max.Hypotheses.PolyMax.Bidegree.Signature.Projection.Equations
import Max.Hypotheses.Electrostatics.ComplexProjection

/-! # Generic orthogonal witnesses along polynomial pencils -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Electrostatics Set Filter

set_option autoImplicit false
noncomputable section

namespace Projection

variable {α β ι : Type} {h : Degree}
  (G : Grid α β h) (m : ℕ) (P : Point α β → ι → Polynomial ℝ)
  (Q : Point α β → Point α β → Polynomial ℝ)

def parameters : Set ℂ :=
  ComplexProjection.values {f | Equation G m P Q f} (diagonal G m Q) (MvPolynomial.X none)

variable {G m P Q} {t : ℝ} {F : Point α β → ι → ℝ} {K : Kernel α β}

/-- On the real parameter line, the complex projection recovers exactly
the desired witness predicate. The weights themselves remain complex. -/
theorem mem (hf : ∀ x i, F x i = (P x i).eval t)
    (hk : ∀ x y, K x y = (Q x y).eval t) :
    (t : ℂ) ∈ parameters G m P Q ↔ Witness G F K m := by
  constructor
  · rintro ⟨v,eq,ne,at_t⟩
    rw [MvPolynomial.eval_X] at at_t
    obtain ⟨sol,off⟩ := (equations at_t hf hk).mp eq
    exact ⟨read v,sol,off,(nonzero at_t hk).mp ne⟩
  · rintro ⟨a,sol,off,ne⟩
    let v : Variables G m → ℂ := fun u => u.elim (t : ℂ) (fun i => a i.1 i.2)
    have at_t : v none = t := rfl
    exact ⟨v,(equations at_t hf hk).mpr ⟨sol,off⟩,(nonzero at_t hk).mpr ne,
      (MvPolynomial.eval_X _).trans at_t⟩

end Projection

/-- Infinitely many instances of the witness along a real polynomial
pencil imply all but finitely many. There is no uniform degree
requirement in the parameter and the equation index may be infinite. -/
theorem generic {α β ι : Type} {h : Degree} {G : Grid α β h} {m : ℕ}
    {F : ℝ → Point α β → ι → ℝ} {K : ℝ → Kernel α β}
    (hf : ∀ x i, ∃ p : Polynomial ℝ, ∀ t : ℝ, F t x i = p.eval t)
    (hk : ∀ x y, ∃ p : Polynomial ℝ, ∀ t : ℝ, K t x y = p.eval t)
    (many : {t : ℝ | Witness G (F t) (K t) m}.Infinite) :
    ∀ᶠ t : ℝ in cofinite, Witness G (F t) (K t) m := by
  choose P hp using hf
  choose Q hq using hk
  have eq (t : ℝ) : (t : ℂ) ∈ Projection.parameters G m P Q ↔ Witness G (F t) (K t) m :=
    Projection.mem (fun x i => hp x i t) (fun x y => hq x y t)
  have inf : (Projection.parameters G m P Q).Infinite := by
    refine (many.image Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨t,h,rfl⟩
    exact (eq t).mpr h
  have fin : (Projection.parameters G m P Q)ᶜ.Finite := ComplexProjection.cofinite inf
  apply eventually_cofinite.mpr
  exact (fin.preimage Complex.ofReal_injective.injOn).subset fun t h k => h ((eq t).mp k)

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
