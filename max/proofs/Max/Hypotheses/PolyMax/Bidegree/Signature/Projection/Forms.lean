import Max.Hypotheses.PolyMax.Bidegree.Signature.Projection.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Polynomial tests in the grid weights and one parameter -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open MvPolynomial

set_option autoImplicit false
noncomputable section

namespace Projection

variable {α β ι : Type} {h : Degree} (G : Grid α β h) (m : ℕ)

/-- One parameter and one coefficient per witness and grid node. -/
abbrev Variables := Option (Fin m × G.I)

abbrev Poly := MvPolynomial (Variables G m) ℂ

variable {G m}

def read (v : Variables G m → ℂ) (i : Fin m) : G.Weight := fun u => v (some (i,u))

def sample (p : Polynomial ℝ) : Poly G m :=
  p.eval₂ (C.comp Complex.ofRealHom) (X none)

def test (i : Fin m) (f : Form α β) : Poly G m :=
  ∑ u, X (some (i,u)) * C ((f (G.node u) : ℝ) : ℂ)

def row (P : Point α β → ι → Polynomial ℝ) (i : Fin m) (k : ι) : Poly G m :=
  ∑ u, X (some (i,u)) * sample (P (G.node u) k)

def pair (Q : Point α β → Point α β → Polynomial ℝ) (i j : Fin m) : Poly G m :=
  ∑ u, ∑ w, X (some (i,u)) * X (some (j,w)) * sample (Q (G.node u) (G.node w))

variable {v : Variables G m → ℂ} {t : ℝ}

theorem eval_sample (at_t : v none = t) (p : Polynomial ℝ) :
    MvPolynomial.eval v (sample p) = ((p.eval t : ℝ) : ℂ) := by
  rw [sample,Polynomial.hom_eval₂,eval_X,at_t]
  have eq : (MvPolynomial.eval v).comp (C.comp Complex.ofRealHom) = Complex.ofRealHom := by
    ext x
    simp only [RingHom.comp_apply,eval_C]
  rw [eq]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem eval_test (v : Variables G m → ℂ) (i : Fin m) (f : Form α β) :
    MvPolynomial.eval v (test i f) = G.test (read v i) f := by
  simp only [test,map_sum,map_mul,eval_C,eval_X]
  rfl

variable {P : Point α β → ι → Polynomial ℝ} {F : Point α β → ι → ℝ}
  {Q : Point α β → Point α β → Polynomial ℝ} {K : Kernel α β}

theorem eval_row (at_t : v none = t) (hf : ∀ x i, F x i = (P x i).eval t)
    (i : Fin m) (k : ι) : MvPolynomial.eval v (row P i k) = G.test (read v i) (fun x => F x k) := by
  simp only [row,map_sum,map_mul,eval_X,eval_sample at_t,hf]
  rfl

theorem eval_pair (at_t : v none = t) (hk : ∀ x y, K x y = (Q x y).eval t)
    (i j : Fin m) : MvPolynomial.eval v (pair Q i j) = G.pair K (read v i) (read v j) := by
  simp only [pair,map_sum,map_mul,eval_X,eval_sample at_t,Grid.pair,hk,read]

end Projection

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
