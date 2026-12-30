import Max.Hypotheses.PolyMax.Bidegree.Signature.Projection.Forms

/-! # The equation set and the diagonal test -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open MvPolynomial Finset

set_option autoImplicit false
noncomputable section

namespace Projection

variable {α β ι : Type} {h : Degree}
  (G : Grid α β h) (m : ℕ) (P : Point α β → ι → Polynomial ℝ)
  (Q : Point α β → Point α β → Polynomial ℝ)

/-- Potentially infinitely many multiplicativity tests impose only
polynomial equations in the fixed list of unknowns. -/
inductive Equation : Poly G m → Prop where
  | unit (i : Fin m) : Equation (test i 1 - 1)
  | prod (i : Fin m) (d e : Degree) (le : d+e ≤ h) (f : Form α β) (hf : f ∈ level α β d)
      (g : Form α β) (hg : g ∈ level α β e) :
      Equation (test i (f*g) - test i f * test i g)
  | root (i : Fin m) (k : ι) : Equation (row P i k)
  | orthogonal (i j : Fin m) (ne : i ≠ j) : Equation (pair Q i j)

/-- All nonvanishing conditions use a single product. -/
def diagonal : Poly G m := ∏ i : Fin m, pair Q i i

variable {G m P Q} {v : Variables G m → ℂ} {t : ℝ}
  {F : Point α β → ι → ℝ} {K : Kernel α β}

theorem equations (at_t : v none = t)
    (hf : ∀ x i, F x i = (P x i).eval t) (hk : ∀ x y, K x y = (Q x y).eval t) :
    (∀ f ∈ {f | Equation G m P Q f}, MvPolynomial.eval v f = 0) ↔
      (∀ i, Solution G F (read v i)) ∧
      (∀ i j, i ≠ j → G.pair K (read v i) (read v j) = 0) := by
  constructor
  · intro all
    refine ⟨fun i => ⟨⟨?_,?_⟩,?_⟩,?_⟩
    · simpa only [map_sub,map_one,eval_test,sub_eq_zero] using all _ (.unit i)
    · intro d e le f fm g gm
      simpa only [map_sub,map_mul,eval_test,sub_eq_zero] using
        all _ (.prod i d e le f fm g gm)
    · intro k
      rw [← eval_row at_t hf]
      exact all _ (.root i k)
    · intro i j ne
      rw [← eval_pair at_t hk]
      exact all _ (.orthogonal i j ne)
  · rintro ⟨sol,off⟩ f eq
    cases eq with
    | unit i => rw [map_sub,map_one,eval_test,(sol i).unit,sub_self]
    | prod i d e le f fm g gm =>
      rw [map_sub,map_mul,eval_test,eval_test,eval_test,(sol i).prod d e le f fm g gm,sub_self]
    | root i k => rw [eval_row at_t hf,(sol i).roots]
    | orthogonal i j ne => rw [eval_pair at_t hk,off i j ne]

theorem nonzero (at_t : v none = t) (hk : ∀ x y, K x y = (Q x y).eval t) :
    MvPolynomial.eval v (diagonal G m Q) ≠ 0 ↔
      ∀ i, G.pair K (read v i) (read v i) ≠ 0 := by
  simp only [diagonal,map_prod,prod_ne_zero_iff,mem_univ,forall_true_left,eval_pair at_t hk]

end Projection

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
