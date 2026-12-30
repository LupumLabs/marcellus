import Mathlib.Algebra.Polynomial.Div
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Roots

/-! # A simple reduced root separates the original roots -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Polynomial

variable {R K : Type} [CommRing R] [IsDomain R] [Field K]

private theorem simple_lift (σ : R →+* K) {f : R[X]} {x y : R}
    (hx : f.IsRoot x) (hy : f.IsRoot y) (eq : σ x = σ y)
    (simple : eval (σ x) (derivative (f.map σ)) ≠ 0) : x = y := by
  by_contra ne
  apply simple
  obtain ⟨g,rfl⟩ := dvd_iff_isRoot.mpr hx
  rw [IsRoot,eval_mul,eval_sub,eval_X,eval_C] at hy
  have h := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr (Ne.symm ne))
  obtain ⟨h,rfl⟩ := dvd_iff_isRoot.mpr (show g.IsRoot y from h)
  simp [Polynomial.map_mul,Polynomial.map_sub,derivative_mul,eval_mul,eq]

omit [IsDomain R] in
theorem eval_eliminant (p q s a b t : R) :
    eval t (eliminant (C p) (C q) (C s) (C a) (C b) X).E =
      (eliminant p q s a b t).E := by
  have h := (preserves (evalRingHom t)).E (C p) (C q) (C s) (C a) (C b) X
  have unfoldEval (u : R[X]) : evalRingHom t u = eval t u := rfl
  simpa only [unfoldEval,eval_C,eval_X] using h

theorem unique (σ : R →+* K) {p q s a b x y : R}
    (hx : (eliminant p q s a b x).E = 0) (hy : (eliminant p q s a b y).E = 0)
    (eq : σ x = σ y)
    (simple : eval (σ x) (derivative (eliminant (C (σ p)) (C (σ q))
      (C (σ s)) (C (σ a)) (C (σ b)) X).E) ≠ 0) : x = y := by
  apply simple_lift σ (f := (eliminant (C p) (C q) (C s) (C a) (C b) X).E)
    (by rw [IsRoot,eval_eliminant,hx]) (by rw [IsRoot,eval_eliminant,hy]) eq
  have h := (preserves (mapRingHom σ)).E (C p) (C q) (C s) (C a) (C b) X
  have unfoldMap (u : R[X]) : mapRingHom σ u = u.map σ := rfl
  simp only [unfoldMap,map_C,map_X] at h
  rw [h]
  exact simple

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
