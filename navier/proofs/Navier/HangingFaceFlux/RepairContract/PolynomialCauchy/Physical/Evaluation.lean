import Navier.HangingFaceFlux.RepairContract.PolynomialCauchy
import Navier.HangingFaceFlux.RepairContract.TargetGap.Fields
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Evaluation and physical derivatives of the centered bivariate polynomials. -/

open Polynomial Set
open scoped Polynomial.Bivariate

namespace Navier.HangingFaceFlux.RepairContract.PolynomialCauchy

noncomputable section

def scalarEval (p : ℝ[X][Y]) (z : ℂ) : ℝ := p.evalEval (z.re - 1/2) (z.im - 1/2)

def Flux.eval (p : Flux) (z : ℂ) : ℂ := ⟨scalarEval p.x z, scalarEval p.y z⟩

private theorem monomial_eval (n : ℕ) (a : ℝ[X]) (z : ℂ) :
    scalarEval (monomial n a) z = a.eval (z.re - 1/2) * (z.im - 1/2)^n := by
  simp [scalarEval, evalEval, eval_monomial]

theorem scalarEval_smooth (p : ℝ[X][Y]) (k : WithTop ℕ∞) : ContDiff ℝ k (scalarEval p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    change ContDiff ℝ k (fun z : ℂ => (p+q).evalEval (z.re-1/2) (z.im-1/2))
    simpa only [evalEval_add, scalarEval] using hp.add hq
  | monomial n a =>
    simp only [funext (monomial_eval n a)]
    have h : ContDiff ℝ k (fun x : ℝ => a.eval x) := by
      induction a using Polynomial.induction_on' with
      | add a b ha hb => simpa only [eval_add] using ha.add hb
      | monomial m r => simp only [eval_monomial]; fun_prop
    exact (h.comp (Complex.reCLM.contDiff.sub contDiff_const)).mul
      ((Complex.imCLM.contDiff.sub contDiff_const).pow n)

theorem Flux.eval_smooth (p : Flux) (k : WithTop ℕ∞) : ContDiff ℝ k p.eval :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((scalarEval_smooth p.x k).prodMk (scalarEval_smooth p.y k))

def fluxField (p : TargetGap.Child → Flux) : TargetGap.Field :=
  TargetGap.field (fun c => (p c).eval) (fun c => ((p c).eval_smooth 1).continuous)

theorem scalarEval_partials (p : ℝ[X][Y]) (z : ℂ) :
    fderiv ℝ (scalarEval p) z 1 = scalarEval (derivativeX p) z ∧
    fderiv ℝ (scalarEval p) z Complex.I = scalarEval (derivative p) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have eq : scalarEval (p+q) = fun w => scalarEval p w + scalarEval q w := by
      funext w; simp [scalarEval]
    rw [eq, fderiv_fun_add ((scalarEval_smooth p 1).differentiable one_ne_zero z)
      ((scalarEval_smooth q 1).differentiable one_ne_zero z)]
    simp only [add_apply, hp.1, hp.2, hq.1, hq.2, derivativeX, map_add, scalarEval, evalEval_add, and_self]
  | monomial n a =>
    have dx := Complex.reCLM.hasFDerivAt (x := z) |>.sub_const (1/2 : ℝ)
    have dy := Complex.imCLM.hasFDerivAt (x := z) |>.sub_const (1/2 : ℝ)
    have hd := ((a.hasDerivAt _).comp_hasFDerivAt z dx).mul (dy.pow n)
    rw [funext (monomial_eval n a)]
    have hx : derivativeX (monomial n a) = monomial n (derivative a) := by
      simp [derivativeX]
    change HasFDerivAt (fun w : ℂ => a.eval (w.re-1/2) * (w.im-1/2)^n) _ z at hd
    rw [hd.fderiv, hx, derivative_monomial, monomial_eval, monomial_eval]
    simp [add_apply, smul_apply, smul_eq_mul, mul_comm]
    ring

/-- A product of two open intervals determines every coefficient. -/
theorem eq_zero_of_scalarEval {p : ℝ[X][Y]} (s : FrozenTrace.Square)
    (h : ∀ z ∈ s.interior, scalarEval p z = 0) : p = 0 := by
  have hx : s.left - 1/2 < s.right - 1/2 := by
    unfold FrozenTrace.Square.right; linarith [s.side_pos]
  have hy : s.bottom - 1/2 < s.top - 1/2 := by
    unfold FrozenTrace.Square.top; linarith [s.side_pos]
  have slice (x : ℝ) (hxx : x ∈ Ioo (s.left-1/2) (s.right-1/2)) :
      p.map (evalRingHom x) = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite hy).mono
    intro y hyy
    have hit : (⟨x+1/2,y+1/2⟩ : ℂ) ∈ s.interior :=
      ⟨⟨by linarith [hxx.1], by linarith [hxx.2]⟩,
       ⟨by linarith [hyy.1], by linarith [hyy.2]⟩⟩
    simpa [map_evalRingHom_eval, scalarEval] using h _ hit
  apply Polynomial.ext
  intro n
  rw [coeff_zero]
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite hx).mono
  intro x hxx
  have hc := congrArg (fun q : ℝ[X] => q.coeff n) (slice x hxx)
  simpa [coeff_map] using hc

end
end Navier.HangingFaceFlux.RepairContract.PolynomialCauchy
