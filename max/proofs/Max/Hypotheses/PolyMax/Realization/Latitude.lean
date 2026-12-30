import Max.Hypotheses.PolyMax.Realization.Kernel
import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.Electrostatics.KernelLatitudeAdjoint

/-! # Exact spherical averaging of the polynomial part

The derivative of the truncated square root integrates to its two
endpoint values. Their errors have an extra power of the radius,
which cancels the denominator in the latitude substitution.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics SpherePolynomial RepresentedKernel MeasureTheory
open Polynomial Finset Kernel
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {w : Fin n → ℝ}

def Area (p : Fin n → Space) (w : Fin n → ℝ) (d : ℕ) : Prop :=
  ∀ f ∈ space Space d, ∑ i, w i * f (p i) =
    ⨍ x, f x.val ∂(volume : Measure Space).toSphere

theorem height_mem (a : Space) {P : ℝ[X]} (h : P.natDegree ≤ d) :
    (fun y => P.eval ⟪a,y⟫) ∈ space Space d := by
  have lin : (innerₗ Space a : Space → ℝ) ∈ space Space 1 := by
    rw [space_one]
    exact ⟨0, innerₗ Space a, by simp⟩
  simp_rw [eval_eq_sum_range]
  suffices (∑ k ∈ range (P.natDegree+1), P.coeff k • (innerₗ Space a : Space → ℝ) ^ k)
      ∈ space Space d by
    convert this using 1
    ext y
    simp [Finset.sum_apply]
  apply Submodule.sum_mem
  intro k hk
  exact (space Space d).smul_mem (P.coeff k)
    (mono (by simpa using (Nat.le_of_lt_succ (mem_range.mp hk)).trans h : 1 * k ≤ d)
      (SpherePolynomial.pow_mem lin k))

theorem Area.height (rule : Area p w d) (a : UnitNode Space)
    {P : ℝ[X]} (h : P.natDegree ≤ d) :
    (∫ u in (-1 : ℝ)..1, P.eval u) = 2 * ∑ i, w i * P.eval ⟪a.val,p i⟫ := by
  rw [Latitude.Circle.height_integral (by simp [Space]) a]
  exact congrArg (2 * ·) (rule _ (height_mem a.val h)).symm

/-- A polynomial in a single height after substituting the squared distance. -/
def translate (P : ℝ[X]) (b c : ℝ) := P.comp (C b - C c * X)

theorem translate_degree (P : ℝ[X]) (b c : ℝ) :
    (translate P b c).natDegree ≤ P.natDegree := by
  have h : (C b - C c * X).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ h).trans_eq (Nat.mul_one _))

theorem translate_eval (P : ℝ[X]) (b c y : ℝ) :
    (translate P b c).eval y = P.eval (b - c*y) := by
  simp [translate]

private theorem endpoint (P : ℝ[X]) (t : ℝ) :
    (-2*t) * (∫ u in (-1 : ℝ)..1, (translate (derivative P) (t^2) (2*t)).eval u) =
      P.eval (t^2-2*t) - P.eval (t^2+2*t) := by
  let g := translate (derivative P) (t^2) (2*t)
  have h (x : ℝ) : HasDerivAt (fun u => P.eval (t^2-2*t*u)) ((-2*t) * g.eval x) x := by
    unfold g
    rw [translate_eval, neg_mul, mul_comm (-(2*t))]
    exact (P.hasDerivAt _).comp x
      (by simpa using (((hasDerivAt_id' x).const_mul (2*t)).const_sub (t^2)))
  rw [← intervalIntegral.integral_const_mul]
  simpa [g] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1 : ℝ)) (b := 1) (fun x _ => h x)
    ((continuous_const.mul g.continuous).intervalIntegrable _ _)

def correction (m : ℕ) (t : ℝ) :=
  ((t-2)^(m+1) * tail (m+1) (t^2-2*t) - (t+2)^(m+1) * tail (m+1) (t^2+2*t)) / 2

theorem analytic_correction (m : ℕ) : AnalyticAt ℝ (correction m) 0 := by
  have h (c : ℝ) : AnalyticAt ℝ (fun t => tail (m+1) (t^2+c*t)) 0 := by
    refine AnalyticAt.comp (g := tail (m+1)) (f := fun t => t^2+c*t) ?_ (by fun_prop)
    simpa using analytic (m+1)
  have lo : AnalyticAt ℝ (fun t => tail (m+1) (t^2-2*t)) 0 := by
    simpa [sub_eq_add_neg] using h (-2)
  exact (((by fun_prop : AnalyticAt ℝ (fun t : ℝ => (t-2)^(m+1)) 0).mul lo).sub
    ((by fun_prop : AnalyticAt ℝ (fun t : ℝ => (t+2)^(m+1)) 0).mul (h 2))).div
    analyticAt_const two_ne_zero

theorem Area.average (rule : Area p w d) (a : UnitNode Space) {t : ℝ}
    (ht : t ≠ 0) (small : |t| < 1) :
    ∑ i, w i * (2 * (derivative (primitive (d+1))).eval (t^2 - 2*t*⟪a.val,p i⟫)) =
      1 + t^(d+1) * correction (d+1) t := by
  let P := primitive (d+1)
  have deg : (derivative P).natDegree ≤ d := by
    have h := (natDegree_derivative_le P).trans (Nat.sub_le_sub_right (degree (d+1)) 1)
    simpa using h
  have e := endpoint P t
  rw [rule.height a ((translate_degree _ _ _).trans deg)] at e
  simp only [translate_eval] at e
  have hp := expansion (d+1) (t^2+2*t)
  have hm := expansion (d+1) (t^2-2*t)
  rw [show 1 + (t^2+2*t) = (1+t)^2 by ring,
    Real.sqrt_sq (by linarith [(abs_lt.mp small).1])] at hp
  rw [show 1 + (t^2-2*t) = (1-t)^2 by ring,
    Real.sqrt_sq (by linarith [(abs_lt.mp small).2])] at hm
  rw [show (t^2+2*t)^(d+1+1) = t^(d+1+1)*(t+2)^(d+1+1) by rw [← mul_pow]; ring] at hp
  rw [show (t^2-2*t)^(d+1+1) = t^(d+1+1)*(t-2)^(d+1+1) by rw [← mul_pow]; ring] at hm
  simp only [mul_left_comm (w _) (2 : ℝ), ← mul_sum]
  rw [correction]
  apply mul_left_cancel₀ ht
  unfold P at e
  linear_combination -e / 2 - hp / 2 + hm / 2

end
end Max.Hypotheses.PolyMax.Realization
