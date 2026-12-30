import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomial
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointFiber

/-! # Two rational observations of a physical position

Each coordinate may have its own denominator. Neither the polynomial
coefficients nor the size of a reciprocal enter the degree. The gradient
of each cleared equation at the observed level is the corresponding
measurement derivative multiplied by its actual denominator.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointProbe

open Electrostatics RaySurface Resolution Resolution.HeightApolloniusJet
open Resolution.HeightApolloniusCross JointPolynomial MvPolynomial Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {d n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {a : Plane}

def read (P : Poly) (x : Space) := eval (vec.symm x) P

theorem continuous (P : Poly) : Continuous (read P) :=
  P.continuous_eval.comp vec.symm.continuous

theorem smooth (P : Poly) (x : Space) : ContDiffAt ℝ 1 (read P) x :=
  ((HeightApolloniusJet.smooth P (vec.symm x)).of_le (by simp)).comp x
    vec.symm.contDiff.contDiffAt

theorem differential (P : Poly) (x v : Space) :
    fderiv ℝ (read P) x v = ∑ i, v i * read (pderiv i P) x := by
  let g (s : ℝ) := x + s • v
  have at0 : g 0 = x := by simp [g]
  have h : HasDerivAt g v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have d := (((smooth P (g 0)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 h)
  have u := vec.symm.hasFDerivAt.comp_hasDerivAt 0 h
  have eq := d.unique (along u P)
  rw [Function.comp_apply,at0] at eq
  exact eq

structure Quotient where
  num : Poly
  den : Poly

def ratio (R : Quotient) (x : Space) := read R.num x / read R.den x

def level (R : Quotient) (c : ℝ) := R.num - C c * R.den

def Low (R : Quotient) (d : ℕ) := R.num.totalDegree ≤ d ∧ R.den.totalDegree ≤ d

variable {R : Quotient}

theorem degree (h : Low R d) (c : ℝ) : (level R c).totalDegree ≤ d :=
  (totalDegree_sub ..).trans (max_le h.1 ((totalDegree_mul ..).trans
    (by rw [totalDegree_C,zero_add]; exact h.2)))

theorem equation (h : read R.den x ≠ 0) (c : ℝ) :
    read (level R c) x = 0 ↔ ratio R x = c := by
  simp only [read,level,map_sub,map_mul,eval_C,sub_eq_zero,ratio]
  exact (div_eq_iff h).symm

theorem good (h : read R.den x ≠ 0) : ContDiffAt ℝ 1 (ratio R) x :=
  (smooth R.num x).div (smooth R.den x) h

theorem derivative (h : read R.den x ≠ 0) (v : Space) :
    fderiv ℝ (read (level R (ratio R x))) x v =
      read R.den x * fderiv ℝ (ratio R) x v := by
  have eq : read (level R (ratio R x)) =ᶠ[𝓝 x]
      fun y => read R.den y * (ratio R y - ratio R x) := by
    filter_upwards [(continuous R.den).continuousAt.eventually_ne h] with y hy
    rw [mul_sub,show read R.den y * ratio R y = read R.num y from mul_div_cancel₀ _ hy]
    simp only [read,level,map_sub,map_mul,eval_C]
    ring
  have a := ((smooth R.den x).differentiableAt one_ne_zero).hasFDerivAt
  have b := ((good h).differentiableAt one_ne_zero).hasFDerivAt
  have e := (a.fun_mul (b.sub_const (ratio R x))).congr_of_eventuallyEq eq
  rw [e.fderiv]
  simp

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointProbe
