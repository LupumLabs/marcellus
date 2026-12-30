import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Rule
import Max.Hypotheses.PolyMax.Realization.Gradient
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # The limiting polynomial and its gradient

On the fixed plane the two real components of the gradient are
independent. At a grid point the remaining eigenvalue is the negative
sum of the two planar derivatives.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice.Sharp

open Realization Electrostatics HarmonicJet Finset Polynomial Complex
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {k n : ℕ} {β : ℝ}

def poly (P : ℝ[X]) (z : ℂ) := (P.map ofRealHom).eval z

theorem poly_real (P : ℝ[X]) (t : ℝ) : poly P t = ↑(P.eval t) :=
  eval_map_apply ofRealHom t

theorem poly_deriv (P : ℝ[X]) (z : ℂ) : HasDerivAt (poly P) (poly (derivative P) z) z := by
  unfold poly
  rw [← derivative_map]
  exact Polynomial.hasDerivAt _ _

def part (P : ℝ[X]) (w : V →L[ℝ] ℂ) (u : V) :=
  ∑ j ∈ range (P.natDegree+1), (P.coeff j : ℂ) * ((j+1 : ℂ)⁻¹ * w u^(j+1))

theorem part_deriv (P : ℝ[X]) (w : V →L[ℝ] ℂ) (u : V) :
    HasFDerivAt (part P w) (poly P (w u) • w) u := by
  have h (j : ℕ) : HasFDerivAt
      (fun v => (P.coeff j : ℂ) * ((j+1 : ℂ)⁻¹ * w v^(j+1)))
      (((P.coeff j : ℂ) * w u^j) • w) u := by
    have ne : (j+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    simpa only [nsmul_eq_mul, smul_smul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      inv_mul_cancel_left₀ ne] using
      ((((w.hasFDerivAt (x := u)).pow (j+1)).const_mul ((j+1 : ℂ)⁻¹)).const_mul (P.coeff j))
  rw [poly, eval_map, eval₂_eq_sum_range]
  erw [Finset.sum_smul (x := w) (f := fun j => (P.coeff j : ℂ) * w u^j)]
  exact HasFDerivAt.fun_sum fun j _ => h j

def model (β : ℝ) (P : ℝ[X]) (u : V) : V :=
  let A := poly P (plane 0 1 u)
  let B := poly P (plane 2 1 u)
  ![A.re, -A.im - β * B.im, β * B.re]

namespace Rule

variable (R : Rule k n β)

def scalar (P : ℝ[X]) (s : ℝ) (x : V) := R.profile P (s, pack x)

def grad (P : ℝ[X]) (s : ℝ) (x : V) : V :=
  fun i => fderiv ℝ (R.scalar P s) x (Pi.single i 1)

theorem scalar_zero {P : ℝ[X]} (deg : P.natDegree = k) (u : V) :
    R.scalar P 0 u = (part P (plane 0 1) u).re + β * (part P (plane 2 1) u).re := by
  rw [scalar, profile, part, part, deg, re_sum, re_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [R.top j (Nat.le_of_lt_succ (mem_range.mp hj))]
  change _ * (_ * ((plane 0 1 u ^ (j+1)).re + β * (plane 2 1 u ^ (j+1)).re)) = _
  rw [show (j+1 : ℂ)⁻¹ = (((j+1 : ℝ)⁻¹ : ℝ) : ℂ) by simp]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  ring

theorem grad_zero {P : ℝ[X]} (deg : P.natDegree = k) : R.grad P 0 = model β P := by
  have eq := funext (R.scalar_zero deg)
  funext u i
  have a := reCLM.hasFDerivAt.comp u (part_deriv P (plane 0 1) u)
  have b := reCLM.hasFDerivAt.comp u (part_deriv P (plane 2 1) u)
  have der := a.fun_add (b.fun_const_smul β)
  rw [grad, eq]
  erw [der.fderiv]
  fin_cases i <;> simp [plane_apply, model]
  ring

end Rule

def grid (x y : ℝ) : V := ![x, 0, y]

theorem model_grid (β : ℝ) (P : ℝ[X]) (x y : ℝ) :
    model β P (grid x y) = grid (P.eval x) (β * P.eval y) := by
  simp [model, grid, plane_apply, poly_real]

private def matrix (β : ℝ) (P : ℝ[X]) (u : V) : V →L[ℝ] V :=
  let A := poly (derivative P) (plane 0 1 u) • plane 0 1
  let B := poly (derivative P) (plane 2 1 u) • plane 2 1
  ContinuousLinearMap.pi ![reCLM.comp A, -(imCLM.comp A) - β • imCLM.comp B, β • reCLM.comp B]

private theorem model_deriv (β : ℝ) (P : ℝ[X]) (u : V) :
    HasFDerivAt (model β P) (matrix β P u) u := by
  have a := (poly_deriv P (plane 0 1 u)).comp_hasFDerivAt u (plane 0 1).hasFDerivAt
  have b := (poly_deriv P (plane 2 1 u)).comp_hasFDerivAt u (plane 2 1).hasFDerivAt
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · exact reCLM.hasFDerivAt.comp u a
  · exact (imCLM.hasFDerivAt.comp u a).neg.sub ((imCLM.hasFDerivAt.comp u b).fun_const_smul β)
  · exact (reCLM.hasFDerivAt.comp u b).fun_const_smul β

theorem grid_deriv (β : ℝ) (P : ℝ[X]) (x y : ℝ) (v : V) :
    let a := (derivative P).eval x
    let b := β * (derivative P).eval y
    fderiv ℝ (model β P) (grid x y) v = ![a * v 0, -(a+b) * v 1, b * v 2] := by
  rw [(model_deriv _ _ _).fderiv]
  funext i
  fin_cases i <;> simp [matrix, grid, plane_apply, poly_real] <;> ring

end
end Max.Hypotheses.PolyMax.LocalSlice.Sharp
