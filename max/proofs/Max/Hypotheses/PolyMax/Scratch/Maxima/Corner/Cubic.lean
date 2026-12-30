import Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Local
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The cubic corner potential and its actual first and second derivatives

The background has cubic term c(x³ − 3xy²/2), a free symmetric quadratic part and
a free linear part. Its Hessian has constant weighted trace. The model subtracts the
inverse distance to the origin. All derivative formulas involving this pole require
a nonzero base point.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Cubic

open Filter Topology Local
open scoped RealInnerProductSpace Gradient

set_option autoImplicit false
noncomputable section

/-- Coordinates in the plane of the sites. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The cubic coefficient, Hessian at the origin and linear coefficients. -/
structure Data where
  c : ℝ
  a : ℝ
  b : ℝ
  d : ℝ
  l : ℝ
  m : ℝ

/-- The polynomial part of a corner potential. -/
def poly (p : Data) (z : Plane) : ℝ :=
  p.c * (z 0 ^ 3 - 3 / 2 * z 0 * z 1 ^ 2) + p.a / 2 * z 0 ^ 2 + p.b * z 0 * z 1 +
    p.d / 2 * z 1 ^ 2 + p.l * z 0 + p.m * z 1

/-- The polynomial with a negative unit charge added at the origin. -/
def model (p : Data) (z : Plane) : ℝ := poly p z - 1 / ‖z‖

/-- The coordinate formula for the distance in the pole term. -/
theorem radius (z : Plane) : ‖z‖ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by
  rw [← Fin.sum_univ_two (fun i => z i ^ 2), ← EuclideanSpace.real_norm_sq_eq,
    Real.sqrt_sq (norm_nonneg z)]

/-- The inner product in coordinates. -/
theorem dot (z w : Plane) : ⟪z, w⟫ = z 0 * w 0 + z 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The horizontal partial derivative of the background. -/
def dx (p : Data) (z : Plane) : ℝ :=
  p.c * (3 * z 0 ^ 2 - 3 / 2 * z 1 ^ 2) + p.a * z 0 + p.b * z 1 + p.l

/-- The vertical partial derivative of the background. -/
def dy (p : Data) (z : Plane) : ℝ :=
  -3 * p.c * z 0 * z 1 + p.b * z 0 + p.d * z 1 + p.m

/-- The bilinear form of a symmetric two by two matrix. -/
def form (a b d : ℝ) (u v : Plane) : ℝ :=
  a * u 0 * v 0 + b * (u 0 * v 1 + u 1 * v 0) + d * u 1 * v 1

variable (p : Data) {z : Plane}

/-- The cubic is C² everywhere. -/
theorem poly_smooth (z : Plane) : ContDiffAt ℝ 2 (poly p) z := by
  have h (i : Fin 2) : ContDiffAt ℝ 2 (fun x : Plane => x i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have x := h 0
  have y := h 1
  unfold poly
  fun_prop

/-- The corner potential is C² off the origin. -/
theorem model_smooth (hz : z ≠ 0) : ContDiffAt ℝ 2 (model p) z :=
  (poly_smooth p z).sub (contDiffAt_const.div (contDiffAt_id.norm ℝ hz)
    (norm_ne_zero_iff.mpr hz))

private theorem coord (z u : Plane) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => (z + t • u) i) (u i) 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (along z u 0)

private theorem poly_line (z u : Plane) :
    HasDerivAt (fun t : ℝ => poly p (z + t • u)) (dx p z * u 0 + dy p z * u 1) 0 := by
  have x := coord z u 0
  have y := coord z u 1
  have d₃ := ((x.fun_pow 3).sub ((x.const_mul (3 / 2)).fun_mul (y.fun_pow 2))).const_mul p.c
  have d₂ := ((d₃.add ((x.fun_pow 2).const_mul (p.a / 2))).add
    ((x.const_mul p.b).fun_mul y)).add ((y.fun_pow 2).const_mul (p.d / 2))
  convert! (d₂.add (x.const_mul p.l)).add (y.const_mul p.m) using 1
  simp only [dx, dy, zero_smul, add_zero]
  norm_num
  ring

private theorem line_slope {f : Plane → ℝ} (sm : ContDiffAt ℝ 2 f z) (u : Plane) :
    HasDerivAt (fun t : ℝ => f (z + t • u)) (fderiv ℝ f z u) 0 := by
  have near : ContDiffAt ℝ 2 f (z + (0 : ℝ) • u) := by simpa
  have h := (near.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 (along z u 0)
  simpa only [Function.comp_apply, zero_smul, add_zero] using! h

/-- The first Fréchet derivative of the cubic in an arbitrary direction. -/
theorem poly_deriv (z u : Plane) :
    fderiv ℝ (poly p) z u = dx p z * u 0 + dy p z * u 1 :=
  (line_slope (poly_smooth p z) u).unique (poly_line p z u)

private theorem poly_slope (z u v : Plane) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (poly p) (z + t • u) v)
      (form (6 * p.c * z 0 + p.a) (p.b - 3 * p.c * z 1) (p.d - 3 * p.c * z 0) u v) 0 := by
  have x := coord z u 0
  have y := coord z u 1
  have a := ((((((x.fun_pow 2).const_mul 3).sub ((y.fun_pow 2).const_mul (3 / 2))).const_mul
    p.c).add (x.const_mul p.a)).add (y.const_mul p.b)).add_const p.l
  have b := ((((x.const_mul (-3 * p.c)).fun_mul y).add (x.const_mul p.b)).add
    (y.const_mul p.d)).add_const p.m
  simp_rw [poly_deriv]
  convert! (a.mul_const (v 0)).add (b.mul_const (v 1)) using 1
  simp only [form, zero_smul, add_zero]
  norm_num
  ring

private theorem slope_zero {f : Plane → ℝ} (sm : ContDiffAt ℝ 2 f z) (u v : Plane) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • u) v) (hess f z u v) 0 := by
  have near : ContDiffAt ℝ 2 f (z + (0 : ℝ) • u) := by simpa
  simpa only [zero_smul, add_zero] using slope_deriv (x := z) (v := u) (t := 0) near v

/-- All ordered Hessian entries of the cubic. -/
theorem poly_hess (z u v : Plane) :
    hess (poly p) z u v =
      form (6 * p.c * z 0 + p.a) (p.b - 3 * p.c * z 1) (p.d - 3 * p.c * z 0) u v :=
  (slope_zero (poly_smooth p z) u v).unique (poly_slope p z u v)

private theorem norm_line (hz : z ≠ 0) (u : Plane) :
    HasDerivAt (fun t : ℝ => ‖z + t • u‖) (⟪z, u⟫ / ‖z‖) 0 := by
  have h := (along z u 0).norm_sq.sqrt (by simp [hz])
  simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at h
  convert! h using 1
  have nz := norm_ne_zero_iff.mpr hz
  field_simp

private theorem inv_line (hz : z ≠ 0) (u : Plane) :
    HasDerivAt (fun t : ℝ => 1 / ‖z + t • u‖) (-⟪z, u⟫ / ‖z‖ ^ 3) 0 := by
  have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div (norm_line hz u) (by simp [hz])
  convert! h using 1
  simp only [zero_smul, add_zero]
  have nz := norm_ne_zero_iff.mpr hz
  field_simp
  ring

/-- The derivative of the full model, with the positive radial contribution from the pit. -/
theorem model_deriv (hz : z ≠ 0) (u : Plane) :
    fderiv ℝ (model p) z u = fderiv ℝ (poly p) z u + ⟪z, u⟫ / ‖z‖ ^ 3 := by
  have h := (line_slope (poly_smooth p z) u).sub (inv_line hz u)
  rw [neg_div, sub_neg_eq_add] at h
  exact (line_slope (model_smooth p hz) u).unique h

private theorem radial_slope (hz : z ≠ 0) (u v : Plane) :
    HasDerivAt (fun t : ℝ => ⟪z + t • u, v⟫ / ‖z + t • u‖ ^ 3)
      (⟪u, v⟫ / ‖z‖ ^ 3 - 3 * ⟪z, u⟫ * ⟪z, v⟫ / ‖z‖ ^ 5) 0 := by
  have a := (along z u 0).inner ℝ (hasDerivAt_const 0 v)
  have b := (norm_line hz u).fun_pow 3
  convert! a.fun_div b (by simp [hz]) using 1
  simp only [zero_smul, add_zero, inner_zero_right, zero_add]
  have nz := norm_ne_zero_iff.mpr hz
  norm_num
  field_simp

/-- The Hessian of the full model, on any ordered pair of directions. -/
theorem model_hess (hz : z ≠ 0) (u v : Plane) :
    hess (model p) z u v = hess (poly p) z u v +
      (⟪u, v⟫ / ‖z‖ ^ 3 - 3 * ⟪z, u⟫ * ⟪z, v⟫ / ‖z‖ ^ 5) := by
  apply (slope_zero (model_smooth p hz) u v).unique
  apply ((slope_zero (poly_smooth p z) u v).add (radial_slope hz u v)).congr_of_eventuallyEq
  have near : ∀ᶠ t : ℝ in 𝓝 0, z + t • u ≠ 0 :=
    (along z u 0).continuousAt.eventually (eventually_ne_nhds (by simpa))
  filter_upwards [near] with t ht using model_deriv p ht v

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Cubic
