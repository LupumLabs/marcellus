import Navier.FreeSurfaceResponseCurl.Transport.Balance
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The Cartesian curl of the unprojected nonlinear momentum direction. -/

namespace Navier.FreeSurfaceResponseCurl.Transport

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization Stretching
open scoped BigOperators ContDiff Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The instantaneous Cartesian acceleration `−(v · ∇)v`. -/
def convectiveAcceleration (v : SlabVelocity) (z : ℝ) (x : Horizontal) (i : Fin 3) : ℝ :=
  -∑ j, v z x j * cartesianGradient v z x i j

theorem acceleration_smooth {v : SlabVelocity} (smooth : SmoothVelocity v) :
    SmoothVelocity (convectiveAcceleration v) := by
  intro i
  unfold packed convectiveAcceleration
  exact (ContDiff.sum (fun j _ => (smooth j).mul (gradient_smooth smooth i j))).neg

private theorem packed_gradient_eq {v : SlabVelocity} (smooth : SmoothVelocity v) (i j : Fin 3) :
    packed (fun z x => cartesianGradient v z x i j) =
      coordinateDerivative (packed fun z x => v z x i) j := by
  simp_rw [gradient_eq_derivative _ _ _ _ _ ((smooth i).differentiable (by simp))]
  exact packed_derivative _ _

private theorem coordinateDerivative_commute {f : SlabPoint → ℝ} (smooth : ContDiff ℝ ∞ f)
    (j k : Fin 3) (q : SlabPoint) :
    coordinateDerivative (coordinateDerivative f j) k q =
      coordinateDerivative (coordinateDerivative f k) j q := by
  have diff : DifferentiableAt ℝ (fderiv ℝ f) q :=
    ((smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) q
  have app (a b : Fin 3) : coordinateDerivative (coordinateDerivative f a) b q =
      fderiv ℝ (fderiv ℝ f) q (axisVector b) (axisVector a) := by
    unfold coordinateDerivative
    rw [fderiv_clm_apply diff (differentiableAt_const (axisVector a))]
    simp
  have symm := (smooth.contDiffAt (x := q)).isSymmSndFDerivAt
    (show minSmoothness ℝ 2 ≤ ∞ by
      simp
      exact WithTop.coe_le_coe.mpr le_top)
  rw [app, app]
  exact symm (axisVector k) (axisVector j)

private def secondPartial (v : SlabVelocity) (z : ℝ) (x : Horizontal) (i j k : Fin 3) : ℝ :=
  coordinateDerivative (coordinateDerivative (packed fun z x => v z x i) j) k (position z x)

private theorem acceleration_gradient {v : SlabVelocity} (smooth : SmoothVelocity v)
    (z : ℝ) (x : Horizontal) (i k : Fin 3) :
    cartesianGradient (convectiveAcceleration v) z x i k =
      -∑ j, (cartesianGradient v z x j k * cartesianGradient v z x i j +
        v z x j * secondPartial v z x i j k) := by
  let q := position z x
  let field (j : Fin 3) := packed (fun z x => v z x j)
  let grad (j : Fin 3) := packed (fun z x => cartesianGradient v z x i j)
  have u (j : Fin 3) := coordinateDerivative_hasDerivAt ((smooth j).differentiable (by simp)) k q
  have g (j : Fin 3) := coordinateDerivative_hasDerivAt ((gradient_smooth smooth i j).differentiable (by simp)) k q
  have mulRule (j : Fin 3) := (u j).mul (g j)
  have sum := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => mulRule j)).neg
  have actual := coordinateDerivative_hasDerivAt (((acceleration_smooth smooth) i).differentiable (by simp)) k q
  have unique := actual.unique sum
  rw [gradient_eq_derivative _ _ _ _ _ (((acceleration_smooth smooth) i).differentiable (by simp))]
  change coordinateDerivative (packed fun z x => convectiveAcceleration v z x i) k q = _
  rw [unique]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change coordinateDerivative (field j) k q * grad j (q + (0 : ℝ) • axisVector k) +
      field j (q + (0 : ℝ) • axisVector k) * coordinateDerivative (grad j) k q = _
  rw [zero_smul, add_zero]
  dsimp only [field, grad, q, secondPartial]
  simp only [packed_position, packed_gradient_eq smooth]
  exact congrArg (fun first => first * cartesianGradient v z x i j +
    v z x j * secondPartial v z x i j k)
    (gradient_eq_derivative v j k z x ((smooth j).differentiable (by simp))).symm

private theorem curl_gradient {v : SlabVelocity} (smooth : SmoothVelocity v)
    (z : ℝ) (x : Horizontal) (i k : Fin 3) : cartesianGradient (cartesianCurl v) z x i k =
      curlEntry (fun a b => secondPartial v z x a b k) i := by
  let q := position z x
  let grad (a b : Fin 3) := packed (fun z x => cartesianGradient v z x a b)
  let spin (a b c d : Fin 3) : SlabVelocity := fun z x _ =>
    cartesianGradient v z x a b - cartesianGradient v z x c d
  have pair (a b c d l : Fin 3) : cartesianGradient (spin a b c d) z x l k =
      secondPartial v z x a b k - secondPartial v z x c d k := by
    have smoothSpin : Differentiable ℝ (packed fun z x => spin a b c d z x l) :=
      ((gradient_smooth smooth a b).sub (gradient_smooth smooth c d)).differentiable (by simp)
    have actual := coordinateDerivative_hasDerivAt smoothSpin k q
    have has (a b : Fin 3) := coordinateDerivative_hasDerivAt
      ((gradient_smooth smooth a b).differentiable (by simp)) k q
    have unique := actual.unique ((has a b).sub (has c d))
    rw [gradient_eq_derivative _ _ _ _ _ smoothSpin]
    change coordinateDerivative (packed fun z x => spin a b c d z x l) k q = _
    rw [unique]
    change coordinateDerivative (grad a b) k q - coordinateDerivative (grad c d) k q = _
    simp only [grad, q, packed_gradient_eq smooth, secondPartial]
  have curl : cartesianCurl v = fun z x => curlEntry (cartesianGradient v z x) := rfl
  rw [curl]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact pair 2 1 1 2 0
  · exact pair 0 2 2 0 1
  · exact pair 1 0 0 1 2

private theorem convective_curl_algebra (u : Fin 3 → ℝ) (g : Fin 3 → Fin 3 → ℝ)
    (d : Fin 3 → Fin 3 → Fin 3 → ℝ) (commute : ∀ a b c, d a b c = d a c b) (i : Fin 3) :
    curlEntry (fun a b => -∑ j, (g j b * g a j + u j * d a j b)) i =
      (∑ j, (g i j * curlEntry g j - curlEntry (fun a b => d a b j) i * u j)) -
        (∑ j, g j j) * curlEntry g i := by
  have mixed01 (a : Fin 3) := commute a 0 1
  have mixed02 (a : Fin 3) := commute a 0 2
  have mixed12 (a : Fin 3) := commute a 1 2
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    simp only [curlEntry, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mixed01, mixed02, mixed12] <;> ring

/-- The vorticity direction is the curl of the actual convective acceleration
of the divergence-free finite slab field. -/
theorem physical_curl_convectiveAcceleration (p : Parameters) (w b : DepthPolynomials)
    (z : ℝ) (x : Horizontal) (i : Fin 3) :
    let v := physicalVelocity p w b
    cartesianCurl (convectiveAcceleration v) z x i = vorticityTendency v z x i := by
  intro v
  have smooth : SmoothVelocity v := physicalVelocity_smooth p w b
  have mixed (a j k : Fin 3) : secondPartial v z x a j k = secondPartial v z x a k j :=
    coordinateDerivative_commute (smooth a) j k (position z x)
  have algebra := convective_curl_algebra (v z x) (cartesianGradient v z x) (secondPartial v z x) mixed i
  have divergence : ∑ j, cartesianGradient v z x j j = 0 := physicalVelocity_divergence_zero p w b z x
  rw [divergence, zero_mul, sub_zero] at algebra
  change curlEntry (cartesianGradient (convectiveAcceleration v) z x) i = vorticityTendency v z x i
  have grad : cartesianGradient (convectiveAcceleration v) z x =
      fun a b => -∑ j, (cartesianGradient v z x j b * cartesianGradient v z x a j +
        v z x j * secondPartial v z x a j b) := by
    funext a b
    exact acceleration_gradient smooth z x a b
  rw [grad]
  simp only [vorticityTendency, curl_gradient smooth]
  exact algebra

/-- Fixed-slab mean enstrophy paired with the curl of nonlinear momentum. -/
theorem physical_column_momentum_transport_balance (p : Parameters) (w b : DepthPolynomials) :
    let v := physicalVelocity p w b
    columnMean p (fun z x => ∑ i, cartesianCurl v z x i * cartesianCurl (convectiveAcceleration v) z x i) =
      columnMean p (stretchingDensity v) -
        (areaFlux p v 0 - areaFlux p v (-p.physical.1.depth)) / p.physical.1.depth := by
  dsimp only
  simp only [physical_curl_convectiveAcceleration]
  exact physical_column_transport_balance p w b

theorem add_scaled_smooth {v a : SlabVelocity} (sv : SmoothVelocity v) (sa : SmoothVelocity a)
    (tau : ℝ) : SmoothVelocity (fun z x i => v z x i + tau * a z x i) := by
  intro i
  exact (sv i).add (contDiff_const.mul (sa i))

theorem curl_add_scaled {v a : SlabVelocity} (sv : SmoothVelocity v) (sa : SmoothVelocity a)
    (tau : ℝ) (z : ℝ) (x : Horizontal) (i : Fin 3) :
    cartesianCurl (fun z x i => v z x i + tau * a z x i) z x i =
      cartesianCurl v z x i + tau * cartesianCurl a z x i := by
  let step : SlabVelocity := fun z x i => v z x i + tau * a z x i
  have ss := add_scaled_smooth sv sa tau
  have grad : cartesianGradient step z x =
      fun j k => cartesianGradient v z x j k + tau * cartesianGradient a z x j k := by
    funext j k
    have dv := (sv j).differentiable (by simp)
    have da := (sa j).differentiable (by simp)
    have ds := (ss j).differentiable (by simp)
    rw [gradient_eq_derivative step j k z x ds, gradient_eq_derivative v j k z x dv,
      gradient_eq_derivative a j k z x da]
    let q := position z x
    have actual := coordinateDerivative_hasDerivAt ds k q
    exact actual.unique ((coordinateDerivative_hasDerivAt dv k q).add
      ((coordinateDerivative_hasDerivAt da k q).const_mul tau))
  change curlEntry (cartesianGradient step z x) i =
    curlEntry (cartesianGradient v z x) i + tau * curlEntry (cartesianGradient a z x) i
  rw [grad]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    simp only [curlEntry, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> ring

theorem columnMean_const_mul (p : Parameters) (a : ℝ) (f : SlabScalar) :
    columnMean p (fun z x => a * f z x) = a * columnMean p f := by
  have area (z : ℝ) : normalizedMean p (fun x => a * f z x) = a * normalizedMean p (f z) :=
    patchMean_smul a (fun y => f z (p.fundamental⁻¹ • y))
  simp only [columnMean, area, intervalIntegral.integral_const_mul]
  ring

/-- Exact difference quotient for the affine unprojected convective snapshot.
The linear term is the instantaneous rate and the correction is quadratic in
the curl of the frozen acceleration. -/
theorem physical_column_enstrophy_snapshot_quotient (p : Parameters) (w b : DepthPolynomials)
    (tau : ℝ) (nonzero : tau ≠ 0) :
    let v := physicalVelocity p w b
    let a := convectiveAcceleration v
    let step : SlabVelocity := fun z x i => v z x i + tau * a z x i
    (columnMean p (enstrophyDensity step) - columnMean p (enstrophyDensity v)) / tau =
      columnMean p (transportDensity v) + tau * columnMean p (enstrophyDensity a) := by
  intro v a step
  have sv : SmoothVelocity v := physicalVelocity_smooth p w b
  have sa : SmoothVelocity a := acceleration_smooth sv
  have ss : SmoothVelocity step := add_scaled_smooth sv sa tau
  have direction (z : ℝ) (x : Horizontal) (i : Fin 3) :
      vorticityTendency v z x i = cartesianCurl a z x i :=
    (physical_curl_convectiveAcceleration p w b z x i).symm
  have cT : Continuous (packed (transportDensity v)) := by
    change Continuous (fun q : SlabPoint => ∑ i, packed (fun z x => cartesianCurl v z x i) q *
      packed (fun z x => vorticityTendency v z x i) q)
    simp only [packed, direction]
    exact continuous_finsetSum _ (fun i _ => (curl_smooth sv i).continuous.mul (curl_smooth sa i).continuous)
  have cLinear : Continuous (packed fun z x => tau * transportDensity v z x) := cT.const_mul tau
  have cQuadratic : Continuous (packed fun z x => -(tau ^ 2) * enstrophyDensity a z x) :=
    (enstrophy_smooth sa).continuous.const_mul _
  have density : (fun z x => enstrophyDensity step z x - enstrophyDensity v z x) =
      (fun z x => tau * transportDensity v z x - (-(tau ^ 2) * enstrophyDensity a z x)) := by
    funext z x
    simp only [enstrophyDensity, step, curl_add_scaled sv sa, transportDensity, direction, Fin.sum_univ_three]
    ring
  rw [← columnMean_sub p (enstrophy_smooth ss).continuous (enstrophy_smooth sv).continuous,
    density, columnMean_sub p cLinear cQuadratic, columnMean_const_mul, columnMean_const_mul]
  apply (div_eq_iff nonzero).2
  ring

end
end Navier.FreeSurfaceResponseCurl.Transport
