import Navier.FreeSurface.PiecewiseCharge.TensorMoments
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Three stored values define the quadratic trajectory. Physical time uses
the original positive duration, independently of recorded floating clocks.
-/

namespace Navier.FreeSurface.PiecewiseCharge.TensorCell

open Polynomial Finset MeasureTheory
open Navier.Semantics.FreeSurfacePolynomial
open Navier.Semantics.FreeSurfacePolynomialDenotation
open PiecewisePolynomial

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

def interpolate {E : Type*} [AddCommGroup E] [Module ℚ E] (u0 y1 y2 : E) : Fin 3 → E :=
  ![u0, (-4 : ℚ) • u0+(9/2 : ℚ) • y1-(1/2 : ℚ) • y2,
    (3 : ℚ) • u0-(9/2 : ℚ) • y1+(3/2 : ℚ) • y2]

def realInterpolate {E : Type*} [AddCommGroup E] [Module ℝ E] (u0 y1 y2 : E) : Fin 3 → E :=
  ![u0, (-4 : ℝ) • u0+(9/2 : ℝ) • y1-(1/2 : ℝ) • y2,
    (3 : ℝ) • u0-(9/2 : ℝ) • y1+(3/2 : ℝ) • y2]

def powerValue {E : Type*} [AddCommGroup E] [Module ℝ E] (c : Fin 3 → E) (theta : ℝ) : E :=
  c 0+theta • c 1+theta^2 • c 2

def powerRate {E : Type*} [AddCommGroup E] [Module ℝ E] (D : ℝ)
    (c : Fin 3 → E) (theta : ℝ) : E := D⁻¹ • (c 1+(2*theta) • c 2)

theorem interpolation_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (u0 y1 y2 : E) :
    powerValue (realInterpolate u0 y1 y2) 0 = u0 := by simp [powerValue,realInterpolate]

theorem interpolation_third {E : Type*} [AddCommGroup E] [Module ℝ E] (u0 y1 y2 : E) :
    powerValue (realInterpolate u0 y1 y2) (1/3) = y1 := by
  change u0+(1/3 : ℝ) • ((-4 : ℝ) • u0+(9/2 : ℝ) • y1-(1/2 : ℝ) • y2)+
    (1/3 : ℝ)^2 • ((3 : ℝ) • u0-(9/2 : ℝ) • y1+(3/2 : ℝ) • y2) = y1
  module

theorem interpolation_one {E : Type*} [AddCommGroup E] [Module ℝ E] (u0 y1 y2 : E) :
    powerValue (realInterpolate u0 y1 y2) 1 = y2 := by
  change u0+(1 : ℝ) • ((-4 : ℝ) • u0+(9/2 : ℝ) • y1-(1/2 : ℝ) • y2)+
    (1 : ℝ)^2 • ((3 : ℝ) • u0-(9/2 : ℝ) • y1+(3/2 : ℝ) • y2) = y2
  module

theorem powerValue_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Fin 3 → E) (theta : ℝ) :
    HasDerivAt (powerValue c) (c 1+(2*theta) • c 2) theta := by
  change HasDerivAt (fun t : ℝ => c 0+t • c 1+t^2 • c 2) _ theta
  convert ((hasDerivAt_const theta (c 0)).add
    ((hasDerivAt_id theta).smul_const (c 1))).add
      (((hasDerivAt_id theta).pow 2).smul_const (c 2)) using 1
  · funext t
    rfl
  · simp

theorem physical_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Fin 3 → E) (start D t : ℝ) :
    HasDerivAt (fun s => powerValue c ((s-start)/D))
      (powerRate D c ((t-start)/D)) t := by
  have h := (powerValue_hasDerivAt c ((t-start)/D)).scomp t
    (((hasDerivAt_id t).sub_const start).div_const D)
  simpa [powerRate,div_eq_mul_inv,Function.comp_def] using h

/-- This retains actual residual values at the two stages; no collocation zero
is a constructor fact. c2 is the signed quadratic coefficient. -/
theorem stage_curvature_identity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : Fin 3 → E) (theta : ℝ) :
    powerValue c theta = ((3/2 : ℝ)*(1-theta)) • powerValue c (1/3) +
      ((3*theta-1)/2) • powerValue c 1 + ((theta-1/3)*(theta-1)) • c 2 := by
  unfold powerValue
  module

def pi2 : Polynomial ℚ := dense ![1/3,-4/3,1]

theorem pi2_square_moment : moment (pi2^2) = 2/135 := by
  rw [pow_two,pi2,dense_product_moment]
  norm_num [Fin.sum_univ_succ]

theorem powerValue_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : Fin 3 → E) (theta : ℝ) : powerValue c theta = ∑ i, theta^i.val • c i := by
  simp [powerValue,Fin.sum_univ_succ,add_assoc]

theorem inner_powerValue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c d : Fin 3 → E) (theta : ℝ) :
    inner ℝ (powerValue c theta) (powerValue d theta) =
      ∑ i, ∑ j, theta^(i.val+j.val)*inner ℝ (c i) (d j) := by
  rw [powerValue_sum,powerValue_sum]
  simp only [sum_inner,inner_sum,real_inner_smul_left,inner_smul_right,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [pow_add]
  ring

theorem power_pair_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c d : Fin 3 → E) :
    (∫ theta in (0 : ℝ)..1, inner ℝ (powerValue c theta) (powerValue d theta)) =
      ∑ i, ∑ j, inner ℝ (c i) (d j)/(i.val+j.val+1 : ℝ) := by
  simp_rw [inner_powerValue]
  have integrable (i j : Fin 3) : IntervalIntegrable
      (fun theta : ℝ => theta^(i.val+j.val)*inner ℝ (c i) (d j)) volume 0 1 := by
    exact (continuous_pow _ |>.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_mul_const,integral_pow]
      simp [div_eq_mul_inv,mul_comm]
    · intro j _; exact integrable i j
  · intro i _
    have hc : Continuous (fun theta : ℝ =>
        ∑ j : Fin 3, theta^(i.val+j.val)*inner ℝ (c i) (d j)) := by
      fun_prop
    exact hc.intervalIntegrable _ _

theorem power_square_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : Fin 3 → E) :
    (∫ theta in (0 : ℝ)..1, ‖powerValue c theta‖^2) =
      ∑ i, ∑ j, inner ℝ (c i) (c j)/(i.val+j.val+1 : ℝ) := by
  simpa only [real_inner_self_eq_norm_sq] using power_pair_integral c c

end
end Navier.FreeSurface.PiecewiseCharge.TensorCell
