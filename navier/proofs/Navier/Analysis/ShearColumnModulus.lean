import Navier.Analysis.ShearColumnPhaseSmall
import Mathlib.Analysis.Complex.RealDeriv

/-!
# A phase-free certificate on the whole first vertical sector

Pair the total scalar with a rotated reverse detector. The rotation
restores drift in the generator. Only the mean enters the source
and the endpoint atom. The launch sees the full detector norm.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Set Complex MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {a b c d T t : ℝ} {f W : ℝ → Sector}

structure Detector (a b c T : ℝ) (W : ℝ → Sector) : Prop where
  state : ContinuousOn W (Icc 0 T)
  seed : W 0 = lp.single 2 1 1
  row : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt W v t ∧
    ∀ j : ℤ, v j = -((j : ℝ)^2) • W t j + advection a b c 0 (T-t) (W t) j

namespace Detector

def triangle (T : ℝ) (W : ℝ → Sector) :=
  6 * (Real.exp (-T) * ‖W T 0‖ + ∫ t in (0:ℝ)..T, Real.exp (-t) * ‖W t 0‖) +
    (Real.exp (-T) * ‖W T‖)^2 / 0.768

private def rotate (W : ℝ → Sector) (z : ℂ) (d t : ℝ) :=
  (z * exp (↑(d*t) * I)) • W t

private theorem rotated (h : Detector a b c T W) (z : ℂ) (d : ℝ) (ht : t ∈ Ioo 0 T) :
    ∃ v : Sector, HasDerivAt (rotate W z d) v t ∧
      ∀ j : ℤ, v j = -((j : ℝ)^2) • rotate W z d t j +
        advection a b c d (T-t) (rotate W z d t) j := by
  obtain ⟨v,hv,row⟩ := h.row t ht
  have dr := ((((hasDerivAt_id' t).const_mul d).ofReal_comp.mul_const I).cexp.const_mul z)
  refine ⟨_, dr.smul hv, fun j => ?_⟩
  simp only [rotate, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, row, advection, Complex.real_smul]
  push_cast
  ring

private theorem cancel (x y v w : Sector)
    (rx : ∀ j : ℤ, v j = -((j : ℝ)^2) • x j + advection a b c d t x j)
    (ry : ∀ j : ℤ, w j = ((j : ℝ)^2) • y j + advection a b c d t y j) :
    ⟪v,y⟫_ℝ + ⟪x,w⟫_ℝ = 0 := by
  have cross := ((advection_sum (x+y) a b c d t).sub
    (advection_sum x a b c d t)).sub (advection_sum y a b c d t)
  rw [sub_zero, sub_zero] at cross
  apply ((lp.hasSum_inner (𝕜 := ℝ) v y).add (lp.hasSum_inner (𝕜 := ℝ) x w)).unique
  refine cross.congr_fun fun j => ?_
  have add : advection a b c d t (x+y : Sector) j =
      advection a b c d t x j + advection a b c d t y j := by
    simp only [advection, lp.coeFn_add, Pi.add_apply]
    ring
  rw [add]
  simp only [lp.coeFn_add, Pi.add_apply, rx, ry, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm (y j) (advection _ _ _ _ _ x j)]
  ring

private theorem source_le (x : Sector) (t : ℝ) :
    ⟪x, sourceSector t⟫_ℝ ≤ 3 * (Real.exp (-t) * ‖x 0‖) := by
  rw [sourceSector, real_inner_smul_right, background, lp.inner_single_right]
  have bound := real_inner_le_norm (x 0) (-6 * I)
  rw [show ‖(-6 * I : ℂ)‖ = 6 by norm_num [norm_mul]] at bound
  linarith only [mul_le_mul_of_nonneg_left bound (Real.exp_pos (-t)).le]

theorem projection (h : Detector a b c T W) (flow : Evolution a b c d T f)
    (ht : 0 ≤ T) {z : ℂ} (hz : ‖z‖ = 1) :
    ⟪z,f T 1⟫_ℝ - 0.192 * ‖f 0‖^2 ≤ triangle T W := by
  let x := rotate W z d
  let y := reverseState T f
  have cx : ContinuousOn x (Icc 0 T) :=
    (show ContinuousOn (fun t : ℝ => z * exp (↑(d*t)*I)) (Icc 0 T) by fun_prop).smul h.state
  have cy : ContinuousOn y (Icc 0 T) := reverseState_cont flow.state
  have cs : ContinuousOn sourceSector (Icc 0 T) := by unfold sourceSector; fun_prop
  have norm (t : ℝ) : ‖x t 0‖ = ‖W t 0‖ := by
    simp [x, rotate, hz, Complex.norm_exp]
  have read := (cx.inner (𝕜 := ℝ) cs).intervalIntegrable_of_Icc (μ := volume) ht
  have pair := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (cx.inner (𝕜 := ℝ) cy)
    (f' := fun t => -⟪x t, sourceSector t⟫_ℝ) (by
      intro t ht
      obtain ⟨v,hv,rx⟩ := h.rotated z d ht
      obtain ⟨w,hw,ry⟩ := flow.reverse_row ht
      have sum := cancel (x t) (y t) v (w + sourceSector t) rx ry
      rw [inner_add_right] at sum
      exact (hv.inner ℝ hw).congr_deriv (by change ⟪x t,w⟫_ℝ + ⟪v,y t⟫_ℝ = _; linarith only [sum]))
    read.neg
  have ca : ContinuousOn (fun t => Real.exp (-t) * ‖W t 0‖) (Icc 0 T) :=
    (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp (-t)) (Icc 0 T)).mul
      (((lp.evalCLM ℝ (fun _ : ℤ => ℂ) 2 0).continuous.comp_continuousOn h.state).norm)
  have le := intervalIntegral.integral_mono_on ht read
    ((ca.intervalIntegrable_of_Icc (μ := volume) ht).const_mul 3)
    (fun t _ => (source_le (x t) t).trans_eq (by rw [norm]))
  rw [intervalIntegral.integral_const_mul] at le
  have first : x 0 = lp.single 2 1 z := by simp [x, rotate, h.seed, ← lp.single_smul]
  have last : y T = sourceSector T + (Real.exp (-T)/2) • f 0 := by
    simp [y, reverseState, sourceSector, smul_add, add_comm]
  rw [intervalIntegral.integral_neg, first, lp.inner_single_left, last, inner_add_right,
    real_inner_smul_right] at pair
  have init : y 0 1 = (1/2:ℝ) • f T 1 := by simp [y, reverseState, background]
  rw [init, real_inner_smul_right] at pair
  have atom := source_le (x T) T
  rw [norm] at atom
  have pass := real_inner_le_norm (x T) (f 0)
  rw [show ‖x T‖ = ‖W T‖ by simp [x, rotate, norm_smul, hz, Complex.norm_exp]] at pass
  unfold triangle
  norm_num only [div_eq_mul_inv, invOf_eq_inv] at pair ⊢
  linarith! only [pair, le, atom, mul_le_mul_of_nonneg_left pass (Real.exp_pos (-T)).le,
    sq_nonneg (Real.exp (-T)*‖W T‖ - 0.384*‖f 0‖)]

theorem modulus (h : Detector a b c T W) (flow : Evolution a b c d T f)
    (ht : 0 ≤ T) : ‖f T 1‖ - 0.192 * ‖f 0‖^2 ≤ triangle T W := by
  by_cases zero : f T 1 = 0
  · simpa [zero] using h.projection flow ht (z := 1) norm_one
  have pos := norm_pos_iff.mpr zero
  have unit : ‖‖f T 1‖⁻¹ • f T 1‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ pos.ne']
  have bound := h.projection flow ht unit
  rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ pos.ne', one_mul] at bound

end Detector
end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.projection

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.modulus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.modulus
