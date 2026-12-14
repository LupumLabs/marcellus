import Navier.Analysis.ShearFourierDomain
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Kinetic energy and the signed streak detector

The readout removes the Wiener weight and includes the kinetic energy
factor in the Hilbert norm. The two conjugate detector coefficients then
recover the real part of the single positive-frequency streak.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Real
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Energy := lp (fun _ : K => Vec) 2

variable {T : ℝ}

private theorem readout_row_le (t : Icc (0 : ℝ) T) (x : Series T) (k : K) :
    ‖(√2)⁻¹ • coeff k x t‖ ≤ ‖x k‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by norm_num))
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans
    (((coeff k x).norm_coe_le_norm t).trans (coeff_le k x))

/-- Embed the unweighted coefficients at one instant into the kinetic energy space. -/
def readout (t : Icc (0 : ℝ) T) : Series T →ₗ[ℝ] Energy where
  toFun x := ⟨fun k => (√2)⁻¹ • coeff k x t,
    ((lp.memℓp x).of_exponent_ge (by norm_num : (1 : ENNReal) ≤ 2)).mono'
      (readout_row_le t x)⟩
  map_add' x y := by
    apply lp.ext
    funext k
    change (√2)⁻¹ • coeff k (x + y) t = (√2)⁻¹ • coeff k x t + (√2)⁻¹ • coeff k y t
    rw [map_add, ContinuousMap.add_apply, smul_add]
  map_smul' c x := by
    apply lp.ext
    funext k
    change (√2)⁻¹ • coeff k (c • x) t = c • (√2)⁻¹ • coeff k x t
    rw [map_smul, ContinuousMap.smul_apply, smul_comm]

theorem readout_apply (t : Icc (0 : ℝ) T) (x : Series T) (k : K) :
    readout t x k = (√2)⁻¹ • coeff k x t := rfl

theorem readout_inner (t : Icc (0 : ℝ) T) (x y : Series T) :
    ⟪readout t x, readout t y⟫_ℝ = (∑' k, ⟪coeff k x t, coeff k y t⟫_ℝ) / 2 := by
  rw [lp.inner_eq_tsum, ← tsum_div_const]
  apply tsum_congr
  intro k
  rw [readout_apply, readout_apply, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, inv_pow, sq_sqrt (by norm_num)]
  ring

theorem readout_sq (t : Icc (0 : ℝ) T) (x : Series T) :
    ‖readout t x‖ ^ 2 = (∑' k, ‖coeff k x t‖ ^ 2) / 2 := by
  rw [← real_inner_self_eq_norm_sq, readout_inner]
  simp only [real_inner_self_eq_norm_sq]

theorem readout_le (t : Icc (0 : ℝ) T) (x : Series T) : ‖readout t x‖ ≤ ‖x‖ := by
  rw [← tsum_norm x]
  apply (lp.hasSum_single (by norm_num) (readout t x)).norm_le_of_bounded
    (series_summable x).hasSum
  intro k
  rw [lp.norm_single (by norm_num)]
  exact readout_row_le t x k

theorem readout_continuous (x : Series T) : Continuous fun t => readout t x := by
  let f (k : K) (t : Icc (0 : ℝ) T) : Energy := lp.single 2 k (readout t x k)
  have hsum (t) : (∑' k, f k t) = readout t x :=
    (lp.hasSum_single (by norm_num) (readout t x)).tsum_eq
  simp_rw [← hsum]
  refine continuous_tsum (f := f) (fun k => ?_) (series_summable x) ?_
  · exact (lp.singleContinuousLinearMap ℝ (fun _ : K => Vec) 2 k).continuous.comp
      (continuous_const.smul (coeff k x).continuous)
  intro k t
  unfold f
  rw [lp.norm_single (by norm_num)]
  exact readout_row_le t x k

private theorem inner_streak (v : Vec) : ⟪v, !₂[1, 0, 0]⟫_ℝ = (v 0).re := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]

theorem readout_detector (t : Icc (0 : ℝ) T) (x y : Series T) (hx : Hermitian x)
    (hy : ∀ k : K, coeff k y t = if k = (1, 1) ∨ k = (-1, -1) then !₂[1, 0, 0] else 0) :
    ⟪readout t x, readout t y⟫_ℝ = (coeff (1, 1) x t 0).re := by
  rw [readout_inner, tsum_eq_sum (s := {(1, 1), (-1, -1)})]
  · rw [Finset.sum_insert (by decide), Finset.sum_singleton, hy, hy, if_pos (Or.inl rfl),
      if_pos (Or.inr rfl), inner_streak, inner_streak,
      show ((-1, -1) : K) = -(1, 1) from rfl, ← hx.coeff_apply, reflect_apply]
    simp
  · intro k hk
    rw [hy, if_neg (by simpa using hk), inner_zero_right]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.readout_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.readout_inner

/-- info: 'Navier.Shear.Nonlinear.Fourier.readout_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.readout_sq

/-- info: 'Navier.Shear.Nonlinear.Fourier.readout_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.readout_le

/-- info: 'Navier.Shear.Nonlinear.Fourier.readout_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.readout_continuous

/-- info: 'Navier.Shear.Nonlinear.Fourier.readout_detector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.readout_detector
