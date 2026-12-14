import Navier.Analysis.ShearColumnPair

/-!
#. Forcing of the detector and reflected diagonal

After using incompressibility to put the derivative on the output
wave, the two projections of each velocity coefficient are y+z and
y-z. They spend one common energy budget. No dissipation or reality
assumption is needed for this step.
-/

namespace Navier.Shear.Nonlinear.Column.Pair

set_option autoImplicit false
noncomputable section

variable {q y z v : Index → ℂ} {B : ℝ}

private theorem parallelogram (y z : Index → ℂ) (k : Index) :
    ‖y k + z k‖^2 + ‖y k - z k‖^2 = 2 * mass y z k := by
  simp only [mass, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

theorem conv_bound (hq : Summable fun k => ‖q k‖^2)
    (hv : Summable fun k => ‖v k‖^2) (j : Index) :
    Summable (fun k => v k * q (j - k)) ∧
      ‖∑' k, v k * q (j - k)‖^2 ≤ (∑' k, ‖v k‖^2) * ∑' k, ‖q k‖^2 := by
  have hs : HasSum (fun k => ‖q (j - k)‖^2) (∑' k, ‖q k‖^2) :=
    (Equiv.subLeft j).hasSum_iff.mpr hq.hasSum
  have hc : Summable (fun k => v k * q (j - k)) := by
    refine (hv.add hs.summable).of_norm_bounded fun k => ?_
    rw [norm_mul]
    linarith only [sq_nonneg (‖v k‖ - ‖q (j-k)‖), sq_nonneg ‖v k‖, sq_nonneg ‖q (j-k)‖]
  refine ⟨hc, le_of_tendsto_of_tendsto' (hc.hasSum.norm.pow 2)
    (Filter.Tendsto.mul hv.hasSum hs) fun s => ?_⟩
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq s (fun k => ‖v k‖) (fun k => ‖q (j-k)‖)

/-- Joint estimate on the two diagonal amplitudes, with no loss for
vanishing roll or scalar. The full scalar norm is at most one. -/
theorem drive (hb : 0 ≤ B) (hq : Summable fun k => ‖q k‖^2)
    (hv : Summable (mass y z)) (hE : (∑' k, ‖q k‖^2) ≤ 2)
    (hB : (∑' k, mass y z k) ≤ 2 * B^2) :
    ‖∑' k, (y k + z k) * q ((1,1) - k)‖ +
      ‖∑' k, (y k - z k) * q ((1,-1) - k)‖ ≤ 4 * B := by
  have hp : Summable fun k => ‖y k + z k‖^2 :=
    .of_nonneg_of_le (fun _ => sq_nonneg _) (fun k =>
      (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (parallelogram y z k)) (hv.mul_left 2)
  have hm : Summable fun k => ‖y k - z k‖^2 :=
    .of_nonneg_of_le (fun _ => sq_nonneg _) (fun k =>
      (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (parallelogram y z k)) (hv.mul_left 2)
  have eq : (∑' k, ‖y k + z k‖^2) + (∑' k, ‖y k - z k‖^2) = 2 * ∑' k, mass y z k := by
    rw [← hp.tsum_add hm, ← tsum_mul_left]
    exact tsum_congr (parallelogram y z)
  have bound := add_le_add (conv_bound hq (v := fun k => y k + z k) hp (1,1)).2
    (conv_bound hq (v := fun k => y k - z k) hm (1,-1)).2
  rw [← add_mul, eq] at bound
  have rhs := mul_le_mul (mul_le_mul_of_nonneg_left hB (show (0:ℝ) ≤ 2 by norm_num))
    hE (tsum_nonneg fun k => sq_nonneg ‖q k‖) (by positivity)
  have finish (x u : ℝ) (h : x^2 + u^2 ≤ 2 * (2 * B^2) * 2) : x + u ≤ 4 * B := by
    refine (Real.le_sqrt_of_sq_le ?_).trans_eq (Real.sqrt_sq (show 0 ≤ 4 * B by positivity))
    linarith only [h, sq_nonneg (x-u)]
  exact finish _ _ (bound.trans rhs)

end
end Navier.Shear.Nonlinear.Column.Pair

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.conv_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.conv_bound

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.drive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.drive
