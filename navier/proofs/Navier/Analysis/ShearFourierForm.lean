import Navier.Analysis.ShearFourierFormSpace

/-!
# The three-dimensional linear form on finite-dissipation fields

The diagonal pairing uses dissipation of both arguments. The two shifts
only need dissipation of the test field and energy of the translated
input. This defines the bilinear form directly by an absolutely
convergent sum without assuming that the Laplacian is square summable.
-/

namespace Navier.Shear.Nonlinear.Fourier

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

private abbrev up : Wave := (0, 0, 1)

private theorem rate_bound (x : Form) (l : Wave) :
    ‖linearRate x.val l‖ ≤ weight l * ‖x.val l‖ +
      (6 * |(l.1 : ℝ)| + 6) * (‖x.val (l - up)‖ + ‖x.val (l + up)‖) := by
  have hv : ‖x.val (l - up) 2 + x.val (l + up) 2‖ ≤ ‖x.val (l - up)‖ + ‖x.val (l + up)‖ :=
    (norm_add_le _ _).trans (add_le_add (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _))
  unfold linearRate
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (weight_nonneg _), norm_smul, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), Real.norm_eq_abs, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), PiLp.norm_single, add_mul, ← add_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (norm_sub_le _ _) (by positivity))) (mul_le_mul_of_nonneg_left hv (by norm_num))

private theorem mixed_bound (a u v w : ℝ) (hw : a^2 ≤ w) :
    (6 * |a| + 6) * u * v ≤ 3 * (w * u^2 + u^2 + 2 * v^2) := by
  have h := sq_nonneg (|a| * u - v)
  rw [sub_sq, mul_pow, sq_abs] at h
  linarith only [h, sq_nonneg (u - v), mul_le_mul_of_nonneg_right hw (sq_nonneg u)]

private theorem total_bound {r a u v m p w : ℝ} (hw : 0 ≤ w) (ha : a^2 ≤ w)
    (h : |r| ≤ u * (w * v + (6 * |a| + 6) * (m + p))) :
    |r| / 2 ≤ w * v^2 + w * u^2 + 6 * (w * u^2 + u^2 + (m^2 + p^2)) := by
  linarith only [h, mixed_bound a u m w ha, mixed_bound a u p w ha, abs_nonneg r,
    mul_nonneg hw (sq_nonneg (v - u)), mul_nonneg hw (sq_nonneg v), mul_nonneg hw (sq_nonneg u)]

private def entry (x y : Form) (l : Wave) : ℝ := ⟪y.val l, linearRate x.val l⟫_ℝ / 2

private def major (x y : Form) (l : Wave) : ℝ :=
  weight l * ‖x.val l‖^2 + weight l * ‖y.val l‖^2 +
    6 * (weight l * ‖y.val l‖^2 + ‖y.val l‖^2 + (‖x.val (l - up)‖^2 + ‖x.val (l + up)‖^2))

private theorem translated (x : Form) (e : Wave ≃ Wave) :
    Summable fun l => ‖x.val (e l)‖^2 :=
  e.summable_iff.mpr (form_energy x)

private theorem major_summable (x y : Form) : Summable (major x y) := by
  unfold major
  apply Summable.add
  · exact (form_diss x).add (form_diss y)
  apply Summable.mul_left
  apply Summable.add
  · exact (form_diss y).add (form_energy y)
  apply Summable.add
  · exact translated x (Equiv.subRight up)
  · exact translated x (Equiv.addRight up)

private theorem entry_le (x y : Form) (l : Wave) : ‖entry x y l‖ ≤ major x y l := by
  have ha : (l.1 : ℝ)^2 ≤ weight l := by
    unfold weight
    linarith [sq_nonneg (l.2.1 : ℝ), sq_nonneg (l.2.2 : ℝ)]
  rw [entry, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact total_bound (u := ‖y.val l‖) (m := ‖x.val (l - up)‖) (p := ‖x.val (l + up)‖)
    (v := ‖x.val l‖) (weight_nonneg l) ha
    ((abs_real_inner_le_norm (y.val l) (linearRate x.val l)).trans
      (mul_le_mul_of_nonneg_left (rate_bound x l) (norm_nonneg _)))

private theorem entry_summable (x y : Form) : Summable (entry x y) :=
  (major_summable x y).of_norm_bounded (entry_le x y)

private theorem single_add (a b : ℂ) :
    (EuclideanSpace.single 0 (a + b) : Vec) =
      EuclideanSpace.single 0 a + EuclideanSpace.single 0 b :=
  PiLp.single_add _ _

private theorem single_smul (c : ℝ) (a : ℂ) :
    (EuclideanSpace.single 0 (c • a) : Vec) = c • EuclideanSpace.single 0 a := by
  ext i
  by_cases hi : i = 0 <;> simp [hi]

private theorem rate_add (x y : Form) (l : Wave) :
    linearRate (x + y).val l = linearRate x.val l + linearRate y.val l := by
  simp only [linearRate, Submodule.coe_add, Pi.add_apply, PiLp.add_apply, add_sub_add_comm,
    smul_add]
  rw [add_add_add_comm (x.val _ 2), single_add, smul_add]
  abel

private theorem rate_smul (c : ℝ) (x : Form) (l : Wave) :
    linearRate (c • x).val l = c • linearRate x.val l := by
  simp only [linearRate, Submodule.coe_smul_of_tower, Pi.smul_apply, PiLp.smul_apply,
    smul_sub, ← smul_add, single_smul]
  simp only [smul_comm c]

def diffusion : Form →ₗ[ℝ] Form →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑' l, entry x y l)
    (by
      intro x y z
      rw [← (entry_summable x z).tsum_add (entry_summable y z)]
      exact tsum_congr fun l => by rw [entry, rate_add, inner_add_right, add_div]; rfl)
    (by
      intro c x y
      rw [smul_eq_mul, ← tsum_mul_left]
      exact tsum_congr fun l => by rw [entry, rate_smul, real_inner_smul_right, mul_div_assoc]; rfl)
    (by
      intro x y z
      rw [← (entry_summable x y).tsum_add (entry_summable x z)]
      exact tsum_congr fun l => by
        simp only [entry, Submodule.coe_add, Pi.add_apply, inner_add_left, add_div])
    (by
      intro c x y
      rw [smul_eq_mul, ← tsum_mul_left]
      exact tsum_congr fun l => by
        simp only [entry, Submodule.coe_smul_of_tower, Pi.smul_apply, real_inner_smul_left,
          mul_div_assoc])

theorem diffusion_sum (x y : Form) :
    HasSum (fun l => ⟪y.val l, linearRate x.val l⟫_ℝ / 2) (diffusion x y) :=
  (entry_summable x y).hasSum

theorem diffusion_self (x : Form) : diffusion x x = production x.val := by
  have h := (linearRate_sum x.val (form_energy x) (form_diss x)).div_const 2
  exact (diffusion_sum x x).unique h |>.trans (by ring)

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.diffusion_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.diffusion_sum

/-- info: 'Navier.Shear.Nonlinear.Fourier.diffusion_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.diffusion_self
