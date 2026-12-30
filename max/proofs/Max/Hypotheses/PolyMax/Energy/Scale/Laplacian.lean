import Max.Hypotheses.PolyMax.Energy.Scale.Profile
import Max.Hypotheses.PolyMax.Energy.Scale.Variance

/-! # Two Laplacians and a nonnegative comparison remainder -/

namespace Max.Hypotheses.PolyMax.Energy.Scale

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {R : ℝ}

variable [NeZero n]

theorem laplacian_W (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    (Δ (W p q)) x / W p q x =
      3 * (moment 5 p q x / moment 3 p q x - ‖axis 3 p q x‖^2) +
      3/4 * ‖axis 3 p q x - axis 1 p q x‖^2 := by
  have e : W p q =ᶠ[𝓝 x] profile (1/2) (-1/2) p q :=
    (off_near away).mono fun _ a => profile_W pos a
  rw [(InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds, e.eq_of_nhds, profile_laplacian _ _ pos away,
    slope, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem laplacian_W_nonneg (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    0 ≤ (Δ (W p q)) x := by
  rw [← zero_mul (W p q x), ← le_div_iff₀ (W_pos pos away)]
  rw [laplacian_W pos away]
  have := sub_nonneg.mpr (axis_sq_le 3 pos away)
  exact add_nonneg (mul_nonneg (by norm_num) this) (by positivity)

theorem laplacian_U (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    (Δ (U p q)) x / U p q x =
      3/4 * ((Δ (W p q)) x / W p q x -
        (moment 5 p q x / moment 3 p q x - ‖axis 1 p q x‖^2)) := by
  have e : U p q =ᶠ[𝓝 x] profile (1/4) (-3/4) p q :=
    (off_near away).mono fun _ a => profile_U pos a
  rw [(InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds, e.eq_of_nhds, profile_laplacian _ _ pos away,
    laplacian_W pos away, slope, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- An integrable upper source is enough, even when the Laplacian of
the weight is negative. -/
theorem source_le (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i) :
    √‖field p q x‖ * (Δ (U p q)) x ≤ 3/4 * (Δ (W p q)) x := by
  have b : (Δ (U p q)) x / U p q x ≤ 3/4 * ((Δ (W p q)) x / W p q x) := by
    rw [laplacian_U pos away]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sub_nonneg.mpr (axis_one_sq_le pos away)))
      (by norm_num)
  have w := W_pos pos away
  have l := laplacian_W_nonneg pos away
  rw [div_le_iff₀ (U_pos pos away)] at b
  refine (mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg _)).trans ?_
  rw [mul_comm _ (U p q x), ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (root_le pos away) (by positivity)).trans_eq ?_
  field_simp

end
end Max.Hypotheses.PolyMax.Energy.Scale
