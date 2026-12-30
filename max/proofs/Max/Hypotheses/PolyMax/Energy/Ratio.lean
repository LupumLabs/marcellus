import Max.Hypotheses.PolyMax.Energy.Ratio.Smooth
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Testing the ratio inequality through equilibrium sets

With positive strengths the potential stays positive away from the sites.
Use √(ρ² + δ) to integrate by parts across arbitrary sets of field zeros.
Fatou's lemma retains the full nonnegative classical Laplacian on the
regular domain. Any extra contribution at field zeros is allowed.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology Laplacian MeasureTheory Ratio
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {φ : Space → ℝ}

namespace Ratio

def approxStep (m : ℕ) : ℝ := 1 / ((m:ℝ) + 1)

theorem approxStep_pos (m : ℕ) : 0 < approxStep m := by unfold approxStep; positivity

theorem approxStep_limit : Tendsto approxStep atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

omit [NeZero n] in
theorem approx_limit (hq : ∀ i, 0 < q i) (p : Fin n → Space) (x : Space) :
    Tendsto (fun m => approx p q (approxStep m) x) atTop (𝓝 (ratio p q x)) := by
  have h := (tendsto_const_nhds (x := ratio p q x ^ 2) |>.add approxStep_limit).sqrt
  simpa only [add_zero, Real.sqrt_sq (ratio_nonneg p hq x)] using! h

theorem approx_integral (hq : ∀ i, 0 < q i) (smoothφ : ContDiff ℝ 2 φ)
    (compact : HasCompactSupport φ) (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    Tendsto (fun m => ∫ x, approx p q (approxStep m) x * (Δ φ) x) atTop
      (𝓝 (∫ x, ratio p q x * (Δ φ) x)) := by
  have int {δ : ℝ} (hδ : 0 < δ) : Integrable (fun x => approx p q δ x * (Δ φ) x) :=
    integrable_mul_laplacian smoothφ compact fun _ hx =>
      (smooth (off _ hx) (potential_pos hq (off _ hx)).ne' hδ).continuousAt
  refine tendsto_integral_of_dominated_convergence
    (fun x => ‖approx p q 1 x * (Δ φ) x‖) (fun m => (int (approxStep_pos m)).aestronglyMeasurable)
    (int one_pos).norm ?_ ?_
  · intro m
    filter_upwards with x
    rw [norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have le : approxStep m ≤ 1 := by
      unfold approxStep
      exact div_le_self zero_le_one (by simp)
    simp only [approx, Function.comp_apply, smoothNorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  filter_upwards with x using (approx_limit hq p x).mul tendsto_const_nhds

theorem approx_test_integrable (hq : ∀ i, 0 < q i) (smoothφ : ContDiff ℝ 2 φ)
    (compact : HasCompactSupport φ) (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) (m : ℕ) :
    Integrable (fun x => φ x * (Δ (approx p q (approxStep m))) x) :=
  integrable_test_mul compact smoothφ.continuous fun _ hx =>
    laplacian_continuousAt (smooth (off _ hx) (potential_pos hq (off _ hx)).ne' (approxStep_pos m))

private theorem test_nonneg (hq : ∀ i, 0 < q i) (pos : ∀ x, 0 ≤ φ x)
    (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) (m : ℕ) (x : Space) :
    0 ≤ φ x * (Δ (approx p q (approxStep m))) x := by
  by_cases hx : x ∈ tsupport φ
  · exact mul_nonneg (pos x) (laplacian_nonneg hq (off x hx) (approxStep_pos m))
  simp [image_eq_zero_of_notMem_tsupport hx]

private theorem integral_limit (hq : ∀ i, 0 < q i) (smoothφ : ContDiff ℝ 2 φ)
    (compact : HasCompactSupport φ) (pos : ∀ x, 0 ≤ φ x)
    (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    Tendsto (fun m => ∫⁻ x, ENNReal.ofReal (φ x * (Δ (approx p q (approxStep m))) x)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, ratio p q x * (Δ φ) x))) := by
  refine (ENNReal.tendsto_ofReal (approx_integral hq smoothφ compact off)).congr' ?_
  filter_upwards with m
  have sm (x) (hx : x ∈ tsupport φ) :=
    smooth (off x hx) (potential_pos hq (off x hx)).ne' (approxStep_pos m)
  rw [← integral_test smoothφ compact sm]
  apply ofReal_integral_eq_lintegral_ofReal (approx_test_integrable hq smoothφ compact off m)
  exact Eventually.of_forall (test_nonneg hq pos off m)

private theorem lower (hq : ∀ i, 0 < q i) (pos : ∀ x, 0 ≤ φ x) (x : Space)
    (ok : domain p q x) :
    ENNReal.ofReal (φ x * (Δ (ratio p q)) x) ≤
      liminf (fun m => ENNReal.ofReal (φ x * (Δ (approx p q (approxStep m))) x)) atTop := by
  have hv := potential_pos hq ok.1
  have hp : 0 < ratio p q x := div_pos (norm_pos_iff.mpr ok.2) hv
  have one : Tendsto (fun m => factor (approxStep m) (ratio p q x)) atTop (𝓝 1) := by
    simpa only [div_self hp.ne'] using!
      (tendsto_const_nhds (x := ratio p q x)).div (approx_limit hq p x) hp.ne'
  have conv : Tendsto (fun m => ENNReal.ofReal
      (φ x * (factor (approxStep m) (ratio p q x) * (Δ (ratio p q)) x))) atTop
      (𝓝 (ENNReal.ofReal (φ x * (Δ (ratio p q)) x))) := by
    apply ENNReal.tendsto_ofReal
    simpa only [one_mul] using (tendsto_const_nhds (x := φ x)).mul
      (one.mul (tendsto_const_nhds (x := (Δ (ratio p q)) x)))
  rw [← conv.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards with m using ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (laplacian_lower ok.1 ok.2 hv.ne' (approxStep_pos m)) (pos x))

end Ratio

/-- Distributional subharmonicity off the sites, including at field zeros. -/
theorem ratio_integral_nonneg (hq : ∀ i, 0 < q i) (smoothφ : ContDiff ℝ 2 φ)
    (compact : HasCompactSupport φ) (pos : ∀ x, 0 ≤ φ x)
    (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    0 ≤ ∫ x, ratio p q x * (Δ φ) x := by
  apply ge_of_tendsto' (approx_integral hq smoothφ compact off)
  intro m
  have sm (x) (hx : x ∈ tsupport φ) :=
    smooth (off x hx) (potential_pos hq (off x hx)).ne' (approxStep_pos m)
  rw [← integral_test smoothφ compact sm]
  exact integral_nonneg (test_nonneg hq pos off m)

/-- The full pointwise defect integrated through an arbitrary equilibrium set. -/
theorem ratio_test_full (hq : ∀ i, 0 < q i) (smooth : ContDiff ℝ 2 φ)
    (compact : HasCompactSupport φ) (pos : ∀ x, 0 ≤ φ x)
    (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    (∫⁻ x, ENNReal.ofReal (if domain p q x then φ x * (ratio p q x *
      (defect p q x + ‖level p q x - (2 / Kelvin.potential p q x) • field p q x‖^2) / 2)
      else 0)) ≤ ENNReal.ofReal (∫ x, ratio p q x * (Δ φ) x) := by
  let g (m : ℕ) (x : Space) := ENNReal.ofReal (φ x * (Δ (approx p q (approxStep m))) x)
  have meas (m) : AEMeasurable (g m) volume :=
    (approx_test_integrable hq smooth compact off m).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) meas).trans_eq
    (integral_limit hq smooth compact pos off).liminf_eq)
  apply lintegral_mono
  intro x
  dsimp only
  by_cases ok : domain p q x
  · rw [if_pos ok, ← laplacian_ratio ok.1 ok.2 (potential_pos hq ok.1).ne']
    exact lower hq pos x ok
  simp [ok]

/-- The curvature defect alone gives a lower bound on the distributional Laplacian. -/
theorem ratio_test (hq : ∀ i, 0 < q i) (smooth : ContDiff ℝ 2 φ)
    (compact : HasCompactSupport φ) (pos : ∀ x, 0 ≤ φ x)
    (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    (∫⁻ x, ENNReal.ofReal
      (if domain p q x then φ x * (ratio p q x * defect p q x / 2) else 0)) ≤
      ENNReal.ofReal (∫ x, ratio p q x * (Δ φ) x) := by
  refine le_trans (lintegral_mono ?_) (ratio_test_full hq smooth compact pos off)
  intro x
  dsimp only
  by_cases ok : domain p q x
  · rw [if_pos ok, if_pos ok, ← laplacian_ratio ok.1 ok.2 (potential_pos hq ok.1).ne']
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (ratio_defect_le_laplacian ok.1 ok.2 (potential_pos hq ok.1)) (pos x))
  simp [ok]

end
end Max.Hypotheses.PolyMax.Energy
