import Max.Hypotheses.PolyMax.Energy.Exact.Comparison
import Max.Hypotheses.PolyMax.Energy.Ratio

/-! # Exact distributional Laplacian of the field-to-potential ratio

Test the regularized comparison with a compactly supported function off
the sites. Green's identity moves the Laplacian in the correction onto
the test function, leaving only powers of the regularized ratio. The
integral of the correction is bounded, so its coefficient δ^(1/8) kills
it in the limit. This excludes any extra mass at field zeros.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology Laplacian MeasureTheory Ratio Exact
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {φ : Space → ℝ}

namespace Exact

omit [NeZero n] in
private theorem integral_power (hq : ∀ i, 0 < q i) {a : ℝ} (ha : 0 ≤ a) {b : Space → ℝ}
    (int : ∀ δ : ℝ, 0 < δ → Integrable (fun x => (approx p q δ x)^a * b x)) :
    Tendsto (fun m => ∫ x, (approx p q (approxStep m) x)^a * b x) atTop
      (𝓝 (∫ x, (ratio p q x)^a * b x)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun x => ‖(approx p q 1 x)^a * b x‖)
    (fun m => (int _ (approxStep_pos m)).aestronglyMeasurable) (int _ one_pos).norm ?_ ?_
  · intro m
    filter_upwards with x
    rw [norm_mul, norm_mul, Real.norm_of_nonneg
      (Real.rpow_nonneg (approx_pos p q (approxStep_pos m) x).le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (approx_pos p q one_pos x).le _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.rpow_le_rpow (approx_pos p q (approxStep_pos m) x).le _ ha
    exact Real.sqrt_le_sqrt (add_le_add_right (div_le_self zero_le_one (by simp)) _)
  filter_upwards with x using
    ((approx_limit hq p x).rpow_const (Or.inr ha)).mul tendsto_const_nhds

private theorem correction_integral (hq : ∀ i, 0 < q i) (h : ContDiff ℝ 2 φ)
    (comp : HasCompactSupport φ) (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    Tendsto (fun m => ∫ x, φ x * correction p q (approxStep m) x) atTop
      (𝓝 ((∫ x, (ratio p q x) ^ (3/4 : ℝ) * (Δ φ) x) +
          ∫ x, (ratio p q x) ^ (11/4 : ℝ) * φ x)) := by
  have sm {δ} (hδ : 0 < δ) (x) (hx : x ∈ tsupport φ) :=
    power_smooth (off x hx) (potential_pos hq (off x hx)).ne' hδ
  have int (δ) (hδ : 0 < δ) :
      Integrable (fun x => (approx p q δ x) ^ (11/4 : ℝ) * φ x) := by
    simp_rw [mul_comm _ (φ _)]
    exact integrable_test_mul comp h.continuous fun x hx =>
      (smooth (off x hx) (potential_pos hq (off x hx)).ne' hδ).continuousAt.rpow_const
        (Or.inr (by norm_num))
  have cong := (integral_power (p := p) hq (a := 3/4) (b := Δ φ) (by norm_num)
    (fun _ hδ => integrable_mul_laplacian h comp (fun x hx => (sm hδ x hx).continuousAt))).add
      (integral_power hq (by norm_num) int)
  apply cong.congr
  intro m
  have hδ := approxStep_pos m
  have eq (x) : φ x * correction p q (approxStep m) x =
      φ x * (Δ (power p q (approxStep m))) x +
        (approx p q (approxStep m) x) ^ (11/4 : ℝ) * φ x := by
    rw [correction, power, show (11/4 : ℝ) = 3/4 + ↑(2:ℕ) by norm_num,
      Real.rpow_add (approx_pos p q hδ x), Real.rpow_natCast]
    ring
  simp_rw [eq]
  rw [integral_add (integrable_test_mul comp h.continuous
    (fun x hx => laplacian_continuousAt (sm hδ x hx))) (int _ hδ), integral_test h comp (sm hδ)]
  rfl

private def adjusted (p : Fin n → Space) (q : Fin n → ℝ) (φ : Space → ℝ)
    (m : ℕ) (x : Space) : ℝ :=
  φ x * (Δ (approx p q (approxStep m))) x -
    16 * approxStep m ^ (1/8 : ℝ) * (φ x * correction p q (approxStep m) x)

private theorem int_correction (hq : ∀ i, 0 < q i) (h : ContDiff ℝ 2 φ)
    (comp : HasCompactSupport φ) (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) (m : ℕ) :
    Integrable (fun x => 16 * approxStep m ^ (1/8 : ℝ) *
      (φ x * correction p q (approxStep m) x)) := by
  apply Integrable.const_mul
  apply integrable_test_mul comp h.continuous
  intro x hx
  have hv := (potential_pos hq (off x hx)).ne'
  have f := smooth (off x hx) hv (approxStep_pos m)
  have g := power_smooth (off x hx) hv (approxStep_pos m)
  exact (laplacian_continuousAt g).add (g.continuousAt.mul (f.continuousAt.pow 2))

private theorem adjusted_limit (hq : ∀ i, 0 < q i) (h : ContDiff ℝ 2 φ)
    (comp : HasCompactSupport φ) (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    Tendsto (fun m => ∫ x, adjusted p q φ m x) atTop
      (𝓝 (∫ x, ratio p q x * (Δ φ) x)) := by
  have van := (approxStep_limit.rpow_const_nhds_zero (show (0:ℝ) < 1/8 by norm_num)).const_mul 16
  have conv := (approx_integral hq h comp off).sub
    (van.mul (correction_integral hq h comp off))
  simp only [mul_zero, zero_mul, sub_zero] at conv
  apply conv.congr
  intro m
  have sm (x) (hx : x ∈ tsupport φ) :=
    smooth (off x hx) (potential_pos hq (off x hx)).ne' (approxStep_pos m)
  unfold adjusted
  rw [integral_sub (approx_test_integrable hq h comp off m) (int_correction hq h comp off m),
    integral_const_mul, integral_test h comp sm]

private theorem upper {f : Space → ℝ} (int : Integrable f) :
    ENNReal.ofReal (∫ x, f x) ≤ ∫⁻ x, ENNReal.ofReal (f x) := by
  have le := integral_mono int int.pos_part fun _ => le_max_left _ _
  refine (ENNReal.ofReal_le_ofReal le).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal int.pos_part
    (Eventually.of_forall fun _ => le_max_right _ _)]
  simp [ENNReal.ofReal_max]

end Exact

/-- The distributional Laplacian has no additional mass on the equilibrium set. -/
theorem ratio_test_eq (hq : ∀ i, 0 < q i) (smooth : ContDiff ℝ 2 φ)
    (compact : HasCompactSupport φ) (pos : ∀ x, 0 ≤ φ x)
    (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    (∫⁻ x, ENNReal.ofReal (if domain p q x then φ x * (ratio p q x *
      (defect p q x + ‖level p q x - (2 / Kelvin.potential p q x) • field p q x‖^2) / 2)
      else 0)) = ENNReal.ofReal (∫ x, ratio p q x * (Δ φ) x) := by
  refine le_antisymm (ratio_test_full hq smooth compact pos off) ?_
  apply le_of_tendsto' (ENNReal.tendsto_ofReal (adjusted_limit hq smooth compact off))
  intro m
  have int : Integrable (adjusted p q φ m) :=
    (approx_test_integrable hq smooth compact off m).sub (int_correction hq smooth compact off m)
  refine (upper int).trans (lintegral_mono ?_)
  intro x
  apply ENNReal.ofReal_le_ofReal
  by_cases hx : x ∈ tsupport φ
  · have away := off x hx
    have h := mul_le_mul_of_nonneg_left (comparison hq away (approxStep_pos m)) (pos x)
    unfold adjusted
    rw [mul_sub, mul_left_comm (φ x) (16 * _)] at h
    by_cases zero : field p q x = 0
    · simpa [domain, zero] using h
    rw [if_pos (show domain p q x from ⟨away, zero⟩),
      ← laplacian_ratio away zero (potential_pos hq away).ne']
    simpa [zero] using h
  simp [adjusted, image_eq_zero_of_notMem_tsupport hx]

end
end Max.Hypotheses.PolyMax.Energy
