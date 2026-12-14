import Navier.FreeSurfaceResponseCurl.MovingWetStage.Enclosure

/-! Project the joint stage error into the endpoint metric. -/

namespace Navier.FreeSurfaceResponseCurl.WetRampTail

open MovingWetStage NonlinearWetStage ReciprocalGraph

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "Z" => EnergyState V H
local notation "X" => WeightedStages Z

theorem state_sub (metric : Metric V H) (x y : Z) :
    metric.state (x - y) = metric.state x - metric.state y := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [Metric.state]

/-- The kinetic and restoring comparisons act on the same joint vector. -/
structure MetricTransfer (source target : Metric V H) where
  velocity : ℝ
  height : ℝ
  velocity_nonnegative : 0 ≤ velocity
  height_nonnegative : 0 ≤ height
  velocity_le : ∀ v, ‖target.velocity v‖ ≤ velocity * ‖source.velocity v‖
  height_le : ∀ h, ‖target.height h‖ ≤ height * ‖source.height h‖

theorem MetricTransfer.joint {source target : Metric V H}
    (transfer : MetricTransfer source target) (z : Z) :
    ‖target.state z‖ ≤ max transfer.velocity transfer.height * ‖source.state z‖ := by
  let gain := max transfer.velocity transfer.height
  have gain_nonnegative : 0 ≤ gain := transfer.velocity_nonnegative.trans (le_max_left _ _)
  have v : ‖target.velocity z.fst‖ ≤ gain * ‖source.velocity z.fst‖ :=
    (transfer.velocity_le _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h : ‖target.height z.snd‖ ≤ gain * ‖source.height z.snd‖ :=
    (transfer.height_le _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg gain_nonnegative (norm_nonneg _))).mp
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖target.velocity z.fst‖ ^ 2 + ‖target.height z.snd‖ ^ 2 ≤
    gain ^ 2 * (‖source.velocity z.fst‖ ^ 2 + ‖source.height z.snd‖ ^ 2)
  rw [mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg gain_nonnegative (norm_nonneg _))).2 v)
    ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg gain_nonnegative (norm_nonneg _))).2 h)

/-- The last stage uses one joint ball radius. The inverse last-stage
weight appears only once when transferring it to a new metric. -/
theorem MetricTransfer.endpoint (σ : StageMetric V H) {target : Metric V H}
    (transfer : MetricTransfer σ.metric target) {x y : X} {radius : ℝ} (error : ‖x - y‖ ≤ radius) :
    ‖target.state (System.rawStages σ x 1 - System.rawStages σ y 1)‖ ≤
      max transfer.velocity transfer.height * (radius / σ.stageFactor 1) := by
  have gain_nonnegative : 0 ≤ max transfer.velocity transfer.height :=
    transfer.velocity_nonnegative.trans (le_max_left _ _)
  exact (transfer.joint _).trans (mul_le_mul_of_nonneg_left
    (by rw [state_sub]; exact System.endpoint_error σ error) gain_nonnegative)

/-- Separate component estimates alone allow both components to attain
their radii. In that case the maximum is smaller than the joint norm. -/
theorem separate_component_max_fails :
    ∃ z : EnergyState ℝ ℝ, ‖z.fst‖ ≤ 1 ∧ ‖z.snd‖ ≤ 1 ∧ max (1 : ℝ) 1 < ‖z‖ := by
  let z : EnergyState ℝ ℝ := WithLp.toLp 2 (1, 1)
  refine ⟨z, by simp [z], by simp [z], ?_⟩
  have square : ‖z‖ ^ 2 = 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; norm_num [z]
  rw [max_self]
  by_contra! bound
  have := (sq_le_sq₀ (norm_nonneg z) (zero_le_one' ℝ)).2 bound
  linarith only [square, this]

/-- The tail carries the upward-rounded joint bound to the next solve. -/
theorem le_dyadic_upper160 (radius : ℝ) :
    radius ≤ ⌈radius * (2 : ℝ) ^ 160⌉ / (2 : ℝ) ^ 160 :=
  (le_div_iff₀ (by positivity)).2 (Int.le_ceil _)

end
end Navier.FreeSurfaceResponseCurl.WetRampTail
