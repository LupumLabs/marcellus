import Navier.Semantics.FreeSurfaceOpticalHeight

/-! Signed constants, zero error, seam crossing and physical-scale regressions.
These statements concern admitted spatial representatives, not time evolution,
pointwise slope inference from energy, or optical branch classification. -/

namespace Navier.Semantics.FreeSurfaceOpticalHeightRegressions

open Set MeasureTheory TractionCapBoundary TractionCapStationaryMoments
open FreeSurfaceOpticalHeight

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem constant_error_rms (L0 c : ℝ) : errorRMS L0 (fun _ => c) = |c| := by
  simp [errorRMS, Real.sqrt_sq_eq_abs]

theorem signed_constants_keep_same_rms (L0 c : ℝ) :
    errorRMS L0 (fun _ => -c) = errorRMS L0 (fun _ => c) := by
  rw [constant_error_rms, constant_error_rms, abs_neg]

theorem constant_periodic (L0 c : ℝ) : PeriodicPhysical L0 (fun _ => c) := by
  intro _i _X
  rfl

theorem constant_global_slope (c : ℝ) : LipschitzWith 0 (fun _ : Horizontal => c) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp

theorem constant_uniform_bound {L0 r : ℝ} (hL : 0 < L0) (hr : 0 < r)
    (hrmax : r ≤ Real.pi * L0) (c : ℝ) :
    |c| ≤ Real.sqrt (fundamentalArea L0) * |c| / (Real.sqrt Real.pi * r) := by
  have square_bound : (∫ _x : Point, c ^ 2 ∂area) ≤ |c| ^ 2 := by simp
  have bound := uniform_height_envelope hL hr hrmax (fun _ => c) 0
    (constant_global_slope c) (constant_periodic L0 c) (abs_nonneg c) square_bound (0 : Horizontal)
  simpa only [NNReal.coe_zero, zero_mul, zero_add] using bound

theorem zero_error_is_pointwise {L0 : ℝ} (hL : 0 < L0) (q : Horizontal → ℝ) (C : NNReal)
    (hq : LipschitzWith C q) (periodic : PeriodicPhysical L0 q)
    (zero_error : (∫ x, q (physicalPoint L0 x) ^ 2 ∂area) = 0) :
    ∀ X, |q X| = 0 := by
  intro X
  rw [zero_error_uniform hL q C hq periodic zero_error X, abs_zero]

theorem physical_diagonal_uses_euclidean_distance (L0 : ℝ) :
    ‖physicalPoint L0 (![1, 1] : Point)‖ ^ 2 = 2 * L0 ^ 2 := by
  simp [physicalPoint, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  ring

/-- A point in the disk about the right seam lies outside the original cell;
the averaging theorem still includes it through a translated integrand. -/
theorem translated_disk_crosses_right_seam :
    (WithLp.toLp 2 ![Real.pi + 1 / 2, 0] : Horizontal) ∈
        Metric.ball (WithLp.toLp 2 ![Real.pi, 0] : Horizontal) 1 ∧
      (WithLp.toLp 2 ![Real.pi + 1 / 2, 0] : Horizontal) ∉ physicalCell 1 := by
  constructor
  · rw [Metric.mem_ball, dist_eq_norm]
    have square : ‖(WithLp.toLp 2 ![Real.pi + 1 / 2, 0] : Horizontal) -
        (WithLp.toLp 2 ![Real.pi, 0] : Horizontal)‖ ^ 2 = 1 / 4 := by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg ((WithLp.toLp 2 ![Real.pi + 1 / 2, 0] : Horizontal) -
      (WithLp.toLp 2 ![Real.pi, 0] : Horizontal))]
  · intro h
    have coordinate := ((physicalCell_coordinates (by norm_num)
      (WithLp.toLp 2 ![Real.pi + 1 / 2, 0] : Horizontal)).mp h) 0
    change -Real.pi * 1 < Real.pi + 1 / 2 ∧ Real.pi + 1 / 2 ≤ Real.pi * 1 at coordinate
    linarith [coordinate.2]

theorem translated_constant_average_at_seam (c : ℝ) :
    diskAverage 1 1 (WithLp.toLp 2 ![Real.pi, 0] : Horizontal) (fun _ => c) = c := by
  rw [diskAverage, integral_mul_const]
  have mass := diskKernel_mass (R := 1) (by norm_num)
    (by linarith [Real.pi_gt_d6] : 1 ≤ Real.pi)
  norm_num only [div_self (by norm_num : (1 : ℝ) ≠ 0)]
  rw [mass, one_mul]

theorem translated_disk_area_at_seam :
    volume.real (Metric.ball (WithLp.toLp 2 ![Real.pi, 0] : Horizontal) 1) = Real.pi := by
  simpa only [one_pow, mul_one] using physical_disk_volume
    (WithLp.toLp 2 ![Real.pi, 0] : Horizontal) (by norm_num : (0 : ℝ) ≤ 1)

theorem zero_radius_has_zero_kernel_mass : (∫ x, diskKernel 0 x ∂area) = 0 := by
  simp [diskKernel]

theorem positive_radius_cannot_be_dropped :
    ¬ (|(1 : ℝ)| ≤ 0 + Real.sqrt (fundamentalArea 1) * 1 / (Real.sqrt Real.pi * 0)) := by
  norm_num

theorem physical_scale_five_preserves_relative_disk_coefficient :
    Real.sqrt (fundamentalArea 5) / (Real.sqrt Real.pi * (5 / 2)) =
      Real.sqrt (fundamentalArea 1) / (Real.sqrt Real.pi * (1 / 2)) := by
  have five := scaled_radius_coefficient (L0 := 5) (R := 1 / 2) (by norm_num)
  have one := scaled_radius_coefficient (L0 := 1) (R := 1 / 2) (by norm_num)
  norm_num at five one ⊢
  exact five.trans one.symm


theorem gradient_adapter_constant (c : ℝ) : LipschitzWith 0 (fun _ : Horizontal => c) := by
  apply lipschitz_of_gradient (fun _ => c) (fun _ => 0) 0
  · intro X
    simpa only [map_zero] using (hasFDerivAt_const c X :
      HasFDerivAt (fun _ : Horizontal => c) 0 X)
  · intro X
    simp

theorem negative_constant_average_stays_negative {c : ℝ} (hc : 0 < c) :
    diskAverage 1 1 (WithLp.toLp 2 ![Real.pi, 0] : Horizontal) (fun _ => -c) < 0 := by
  rw [translated_constant_average_at_seam]
  linarith

theorem maximum_admissible_disk_has_mass_one : (∫ x, diskKernel Real.pi x ∂area) = 1 :=
  diskKernel_mass Real.pi_pos le_rfl

theorem two_axis_seam_energy_invariant {L0 : ℝ} (hL : 0 < L0)
    (q : Horizontal → ℝ) (hc : Continuous q) (hp : PeriodicPhysical L0 q) :
    (∫ x, q ((WithLp.toLp 2 ![Real.pi * L0, Real.pi * L0] : Horizontal) +
      physicalPoint L0 x) ^ 2 ∂area) = ∫ x, q (physicalPoint L0 x) ^ 2 ∂area :=
  square_integral_translate hL.ne' q hc hp _

theorem zero_energy_with_admitted_slopes {L0 rho g : ℝ} (hL : 0 < L0)
    (rho_pos : 0 < rho) (gravity_pos : 0 < g)
    (eta zeta : Horizontal → ℝ) (P : NNReal)
    (eta_slope : LipschitzWith P eta) (zeta_slope : LipschitzWith P zeta)
    (eta_periodic : PeriodicPhysical L0 eta) (zeta_periodic : PeriodicPhysical L0 zeta)
    (coercivity : rho * g * (∫ x, (eta (physicalPoint L0 x) - zeta (physicalPoint L0 x)) ^ 2 ∂area) ≤ 0) :
    ∀ X, eta X = zeta X := by
  have nonneg : 0 ≤ ∫ x, (eta (physicalPoint L0 x) - zeta (physicalPoint L0 x)) ^ 2 ∂area :=
    integral_nonneg (fun _ => sq_nonneg _)
  have zero_error : (∫ x, (eta (physicalPoint L0 x) - zeta (physicalPoint L0 x)) ^ 2 ∂area) = 0 := by
    nlinarith [mul_pos rho_pos gravity_pos]
  intro X
  exact sub_eq_zero.mp (zero_error_uniform hL (fun X => eta X - zeta X) (P + P)
    (eta_slope.sub zeta_slope) (periodicPhysical_sub eta_periodic zeta_periodic) zero_error X)

end

end Navier.Semantics.FreeSurfaceOpticalHeightRegressions

-- BEGIN EXACT PUBLIC AXIOM GUARDS

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_error_rms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_error_rms

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.signed_constants_keep_same_rms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.signed_constants_keep_same_rms

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_periodic

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_global_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_global_slope

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.constant_uniform_bound

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.zero_error_is_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.zero_error_is_pointwise

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.physical_diagonal_uses_euclidean_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.physical_diagonal_uses_euclidean_distance

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.translated_disk_crosses_right_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.translated_disk_crosses_right_seam

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.translated_constant_average_at_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.translated_constant_average_at_seam

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.translated_disk_area_at_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.translated_disk_area_at_seam

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.zero_radius_has_zero_kernel_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.zero_radius_has_zero_kernel_mass

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.positive_radius_cannot_be_dropped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.positive_radius_cannot_be_dropped

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.physical_scale_five_preserves_relative_disk_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.physical_scale_five_preserves_relative_disk_coefficient

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.gradient_adapter_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.gradient_adapter_constant

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.negative_constant_average_stays_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.negative_constant_average_stays_negative

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.maximum_admissible_disk_has_mass_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.maximum_admissible_disk_has_mass_one

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.two_axis_seam_energy_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.two_axis_seam_energy_invariant

/-- info: 'Navier.Semantics.FreeSurfaceOpticalHeightRegressions.zero_energy_with_admitted_slopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceOpticalHeightRegressions.zero_energy_with_admitted_slopes
