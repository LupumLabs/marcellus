import Navier.Semantics.TractionCapStationaryFootprint

/-! Physical disk and normalization regressions, independent of any PDE class. -/

namespace Navier.Semantics.TractionCapStationaryFootprintRegressions

open Set MeasureTheory TractionCapStationaryMoments TractionCapStationaryFootprint

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem origin_in_physical_disk : (0 : Point) ∈ disk := by norm_num [disk]

theorem both_axis_endpoints_in_physical_disk :
    (![(-1 : ℝ), 0] : Point) ∈ disk ∧ (![1, 0] : Point) ∈ disk := by norm_num [disk]

/-- The sup-norm unit-square corner is outside the physical Euclidean disk. -/
theorem unit_square_corner_outside_disk : (![1, 1] : Point) ∉ disk := by norm_num [disk]

theorem centered_seam_outside_disk : (![Real.pi, 0] : Point) ∉ disk := by
  intro h
  have hsum : Real.pi ^ 2 ≤ 1 := by simpa [disk] using h
  nlinarith [Real.pi_gt_d6]

theorem kernel_at_origin : kernel (0 : Point) = 4 * Real.pi := by
  simp [kernel, origin_in_physical_disk]

theorem physical_constant_average (c : ℝ) : observation (fun _ => c) = c := by
  rw [observation, integral_mul_const, kernel_mass, one_mul]

theorem physical_negative_constant_average : observation (fun _ => (-1 : ℝ)) = -1 :=
  physical_constant_average (-1)

theorem disk_is_strict_subarea : area.real disk < 1 := by
  rw [disk_area]
  apply (div_lt_iff₀ (by positivity : 0 < 4 * Real.pi)).mpr
  nlinarith [Real.pi_gt_d6]

theorem kernel_norm_and_rational_bound :
    ‖kernel_memLp.toLp kernel‖ ^ 2 = 4 * Real.pi ∧
      4 * Real.pi ≤ (3141593 / 250000 : ℝ) :=
  ⟨kernel_l2_norm_sq, four_pi_le_observationNormSquared⟩

theorem instantaneous_zero_height_energy (q : Point → ℝ) (hq : MemLp q 2 area)
    {rho g : ℝ} (hrho : 0 < rho) (hg : 0 < g)
    (height_coercivity : rho * g * (∫ x, q x ^ 2 ∂area) ≤ 0) :
    observation q = 0 := by
  have bound := observation_energy_bound q hq hrho.le hg.le height_coercivity
  have scaled : observation q ^ 2 * (rho * g) ≤ 0 := by simpa [mul_assoc] using bound
  have square_le : observation q ^ 2 ≤ 0 :=
    (mul_le_mul_iff_of_pos_right (mul_pos hrho hg)).mp (by simpa only [zero_mul] using scaled)
  nlinarith [sq_nonneg (observation q)]

end

end Navier.Semantics.TractionCapStationaryFootprintRegressions

-- BEGIN EXACT PUBLIC AXIOM GUARDS

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.origin_in_physical_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.origin_in_physical_disk

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.both_axis_endpoints_in_physical_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.both_axis_endpoints_in_physical_disk

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.unit_square_corner_outside_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.unit_square_corner_outside_disk

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.centered_seam_outside_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.centered_seam_outside_disk

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.kernel_at_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.kernel_at_origin

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.physical_constant_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.physical_constant_average

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.physical_negative_constant_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.physical_negative_constant_average

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.disk_is_strict_subarea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.disk_is_strict_subarea

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.kernel_norm_and_rational_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.kernel_norm_and_rational_bound

/-- info: 'Navier.Semantics.TractionCapStationaryFootprintRegressions.instantaneous_zero_height_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapStationaryFootprintRegressions.instantaneous_zero_height_energy
