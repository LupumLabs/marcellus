import Navier.Semantics.MovingKinetics
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Finite obligations for cumulative moving-boundary comparison.

The input derivatives, concentration range and coefficient bounds are hypotheses.
No startup, PDE comparison, polynomial reconstruction or Rust correspondence is assumed as an axiom.
-/

namespace Navier.Semantics.MovingComparison

noncomputable section

theorem occupancy_flux (epsilon radius concentration removal : ℝ) (he : epsilon ≠ 0) :
    -radius ^ 2 * (1 - epsilon * concentration) * removal =
      (-epsilon * radius ^ 2 * removal) * (1 / epsilon - concentration) := by
  field_simp

theorem cumulative_cancellation (speed slope innerFlux outerFlux : ℝ)
    (boundary : innerFlux = speed * slope) :
    -speed * slope - outerFlux + innerFlux = -outerFlux := by
  rw [boundary]
  ring

theorem physical_slope (epsilon concentration : ℝ)
    (he : 0 < epsilon) (he1 : epsilon < 1)
    (hc : concentration ∈ Set.Icc (0 : ℝ) 1) :
    0 < (1 - epsilon) / epsilon ∧
      1 / epsilon - concentration ∈ Set.Icc ((1 - epsilon) / epsilon) (1 / epsilon) := by
  have floor : (1 - epsilon) / epsilon = 1 / epsilon - 1 := by
    field_simp
  refine ⟨div_pos (sub_pos.mpr he1) he, ?_, ?_⟩
  · rw [floor]
    linarith [hc.2]
  · linarith [hc.1]

theorem affine_radius_zero_derivative (initial delta z : ℝ) :
    HasDerivAt (fun t : ℝ => (initial + t * delta) ^ 3 / 3)
      ((initial + z * delta) ^ 2 * delta) z := by
  have affine : HasDerivAt (fun t : ℝ => initial + t * delta) delta z := by
    simpa [mul_comm] using ((hasDerivAt_id z).mul_const delta).const_add initial
  have cubic := (affine.pow 3).div_const 3
  have coefficient : (3 : ℝ) * (initial + z * delta) ^ 2 * delta / 3 =
      (initial + z * delta) ^ 2 * delta := by ring
  simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, coefficient] using cubic

theorem positive_scale_signs (scale value : ℝ) (hs : 0 < scale) :
    (0 ≤ scale * value ↔ 0 ≤ value) ∧ (scale * value ≤ 0 ↔ value ≤ 0) := by
  refine ⟨mul_nonneg_iff_of_pos_left hs, ?_⟩
  have nonnegative : 0 ≤ scale * (-value) ↔ 0 ≤ -value := mul_nonneg_iff_of_pos_left hs
  simpa only [mul_neg, neg_nonneg] using nonnegative

def bulkResidual (length width duration zeroRate y coefficient timeSlope spaceSlope curvature : ℝ) : ℝ :=
  timeSlope / duration - zeroRate / duration * (1 - y) / (length * width) * spaceSlope -
    coefficient * curvature / (length * width) ^ 2

def clearedBulk (length width duration zeroRate y coefficient timeSlope spaceSlope curvature : ℝ) : ℝ :=
  (length * width) ^ 2 * timeSlope - zeroRate * (length * width) * (1 - y) * spaceSlope -
    duration * coefficient * curvature

theorem cleared_bulk_eq (length width duration zeroRate y coefficient timeSlope spaceSlope curvature : ℝ)
    (hl : length ≠ 0) (hw : width ≠ 0) (ht : duration ≠ 0) :
    clearedBulk length width duration zeroRate y coefficient timeSlope spaceSlope curvature =
      duration * (length * width) ^ 2 *
        bulkResidual length width duration zeroRate y coefficient timeSlope spaceSlope curvature := by
  unfold clearedBulk bulkResidual
  field_simp

theorem bulk_signs (length width duration zeroRate y coefficient timeSlope spaceSlope curvature : ℝ)
    (hl : 0 < length) (hw : 0 < width) (ht : 0 < duration) :
    (0 ≤ clearedBulk length width duration zeroRate y coefficient timeSlope spaceSlope curvature ↔
      0 ≤ bulkResidual length width duration zeroRate y coefficient timeSlope spaceSlope curvature) ∧
    (clearedBulk length width duration zeroRate y coefficient timeSlope spaceSlope curvature ≤ 0 ↔
      bulkResidual length width duration zeroRate y coefficient timeSlope spaceSlope curvature ≤ 0) := by
  rw [cleared_bulk_eq length width duration zeroRate y coefficient timeSlope spaceSlope curvature
    (ne_of_gt hl) (ne_of_gt hw) (ne_of_gt ht)]
  have scale : 0 < duration * (length * width) ^ 2 := by positivity
  exact positive_scale_signs _ _ scale

def kineticResidual (radius delta duration epsilon kappa slope floor : ℝ) : ℝ :=
  radius ^ 2 * delta / duration + epsilon * kappa * radius ^ 2 * max (slope - floor) 0

def clearedKinetic (length width duration delta epsilon kappa spaceSlope floor : ℝ) : ℝ :=
  delta * length * width + duration * epsilon * kappa * (spaceSlope - floor * length * width)

theorem cleared_kinetic_eq (length width duration radius delta epsilon kappa spaceSlope floor : ℝ)
    (hl : 0 < length) (hw : 0 < width) (ht : duration ≠ 0) (hr : radius ≠ 0)
    (hs : floor * (length * width) ≤ spaceSlope) :
    clearedKinetic length width duration delta epsilon kappa spaceSlope floor =
      (duration * length * width / radius ^ 2) *
        kineticResidual radius delta duration epsilon kappa (spaceSlope / (length * width)) floor := by
  have slope : 0 ≤ spaceSlope / (length * width) - floor :=
    sub_nonneg.mpr ((le_div_iff₀ (mul_pos hl hw)).2 hs)
  unfold clearedKinetic kineticResidual
  rw [max_eq_left slope]
  have hn : length ≠ 0 := ne_of_gt hl
  have wn : width ≠ 0 := ne_of_gt hw
  field_simp

theorem kinetic_signs (length width duration radius delta epsilon kappa spaceSlope floor : ℝ)
    (hl : 0 < length) (hw : 0 < width) (ht : 0 < duration) (hr : 0 < radius)
    (hs : floor * (length * width) ≤ spaceSlope) :
    (0 ≤ clearedKinetic length width duration delta epsilon kappa spaceSlope floor ↔
      0 ≤ kineticResidual radius delta duration epsilon kappa (spaceSlope / (length * width)) floor) ∧
    (clearedKinetic length width duration delta epsilon kappa spaceSlope floor ≤ 0 ↔
      kineticResidual radius delta duration epsilon kappa (spaceSlope / (length * width)) floor ≤ 0) := by
  rw [cleared_kinetic_eq length width duration radius delta epsilon kappa spaceSlope floor
    hl hw (ne_of_gt ht) (ne_of_gt hr) hs]
  have scale : 0 < duration * length * width / radius ^ 2 := by positivity
  exact positive_scale_signs _ _ scale

theorem kinetic_speed_order (coefficient floor upperSlope lowerSlope upperSpeed lowerSpeed : ℝ)
    (hc : 0 ≤ coefficient) (hs : lowerSlope ≤ upperSlope)
    (hu : upperSpeed < -coefficient * max (upperSlope - floor) 0)
    (hv : -coefficient * max (lowerSlope - floor) 0 ≤ lowerSpeed) :
    upperSpeed < lowerSpeed := by
  have slopes : max (lowerSlope - floor) 0 ≤ max (upperSlope - floor) 0 :=
    max_le_max (sub_le_sub_right hs floor) le_rfl
  have rates := mul_le_mul_of_nonneg_left slopes hc
  nlinarith

theorem zero_release_order (epsilon initial upperZero lowerZero : ℝ)
    (he : 0 < epsilon) (hz : upperZero ≤ lowerZero) :
    (initial - lowerZero) / epsilon ≤ (initial - upperZero) / epsilon := by
  exact div_le_div_of_nonneg_right (sub_le_sub_left hz initial) he.le

theorem radius_release (epsilon radius : ℝ) :
    ((1 / 3 : ℝ) - radius ^ 3 / 3) / epsilon = (1 - radius ^ 3) / (3 * epsilon) := by
  ring

theorem dilation_zero_strict (outer zero lam : ℝ)
    (hl : 0 < lam) (hl1 : lam < 1) (hz : zero < outer) :
    outer - (outer - zero) / lam < zero := by
  have h : outer - zero < (outer - zero) / lam := by
    apply (lt_div_iff₀ hl).2
    nlinarith
  linarith

theorem dilation_zero_image (outer zero lam : ℝ) (hl : lam ≠ 0) :
    outer - lam * (outer - (outer - (outer - zero) / lam)) = zero := by
  field_simp
  ring

theorem dilation_wall_value (value lam : ℝ)
    (hv : 0 ≤ value) (hl : 0 < lam) (hl1 : lam ≤ 1) :
    value ≤ value / lam := by
  apply (le_div_iff₀ hl).2
  nlinarith

theorem dilation_speed_strict (outer zero lam qdot oldCoefficient newCoefficient deficit speed : ℝ)
    (hl : 0 < lam) (hl1 : lam ≤ 1) (hz : zero < outer) (hq : 0 < qdot)
    (hc : 0 ≤ newCoefficient) (horder : newCoefficient ≤ oldCoefficient) (hk : 0 ≤ deficit)
    (hv : speed ≤ -oldCoefficient * deficit) :
    speed / lam - (outer - zero) * qdot / lam ^ 2 < -newCoefficient * deficit := by
  have hnonneg : 0 ≤ oldCoefficient * deficit := mul_nonneg (hc.trans horder) hk
  have base : speed / lam ≤ -(oldCoefficient * deficit) := by
    apply (div_le_iff₀ hl).2
    nlinarith
  have rate := mul_le_mul_of_nonneg_right horder hk
  have extra : 0 < (outer - zero) * qdot / lam ^ 2 :=
    div_pos (mul_pos (sub_pos.mpr hz) hq) (sq_pos_of_pos hl)
  nlinarith

end

end Navier.Semantics.MovingComparison

/-- info: 'Navier.Semantics.MovingComparison.bulk_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingComparison.bulk_signs

/-- info: 'Navier.Semantics.MovingComparison.kinetic_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingComparison.kinetic_signs

/-- info: 'Navier.Semantics.MovingComparison.affine_radius_zero_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingComparison.affine_radius_zero_derivative

/-- info: 'Navier.Semantics.MovingComparison.dilation_speed_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingComparison.dilation_speed_strict

/-- info: 'Navier.Semantics.MovingComparison.occupancy_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingComparison.occupancy_flux

/-- info: 'Navier.Semantics.MovingComparison.physical_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingComparison.physical_slope

/-- info: 'Navier.Semantics.MovingComparison.kinetic_speed_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingComparison.kinetic_speed_order

/-- info: 'Navier.Semantics.MovingComparison.zero_release_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingComparison.zero_release_order

/-- info: 'Navier.Semantics.MovingComparison.dilation_zero_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingComparison.dilation_zero_strict

/-- info: 'Navier.Semantics.MovingComparison.dilation_zero_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingComparison.dilation_zero_image

/-- info: 'Navier.Semantics.MovingComparison.dilation_wall_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.MovingComparison.dilation_wall_value
