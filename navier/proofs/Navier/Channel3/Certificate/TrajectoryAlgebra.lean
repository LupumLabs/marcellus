import Navier.Channel3.Certificate.StageResidual

/-! Finite relative work and repair of arbitrary candidate/derivative arrays.
The projection is mathematical. No time or force regularity is asserted. -/

open Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.TrajectoryAlgebra

open FaceTable PressureGraph WallOperators WallGap
noncomputable section

def field (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (force u : Faces grid → ℝ) : Faces grid → ℝ :=
  Projection.P grid admitted c positive
    ((Viscosity.model grid admitted rate).generator u - CenteredTransport.convection grid admitted c u + force)

theorem field_positive (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (force u : Faces grid → ℝ) :
    field grid admitted c positive rate force u = Projection.P grid admitted c positive
      (-viscousMap grid admitted rate u - CenteredTransport.convection grid admitted c u + force) := by
  simp only [field, viscousMap, LinearMap.neg_apply, neg_neg]
  rfl

theorem field_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (force u : Faces grid → ℝ) :
    field grid admitted c positive rate force u = Projection.P grid admitted c positive
      (Gather.gather grid admitted rate u - CenteredTransport.convection grid admitted c u + force) := by
  rw [field_positive]
  congr 1
  funext face
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, viscous_row, neg_neg]

theorem pair_neg_right (grid : ChannelLayout3) (u v : Faces grid → ℝ) :
    pair grid u (-v) = -pair grid u v := by simp only [pair, Pi.neg_apply, mul_neg, sum_neg_distrib]

theorem pair_sub_right (grid : ChannelLayout3) (u v w : Faces grid → ℝ) :
    pair grid u (v - w) = pair grid u v - pair grid u w := by
  simp only [pair, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem relative_work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (force x e : Faces grid → ℝ) (center_closed : SourceSolenoidal grid admitted c x)
    (direction_closed : SourceSolenoidal grid admitted c e) :
    pair grid e (field grid admitted c positive rate force (x + e) - field grid admitted c positive rate force x) =
      -pair grid e (viscousMap grid admitted rate e) - H grid admitted c x e := by
  rw [field_positive, field_positive, ← map_sub, Projection.P_self_adjoint,
    Projection.P_solenoidal grid admitted c positive e direction_closed]
  have increment := exact_increment grid admitted c x e
  rw [map_add, increment]
  have regroup : (- (viscousMap grid admitted rate x + viscousMap grid admitted rate e) -
      (CenteredTransport.convection grid admitted c x + linearPart grid admitted c x e + CenteredTransport.convection grid admitted c e) + force) -
      (-viscousMap grid admitted rate x - CenteredTransport.convection grid admitted c x + force) =
      -viscousMap grid admitted rate e - linearPart grid admitted c x e - CenteredTransport.convection grid admitted c e := by abel
  rw [regroup, pair_sub_right, pair_sub_right, pair_neg_right,
    strain_solenoidal grid admitted c x e direction_closed center_closed]
  have cubic := self_solenoidal grid admitted c e e direction_closed
  rw [self_eq] at cubic
  rw [cubic, sub_zero]

theorem relative_rate (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (force x e : Faces grid → ℝ) (center_closed : SourceSolenoidal grid admitted c x)
    (direction_closed : SourceSolenoidal grid admitted c e) (gamma : ℝ≥0)
    (upper : streamingGamma grid admitted c x ≤ gamma) :
    pair grid e (field grid admitted c positive rate force (x + e) - field grid admitted c positive rate force x) ≤
      ((gamma : ℝ) - lambdaL grid rate) * squaredNorm grid e := by
  rw [relative_work grid admitted c positive rate force x e center_closed direction_closed]
  have viscosity := coercivity grid admitted rate e
  have strain := streaming_strain_lower grid admitted c x e
  have scale := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr upper) (squared_nonnegative grid e)
  change -(streamingGamma grid admitted c x : ℝ) * squaredNorm grid e ≤ H grid admitted c x e at strain
  nlinarith

theorem volume_squared (grid : ChannelLayout3) (volume : ℝ) (positive : 0 < volume) (u : Faces grid → ℝ) :
    volumeNorm grid volume u ^ 2 = volume * squaredNorm grid u := by
  rw [volumeNorm, mul_pow, Real.sq_sqrt positive.le, counted_squared]

theorem relative_work_volume (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (volume : ℝ)
    (force x e : Faces grid → ℝ) (center_closed : SourceSolenoidal grid admitted c x)
    (direction_closed : SourceSolenoidal grid admitted c e) :
    work grid volume e (field grid admitted c positive rate force (x + e) - field grid admitted c positive rate force x) =
      -volume * pair grid e (viscousMap grid admitted rate e) - volume * H grid admitted c x e := by
  rw [work, relative_work grid admitted c positive rate force x e center_closed direction_closed]
  ring

theorem relative_rate_volume (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (volume : ℝ) (volume_positive : 0 < volume) (force x e : Faces grid → ℝ)
    (center_closed : SourceSolenoidal grid admitted c x) (direction_closed : SourceSolenoidal grid admitted c e)
    (gamma : ℝ≥0) (upper : streamingGamma grid admitted c x ≤ gamma) :
    work grid volume e (field grid admitted c positive rate force (x + e) - field grid admitted c positive rate force x) ≤
      ((gamma : ℝ) - lambdaL grid rate) * volumeNorm grid volume e ^ 2 := by
  rw [work, volume_squared grid volume volume_positive]
  have bound := mul_le_mul_of_nonneg_left
    (relative_rate grid admitted c positive rate force x e center_closed direction_closed gamma upper) volume_positive.le
  nlinarith

def rawResidual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (w wdot force : Faces grid → ℝ) : Faces grid → ℝ :=
  wdot + viscousMap grid admitted rate w + CenteredTransport.convection grid admitted c w - force

def repairedResidual (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (w wdot force : Faces grid → ℝ) : Faces grid → ℝ :=
  Projection.P grid admitted c positive wdot -
    field grid admitted c positive rate force (Projection.P grid admitted c positive w)

theorem repair_identity (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (w wdot force : Faces grid → ℝ) :
    repairedResidual grid admitted c positive rate w wdot force =
      Projection.P grid admitted c positive (rawResidual grid admitted c rate w wdot force) -
      Projection.P grid admitted c positive (viscousMap grid admitted rate (Projection.Q grid admitted c positive w)) +
      Projection.P grid admitted c positive (CenteredTransport.convection grid admitted c (Projection.P grid admitted c positive w) -
        CenteredTransport.convection grid admitted c w) := by
  rw [repairedResidual, field_positive]
  have split : Projection.P grid admitted c positive w = w - Projection.Q grid admitted c positive w := Projection.P_apply grid admitted c positive w
  rw [split]
  simp only [rawResidual, map_sub, map_add, map_neg]
  abel

theorem repair_bound (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (w wdot force : Faces grid → ℝ) (residual W a k : ℝ)
    (W_nonnegative : 0 ≤ W) (a_nonnegative : 0 ≤ a) (k_upper : kappa grid c ≤ k)
    (raw_bound : countedNorm grid (rawResidual grid admitted c rate w wdot force) ≤ residual)
    (velocity_bound : countedNorm grid w ≤ W) (lift_bound : countedNorm grid (Projection.Q grid admitted c positive w) ≤ a) :
    countedNorm grid (repairedResidual grid admitted c positive rate w wdot force) ≤ residual + (delta grid rate + 2 * k * W) * a := by
  rw [repair_identity]
  have raw := (Projection.P_nonincreasing grid admitted c positive _).trans raw_bound
  have viscous := (WallProjection.P_viscous_Q_bound grid admitted c positive rate w).trans
    (mul_le_mul_of_nonneg_left lift_bound (delta_nonnegative grid admitted rate))
  have convection := (Projection.P_nonincreasing grid admitted c positive _).trans
    (StageResidual.convection_repair grid admitted c positive w a W k a_nonnegative W_nonnegative k_upper lift_bound velocity_bound)
  have sum := (counted_add grid _ _).trans (add_le_add ((StageResidual.counted_sub grid _ _).trans (add_le_add raw viscous)) convection)
  nlinarith

theorem lift_from_divergence (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (w : Faces grid → ℝ) (a : ℝ) (nonnegative : 0 ≤ a)
    (check : Semantics.PressureBounds.squareSum (divergenceMap grid admitted c w) ≤ PressureGap.ell grid c * a ^ 2) :
    countedNorm grid (Projection.Q grid admitted c positive w) ≤ a := by
  have bound := Projection.lifting_radius grid admitted c positive w a nonnegative check
  have same : w - Projection.P grid admitted c positive w = Projection.Q grid admitted c positive w := by rw [Projection.P_apply]; abel
  simpa only [same] using bound

theorem repair_from_divergence (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (w wdot force : Faces grid → ℝ) (residual W a k : ℝ)
    (W_nonnegative : 0 ≤ W) (a_nonnegative : 0 ≤ a) (k_upper : kappa grid c ≤ k)
    (raw_bound : countedNorm grid (rawResidual grid admitted c rate w wdot force) ≤ residual)
    (velocity_bound : countedNorm grid w ≤ W)
    (divergence_bound : Semantics.PressureBounds.squareSum (divergenceMap grid admitted c w) ≤ PressureGap.ell grid c * a ^ 2) :
    countedNorm grid (repairedResidual grid admitted c positive rate w wdot force) ≤ residual + (delta grid rate + 2 * k * W) * a :=
  repair_bound grid admitted c positive rate w wdot force residual W a k W_nonnegative a_nonnegative k_upper raw_bound velocity_bound
    (lift_from_divergence grid admitted c positive w a a_nonnegative divergence_bound)

theorem repaired_strain (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (w e : Faces grid → ℝ)
    (direction_closed : SourceSolenoidal grid admitted c e) (a gamma k : ℝ)
    (k_upper : kappa grid c ≤ k) (gamma_upper : (streamingGamma grid admitted c w : ℝ) ≤ gamma)
    (lift_bound : countedNorm grid (Projection.Q grid admitted c positive w) ≤ a) :
    -(gamma + k * a) * squaredNorm grid e ≤ H grid admitted c (Projection.P grid admitted c positive w) e := by
  have bound := StageResidual.point_strain_lower grid admitted c positive w e direction_closed a gamma k k_upper gamma_upper lift_bound
  rw [strain_solenoidal grid admitted c _ e direction_closed (Projection.P_source_solenoidal grid admitted c positive w)] at bound
  exact bound

theorem repaired_rate (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (force w e : Faces grid → ℝ) (direction_closed : SourceSolenoidal grid admitted c e) (a gamma k : ℝ)
    (k_upper : kappa grid c ≤ k) (gamma_upper : (streamingGamma grid admitted c w : ℝ) ≤ gamma)
    (lift_bound : countedNorm grid (Projection.Q grid admitted c positive w) ≤ a) :
    pair grid e (field grid admitted c positive rate force (Projection.P grid admitted c positive w + e) -
      field grid admitted c positive rate force (Projection.P grid admitted c positive w)) ≤
      (gamma + k * a - lambdaL grid rate) * squaredNorm grid e := by
  rw [relative_work grid admitted c positive rate force _ e
    (Projection.P_source_solenoidal grid admitted c positive w) direction_closed]
  have strain := repaired_strain grid admitted c positive w e direction_closed a gamma k k_upper gamma_upper lift_bound
  have viscosity := coercivity grid admitted rate e
  nlinarith

theorem retained_divergence (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (w : Faces grid → ℝ) :
    divergenceMap grid admitted c (Projection.P grid admitted c positive w) = 0 ∧
      divergenceMap grid admitted c (Projection.Q grid admitted c positive w) = divergenceMap grid admitted c w :=
  ⟨Projection.divergence_P grid admitted c positive w, Projection.divergence_Q grid admitted c positive w⟩

theorem repair_volume (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (volume : ℝ) (volume_positive : 0 < volume) (w wdot force : Faces grid → ℝ) (residual W a k : ℝ)
    (W_nonnegative : 0 ≤ W) (a_nonnegative : 0 ≤ a) (k_upper : kappa grid c ≤ k)
    (raw_bound : countedNorm grid (rawResidual grid admitted c rate w wdot force) ≤ residual)
    (velocity_bound : countedNorm grid w ≤ W)
    (divergence_bound : Semantics.PressureBounds.squareSum (divergenceMap grid admitted c w) ≤ PressureGap.ell grid c * a ^ 2) :
    volumeNorm grid volume (repairedResidual grid admitted c positive rate w wdot force) ≤
      Real.sqrt volume * (residual + (delta grid rate + 2 * k * W) * a) := by
  unfold volumeNorm
  exact mul_le_mul_of_nonneg_left (repair_from_divergence grid admitted c positive rate w wdot force residual W a k
    W_nonnegative a_nonnegative k_upper raw_bound velocity_bound divergence_bound) (Real.sqrt_pos.mpr volume_positive).le

end
end Navier.Channel3.Certificate.TrajectoryAlgebra
