import Navier.Channel3.Certificate.TrajectoryJump
import Navier.Channel3.Certificate.TrajectoryRegressions

/-! Explicit source solutions and independent interval/jump controls. -/

open Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.TrajectoryFlowRegressions

open FaceTable PressureGraph SourceRegressions CenteredRegressionEvaluation PressureEvaluation
open WallOperators TrajectoryPath TrajectoryAlgebra TrajectorySlab
noncomputable section

abbrev flowGrid := thinOne
abbrev flowAdmitted := thin_one_admitted
abbrev flowC := CenteredSourceRegressions.spacings
abbrev flowCoefficients := CenteredSourceRegressions.coefficients
abbrev flowRate := WallFinite.rate

theorem flowPositive : Positive flowC := by
  intro direction
  cases direction <;> norm_num [flowC, CenteredSourceRegressions.spacings]

def mode : Field flowGrid := lift flowGrid (WallFinite.uniformX flowGrid)

theorem thin_numbers :
    (∀ face : Faces flowGrid, qConvection flowGrid flowCoefficients (WallFinite.uniformX flowGrid) face.val = 0) ∧
    (∀ cell : Cells flowGrid, qDivergence flowGrid flowCoefficients (WallFinite.uniformX flowGrid) cell.val = 0) ∧
    (∀ face : Faces flowGrid, WallFinite.qPositive flowGrid WallFinite.qRate (WallFinite.uniformX flowGrid) face.val =
      28 * WallFinite.uniformX flowGrid face.val) ∧
    qFaceSquared flowGrid (WallFinite.uniformX flowGrid) = 15 ∧
    qFaceSquared flowGrid (fun face => -WallFinite.uniformX flowGrid face) = 15 ∧
    qFaceSquared flowGrid (fun face => -WallFinite.uniformX flowGrid face - WallFinite.uniformX flowGrid face) = 60 ∧
    WallFinite.uniformX flowGrid 0 = 1 := by
  decide +kernel

theorem mode_convection : CenteredTransport.convection flowGrid flowAdmitted flowC mode = 0 := by
  funext face
  unfold mode
  rw [convection_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact, thin_numbers.1]
  norm_num

theorem mode_closed : SourceSolenoidal flowGrid flowAdmitted flowC mode := by
  intro cell
  unfold mode
  rw [divergence_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact, thin_numbers.2.1]
  norm_num

theorem mode_uniform (a : ℝ) : a • mode = uniformTangential flowGrid flowAdmitted a 0 := by
  funext face
  simp only [mode, lift, Pi.smul_apply, smul_eq_mul, uniformTangential, Viscosity.constant]
  rw [(FaceTable.block_description flowGrid flowAdmitted face).1]
  cases value : componentAt flowGrid face.val <;> norm_num [WallFinite.uniformX, value]

theorem mode_gamma (a : ℝ) : streamingGamma flowGrid flowAdmitted flowC (a • mode) = 0 := by
  rw [mode_uniform]
  exact (uniform_gamma_zero flowGrid flowAdmitted flowC a 0).2

theorem mode_viscous : viscousMap flowGrid flowAdmitted flowRate mode = (28 : ℝ) • mode := by
  funext face
  unfold mode
  rw [WallRegressions.positive_cast _ _ _ _ WallFinite.rate_exact, thin_numbers.2.2.1]
  simp only [lift, Rat.cast_mul, Rat.cast_ofNat, Pi.smul_apply, smul_eq_mul]

theorem mode_squared : squaredNorm flowGrid mode = 15 := by
  rw [squaredNorm, mode, face_squared_cast, thin_numbers.2.2.2.1]
  norm_num

theorem mode_norm : countedNorm flowGrid mode = Real.sqrt 15 := by rw [countedNorm, mode_squared]

theorem mode_nonzero : mode ≠ 0 := by
  intro zero
  have value := congrFun zero (⟨0, by decide⟩ : Faces flowGrid)
  change (WallFinite.uniformX flowGrid 0 : ℝ) = 0 at value
  rw [thin_numbers.2.2.2.2.2.2] at value
  norm_num at value

theorem scaled_convection (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (a : ℝ) (v : Field grid) :
    CenteredTransport.convection grid admitted c (a • v) = (a * a) • CenteredTransport.convection grid admitted c v := by
  rw [← self_eq, smul_left, smul_right, self_eq, smul_smul]

theorem convection_zero : CenteredTransport.convection flowGrid flowAdmitted flowC 0 = 0 := by
  simpa only [zero_smul, zero_mul] using scaled_convection flowGrid flowAdmitted flowC 0 mode

theorem scaled_mode_closed (a : ℝ) : SourceSolenoidal flowGrid flowAdmitted flowC (a • mode) := by
  intro cell
  change divergenceMap flowGrid flowAdmitted flowC (a • mode) cell = 0
  rw [map_smul]
  change a * (FaceTable.model flowGrid flowAdmitted flowC).divergence mode cell = 0
  rw [mode_closed cell, mul_zero]

theorem mode_field (a b : ℝ) :
    field flowGrid flowAdmitted flowC flowPositive flowRate (b • mode) (a • mode) = (b - 28 * a) • mode := by
  rw [field_positive, map_smul, mode_viscous, scaled_convection, mode_convection, smul_zero, sub_zero]
  have combine : -(a • (28 : ℝ) • mode) + b • mode = (b - 28 * a) • mode := by
    funext face
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [combine, map_smul, Projection.P_solenoidal flowGrid flowAdmitted flowC flowPositive mode mode_closed]

theorem mode_unforced (a : ℝ) :
    field flowGrid flowAdmitted flowC flowPositive flowRate 0 (a • mode) = (-28 * a) • mode := by
  simpa only [zero_smul, zero_sub, neg_mul] using mode_field a 0

def decaying (start q : ℝ) : Field flowGrid := Real.exp (-28 * (q - start)) • mode

theorem decaying_derivative (start q : ℝ) :
    HasDerivAt (decaying start)
      (field flowGrid flowAdmitted flowC flowPositive flowRate 0 (decaying start q)) q := by
  change HasDerivAt (fun z => Real.exp (-28 * (z - start)) • mode)
    (field flowGrid flowAdmitted flowC flowPositive flowRate 0 (Real.exp (-28 * (q - start)) • mode)) q
  rw [mode_unforced]
  convert! ((((hasDerivAt_id q).sub_const start).const_mul (-28)).exp).smul_const mode using 1
  funext face
  simp only [Pi.smul_apply, smul_eq_mul, id_eq, mul_one]
  ring

theorem decaying_reference (start finish : ℝ) :
    Reference flowGrid flowAdmitted flowC flowPositive flowRate start finish (fun _ => 0) (decaying start) where
  continuous := (show Continuous (decaying start) from
    continuous_iff_continuousAt.mpr (fun q => (decaying_derivative start q).continuousAt)).continuousOn
  closed _ _ := scaled_mode_closed _
  derivative q _ := (decaying_derivative start q).hasDerivWithinAt

theorem nonvacuous_reference (start finish : ℝ) :
    ∃ u : ℝ → Field flowGrid, Reference flowGrid flowAdmitted flowC flowPositive flowRate start finish (fun _ => 0) u ∧
      u start = mode ∧ u start ≠ 0 := by
  refine ⟨decaying start, decaying_reference start finish, ?_, ?_⟩
  · simp [decaying]
  · simpa only [decaying, sub_self, mul_zero, Real.exp_zero, one_smul] using mode_nonzero

theorem decaying_norm (start q : ℝ) :
    countedNorm flowGrid (decaying start q) = Real.exp (-28 * (q - start)) * Real.sqrt 15 := by
  rw [decaying, counted_smul, abs_of_pos (Real.exp_pos _), mode_norm]

theorem negative_rate_exact (start q : ℝ) :
    countedNorm flowGrid (decaying start q) = propagate (Real.sqrt 15) (-28) 0 (q - start) := by
  rw [decaying_norm]
  norm_num [propagate, gronwallBound]
  ring

def zeroBounds (start finish : ℝ) :
    Bounds flowGrid flowAdmitted flowC flowPositive flowRate start finish
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  R := 0
  W := 0
  lift := 0
  gamma := 0
  forcing := 0
  k := kappa flowGrid flowC
  R_nonnegative := le_rfl
  W_nonnegative := le_rfl
  lift_nonnegative := le_rfl
  gamma_nonnegative := le_rfl
  forcing_nonnegative := le_rfl
  k_upper := le_rfl
  raw _ _ := by simp [rawResidual, map_zero, convection_zero, counted_zero]
  velocity _ _ := by rw [counted_zero]
  divergence _ _ := by simp [map_zero, Semantics.PressureBounds.squareSum]
  strain _ _ := by
    rw [show streamingGamma flowGrid flowAdmitted flowC 0 = 0 by simpa only [zero_smul] using mode_gamma 0]
    norm_num
  force _ _ := by simp [map_zero, counted_zero]

theorem zeroBounds_values (start finish : ℝ) :
    (zeroBounds start finish).growth = -28 ∧ (zeroBounds start finish).eta = 0 := by
  constructor <;> norm_num [Bounds.growth, Bounds.eta, Bounds.epsilon, zeroBounds,
    WallRegressions.exact_bound_constants.1]

theorem zero_curve (start finish : ℝ) : Curve flowGrid start finish (fun _ => 0) (fun _ => 0) where
  continuous := continuous_const.continuousOn
  derivative q _ := (hasDerivAt_const q (0 : Field flowGrid)).hasDerivWithinAt

theorem decaying_slab_consumer : ∀ q ∈ Set.Icc (0 : ℝ) 1,
    countedNorm flowGrid (decaying 0 q) ≤ Real.exp (-28 * q) * Real.sqrt 15 := by
  have initial : countedNorm flowGrid (error flowGrid flowAdmitted flowC flowPositive (decaying 0) (fun _ => 0) 0) ≤ Real.sqrt 15 := by
    simp [error, TrajectorySlab.center, decaying, mode_norm]
  have bound := slab_radius (decaying_reference 0 1) (zero_curve 0 1) (zeroBounds 0 1) (Real.sqrt 15) initial
  intro q inside
  have at_point := bound q inside
  rw [(zeroBounds_values 0 1).1, (zeroBounds_values 0 1).2] at at_point
  simpa only [error, TrajectorySlab.center, map_zero, sub_zero, propagate, gronwallBound_ε0, mul_comm] using at_point

def forced (q : ℝ) : Field flowGrid := q • mode
def forcing (q : ℝ) : Field flowGrid := (1 + 28 * q) • mode

theorem forced_derivative (q : ℝ) :
    HasDerivAt forced (field flowGrid flowAdmitted flowC flowPositive flowRate (forcing q) (forced q)) q := by
  have value : field flowGrid flowAdmitted flowC flowPositive flowRate (forcing q) (forced q) = mode := by
    rw [forcing, forced, mode_field]
    rw [show 1 + 28 * q - 28 * q = (1 : ℝ) by ring, one_smul]
  rw [value]
  convert! (hasDerivAt_id q).smul_const mode using 1
  simp only [one_smul]

theorem forced_reference :
    Reference flowGrid flowAdmitted flowC flowPositive flowRate 0 1 forcing forced where
  continuous := (show Continuous forced from continuous_iff_continuousAt.mpr
    (fun q => (forced_derivative q).continuousAt)).continuousOn
  closed q _ := scaled_mode_closed q
  derivative q _ := (forced_derivative q).hasDerivWithinAt

theorem zero_error_forced_separation : forced 0 = 0 ∧ forced 1 = mode ∧ forced 1 ≠ forced 0 ∧
    field flowGrid flowAdmitted flowC flowPositive flowRate (forcing 0) (forced 0) = mode := by
  refine ⟨by simp [forced], by simp [forced], ?_, ?_⟩
  · simpa only [forced, one_smul, zero_smul] using mode_nonzero
  · rw [forcing, forced, mode_field]
    norm_num

theorem equilibrium_propagation (duration : ℝ) :
    propagate (2 * Real.sqrt 15) (-28) (56 * Real.sqrt 15) duration = 2 * Real.sqrt 15 := by
  norm_num [propagate, gronwallBound]
  ring

theorem steady_reference (start finish : ℝ) :
    Reference flowGrid flowAdmitted flowC flowPositive flowRate start finish
      (fun _ => (28 : ℝ) • mode) (fun _ => mode) where
  continuous := continuous_const.continuousOn
  closed _ _ := mode_closed
  derivative q _ := by
    have value : field flowGrid flowAdmitted flowC flowPositive flowRate ((28 : ℝ) • mode) mode = 0 := by
      simpa only [one_smul, mul_one, sub_self, zero_smul] using mode_field 1 28
    rw [value]
    exact (hasDerivAt_const q mode).hasDerivWithinAt

theorem constant_raw (amount : ℝ) :
    rawResidual flowGrid flowAdmitted flowC flowRate (amount • mode) 0 ((28 : ℝ) • mode) =
      (28 * amount - 28) • mode := by
  rw [rawResidual, map_smul, mode_viscous, scaled_convection, mode_convection, smul_zero, add_zero, zero_add]
  funext face
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

def constantBounds (amount start finish : ℝ) :
    Bounds flowGrid flowAdmitted flowC flowPositive flowRate start finish
      (fun _ => amount • mode) (fun _ => 0) (fun _ => (28 : ℝ) • mode) (fun _ => (28 : ℝ) • mode) where
  R := |28 * amount - 28| * Real.sqrt 15
  W := |amount| * Real.sqrt 15
  lift := 0
  gamma := 0
  forcing := 0
  k := kappa flowGrid flowC
  R_nonnegative := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  W_nonnegative := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  lift_nonnegative := le_rfl
  gamma_nonnegative := le_rfl
  forcing_nonnegative := le_rfl
  k_upper := le_rfl
  raw _ _ := by rw [constant_raw, counted_smul, mode_norm]
  velocity _ _ := by rw [counted_smul, mode_norm]
  divergence _ _ := by
    rw [show divergenceMap flowGrid flowAdmitted flowC (amount • mode) = 0 from funext (scaled_mode_closed amount)]
    simp [Semantics.PressureBounds.squareSum]
  strain _ _ := by rw [mode_gamma]; norm_num
  force _ _ := by simp [map_zero, counted_zero]

theorem constantBounds_values (amount start finish : ℝ) :
    (constantBounds amount start finish).growth = -28 ∧
      (constantBounds amount start finish).eta = |28 * amount - 28| * Real.sqrt 15 := by
  constructor <;> norm_num [Bounds.growth, Bounds.eta, Bounds.epsilon, constantBounds,
    WallRegressions.exact_bound_constants.1]

theorem constant_curve (amount start finish : ℝ) :
    Curve flowGrid start finish (fun _ => amount • mode) (fun _ => 0) where
  continuous := continuous_const.continuousOn
  derivative q _ := (hasDerivAt_const q (amount • mode)).hasDerivWithinAt

theorem retained_displacement :
    countedNorm flowGrid (Projection.P flowGrid flowAdmitted flowC flowPositive ((-1 : ℝ) • mode) -
      Projection.P flowGrid flowAdmitted flowC flowPositive ((1 : ℝ) • mode)) = 2 * Real.sqrt 15 := by
  simp only [one_smul, neg_one_smul, map_neg, Projection.P_solenoidal flowGrid flowAdmitted flowC flowPositive mode mode_closed]
  have combine : -mode - mode = (-2 : ℝ) • mode := by
    funext face
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [combine, counted_smul, mode_norm]
  norm_num

theorem retained_two_slab_consumer : ∀ q ∈ Set.Icc (1 : ℝ) 2,
    countedNorm flowGrid (error flowGrid flowAdmitted flowC flowPositive (fun _ => mode)
      (fun _ => (-1 : ℝ) • mode) q) ≤ 2 * Real.sqrt 15 := by
  have initial : countedNorm flowGrid (error flowGrid flowAdmitted flowC flowPositive (fun _ => mode)
      (fun _ => (1 : ℝ) • mode) 0) ≤ 0 := by
    simp [error, TrajectorySlab.center, Projection.P_solenoidal flowGrid flowAdmitted flowC flowPositive mode mode_closed, counted_zero]
  have bound := TrajectoryJump.two_slab_radius (steady_reference 0 2) (1 : ℝ) (by norm_num) (by norm_num)
    (fun _ => (1 : ℝ) • mode) (fun _ => 0) (fun _ => (-1 : ℝ) • mode) (fun _ => 0)
    (fun _ => (28 : ℝ) • mode) (fun _ => (28 : ℝ) • mode)
    (constant_curve 1 0 1) (constant_curve (-1) 1 2)
    (constantBounds 1 0 1) (constantBounds (-1) 1 2) 0 (2 * Real.sqrt 15) initial retained_displacement.le
  intro q inside
  have at_point := bound q inside
  rw [(constantBounds_values 1 0 1).1, (constantBounds_values (-1) 1 2).1,
    (constantBounds_values 1 0 1).2, (constantBounds_values (-1) 1 2).2] at at_point
  norm_num only [mul_one, sub_self, abs_zero, zero_mul, propagate_zero, zero_add, mul_neg,
    mul_one, sub_neg_eq_add, abs_neg] at at_point
  simpa only [equilibrium_propagation] using at_point

theorem conserved_energy_nonzero_jump :
    squaredNorm flowGrid mode = squaredNorm flowGrid (-mode) ∧
    squaredNorm flowGrid (-mode - mode) = 60 ∧ -mode - mode ≠ 0 := by
  have neg_lift : -mode = lift flowGrid (fun face => -WallFinite.uniformX flowGrid face) := by
    funext face
    simp only [mode, lift, Pi.neg_apply, Rat.cast_neg]
  have difference : -mode - mode = lift flowGrid (fun face => -WallFinite.uniformX flowGrid face - WallFinite.uniformX flowGrid face) := by
    funext face
    simp only [mode, lift, Pi.neg_apply, Pi.sub_apply, Rat.cast_neg, Rat.cast_sub]
  constructor
  · rw [mode_squared, neg_lift, squaredNorm, face_squared_cast, thin_numbers.2.2.2.2.1]
    norm_num
  · have square : squaredNorm flowGrid (-mode - mode) = 60 := by
      rw [difference, squaredNorm, face_squared_cast, thin_numbers.2.2.2.2.2.1]
      norm_num
    refine ⟨square, ?_⟩
    intro zero
    rw [zero] at square
    norm_num [squaredNorm] at square

theorem projected_jump_is_retained :
    squaredNorm flowGrid (Projection.P flowGrid flowAdmitted flowC flowPositive (-mode) -
      Projection.P flowGrid flowAdmitted flowC flowPositive mode) = 60 := by
  rw [map_neg, Projection.P_solenoidal flowGrid flowAdmitted flowC flowPositive mode mode_closed]
  exact conserved_energy_nonzero_jump.2.1

theorem initial_numbers :
    qFaceSquared TrajectoryRegressions.repairGrid TrajectoryRegressions.gradientDirection = 67 ∧
    qDivergence TrajectoryRegressions.repairGrid flowCoefficients TrajectoryRegressions.gradientDirection 0 = -67 := by
  decide +kernel

theorem raw_initial_projection_is_not_equality :
    let g := gradientMap TrajectoryRegressions.repairGrid TrajectoryRegressions.repairAdmitted flowC
      (pressureLift TrajectoryRegressions.repairGrid TrajectoryRegressions.pointPressure)
    squaredNorm TrajectoryRegressions.repairGrid g = 67 ∧
      Projection.P TrajectoryRegressions.repairGrid TrajectoryRegressions.repairAdmitted flowC flowPositive g = 0 ∧
      divergenceMap TrajectoryRegressions.repairGrid TrajectoryRegressions.repairAdmitted flowC g ⟨0, by decide⟩ = -67 := by
  dsimp only
  have gradient : gradientMap TrajectoryRegressions.repairGrid TrajectoryRegressions.repairAdmitted flowC
      (pressureLift TrajectoryRegressions.repairGrid TrajectoryRegressions.pointPressure) =
      lift TrajectoryRegressions.repairGrid TrajectoryRegressions.gradientDirection :=
    funext (gradient_cast TrajectoryRegressions.repairGrid TrajectoryRegressions.repairAdmitted
      flowC flowCoefficients CenteredSourceRegressions.coefficients_exact TrajectoryRegressions.pointPressure)
  refine ⟨?_, StageResidual.P_gradient _ _ _ _ _, ?_⟩
  · rw [gradient, squaredNorm, face_squared_cast, initial_numbers.1]
    norm_num
  · rw [gradient]
    change (FaceTable.model _ _ _).divergence _ _ = _
    rw [divergence_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact, initial_numbers.2]
    norm_num

abbrev bumpGrid := TrajectoryRegressions.cubicGrid
abbrev bumpAdmitted := TrajectoryRegressions.cubicAdmitted
abbrev bumpC := TrajectoryRegressions.cubicC
abbrev bumpCoefficients := TrajectoryRegressions.cubicCoefficients
abbrev bumpDirection := TrajectoryRegressions.cubicDirection

def quarter (face : Nat) : ℚ := 1 / 4 * bumpDirection face
def node (face : Nat) : ℚ := 2 / 9 * bumpDirection face

theorem node_numbers :
    qConvection bumpGrid bumpCoefficients quarter 0 = 1 / 16 ∧
    qConvection bumpGrid bumpCoefficients node 0 = 4 / 81 ∧
    (4 / 81 : ℚ) < 1 / 16 := by decide +kernel

theorem quadratic_between_node_peak :
    CenteredTransport.convection bumpGrid bumpAdmitted bumpC
      (TrajectoryPath.quadratic bumpGrid 0 (1 / 3) 1 0 (lift bumpGrid node) 0 (1 / 2)) ⟨0, by decide⟩ = 1 / 16 ∧
    CenteredTransport.convection bumpGrid bumpAdmitted bumpC (lift bumpGrid node) ⟨0, by decide⟩ = 4 / 81 := by
  have middle : TrajectoryPath.quadratic bumpGrid 0 (1 / 3) 1 0 (lift bumpGrid node) 0 (1 / 2) = lift bumpGrid quarter := by
    funext face
    norm_num [TrajectoryPath.quadratic, lagrange1, lagrange2, lift, node, quarter, Rat.cast_mul]
    ring
  rw [middle]
  constructor
  · rw [convection_cast _ _ _ _ CenteredCutRegressions.coefficients_exact, node_numbers.1]
    norm_num
  · rw [convection_cast _ _ _ _ CenteredCutRegressions.coefficients_exact, node_numbers.2.1]
    norm_num

def hiddenForce (q : ℝ) : ℝ := (q * (q - 1 / 3) * (q - 1)) ^ 2

theorem force_samples_do_not_bound_interval :
    hiddenForce 0 = 0 ∧ hiddenForce (1 / 3) = 0 ∧ hiddenForce 1 = 0 ∧ hiddenForce (1 / 2) = 1 / 576 ∧
      ¬ (∀ q ∈ Set.Icc (0 : ℝ) 1, |hiddenForce q| ≤ 0) := by
  refine ⟨by norm_num [hiddenForce], by norm_num [hiddenForce], by norm_num [hiddenForce],
    by norm_num [hiddenForce], ?_⟩
  intro all
  have middle := all (1 / 2) (by norm_num)
  norm_num [hiddenForce] at middle

theorem hidden_source_force :
    Projection.P flowGrid flowAdmitted flowC flowPositive (hiddenForce 0 • mode) = 0 ∧
    Projection.P flowGrid flowAdmitted flowC flowPositive (hiddenForce (1 / 3) • mode) = 0 ∧
    Projection.P flowGrid flowAdmitted flowC flowPositive (hiddenForce 1 • mode) = 0 ∧
    Projection.P flowGrid flowAdmitted flowC flowPositive (hiddenForce (1 / 2) • mode) ≠ 0 := by
  simp only [map_smul, Projection.P_solenoidal flowGrid flowAdmitted flowC flowPositive mode mode_closed]
  norm_num [hiddenForce]
  exact mode_nonzero

theorem zero_time_zero_rate_controls (radius eta duration : ℝ) :
    propagate radius 0 eta duration = radius + eta * duration ∧
    propagate radius (-28) eta 0 = radius ∧ propagate 0 (-28) 0 duration = 0 := by
  norm_num [propagate, gronwallBound]

end
end Navier.Channel3.Certificate.TrajectoryFlowRegressions
