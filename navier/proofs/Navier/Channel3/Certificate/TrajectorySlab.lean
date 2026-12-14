import Navier.Channel3.Certificate.TrajectoryPath
import Mathlib.Analysis.ODE.Gronwall

/-! Conditional comparison with one continuous source-model reference. -/

open Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.TrajectorySlab

open FaceTable PressureGraph WallOperators WallGap TrajectoryPath TrajectoryAlgebra
noncomputable section

structure Curve (grid : ChannelLayout3) (left right : ℝ) (w wdot : ℝ → Field grid) : Prop where
  continuous : ContinuousOn w (Set.Icc left right)
  derivative : ∀ q ∈ Set.Ico left right, HasDerivWithinAt w (wdot q) (Set.Ici q) q

structure Reference (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (left right : ℝ) (force u : ℝ → Field grid) : Prop where
  continuous : ContinuousOn u (Set.Icc left right)
  closed : ∀ q ∈ Set.Icc left right, SourceSolenoidal grid admitted c (u q)
  derivative : ∀ q ∈ Set.Ico left right,
    HasDerivWithinAt u (field grid admitted c positive rate (force q) (u q)) (Set.Ici q) q

structure Bounds (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (left right : ℝ) (w wdot force approximateForce : ℝ → Field grid) where
  R : ℝ
  W : ℝ
  lift : ℝ
  gamma : ℝ
  forcing : ℝ
  k : ℝ
  R_nonnegative : 0 ≤ R
  W_nonnegative : 0 ≤ W
  lift_nonnegative : 0 ≤ lift
  gamma_nonnegative : 0 ≤ gamma
  forcing_nonnegative : 0 ≤ forcing
  k_upper : kappa grid c ≤ k
  raw : ∀ q ∈ Set.Icc left right,
    countedNorm grid (rawResidual grid admitted c rate (w q) (wdot q) (approximateForce q)) ≤ R
  velocity : ∀ q ∈ Set.Icc left right, countedNorm grid (w q) ≤ W
  divergence : ∀ q ∈ Set.Icc left right,
    Semantics.PressureBounds.squareSum (divergenceMap grid admitted c (w q)) ≤ PressureGap.ell grid c * lift ^ 2
  strain : ∀ q ∈ Set.Icc left right, (streamingGamma grid admitted c (w q) : ℝ) ≤ gamma
  force : ∀ q ∈ Set.Icc left right,
    countedNorm grid (Projection.P grid admitted c positive (force q - approximateForce q)) ≤ forcing

variable {grid : ChannelLayout3} {admitted : AdmittedIntegerLayout grid}
  {c : Axis3 → ℝ≥0} {positive : Positive c} {rate : Axis3 → ℝ≥0}
  {left right : ℝ} {w wdot force approximateForce u : ℝ → Field grid}

def Bounds.epsilon (b : Bounds grid admitted c positive rate left right w wdot force approximateForce) : ℝ :=
  b.R + (delta grid rate + 2 * b.k * b.W) * b.lift

def Bounds.eta (b : Bounds grid admitted c positive rate left right w wdot force approximateForce) : ℝ :=
  b.epsilon + b.forcing

def Bounds.growth (b : Bounds grid admitted c positive rate left right w wdot force approximateForce) : ℝ :=
  b.gamma + b.k * b.lift - lambdaL grid rate

theorem Bounds.epsilon_nonnegative (b : Bounds grid admitted c positive rate left right w wdot force approximateForce) :
    0 ≤ b.epsilon := by
  have kp : 0 ≤ b.k := (kappa_nonnegative grid c).trans b.k_upper
  exact add_nonneg b.R_nonnegative (mul_nonneg
    (add_nonneg (delta_nonnegative grid admitted rate) (mul_nonneg (mul_nonneg (by norm_num) kp) b.W_nonnegative))
    b.lift_nonnegative)

theorem Bounds.eta_nonnegative (b : Bounds grid admitted c positive rate left right w wdot force approximateForce) :
    0 ≤ b.eta := add_nonneg b.epsilon_nonnegative b.forcing_nonnegative

def center (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (w : ℝ → Field grid) (q : ℝ) : Field grid :=
  Projection.P grid admitted c positive (w q)

def error (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (u w : ℝ → Field grid) (q : ℝ) : Field grid :=
  u q - center grid admitted c positive w q

def errorDot (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (force u wdot : ℝ → Field grid) (q : ℝ) : Field grid :=
  field grid admitted c positive rate (force q) (u q) - Projection.P grid admitted c positive (wdot q)

theorem force_difference (f g v : Field grid) :
    field grid admitted c positive rate f v - field grid admitted c positive rate g v =
      Projection.P grid admitted c positive (f - g) := by
  rw [field_positive, field_positive, ← map_sub]
  congr 1
  abel

theorem error_derivative (reference : Reference grid admitted c positive rate left right force u)
    (curve : Curve grid left right w wdot) (q : ℝ) (inside : q ∈ Set.Ico left right) :
    HasDerivWithinAt (error grid admitted c positive u w)
      (errorDot grid admitted c positive rate force u wdot q) (Set.Ici q) q :=
  (reference.derivative q inside).sub (projected_derivative grid admitted c positive w (wdot q) q (curve.derivative q inside))

theorem error_closed (reference : Reference grid admitted c positive rate left right force u)
    (q : ℝ) (inside : q ∈ Set.Icc left right) :
    SourceSolenoidal grid admitted c (error grid admitted c positive u w q) := by
  have du : divergenceMap grid admitted c (u q) = 0 := funext (reference.closed q inside)
  intro cell
  have zero : divergenceMap grid admitted c (error grid admitted c positive u w q) = 0 := by
    simp only [error, center, map_sub, du, Projection.divergence_P, sub_self]
  exact congrFun zero cell

theorem residual_bound (b : Bounds grid admitted c positive rate left right w wdot force approximateForce)
    (q : ℝ) (inside : q ∈ Set.Icc left right) :
    countedNorm grid (repairedResidual grid admitted c positive rate (w q) (wdot q) (approximateForce q)) ≤ b.epsilon :=
  repair_from_divergence grid admitted c positive rate (w q) (wdot q) (approximateForce q)
    b.R b.W b.lift b.k b.W_nonnegative b.lift_nonnegative b.k_upper
    (b.raw q inside) (b.velocity q inside) (b.divergence q inside)

theorem error_equation (q : ℝ) :
    errorDot grid admitted c positive rate force u wdot q =
      (field grid admitted c positive rate (approximateForce q) (u q) -
        field grid admitted c positive rate (approximateForce q) (center grid admitted c positive w q)) +
      Projection.P grid admitted c positive (force q - approximateForce q) -
      repairedResidual grid admitted c positive rate (w q) (wdot q) (approximateForce q) := by
  have change_force := force_difference (grid := grid) (admitted := admitted) (c := c) (positive := positive)
    (rate := rate) (force q) (approximateForce q) (u q)
  unfold errorDot repairedResidual center
  rw [show field grid admitted c positive rate (force q) (u q) =
      field grid admitted c positive rate (approximateForce q) (u q) +
        Projection.P grid admitted c positive (force q - approximateForce q) by
    linear_combination change_force]
  abel

theorem error_work (reference : Reference grid admitted c positive rate left right force u)
    (b : Bounds grid admitted c positive rate left right w wdot force approximateForce)
    (q : ℝ) (inside : q ∈ Set.Icc left right) :
    pair grid (error grid admitted c positive u w q) (errorDot grid admitted c positive rate force u wdot q) ≤
      b.growth * squaredNorm grid (error grid admitted c positive u w q) +
        b.eta * countedNorm grid (error grid admitted c positive u w q) := by
  let e := error grid admitted c positive u w q
  have closed := error_closed (w := w) reference q inside
  have lift := lift_from_divergence grid admitted c positive (w q) b.lift b.lift_nonnegative (b.divergence q inside)
  have relative := repaired_rate grid admitted c positive rate (approximateForce q) (w q) e closed
    b.lift b.gamma b.k b.k_upper (b.strain q inside) lift
  have same : Projection.P grid admitted c positive (w q) + e = u q := by dsimp [e, error, center]; abel
  rw [same] at relative
  have forcing := (le_abs_self (pair grid e (Projection.P grid admitted c positive (force q - approximateForce q)))).trans
    ((pair_cauchy grid e _).trans (mul_le_mul_of_nonneg_left (b.force q inside) (counted_nonnegative grid e)))
  have defect := (neg_le_abs (pair grid e (repairedResidual grid admitted c positive rate (w q) (wdot q) (approximateForce q)))).trans
    ((pair_cauchy grid e _).trans (mul_le_mul_of_nonneg_left (residual_bound b q inside) (counted_nonnegative grid e)))
  have decomposition : pair grid e (errorDot grid admitted c positive rate force u wdot q) =
      pair grid e (field grid admitted c positive rate (approximateForce q) (u q) -
        field grid admitted c positive rate (approximateForce q) (Projection.P grid admitted c positive (w q))) +
      pair grid e (Projection.P grid admitted c positive (force q - approximateForce q)) +
      -pair grid e (repairedResidual grid admitted c positive rate (w q) (wdot q) (approximateForce q)) := by
    rw [error_equation (w := w) (approximateForce := approximateForce)]
    simp only [center, pair, sub_eq_add_neg, Pi.add_apply, Pi.neg_apply, mul_add,
      mul_neg, sum_add_distrib, sum_neg_distrib]
  change pair grid e _ ≤ b.growth * squaredNorm grid e + b.eta * countedNorm grid e
  rw [decomposition]
  calc
    _ ≤ (b.growth * squaredNorm grid e + countedNorm grid e * b.forcing) + countedNorm grid e * b.epsilon :=
      add_le_add (add_le_add relative forcing) defect
    _ = b.growth * squaredNorm grid e + b.eta * countedNorm grid e := by
      unfold Bounds.eta
      ring

theorem zero_error_dot (b : Bounds grid admitted c positive rate left right w wdot force approximateForce)
    (q : ℝ) (inside : q ∈ Set.Icc left right) (zero : error grid admitted c positive u w q = 0) :
    countedNorm grid (errorDot grid admitted c positive rate force u wdot q) ≤ b.eta := by
  have same : u q = center grid admitted c positive w q := sub_eq_zero.mp zero
  rw [error_equation (w := w) (approximateForce := approximateForce), same, sub_self, zero_add]
  calc
    _ ≤ countedNorm grid (Projection.P grid admitted c positive (force q - approximateForce q)) +
        countedNorm grid (repairedResidual grid admitted c positive rate (w q) (wdot q) (approximateForce q)) :=
      StageResidual.counted_sub grid _ _
    _ ≤ b.forcing + b.epsilon := add_le_add (b.force q inside) (residual_bound b q inside)
    _ = b.eta := by rw [Bounds.eta, add_comm]

theorem error_norm_liminf (reference : Reference grid admitted c positive rate left right force u)
    (curve : Curve grid left right w wdot)
    (b : Bounds grid admitted c positive rate left right w wdot force approximateForce)
    (q : ℝ) (inside : q ∈ Set.Ico left right) (r : ℝ)
    (above : b.growth * countedNorm grid (error grid admitted c positive u w q) + b.eta < r) :
    ∃ᶠ z in nhdsWithin q (Set.Ioi q), (z - q)⁻¹ *
      (countedNorm grid (error grid admitted c positive u w z) - countedNorm grid (error grid admitted c positive u w q)) < r := by
  have cc : q ∈ Set.Icc left right := ⟨inside.1, inside.2.le⟩
  have derivative := error_derivative reference curve q inside
  by_cases zero : countedNorm grid (error grid admitted c positive u w q) = 0
  · have ze := (counted_eq_zero grid _).mp zero
    have bound := zero_error_dot b q cc ze
    have above_zero : b.eta < r := by simpa only [zero, mul_zero, zero_add] using above
    have strict : ‖pack grid (errorDot grid admitted c positive rate force u wdot q)‖ < r := by
      rw [pack_norm]
      exact bound.trans_lt above_zero
    simpa only [pack_norm] using (packed_derivative grid _ _ q derivative).liminf_right_slope_norm_le strict
  · have nonnegative := counted_nonnegative grid (error grid admitted c positive u w q)
    have strictly_positive : 0 < countedNorm grid (error grid admitted c positive u w q) :=
      lt_of_le_of_ne nonnegative (Ne.symm zero)
    have work := error_work reference b q cc
    rw [← counted_squared] at work
    have bound : pair grid (error grid admitted c positive u w q) (errorDot grid admitted c positive rate force u wdot q) /
        countedNorm grid (error grid admitted c positive u w q) ≤
        b.growth * countedNorm grid (error grid admitted c positive u w q) + b.eta := by
      apply (div_le_iff₀ strictly_positive).mpr
      nlinarith
    have deriv := norm_derivative_of_nonzero grid _ _ q derivative zero
    simpa only [slope_def_module, smul_eq_mul] using deriv.liminf_right_slope_le (bound.trans_lt above)

def beta (growth duration : ℝ) : ℝ := if growth = 0 then duration else (Real.exp (growth * duration) - 1) / growth

def propagate (radius growth eta duration : ℝ) : ℝ := gronwallBound radius growth eta duration

theorem propagate_formula (radius growth eta duration : ℝ) :
    propagate radius growth eta duration = Real.exp (growth * duration) * radius + beta growth duration * eta := by
  by_cases zero : growth = 0
  · simp [propagate, gronwallBound, beta, zero, mul_comm]
  · simp only [propagate, gronwallBound, beta, if_neg zero]
    ring

theorem beta_nonnegative (growth duration : ℝ) (time : 0 ≤ duration) : 0 ≤ beta growth duration := by
  by_cases zero : growth = 0
  · simpa [beta, zero] using time
  · rw [beta, if_neg zero]
    rcases lt_or_gt_of_ne zero with negative | positive
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg negative.le time))) negative.le
    · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg positive.le time))) positive.le

theorem propagate_zero_time (radius growth eta : ℝ) : propagate radius growth eta 0 = radius := gronwallBound_x0 _ _ _
theorem propagate_zero_rate (radius eta duration : ℝ) : propagate radius 0 eta duration = radius + eta * duration := by
  simp [propagate, gronwallBound]
theorem propagate_zero_forcing (radius growth duration : ℝ) :
    propagate radius growth 0 duration = radius * Real.exp (growth * duration) := gronwallBound_ε0 _ _ _
theorem propagate_zero (growth duration : ℝ) : propagate 0 growth 0 duration = 0 := gronwallBound_ε0_δ0 _ _

theorem propagate_mono_radius (small large growth eta duration : ℝ) (bound : small ≤ large) :
    propagate small growth eta duration ≤ propagate large growth eta duration := by
  rw [propagate_formula, propagate_formula]
  exact add_le_add (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le) le_rfl

theorem propagate_nonnegative (radius growth eta duration : ℝ) (rr : 0 ≤ radius) (ee : 0 ≤ eta) (time : 0 ≤ duration) :
    0 ≤ propagate radius growth eta duration := by
  rw [propagate_formula]
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le rr) (mul_nonneg (beta_nonnegative growth duration time) ee)

theorem slab_radius (reference : Reference grid admitted c positive rate left right force u)
    (curve : Curve grid left right w wdot)
    (b : Bounds grid admitted c positive rate left right w wdot force approximateForce)
    (radius : ℝ) (initial : countedNorm grid (error grid admitted c positive u w left) ≤ radius) :
    ∀ q ∈ Set.Icc left right, countedNorm grid (error grid admitted c positive u w q) ≤
      propagate radius b.growth b.eta (q - left) := by
  have continuous := (pack grid).continuous.comp_continuousOn
    (reference.continuous.sub ((projection grid admitted c positive).continuous.comp_continuousOn curve.continuous))
  have norm_continuous : ContinuousOn (fun q => countedNorm grid (error grid admitted c positive u w q)) (Set.Icc left right) := by
    have norm_continuous := continuous.norm
    change ContinuousOn (fun q => ‖pack grid (error grid admitted c positive u w q)‖) (Set.Icc left right) at norm_continuous
    simpa only [pack_norm] using norm_continuous
  exact le_gronwallBound_of_liminf_deriv_right_le norm_continuous
    (fun q inside r above => error_norm_liminf reference curve b q inside r above) initial (fun _ _ => le_rfl)

theorem raw_radius (reference : Reference grid admitted c positive rate left right force u)
    (curve : Curve grid left right w wdot)
    (b : Bounds grid admitted c positive rate left right w wdot force approximateForce)
    (radius : ℝ) (initial : countedNorm grid (error grid admitted c positive u w left) ≤ radius)
    (q : ℝ) (inside : q ∈ Set.Icc left right) :
    countedNorm grid (u q - w q) ≤ propagate radius b.growth b.eta (q - left) + b.lift := by
  have split : u q - w q = error grid admitted c positive u w q - Projection.Q grid admitted c positive (w q) := by
    dsimp [error, center]
    rw [Projection.P_apply]
    abel
  rw [split]
  exact (StageResidual.counted_sub grid _ _).trans (add_le_add
    (slab_radius reference curve b radius initial q inside)
    (lift_from_divergence grid admitted c positive (w q) b.lift b.lift_nonnegative (b.divergence q inside)))

theorem slab_volume_radius (reference : Reference grid admitted c positive rate left right force u)
    (curve : Curve grid left right w wdot)
    (b : Bounds grid admitted c positive rate left right w wdot force approximateForce)
    (volume radius : ℝ) (volume_positive : 0 < volume)
    (initial : countedNorm grid (error grid admitted c positive u w left) ≤ radius)
    (q : ℝ) (inside : q ∈ Set.Icc left right) :
    volumeNorm grid volume (error grid admitted c positive u w q) ≤
      Real.sqrt volume * propagate radius b.growth b.eta (q - left) := by
  exact mul_le_mul_of_nonneg_left (slab_radius reference curve b radius initial q inside)
    (Real.sqrt_pos.mpr volume_positive).le

theorem affine_curve (grid : ChannelLayout3) (left right : ℝ) (u0 u1 : Field grid) :
    Curve grid left right (affine grid left right u0 u1) (fun _ => affineDot grid left right u0 u1) where
  continuous := (show Continuous (affine grid left right u0 u1) from
    continuous_iff_continuousAt.mpr (fun q => (affine_derivative grid left right u0 u1 q).continuousAt)).continuousOn
  derivative q _ := (affine_derivative grid left right u0 u1 q).hasDerivWithinAt

theorem quadratic_curve (grid : ChannelLayout3) (left middle right : ℝ) (u0 u1 u2 : Field grid) :
    Curve grid left right (TrajectoryPath.quadratic grid left middle right u0 u1 u2)
      (quadraticDot grid left middle right u0 u1 u2) where
  continuous := (show Continuous (TrajectoryPath.quadratic grid left middle right u0 u1 u2) from
    continuous_iff_continuousAt.mpr (fun q => (quadratic_derivative grid left middle right u0 u1 u2 q).continuousAt)).continuousOn
  derivative q _ := (quadratic_derivative grid left middle right u0 u1 u2 q).hasDerivWithinAt

theorem initial_projection_bound (reference_value raw : Field grid)
    (closed : SourceSolenoidal grid admitted c reference_value) (radius : ℝ)
    (raw_mismatch : countedNorm grid (reference_value - raw) ≤ radius) :
    countedNorm grid (reference_value - Projection.P grid admitted c positive raw) ≤ radius := by
  have identity : Projection.P grid admitted c positive (reference_value - raw) =
      reference_value - Projection.P grid admitted c positive raw := by
    rw [map_sub, Projection.P_solenoidal grid admitted c positive reference_value closed]
  rw [← identity]
  exact (Projection.P_nonincreasing grid admitted c positive _).trans raw_mismatch

theorem initial_mismatch_split (reference_value raw : Field grid)
    (closed : SourceSolenoidal grid admitted c reference_value) :
    squaredNorm grid (reference_value - raw) =
      squaredNorm grid (reference_value - Projection.P grid admitted c positive raw) +
        squaredNorm grid (Projection.Q grid admitted c positive raw) := by
  have split := Projection.pythagoras grid admitted c positive (reference_value - raw)
  rw [map_sub, Projection.P_solenoidal grid admitted c positive reference_value closed,
    map_sub, Projection.Q_solenoidal grid admitted c positive reference_value closed, zero_sub] at split
  simpa only [squaredNorm, Pi.neg_apply, neg_sq] using split

end
end Navier.Channel3.Certificate.TrajectorySlab
