import Navier.Channel3.Certificate.StageAlgebra
import Navier.Channel3.Certificate.Gershgorin
import Navier.Channel3.Certificate.Variation
import Navier.Channel3.CenteredStokes

/-! Original-source stage equations and their projected certificate estimates. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.StageResidual

open FaceTable PressureGraph StageAlgebra WallOperators WallGap
noncomputable section

def convectionStages (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Stages method grid) : Stages method grid :=
  fun stage => CenteredTransport.convection grid admitted c (u stage)

def gradientStages (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (p : Pressures method grid) : Stages method grid :=
  fun stage => gradientMap grid admitted c (p stage)

def bare (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ) (forces u : Stages method grid) : Stages method grid :=
  derivative method grid dt old u + convectionStages method grid admitted c u +
    liftMap method grid (viscousMap grid admitted rate) u - forces

def residual (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ) (forces u : Stages method grid)
    (pressures : Pressures method grid) : Stages method grid :=
  bare method grid admitted c rate dt old forces u + gradientStages method grid admitted c pressures

def rootMap (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ)
    (forces : Stages method grid) (u : RootSpace method grid admitted c) : RootSpace method grid admitted c :=
  project method grid admitted c positive (bare method grid admitted c rate dt old forces (decode method grid admitted c u))

theorem be_residual_contact (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ) (forces u : Stages .backwardEuler grid)
    (pressures : Pressures .backwardEuler grid) :
    residual .backwardEuler grid admitted c rate dt old forces u pressures 0 =
      CenteredStokes.residual grid admitted c rate dt old (u 0) (forces 0) (pressures 0) := by
  funext face
  change derivative .backwardEuler grid dt old u 0 face + CenteredTransport.convection grid admitted c (u 0) face +
    viscousMap grid admitted rate (u 0) face - forces 0 face + gradientMap grid admitted c (pressures 0) face = _
  rw [be_derivative, viscous_row]
  unfold CenteredStokes.residual
  change _ + (FaceTable.model grid admitted c).gradient (pressures 0) face = _
  ring

theorem radau_residual_contact (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ) (forces u : Stages .radau grid)
    (pressures : Pressures .radau grid) (stage : Fin 2) :
    residual .radau grid admitted c rate dt old forces u pressures stage =
      CenteredStokes.radauResidual grid admitted c rate dt old u forces pressures stage := by
  funext face
  change derivative .radau grid dt old u stage face + CenteredTransport.convection grid admitted c (u stage) face +
    viscousMap grid admitted rate (u stage) face - forces stage face + gradientMap grid admitted c (pressures stage) face = _
  rw [radau_derivative, viscous_row]
  unfold CenteredStokes.radauResidual
  change _ + (FaceTable.model grid admitted c).gradient (pressures stage) face = _
  ring

def sigma : Method → ℝ | .backwardEuler => 1 | .radau => 2

def numerator (method : Method) (grid : ChannelLayout3) (old : Faces grid → ℝ) (u : Stages method grid) : Stages method grid :=
  match method with
  | .backwardEuler => fun _ face => u 0 face - old face
  | .radau => RadauWork.numerator old u

def scaledResidual (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ) (forces u : Stages method grid)
    (pressures : Pressures method grid) : Stages method grid :=
  numerator method grid old u + (sigma method * dt) •
    (convectionStages method grid admitted c u + liftMap method grid (viscousMap grid admitted rate) u +
      gradientStages method grid admitted c pressures - forces)

theorem numerator_derivative (method : Method) (grid : ChannelLayout3) (dt : ℝ) (nonzero : dt ≠ 0)
    (old : Faces grid → ℝ) (u : Stages method grid) :
    numerator method grid old u = (sigma method * dt) • derivative method grid dt old u := by
  funext stage face
  cases method with
  | backwardEuler =>
    fin_cases stage
    change u 0 face - old face = (1 * dt) * derivative .backwardEuler grid dt old u 0 face
    rw [be_derivative, one_mul]
    field_simp
  | radau =>
    change RadauWork.numerator old u stage face = (2 * dt) * derivative .radau grid dt old u stage face
    rw [radau_derivative, RadauWork.derivative]
    field_simp

theorem scaled_eq (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (nonzero : dt ≠ 0) (old : Faces grid → ℝ)
    (forces u : Stages method grid) (pressures : Pressures method grid) :
    scaledResidual method grid admitted c rate dt old forces u pressures =
      (sigma method * dt) • residual method grid admitted c rate dt old forces u pressures := by
  rw [scaledResidual, numerator_derivative method grid dt nonzero]
  funext stage face
  simp only [residual, bare, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem scaled_norm (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (positive : 0 < dt) (old : Faces grid → ℝ)
    (forces u : Stages method grid) (pressures : Pressures method grid) (stage : Fin (count method)) :
    countedNorm grid (scaledResidual method grid admitted c rate dt old forces u pressures stage) =
      sigma method * dt * countedNorm grid (residual method grid admitted c rate dt old forces u pressures stage) := by
  rw [scaled_eq method grid admitted c rate dt (ne_of_gt positive)]
  change countedNorm grid ((sigma method * dt) • residual method grid admitted c rate dt old forces u pressures stage) = _
  rw [counted_smul, abs_of_pos]
  cases method <;> simp only [sigma] <;> positivity

theorem radau_scaled_contact (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ) (forces u : Stages .radau grid)
    (pressures : Pressures .radau grid) (stage : Fin 2) :
    scaledResidual .radau grid admitted c rate dt old forces u pressures stage =
      CenteredStokes.radauScaledResidual grid admitted c rate dt old u forces pressures stage := by
  funext face
  change RadauWork.numerator old u stage face + (2 * dt) *
    (CenteredTransport.convection grid admitted c (u stage) face + viscousMap grid admitted rate (u stage) face +
      gradientMap grid admitted c (pressures stage) face - forces stage face) = _
  rw [viscous_row]
  rfl

theorem projection_pair (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (e : RootSpace method grid admitted c) (u : Stages method grid) :
    inner ℝ e (project method grid admitted c positive u) =
      stagePair method grid (decode method grid admitted c e) u := by
  rw [← decode_pair, decode_project]
  unfold stagePair weighted
  apply sum_congr rfl
  intro stage _
  change _ * pair grid _ (Projection.P grid admitted c positive (u stage)) = _
  rw [Projection.P_self_adjoint, Projection.P_solenoidal grid admitted c positive _ (decode_closed method grid admitted c e stage)]

theorem root_pair (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ)
    (forces : Stages method grid) (e u : RootSpace method grid admitted c) :
    inner ℝ e (rootMap method grid admitted c positive rate dt old forces u) =
      stagePair method grid (decode method grid admitted c e)
        (bare method grid admitted c rate dt old forces (decode method grid admitted c u)) :=
  projection_pair method grid admitted c positive e _

structure Problem (method : Method) (grid : ChannelLayout3) where
  c : Axis3 → ℝ≥0
  positive : Positive c
  rate : Axis3 → ℝ≥0
  rate_positive : ∀ direction, 0 < rate direction
  dt : ℝ
  dt_positive : 0 < dt
  old : Faces grid → ℝ
  forces : Stages method grid

structure Submission (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) where
  velocity : Stages method grid
  pressure : Pressures method grid
  gauge : ∀ stage, pressure stage (cell0 grid admitted) = 0

def solutionMap {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) : RootSpace method grid admitted problem.c → RootSpace method grid admitted problem.c :=
  rootMap method grid admitted problem.c problem.positive problem.rate problem.dt problem.old problem.forces

def center {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted) : RootSpace method grid admitted problem.c :=
  project method grid admitted problem.c problem.positive submission.velocity

structure Estimates {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted) where
  momentum : Fin (count method) → ℝ≥0
  continuity : Fin (count method) → ℝ≥0
  velocity : Fin (count method) → ℝ≥0
  gamma : Fin (count method) → ℝ≥0
  kappaUpper : ℝ≥0
  momentum_bound : ∀ stage, countedNorm grid
    (residual method grid admitted problem.c problem.rate problem.dt problem.old problem.forces submission.velocity submission.pressure stage) ≤ momentum stage
  continuity_bound : ∀ stage, Semantics.PressureBounds.squareSum
    (divergenceMap grid admitted problem.c (submission.velocity stage)) ≤ (continuity stage : ℝ) ^ 2
  velocity_bound : ∀ stage, countedNorm grid (submission.velocity stage) ≤ velocity stage
  gamma_bound : ∀ stage, streamingGamma grid admitted problem.c (submission.velocity stage) ≤ gamma stage
  kappa_bound : kappa grid problem.c ≤ kappaUpper

def beta (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) : ℝ :=
  if ny grid = 1 then min (4 * (c .X : ℝ) / nx grid) (4 * (c .Z : ℝ) / nz grid)
  else min (4 * (c .X : ℝ) / nx grid) (min (2 * (c .Y : ℝ) / ny grid) (4 * (c .Z : ℝ) / nz grid))

theorem square_min (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ^ 2 = min (a ^ 2) (b ^ 2) := by
  by_cases order : a ≤ b
  · rw [min_eq_left order, min_eq_left (by nlinarith)]
  · have reverse : b ≤ a := le_of_not_ge order
    rw [min_eq_right reverse, min_eq_right (by nlinarith)]

theorem beta_squared (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) : beta grid c ^ 2 = PressureGap.ell grid c := by
  have x : 0 ≤ 4 * (c .X : ℝ) / nx grid := by positivity
  have y : 0 ≤ 2 * (c .Y : ℝ) / ny grid := by positivity
  have z : 0 ≤ 4 * (c .Z : ℝ) / nz grid := by positivity
  simp only [beta, PressureGap.ell, PressureGap.ellX, PressureGap.ellY, PressureGap.ellZ]
  split_ifs
  · rw [square_min _ _ x z]
    congr 1 <;> ring
  · rw [square_min _ _ x (le_min y z), square_min _ _ y z]
    congr 1
    · ring
    · congr 1 <;> ring

theorem beta_positive (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) : 0 < beta grid c := by
  have hx : (0 : ℝ) < c .X := positive .X
  have hy : (0 : ℝ) < c .Y := positive .Y
  have hz : (0 : ℝ) < c .Z := positive .Z
  have nxPositive : 0 < nx grid := by have := admitted.nx_min; omega
  have nyPositive : 0 < ny grid := by have := admitted.ny_min; omega
  have nzPositive : 0 < nz grid := by have := admitted.nz_min; omega
  unfold beta
  split_ifs <;> positivity

def liftRadius {method : Method} {grid : ChannelLayout3} {admitted : AdmittedIntegerLayout grid}
    {problem : Problem method grid} {submission : Submission method grid admitted}
    (estimates : Estimates admitted problem submission) (stage : Fin (count method)) : ℝ :=
  (estimates.continuity stage : ℝ) / beta grid problem.c

theorem lift_radius_nonnegative {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (stage : Fin (count method)) :
    0 ≤ liftRadius estimates stage := div_nonneg (estimates.continuity stage).coe_nonneg (beta_positive grid admitted problem.c problem.positive).le

theorem repair_bound {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (stage : Fin (count method)) :
    countedNorm grid (Projection.Q grid admitted problem.c problem.positive (submission.velocity stage)) ≤ liftRadius estimates stage := by
  have lift := Projection.continuity_lift_squared grid admitted problem.c problem.positive (submission.velocity stage)
  have residualBound := estimates.continuity_bound stage
  have positive := beta_positive grid admitted problem.c problem.positive
  apply counted_le_of_squared grid _ _ (lift_radius_nonnegative admitted problem submission estimates stage)
  rw [← beta_squared] at lift
  unfold liftRadius
  rw [div_pow]
  apply (le_div_iff₀ (sq_pos_of_pos positive)).mpr
  nlinarith

def g {method : Method} {grid : ChannelLayout3} {admitted : AdmittedIntegerLayout grid}
    {problem : Problem method grid} {submission : Submission method grid admitted}
    (estimates : Estimates admitted problem submission) (stage : Fin (count method)) : ℝ :=
  (estimates.gamma stage : ℝ) + (estimates.kappaUpper : ℝ) * liftRadius estimates stage

def eta {method : Method} {grid : ChannelLayout3} {admitted : AdmittedIntegerLayout grid}
    {problem : Problem method grid} {submission : Submission method grid admitted}
    (estimates : Estimates admitted problem submission) (stage : Fin (count method)) : ℝ :=
  (estimates.momentum stage : ℝ) +
    (delta grid problem.rate + 2 * (estimates.kappaUpper : ℝ) * estimates.velocity stage) * liftRadius estimates stage

def epsilon {method : Method} {grid : ChannelLayout3} {admitted : AdmittedIntegerLayout grid}
    {problem : Problem method grid} {submission : Submission method grid admitted}
    (estimates : Estimates admitted problem submission) : ℝ := Real.sqrt (weighted method (fun stage => eta estimates stage ^ 2))

def variationConstant {method : Method} {grid : ChannelLayout3} {admitted : AdmittedIntegerLayout grid}
    {problem : Problem method grid} {submission : Submission method grid admitted}
    (estimates : Estimates admitted problem submission) : ℝ :=
  (estimates.kappaUpper : ℝ) / Real.sqrt (minimumWeight method)

def stageMax (method : Method) (q : Fin (count method) → ℝ) : ℝ :=
  match method with | .backwardEuler => q 0 | .radau => max (q 0) (q 1)

theorem le_stageMax (method : Method) (q : Fin (count method) → ℝ) (stage : Fin (count method)) : q stage ≤ stageMax method q := by
  cases method <;> fin_cases stage
  · exact le_refl _
  · exact le_max_left _ _
  · exact le_max_right _ _

def margin {method : Method} {grid : ChannelLayout3} {admitted : AdmittedIntegerLayout grid}
    {problem : Problem method grid} {submission : Submission method grid admitted}
    (estimates : Estimates admitted problem submission) : ℝ :=
  1 / problem.dt + lambdaL grid problem.rate - stageMax method (g estimates)

theorem counted_neg (grid : ChannelLayout3) (u : Faces grid → ℝ) : countedNorm grid (-u) = countedNorm grid u := by
  have identity := counted_smul grid (-1) u
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using identity

theorem bilinear_sub_left (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w z : Faces grid → ℝ) :
    B grid admitted c (v - w) z = B grid admitted c v z - B grid admitted c w z := by
  rw [sub_eq_add_neg]
  have negative : B grid admitted c (-w) z = -B grid admitted c w z := by
    simpa only [neg_one_smul] using smul_left grid admitted c (-1) w z
  rw [add_left, negative]
  rfl

theorem bilinear_sub_right (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w z : Faces grid → ℝ) :
    B grid admitted c v (w - z) = B grid admitted c v w - B grid admitted c v z := by
  rw [sub_eq_add_neg]
  have negative : B grid admitted c v (-z) = -B grid admitted c v z := by
    simpa only [neg_one_smul] using smul_right grid admitted c (-1) v z
  rw [add_right, negative]
  rfl

theorem convection_difference (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w : Faces grid → ℝ) :
    CenteredTransport.convection grid admitted c v - CenteredTransport.convection grid admitted c w =
      B grid admitted c v (v - w) + B grid admitted c (v - w) w := by
  rw [bilinear_sub_left, bilinear_sub_right, self_eq, self_eq]
  abel

theorem convection_repair (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (u : Faces grid → ℝ) (a W k : ℝ)
    (a_nonnegative : 0 ≤ a) (W_nonnegative : 0 ≤ W) (k_upper : kappa grid c ≤ k)
    (repair : countedNorm grid (Projection.Q grid admitted c positive u) ≤ a)
    (velocity : countedNorm grid u ≤ W) :
    countedNorm grid (CenteredTransport.convection grid admitted c (Projection.P grid admitted c positive u) -
      CenteredTransport.convection grid admitted c u) ≤ 2 * k * W * a := by
  have kp : 0 ≤ k := (kappa_nonnegative grid c).trans k_upper
  have projected : countedNorm grid (Projection.P grid admitted c positive u) ≤ W :=
    (Projection.P_nonincreasing grid admitted c positive u).trans velocity
  have distance : countedNorm grid (Projection.P grid admitted c positive u - u) ≤ a := by
    have same : Projection.P grid admitted c positive u - u = -Projection.Q grid admitted c positive u := by
      rw [Projection.P_apply]
      abel
    rw [same, counted_neg]
    exact repair
  rw [convection_difference]
  have first := bilinear_norm grid admitted c (Projection.P grid admitted c positive u) (Projection.P grid admitted c positive u - u)
  have second := bilinear_norm grid admitted c (Projection.P grid admitted c positive u - u) u
  have firstBound : kappa grid c * countedNorm grid (Projection.P grid admitted c positive u) *
      countedNorm grid (Projection.P grid admitted c positive u - u) ≤ k * W * a := by
    exact mul_le_mul (mul_le_mul k_upper projected (counted_nonnegative grid _) kp) distance
      (counted_nonnegative grid _) (mul_nonneg kp W_nonnegative)
  have secondBound : kappa grid c * countedNorm grid (Projection.P grid admitted c positive u - u) * countedNorm grid u ≤ k * a * W := by
    exact mul_le_mul (mul_le_mul k_upper distance (counted_nonnegative grid _) kp) velocity
      (counted_nonnegative grid _) (mul_nonneg kp a_nonnegative)
  have total := (counted_add grid _ _).trans (add_le_add (first.trans firstBound) (second.trans secondBound))
  nlinarith

theorem P_gradient (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (q : Cells grid → ℝ) :
    Projection.P grid admitted c positive (gradientMap grid admitted c q) = 0 := by
  rw [Projection.P_apply, Projection.Q_gradient, sub_self]

theorem projected_derivative (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (dt : ℝ) (old : Faces grid → ℝ) (u : Stages method grid) :
    liftMap method grid (Projection.P grid admitted c positive)
      (derivative method grid dt old (liftMap method grid (Projection.P grid admitted c positive) u)) =
    liftMap method grid (Projection.P grid admitted c positive) (derivative method grid dt old u) := by
  let A := liftMap method grid (Projection.P grid admitted c positive)
  have idempotent : A (A u) = A u := by funext stage; exact Projection.P_idempotent grid admitted c positive (u stage)
  change A (timeLinear method grid dt (A u) + sourceTerm method grid dt old) =
    A (timeLinear method grid dt u + sourceTerm method grid dt old)
  rw [map_add, map_add]
  change liftMap method grid (Projection.P grid admitted c positive) (timeLinear method grid dt (A u)) + _ =
    liftMap method grid (Projection.P grid admitted c positive) (timeLinear method grid dt u) + _
  rw [time_lift_commute, time_lift_commute]
  change timeLinear method grid dt (A (A u)) + _ = _
  rw [idempotent]

theorem projected_repair_identity (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ)
    (forces u : Stages method grid) (pressures : Pressures method grid) :
    liftMap method grid (Projection.P grid admitted c positive)
        (bare method grid admitted c rate dt old forces (liftMap method grid (Projection.P grid admitted c positive) u)) =
      liftMap method grid (Projection.P grid admitted c positive) (residual method grid admitted c rate dt old forces u pressures) +
      liftMap method grid (Projection.P grid admitted c positive)
        (convectionStages method grid admitted c (liftMap method grid (Projection.P grid admitted c positive) u) -
          convectionStages method grid admitted c u) -
      liftMap method grid (Projection.P grid admitted c positive)
        (liftMap method grid (viscousMap grid admitted rate) (liftMap method grid (Projection.Q grid admitted c positive) u)) := by
  let A := liftMap method grid (Projection.P grid admitted c positive)
  let Bv := liftMap method grid (viscousMap grid admitted rate)
  let Qv := liftMap method grid (Projection.Q grid admitted c positive)
  have split : A u = u - Qv u := by funext stage; exact Projection.P_apply grid admitted c positive (u stage)
  have pressureZero : A (gradientStages method grid admitted c pressures) = 0 := by
    funext stage
    exact P_gradient grid admitted c positive (pressures stage)
  have viscous : A (Bv (A u)) = A (Bv u) - A (Bv (Qv u)) := by rw [split, map_sub, map_sub]
  change A (bare method grid admitted c rate dt old forces (A u)) = _
  simp only [bare, residual, map_add, map_sub]
  rw [show A (derivative method grid dt old (A u)) = A (derivative method grid dt old u)
      from projected_derivative method grid admitted c positive dt old u]
  change _ + _ + A (Bv (A u)) - _ = _
  rw [viscous]
  change _ = (A (derivative method grid dt old u) + A (convectionStages method grid admitted c u) +
      A (Bv u) - A forces + A (gradientStages method grid admitted c pressures)) +
    (A (convectionStages method grid admitted c (A u)) - A (convectionStages method grid admitted c u)) - A (Bv (Qv u))
  rw [pressureZero]
  abel

theorem counted_sub (grid : ChannelLayout3) (u v : Faces grid → ℝ) :
    countedNorm grid (u - v) ≤ countedNorm grid u + countedNorm grid v := by
  rw [sub_eq_add_neg]
  simpa only [counted_neg] using counted_add grid u (-v)

theorem eta_nonnegative {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (stage : Fin (count method)) : 0 ≤ eta estimates stage := by
  unfold eta
  exact add_nonneg (estimates.momentum stage).coe_nonneg (mul_nonneg
    (add_nonneg (delta_nonnegative grid admitted problem.rate) (by positivity))
    (lift_radius_nonnegative admitted problem submission estimates stage))

theorem projected_stage_bound {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (stage : Fin (count method)) :
    countedNorm grid (Projection.P grid admitted problem.c problem.positive
      (bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
        (liftMap method grid (Projection.P grid admitted problem.c problem.positive) submission.velocity) stage)) ≤ eta estimates stage := by
  have identity := congrFun (projected_repair_identity method grid admitted problem.c problem.positive problem.rate
    problem.dt problem.old problem.forces submission.velocity submission.pressure) stage
  change Projection.P grid admitted problem.c problem.positive _ =
    Projection.P grid admitted problem.c problem.positive (residual method grid admitted problem.c problem.rate problem.dt
      problem.old problem.forces submission.velocity submission.pressure stage) +
    Projection.P grid admitted problem.c problem.positive
      (CenteredTransport.convection grid admitted problem.c (Projection.P grid admitted problem.c problem.positive (submission.velocity stage)) -
        CenteredTransport.convection grid admitted problem.c (submission.velocity stage)) -
    Projection.P grid admitted problem.c problem.positive
      (viscousMap grid admitted problem.rate (Projection.Q grid admitted problem.c problem.positive (submission.velocity stage))) at identity
  rw [identity]
  have residualBound := (Projection.P_nonincreasing grid admitted problem.c problem.positive _).trans (estimates.momentum_bound stage)
  have convectionBound := (Projection.P_nonincreasing grid admitted problem.c problem.positive _).trans
    (convection_repair grid admitted problem.c problem.positive (submission.velocity stage)
      (liftRadius estimates stage) (estimates.velocity stage) estimates.kappaUpper
      (lift_radius_nonnegative admitted problem submission estimates stage) (estimates.velocity stage).coe_nonneg estimates.kappa_bound
      (repair_bound admitted problem submission estimates stage) (estimates.velocity_bound stage))
  have viscousBound := (WallProjection.P_viscous_Q_bound grid admitted problem.c problem.positive problem.rate (submission.velocity stage)).trans
    (mul_le_mul_of_nonneg_left (repair_bound admitted problem submission estimates stage) (delta_nonnegative grid admitted problem.rate))
  have total := (counted_sub grid _ _).trans (add_le_add
    ((counted_add grid _ _).trans (add_le_add residualBound convectionBound)) viscousBound)
  unfold eta
  nlinarith

theorem projected_residual_bound {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) :
    ‖solutionMap admitted problem (center admitted problem submission)‖ ≤ epsilon estimates := by
  rw [← decode_norm method grid admitted problem.c]
  change stageNorm method grid (decode method grid admitted problem.c
    (project method grid admitted problem.c problem.positive
      (bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
        (decode method grid admitted problem.c (project method grid admitted problem.c problem.positive submission.velocity))))) ≤ _
  rw [decode_project, decode_project]
  exact norm_le_bounds method grid _ (eta estimates) (eta_nonnegative admitted problem submission estimates)
    (projected_stage_bound admitted problem submission estimates)

def nonlinearLinear (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v e : Stages method grid) : Stages method grid :=
  fun stage => linearPart grid admitted c (v stage) (e stage)

def linearStages (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (v e : Stages method grid) : Stages method grid :=
  timeLinear method grid dt e + liftMap method grid (viscousMap grid admitted rate) e + nonlinearLinear method grid admitted c v e

theorem stagePair_add_right (method : Method) (grid : ChannelLayout3) (x y z : Stages method grid) :
    stagePair method grid x (y + z) = stagePair method grid x y + stagePair method grid x z := by
  simp only [stagePair, weighted, Pi.add_apply, Projection.pair_add_right, mul_add, sum_add_distrib]

theorem point_strain_lower (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (y e : Faces grid → ℝ) (closed : SourceSolenoidal grid admitted c e)
    (a gamma k : ℝ) (k_upper : kappa grid c ≤ k)
    (gamma_upper : (streamingGamma grid admitted c y : ℝ) ≤ gamma)
    (repair : countedNorm grid (Projection.Q grid admitted c positive y) ≤ a) :
    -(gamma + k * a) * squaredNorm grid e ≤
      pair grid e (linearPart grid admitted c (Projection.P grid admitted c positive y) e) := by
  have k_nonnegative : 0 ≤ k := (kappa_nonnegative grid c).trans k_upper
  have lower := streaming_strain_lower grid admitted c y e
  change -(streamingGamma grid admitted c y : ℝ) * squaredNorm grid e ≤ H grid admitted c y e at lower
  have splitting := H_add_candidate grid admitted c (Projection.P grid admitted c positive y) (Projection.Q grid admitted c positive y) e
  rw [Projection.split] at splitting
  have absolute := strain_absolute_bound grid admitted c (Projection.Q grid admitted c positive y) e
  rw [counted_squared] at absolute
  have rateBound := mul_le_mul k_upper repair (counted_nonnegative grid _) k_nonnegative
  have scaled := mul_le_mul_of_nonneg_right rateBound (squared_nonnegative grid e)
  have upper : H grid admitted c (Projection.Q grid admitted c positive y) e ≤ k * a * squaredNorm grid e :=
    (le_abs_self _).trans (absolute.trans scaled)
  have gammaScaled := mul_le_mul_of_nonneg_right gamma_upper (squared_nonnegative grid e)
  rw [strain_solenoidal grid admitted c _ e closed (Projection.P_source_solenoidal grid admitted c positive y)]
  nlinarith

theorem center_decode {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted) :
    decode method grid admitted problem.c (center admitted problem submission) =
      liftMap method grid (Projection.P grid admitted problem.c problem.positive) submission.velocity :=
  decode_project method grid admitted problem.c problem.positive submission.velocity

theorem center_coercivity {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (e : RootSpace method grid admitted problem.c) :
    margin estimates * ‖e‖ ^ 2 ≤ stagePair method grid (decode method grid admitted problem.c e)
      (linearStages method grid admitted problem.c problem.rate problem.dt
        (decode method grid admitted problem.c (center admitted problem submission)) (decode method grid admitted problem.c e)) := by
  let E := decode method grid admitted problem.c e
  let v := decode method grid admitted problem.c (center admitted problem submission)
  have timeBound := time_coercivity method grid problem.dt problem.dt_positive E
  have viscousBound : lambdaL grid problem.rate * stageSquared method grid E ≤
      stagePair method grid E (liftMap method grid (viscousMap grid admitted problem.rate) E) := by
    unfold stageSquared stagePair weighted
    rw [mul_sum]
    apply sum_le_sum
    intro stage _
    change lambdaL grid problem.rate * (weight method stage * squaredNorm grid (E stage)) ≤
      weight method stage * pair grid (E stage) (viscousMap grid admitted problem.rate (E stage))
    have bound := mul_le_mul_of_nonneg_left (coercivity grid admitted problem.rate (E stage))
      (le_of_lt (weight_positive method stage))
    simpa only [mul_assoc, mul_left_comm] using bound
  have nonlinearBound : -stageMax method (g estimates) * stageSquared method grid E ≤
      stagePair method grid E (nonlinearLinear method grid admitted problem.c v E) := by
    unfold stageSquared stagePair weighted
    rw [mul_sum]
    apply sum_le_sum
    intro stage _
    have upperGamma : (streamingGamma grid admitted problem.c (submission.velocity stage) : ℝ) ≤ estimates.gamma stage :=
      NNReal.coe_le_coe.mpr (estimates.gamma_bound stage)
    have point := point_strain_lower grid admitted problem.c problem.positive (submission.velocity stage) (E stage)
      (decode_closed method grid admitted problem.c e stage) (liftRadius estimates stage) (estimates.gamma stage)
      estimates.kappaUpper estimates.kappa_bound upperGamma (repair_bound admitted problem submission estimates stage)
    change -(g estimates stage) * squaredNorm grid (E stage) ≤ _ at point
    have component : v stage = Projection.P grid admitted problem.c problem.positive (submission.velocity stage) :=
      congrFun (center_decode admitted problem submission) stage
    have compare := mul_le_mul_of_nonneg_right (le_stageMax method (g estimates) stage) (squared_nonnegative grid (E stage))
    have result : -stageMax method (g estimates) * squaredNorm grid (E stage) ≤ pair grid (E stage)
        (linearPart grid admitted problem.c (v stage) (E stage)) := by
      rw [component]
      nlinarith
    have scaled := mul_le_mul_of_nonneg_left result (le_of_lt (weight_positive method stage))
    simpa only [nonlinearLinear, mul_assoc, mul_left_comm] using scaled
  have normIdentity : stageSquared method grid E = ‖e‖ ^ 2 := by
    rw [← norm_squared, decode_norm]
  change margin estimates * ‖e‖ ^ 2 ≤ stagePair method grid E (linearStages method grid admitted problem.c problem.rate problem.dt v E)
  rw [linearStages, stagePair_add_right, stagePair_add_right]
  rw [normIdentity] at timeBound viscousBound nonlinearBound
  unfold margin
  nlinarith

theorem bare_increment (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ) (forces v e : Stages method grid) :
    bare method grid admitted c rate dt old forces (v + e) =
      bare method grid admitted c rate dt old forces v +
        linearStages method grid admitted c rate dt v e + convectionStages method grid admitted c e := by
  have time : derivative method grid dt old (v + e) = derivative method grid dt old v + timeLinear method grid dt e := by
    simp only [derivative, map_add]
    abel
  have convection : convectionStages method grid admitted c (v + e) =
      convectionStages method grid admitted c v + nonlinearLinear method grid admitted c v e + convectionStages method grid admitted c e := by
    funext stage
    exact exact_increment grid admitted c (v stage) (e stage)
  simp only [bare, time, convection, map_add, linearStages]
  abel

theorem stage_self_zero (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (e : RootSpace method grid admitted c) :
    stagePair method grid (decode method grid admitted c e)
      (convectionStages method grid admitted c (decode method grid admitted c e)) = 0 := by
  unfold stagePair weighted
  apply sum_eq_zero
  intro stage _
  change _ * pair grid _ (CenteredTransport.convection grid admitted c _) = 0
  have zero := self_solenoidal grid admitted c (decode method grid admitted c e stage)
    (decode method grid admitted c e stage) (decode_closed method grid admitted c e stage)
  rw [self_eq] at zero
  rw [zero, mul_zero]

theorem radial_identity {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted) (e : RootSpace method grid admitted problem.c) :
    inner ℝ e (solutionMap admitted problem (center admitted problem submission + e)) =
      inner ℝ e (solutionMap admitted problem (center admitted problem submission)) +
        stagePair method grid (decode method grid admitted problem.c e)
          (linearStages method grid admitted problem.c problem.rate problem.dt
            (decode method grid admitted problem.c (center admitted problem submission)) (decode method grid admitted problem.c e)) := by
  simp only [solutionMap, root_pair, map_add]
  rw [bare_increment, stagePair_add_right, stagePair_add_right, stage_self_zero, add_zero]

theorem radial_bound {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (alpha : ℝ) (lower : alpha ≤ margin estimates)
    (e : RootSpace method grid admitted problem.c) :
    alpha * ‖e‖ ^ 2 - epsilon estimates * ‖e‖ ≤
      inner ℝ e (solutionMap admitted problem (center admitted problem submission + e)) := by
  have identity := radial_identity admitted problem submission e
  have linear := (mul_le_mul_of_nonneg_right lower (sq_nonneg ‖e‖)).trans
    (center_coercivity admitted problem submission estimates e)
  have absolute := abs_real_inner_le_norm e (solutionMap admitted problem (center admitted problem submission))
  have scale := mul_le_mul_of_nonneg_left (projected_residual_bound admitted problem submission estimates) (norm_nonneg e)
  have negative := neg_abs_le (inner ℝ e (solutionMap admitted problem (center admitted problem submission)))
  nlinarith

end
end Navier.Channel3.Certificate.StageResidual
