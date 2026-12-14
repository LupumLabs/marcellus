import Navier.Channel3.Certificate.StageRoot

/-! Physical stage pressure keeps the original source divergence and gauge. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.StagePressure

open FaceTable PressureGraph StageAlgebra StageResidual WallOperators WallGap
noncomputable section

def anchor (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (q : Cells grid → ℝ) : Cells grid → ℝ :=
  Semantics.PressureBounds.reanchor q (cell0 grid admitted)

theorem anchor_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (q : Cells grid → ℝ) :
    anchor grid admitted q (cell0 grid admitted) = 0 := sub_self _

theorem anchor_gradient (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (q : Cells grid → ℝ) :
    gradientMap grid admitted c (anchor grid admitted q) = gradientMap grid admitted c q := by
  funext face
  change (c (axis grid admitted face) : ℝ) *
    ((q (head grid admitted face) - q (cell0 grid admitted)) -
      (q (tail grid admitted face) - q (cell0 grid admitted))) = _
  change _ = (c (axis grid admitted face) : ℝ) * (q (head grid admitted face) - q (tail grid admitted face))
  ring

def reconstructed {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (u : Stages method grid) : Pressures method grid :=
  fun stage => anchor grid admitted (Lplus grid admitted problem.c problem.positive
    (divergenceMap grid admitted problem.c (bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces u stage)))

theorem reconstructed_gauge {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (u : Stages method grid) (stage : Fin (count method)) :
    reconstructed admitted problem u stage (cell0 grid admitted) = 0 := anchor_zero grid admitted _

theorem reconstructed_gradient {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (u : Stages method grid) (stage : Fin (count method)) :
    gradientMap grid admitted problem.c (reconstructed admitted problem u stage) =
      -Projection.Q grid admitted problem.c problem.positive
        (bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces u stage) := by
  rw [reconstructed, anchor_gradient, Projection.Q_apply, neg_neg]

theorem reconstruction_residual {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (u : RootSpace method grid admitted problem.c) :
    residual method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
      (decode method grid admitted problem.c u) (reconstructed admitted problem (decode method grid admitted problem.c u)) =
      decode method grid admitted problem.c (solutionMap admitted problem u) := by
  rw [show solutionMap admitted problem u = project method grid admitted problem.c problem.positive
    (bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces (decode method grid admitted problem.c u)) from rfl,
    decode_project]
  funext stage
  change bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces _ stage +
    gradientMap grid admitted problem.c (reconstructed admitted problem _ stage) =
      Projection.P grid admitted problem.c problem.positive _
  rw [reconstructed_gradient, Projection.P_apply]
  rfl

theorem reconstructed_solves {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (u : RootSpace method grid admitted problem.c)
    (solved : solutionMap admitted problem u = 0) :
    residual method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
      (decode method grid admitted problem.c u) (reconstructed admitted problem (decode method grid admitted problem.c u)) = 0 := by
  rw [reconstruction_residual, solved, map_zero]

theorem pressure_unique {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (u : RootSpace method grid admitted problem.c)
    (solved : solutionMap admitted problem u = 0) (p : Pressures method grid)
    (gauge : ∀ stage, p stage (cell0 grid admitted) = 0)
    (equations : residual method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
      (decode method grid admitted problem.c u) p = 0) :
    p = reconstructed admitted problem (decode method grid admitted problem.c u) := by
  funext stage
  have first := congrFun equations stage
  have second := congrFun (reconstructed_solves admitted problem u solved) stage
  have gradient : (FaceTable.model grid admitted problem.c).gradient
      (p stage - reconstructed admitted problem (decode method grid admitted problem.c u) stage) = 0 := by
    change gradientMap grid admitted problem.c (p stage - reconstructed admitted problem (decode method grid admitted problem.c u) stage) = 0
    rw [map_sub]
    funext face
    have a := congrFun first face
    have b := congrFun second face
    change _ + gradientMap grid admitted problem.c (p stage) face = 0 at a
    change _ + gradientMap grid admitted problem.c (reconstructed admitted problem (decode method grid admitted problem.c u) stage) face = 0 at b
    change gradientMap grid admitted problem.c (p stage) face -
      gradientMap grid admitted problem.c (reconstructed admitted problem (decode method grid admitted problem.c u) stage) face = 0
    linarith
  have constant := (gradient_kernel grid admitted problem.c problem.positive _).mp gradient
  funext cell
  have value := constant cell
  simp only [Pi.sub_apply, gauge stage, reconstructed_gauge, sub_self] at value
  exact sub_eq_zero.mp value

theorem solution_of_mixed {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (u : RootSpace method grid admitted problem.c) (p : Pressures method grid)
    (equations : residual method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
      (decode method grid admitted problem.c u) p = 0) : solutionMap admitted problem u = 0 := by
  apply decode_injective method grid admitted problem.c
  rw [map_zero]
  change decode method grid admitted problem.c (project method grid admitted problem.c problem.positive
    (bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces (decode method grid admitted problem.c u))) = 0
  rw [decode_project]
  have projected := congrArg (liftMap method grid (Projection.P grid admitted problem.c problem.positive)) equations
  simp only [StageResidual.residual, map_add, map_zero] at projected
  have pressureZero : liftMap method grid (Projection.P grid admitted problem.c problem.positive)
      (gradientStages method grid admitted problem.c p) = 0 := by
    funext stage
    exact P_gradient grid admitted problem.c problem.positive (p stage)
  simpa only [pressureZero, add_zero] using projected

theorem derivative_divergence {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ)
    (u : RootSpace method grid admitted c) (stage : Fin (count method)) :
    divergenceMap grid admitted c (derivative method grid dt old (decode method grid admitted c u) stage) =
      divergenceMap grid admitted c (sourceTerm method grid dt old stage) := by
  change divergenceMap grid admitted c (timeLinear method grid dt (decode method grid admitted c u) stage + _) = _
  rw [map_add, timeLinear_stage, map_sum]
  have zero : (∑ j, divergenceMap grid admitted c (timeEntry method dt stage j • decode method grid admitted c u j)) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [map_smul]
    have closed : divergenceMap grid admitted c (decode method grid admitted c u j) = 0 :=
      funext (decode_closed method grid admitted c u j)
    rw [closed, smul_zero]
  rw [zero, zero_add]

theorem be_source_divergence (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ) (u : RootSpace .backwardEuler grid admitted c) :
    divergenceMap grid admitted c (derivative .backwardEuler grid dt old (decode .backwardEuler grid admitted c u) 0) =
      (-1 / dt) • divergenceMap grid admitted c old := by
  rw [derivative_divergence]
  have source : sourceTerm .backwardEuler grid dt old 0 = (-1 / dt) • old := by
    funext face
    simp only [sourceTerm, Pi.smul_apply, smul_eq_mul]
    ring
  rw [source, map_smul]

theorem radau_source_divergence (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ) (u : RootSpace .radau grid admitted c) :
    divergenceMap grid admitted c (derivative .radau grid dt old (decode .radau grid admitted c u) 0) =
      (-2 / dt) • divergenceMap grid admitted c old ∧
    divergenceMap grid admitted c (derivative .radau grid dt old (decode .radau grid admitted c u) 1) =
      (2 / dt) • divergenceMap grid admitted c old := by
  constructor <;> rw [derivative_divergence]
  · have source : sourceTerm .radau grid dt old 0 = (-2 / dt) • old := by
      funext face
      simp only [sourceTerm, Fin.val_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      ring
    rw [source, map_smul]
  · have source : sourceTerm .radau grid dt old 1 = (2 / dt) • old := by
      funext face
      simp only [sourceTerm, Fin.val_one, one_ne_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      ring
    rw [source, map_smul]

theorem reconstructed_poisson {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (u : Stages method grid) (stage : Fin (count method)) :
    laplacianMap grid admitted problem.c (reconstructed admitted problem u stage) =
      divergenceMap grid admitted problem.c (bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces u stage) := by
  change -divergenceMap grid admitted problem.c (gradientMap grid admitted problem.c (reconstructed admitted problem u stage)) = _
  rw [reconstructed_gradient, map_neg, neg_neg, Projection.divergence_Q]

theorem anchored_gradient_bounds (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (q : Cells grid → ℝ) (anchored : q (cell0 grid admitted) = 0)
    (theta : ℝ) (nonnegative : 0 ≤ theta) (bound : countedNorm grid (gradientMap grid admitted c q) ≤ theta) :
    beta grid c ^ 2 * (∑ cell, q cell ^ 2) ≤ (grid.cells.val : ℝ) * theta ^ 2 ∧
    ∀ cell, beta grid c ^ 2 * q cell ^ 2 ≤ 2 * theta ^ 2 := by
  let qc := Semantics.PressureBounds.centered q
  have gap := PressureGap.centered_coercivity grid admitted c positive q
  rw [← beta_squared] at gap
  have square := (sq_le_sq₀ (counted_nonnegative grid _) nonnegative).mpr bound
  rw [counted_squared] at square
  have lower : beta grid c ^ 2 * Semantics.PressureBounds.squareSum qc ≤ theta ^ 2 := gap.trans square
  have anchorSame : Semantics.PressureBounds.reanchor qc (cell0 grid admitted) = q := by
    rw [Semantics.PressureBounds.reanchor_centered]
    funext cell
    simp only [Semantics.PressureBounds.reanchor, anchored, sub_zero]
  have total := Semantics.PressureBounds.squareSum_reanchor_le (cells_positive grid admitted) qc
    (Semantics.PressureBounds.centered_total (cells_positive grid admitted) q) (cell0 grid admitted)
  rw [anchorSame] at total
  have scaled := mul_le_mul_of_nonneg_left total (sq_nonneg (beta grid c))
  have upper := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg grid.cells.val)
  constructor
  · change beta grid c ^ 2 * Semantics.PressureBounds.squareSum q ≤ _
    nlinarith
  · intro cell
    have point := Semantics.PressureBounds.pointwise_reanchor_sq_le qc (cell0 grid admitted) cell
    rw [anchorSame] at point
    have scaledPoint := mul_le_mul_of_nonneg_left point (sq_nonneg (beta grid c))
    nlinarith

def h {method : Method} {grid : ChannelLayout3} {admitted : AdmittedIntegerLayout grid}
    {problem : Problem method grid} {submission : Submission method grid admitted}
    (estimates : Estimates admitted problem submission) (stage : Fin (count method)) : ℝ :=
  (estimates.momentum stage : ℝ) +
    (∑ j, |timeEntry method problem.dt stage j| * liftRadius estimates j) +
    (Lambda problem.rate + 2 * estimates.kappaUpper * estimates.velocity stage) * liftRadius estimates stage

theorem temporal_repair_bound {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (stage : Fin (count method)) :
    countedNorm grid (timeLinear method grid problem.dt
      (liftMap method grid (Projection.Q grid admitted problem.c problem.positive) submission.velocity) stage) ≤
      ∑ j, |timeEntry method problem.dt stage j| * liftRadius estimates j := by
  rw [timeLinear_stage]
  exact (counted_sum grid univ _).trans (sum_le_sum (fun j _ => by
    rw [counted_smul]
    exact mul_le_mul_of_nonneg_left (repair_bound admitted problem submission estimates j) (abs_nonneg _)))

theorem full_repair_identity (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ)
    (forces u : Stages method grid) (p : Pressures method grid) :
    bare method grid admitted c rate dt old forces (liftMap method grid (Projection.P grid admitted c positive) u) +
      gradientStages method grid admitted c p =
      residual method grid admitted c rate dt old forces u p -
      timeLinear method grid dt (liftMap method grid (Projection.Q grid admitted c positive) u) +
      (convectionStages method grid admitted c (liftMap method grid (Projection.P grid admitted c positive) u) -
       convectionStages method grid admitted c u) -
      liftMap method grid (viscousMap grid admitted rate) (liftMap method grid (Projection.Q grid admitted c positive) u) := by
  have projected : liftMap method grid (Projection.P grid admitted c positive) u =
      u - liftMap method grid (Projection.Q grid admitted c positive) u := by
    funext stage
    exact Projection.P_apply grid admitted c positive (u stage)
  rw [projected]
  simp only [bare, derivative, StageResidual.residual, map_sub]
  abel

theorem full_repair_bound {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (stage : Fin (count method)) :
    countedNorm grid (bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
      (decode method grid admitted problem.c (center admitted problem submission)) stage +
      gradientMap grid admitted problem.c (submission.pressure stage)) ≤ h estimates stage := by
  rw [center_decode]
  have identity := congrFun (full_repair_identity method grid admitted problem.c problem.positive problem.rate problem.dt
    problem.old problem.forces submission.velocity submission.pressure) stage
  change _ + gradientMap grid admitted problem.c (submission.pressure stage) =
    residual method grid admitted problem.c problem.rate problem.dt problem.old problem.forces submission.velocity submission.pressure stage -
      timeLinear method grid problem.dt (liftMap method grid (Projection.Q grid admitted problem.c problem.positive) submission.velocity) stage +
      (CenteredTransport.convection grid admitted problem.c (Projection.P grid admitted problem.c problem.positive (submission.velocity stage)) -
       CenteredTransport.convection grid admitted problem.c (submission.velocity stage)) -
      viscousMap grid admitted problem.rate (Projection.Q grid admitted problem.c problem.positive (submission.velocity stage)) at identity
  rw [identity]
  have nonlinear := convection_repair grid admitted problem.c problem.positive (submission.velocity stage)
    (liftRadius estimates stage) (estimates.velocity stage) estimates.kappaUpper
    (lift_radius_nonnegative admitted problem submission estimates stage) (estimates.velocity stage).coe_nonneg estimates.kappa_bound
    (repair_bound admitted problem submission estimates stage) (estimates.velocity_bound stage)
  have viscous := (viscous_norm grid admitted problem.rate _).trans
    (mul_le_mul_of_nonneg_left (repair_bound admitted problem submission estimates stage) (by unfold Lambda; positivity))
  have total := (counted_sub grid _ _).trans (add_le_add
    ((counted_add grid _ _).trans (add_le_add
      ((counted_sub grid _ _).trans (add_le_add (estimates.momentum_bound stage)
        (temporal_repair_bound admitted problem submission estimates stage))) nonlinear)) viscous)
  unfold h
  nlinarith

def stageRadius (method : Method) (rho : ℝ) (stage : Fin (count method)) : ℝ := rho / Real.sqrt (weight method stage)

def theta {method : Method} {grid : ChannelLayout3} {admitted : AdmittedIntegerLayout grid}
    {problem : Problem method grid} {submission : Submission method grid admitted}
    (estimates : Estimates admitted problem submission) (rho : ℝ) (stage : Fin (count method)) : ℝ :=
  h estimates stage + (delta grid problem.rate + 2 * estimates.kappaUpper * estimates.velocity stage) * stageRadius method rho stage +
    estimates.kappaUpper * stageRadius method rho stage ^ 2

theorem h_nonnegative {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (stage : Fin (count method)) : 0 ≤ h estimates stage := by
  unfold h
  exact add_nonneg (add_nonneg (estimates.momentum stage).coe_nonneg
    (sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (lift_radius_nonnegative admitted problem submission estimates j))))
    (mul_nonneg (add_nonneg (by unfold Lambda; positivity) (by positivity))
      (lift_radius_nonnegative admitted problem submission estimates stage))

theorem theta_nonnegative {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (rho : ℝ) (nonnegative : 0 ≤ rho) (stage : Fin (count method)) :
    0 ≤ theta estimates rho stage := by
  unfold theta stageRadius
  exact add_nonneg (add_nonneg (h_nonnegative admitted problem submission estimates stage)
    (mul_nonneg (add_nonneg (delta_nonnegative grid admitted problem.rate) (by positivity))
      (div_nonneg nonnegative (Real.sqrt_nonneg _)))) (by positivity)

theorem Q_time_closed {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (dt : ℝ) (e : RootSpace method grid admitted c)
    (stage : Fin (count method)) :
    Projection.Q grid admitted c positive (timeLinear method grid dt (decode method grid admitted c e) stage) = 0 := by
  rw [timeLinear_stage, map_sum]
  apply sum_eq_zero
  intro j _
  rw [map_smul, Projection.Q_solenoidal grid admitted c positive _ (decode_closed method grid admitted c e j), smul_zero]

theorem Q_viscous_closed {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0)
    (e : RootSpace method grid admitted c) (stage : Fin (count method)) :
    countedNorm grid (Projection.Q grid admitted c positive (viscousMap grid admitted rate (decode method grid admitted c e stage))) ≤
      delta grid rate * countedNorm grid (decode method grid admitted c e stage) := by
  have bound := WallProjection.Q_viscous_P_bound grid admitted c positive rate (decode method grid admitted c e stage)
  rw [Projection.P_solenoidal grid admitted c positive _ (decode_closed method grid admitted c e stage)] at bound
  exact bound

theorem nonlinear_increment_bound (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (k W t : ℝ) (kn : 0 ≤ k) (Wn : 0 ≤ W) (tn : 0 ≤ t)
    (upper : kappa grid c ≤ k) (v e : Faces grid → ℝ)
    (vb : countedNorm grid v ≤ W) (eb : countedNorm grid e ≤ t) :
    countedNorm grid (linearPart grid admitted c v e + CenteredTransport.convection grid admitted c e) ≤
      2 * k * W * t + k * t ^ 2 := by
  have linear := linear_part_norm grid admitted c v e
  have factor := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left upper (by norm_num : (0 : ℝ) ≤ 2)) vb
    (counted_nonnegative grid v) (by positivity)) eb (counted_nonnegative grid e) (by positivity : 0 ≤ 2 * k * W)
  have quadratic := convection_norm grid admitted c e
  have sq := (sq_le_sq₀ (counted_nonnegative grid e) tn).mpr eb
  have qfactor := mul_le_mul upper sq (sq_nonneg _) kn
  exact (counted_add grid _ _).trans (add_le_add (linear.trans factor) (quadratic.trans qfactor))

theorem pressure_gradient_radius {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (rho : ℝ) (nonnegative : 0 ≤ rho)
    (e : RootSpace method grid admitted problem.c) (inside : ‖e‖ ≤ rho) (stage : Fin (count method)) :
    countedNorm grid (gradientMap grid admitted problem.c
      (reconstructed admitted problem (decode method grid admitted problem.c (center admitted problem submission + e)) stage -
        submission.pressure stage)) ≤ theta estimates rho stage := by
  let base := decode method grid admitted problem.c (center admitted problem submission)
  let E := decode method grid admitted problem.c e
  let Q := Projection.Q grid admitted problem.c problem.positive
  have eb : countedNorm grid (E stage) ≤ stageRadius method rho stage := by
    have bound := component_norm method grid E stage
    rw [decode_norm] at bound
    exact bound.trans (div_le_div_of_nonneg_right inside (Real.sqrt_nonneg _))
  have vb : countedNorm grid (base stage) ≤ estimates.velocity stage := by
    dsimp [base]
    rw [center_decode]
    exact (Projection.P_nonincreasing grid admitted problem.c problem.positive _).trans (estimates.velocity_bound stage)
  have tn : 0 ≤ stageRadius method rho stage := div_nonneg nonnegative (Real.sqrt_nonneg _)
  have nonlinear := (WallProjection.Q_nonincreasing grid admitted problem.c problem.positive _).trans
    (nonlinear_increment_bound grid admitted problem.c estimates.kappaUpper (estimates.velocity stage) (stageRadius method rho stage)
      estimates.kappaUpper.coe_nonneg (estimates.velocity stage).coe_nonneg tn estimates.kappa_bound (base stage) (E stage) vb eb)
  have viscous := (Q_viscous_closed admitted problem.c problem.positive problem.rate e stage).trans
    (mul_le_mul_of_nonneg_left eb (delta_nonnegative grid admitted problem.rate))
  have initial := (WallProjection.Q_nonincreasing grid admitted problem.c problem.positive _).trans
    (full_repair_bound admitted problem submission estimates stage)
  have identity : gradientMap grid admitted problem.c
      (reconstructed admitted problem (decode method grid admitted problem.c (center admitted problem submission + e)) stage -
        submission.pressure stage) =
      -(Q (bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces base stage +
          gradientMap grid admitted problem.c (submission.pressure stage)) +
        Q (viscousMap grid admitted problem.rate (E stage)) +
        Q (linearPart grid admitted problem.c (base stage) (E stage) + CenteredTransport.convection grid admitted problem.c (E stage))) := by
    rw [map_sub, reconstructed_gradient]
    have increment := congrFun (bare_increment method grid admitted problem.c problem.rate problem.dt problem.old problem.forces base E) stage
    have sumDecode : decode method grid admitted problem.c (center admitted problem submission + e) = base + E := map_add _ _ _
    rw [sumDecode, increment]
    change -(Q (_ + _ + _)) - _ = _
    dsimp only [Q]
    simp only [linearStages, nonlinearLinear, Pi.add_apply, map_add, Projection.Q_gradient]
    have timeZero := Q_time_closed admitted problem.c problem.positive problem.dt e stage
    change Projection.Q grid admitted problem.c problem.positive (timeLinear method grid problem.dt E stage) = 0 at timeZero
    rw [timeZero]
    change -(Projection.Q grid admitted problem.c problem.positive _ + (0 +
      Projection.Q grid admitted problem.c problem.positive (viscousMap grid admitted problem.rate (E stage)) +
      Projection.Q grid admitted problem.c problem.positive (linearPart grid admitted problem.c (base stage) (E stage))) +
      Projection.Q grid admitted problem.c problem.positive (CenteredTransport.convection grid admitted problem.c (E stage))) - _ = _
    abel
  rw [identity, counted_neg]
  have total := (counted_add grid _ _).trans (add_le_add
    ((counted_add grid _ _).trans (add_le_add initial viscous)) nonlinear)
  unfold theta
  nlinarith

theorem pressure_radii {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (rho : ℝ) (nonnegative : 0 ≤ rho)
    (e : RootSpace method grid admitted problem.c) (inside : ‖e‖ ≤ rho) (stage : Fin (count method)) :
    let q := reconstructed admitted problem (decode method grid admitted problem.c (center admitted problem submission + e)) stage - submission.pressure stage
    q (cell0 grid admitted) = 0 ∧
    beta grid problem.c ^ 2 * (∑ cell, q cell ^ 2) ≤ grid.cells.val * theta estimates rho stage ^ 2 ∧
    ∀ cell, beta grid problem.c ^ 2 * q cell ^ 2 ≤ 2 * theta estimates rho stage ^ 2 := by
  dsimp only
  have gauge : (reconstructed admitted problem (decode method grid admitted problem.c (center admitted problem submission + e)) stage -
      submission.pressure stage) (cell0 grid admitted) = 0 := by
    simp only [Pi.sub_apply, reconstructed_gauge, submission.gauge, sub_self]
  exact ⟨gauge, anchored_gradient_bounds grid admitted problem.c problem.positive _ gauge _
    (theta_nonnegative admitted problem submission estimates rho nonnegative stage)
    (pressure_gradient_radius admitted problem submission estimates rho nonnegative e inside stage)⟩

theorem pressure_equation {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (u : RootSpace method grid admitted problem.c) (stage : Fin (count method)) :
    laplacianMap grid admitted problem.c (reconstructed admitted problem (decode method grid admitted problem.c u) stage) =
      divergenceMap grid admitted problem.c (sourceTerm method grid problem.dt problem.old stage) +
      divergenceMap grid admitted problem.c (CenteredTransport.convection grid admitted problem.c (decode method grid admitted problem.c u stage) +
        viscousMap grid admitted problem.rate (decode method grid admitted problem.c u stage) - problem.forces stage) := by
  rw [reconstructed_poisson]
  change divergenceMap grid admitted problem.c
    (derivative method grid problem.dt problem.old (decode method grid admitted problem.c u) stage +
      CenteredTransport.convection grid admitted problem.c (decode method grid admitted problem.c u stage) +
      viscousMap grid admitted problem.rate (decode method grid admitted problem.c u stage) - problem.forces stage) = _
  have regroup : derivative method grid problem.dt problem.old (decode method grid admitted problem.c u) stage +
      CenteredTransport.convection grid admitted problem.c (decode method grid admitted problem.c u stage) +
      viscousMap grid admitted problem.rate (decode method grid admitted problem.c u stage) - problem.forces stage =
      derivative method grid problem.dt problem.old (decode method grid admitted problem.c u) stage +
      (CenteredTransport.convection grid admitted problem.c (decode method grid admitted problem.c u stage) +
        viscousMap grid admitted problem.rate (decode method grid admitted problem.c u stage) - problem.forces stage) := by abel
  rw [regroup, map_add, derivative_divergence]

theorem velocity_radius {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (rho : ℝ)
    (e : RootSpace method grid admitted problem.c) (inside : ‖e‖ ≤ rho) (stage : Fin (count method)) :
    countedNorm grid (decode method grid admitted problem.c (center admitted problem submission + e) stage - submission.velocity stage) ≤
      liftRadius estimates stage + stageRadius method rho stage := by
  have eb := component_norm method grid (decode method grid admitted problem.c e) stage
  rw [decode_norm] at eb
  have ebound := eb.trans (div_le_div_of_nonneg_right inside (Real.sqrt_nonneg _))
  have identity : decode method grid admitted problem.c (center admitted problem submission + e) stage - submission.velocity stage =
      decode method grid admitted problem.c e stage - Projection.Q grid admitted problem.c problem.positive (submission.velocity stage) := by
    rw [map_add, center_decode]
    change Projection.P grid admitted problem.c problem.positive (submission.velocity stage) + _ - _ = _
    rw [Projection.P_apply]
    abel
  rw [identity]
  have bound := (counted_sub grid _ _).trans (add_le_add ebound (repair_bound admitted problem submission estimates stage))
  simpa only [stageRadius, add_comm] using bound

theorem strict_certificate {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (alpha rho : ℝ) (positive : 0 < alpha)
    (lower : alpha ≤ margin estimates) (large : epsilon estimates / alpha ≤ rho)
    (strict : variationConstant estimates * rho < alpha) :
    ∃ u : RootSpace method grid admitted problem.c,
      residual method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
        (decode method grid admitted problem.c u) (reconstructed admitted problem (decode method grid admitted problem.c u)) = 0 ∧
      ‖u - center admitted problem submission‖ ≤ epsilon estimates / alpha ∧
      (∀ v : RootSpace method grid admitted problem.c, solutionMap admitted problem v = 0 → v = u) ∧
      ∀ stage, countedNorm grid (decode method grid admitted problem.c u stage - submission.velocity stage) ≤
          liftRadius estimates stage + stageRadius method rho stage ∧
        let q := reconstructed admitted problem (decode method grid admitted problem.c u) stage - submission.pressure stage
        q (cell0 grid admitted) = 0 ∧
        beta grid problem.c ^ 2 * (∑ cell, q cell ^ 2) ≤ grid.cells.val * theta estimates rho stage ^ 2 ∧
        ∀ cell, beta grid problem.c ^ 2 * q cell ^ 2 ≤ 2 * theta estimates rho stage ^ 2 := by
  obtain ⟨u, solved, trapped, unique⟩ := StageRoot.exists_unique_strict admitted problem submission estimates alpha rho positive lower large strict
  have inside := trapped.trans large
  have nonnegative : 0 ≤ rho := (div_nonneg (Real.sqrt_nonneg _) positive.le).trans large
  have shift : center admitted problem submission + (u - center admitted problem submission) = u := by abel
  refine ⟨u, reconstructed_solves admitted problem u solved, trapped, unique, ?_⟩
  intro stage
  have velocity := velocity_radius admitted problem submission estimates rho (u - center admitted problem submission) inside stage
  have pressure := pressure_radii admitted problem submission estimates rho nonnegative (u - center admitted problem submission) inside stage
  rw [shift] at velocity pressure
  exact ⟨velocity, pressure⟩

theorem volume_conversion (volume radius value : ℝ) (positive : 0 < volume) (bound : value ≤ radius) :
    Real.sqrt volume * value ≤ Real.sqrt volume * radius :=
  mul_le_mul_of_nonneg_left bound (Real.sqrt_pos.mpr positive).le

end
end Navier.Channel3.Certificate.StagePressure
