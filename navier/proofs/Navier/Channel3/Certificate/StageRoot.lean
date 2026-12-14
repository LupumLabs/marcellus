import Navier.Channel3.Certificate.StageResidual
import Navier.Channel3.Certificate.StageBall

/-! Strict certificates on the actual source-solenoidal stage space. -/

open Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.StageRoot

open FaceTable PressureGraph StageAlgebra StageResidual WallOperators WallGap
noncomputable section

theorem convection_lipschitz (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u v : Faces grid → ℝ) :
    countedNorm grid (CenteredTransport.convection grid admitted c u - CenteredTransport.convection grid admitted c v) ≤
      kappa grid c * (countedNorm grid u + countedNorm grid v) * countedNorm grid (u - v) := by
  rw [convection_difference]
  have bound := (counted_add grid _ _).trans
    (add_le_add (bilinear_norm grid admitted c u (u - v)) (bilinear_norm grid admitted c (u - v) v))
  nlinarith

theorem convection_midpoint (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u v : Faces grid → ℝ) :
    CenteredTransport.convection grid admitted c u - CenteredTransport.convection grid admitted c v =
      linearPart grid admitted c ((1 / 2 : ℝ) • (u + v)) (u - v) := by
  rw [convection_difference]
  simp only [linearPart, smul_left, smul_right, add_left, add_right, bilinear_sub_left, bilinear_sub_right]
  funext face
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem linear_part_sub (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v x y : Faces grid → ℝ) :
    linearPart grid admitted c v (x - y) = linearPart grid admitted c v x - linearPart grid admitted c v y := by
  simp only [linearPart, bilinear_sub_left, bilinear_sub_right]
  abel

theorem linear_candidate_add (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x y e : Faces grid → ℝ) :
    linearPart grid admitted c (x + y) e = linearPart grid admitted c x e + linearPart grid admitted c y e := by
  simp only [linearPart, add_left, add_right]
  abel

theorem bare_midpoint (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (dt : ℝ) (old : Faces grid → ℝ) (forces v x y : Stages method grid) :
    bare method grid admitted c rate dt old forces (v + x) - bare method grid admitted c rate dt old forces (v + y) =
      linearStages method grid admitted c rate dt v (x - y) +
        nonlinearLinear method grid admitted c ((1 / 2 : ℝ) • (x + y)) (x - y) := by
  have midpoint : (1 / 2 : ℝ) • ((v + x) + (v + y)) = v + (1 / 2 : ℝ) • (x + y) := by
    funext stage face
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have difference : (v + x) - (v + y) = x - y := by abel
  have nonlinear : convectionStages method grid admitted c (v + x) - convectionStages method grid admitted c (v + y) =
      nonlinearLinear method grid admitted c v (x - y) +
        nonlinearLinear method grid admitted c ((1 / 2 : ℝ) • (x + y)) (x - y) := by
    funext stage
    change CenteredTransport.convection grid admitted c ((v + x) stage) -
      CenteredTransport.convection grid admitted c ((v + y) stage) = _
    rw [convection_midpoint]
    have mid := congrFun midpoint stage
    have dif := congrFun difference stage
    change (1 / 2 : ℝ) • ((v + x) stage + (v + y) stage) = v stage + (1 / 2 : ℝ) • (x stage + y stage) at mid
    change (v + x) stage - (v + y) stage = (x - y) stage at dif
    rw [mid, dif, linear_candidate_add]
    rfl
  have time : derivative method grid dt old (v + x) - derivative method grid dt old (v + y) =
      timeLinear method grid dt (x - y) := by simp only [derivative, map_add, map_sub]; abel
  have viscosity : liftMap method grid (viscousMap grid admitted rate) (v + x) -
      liftMap method grid (viscousMap grid admitted rate) (v + y) =
        liftMap method grid (viscousMap grid admitted rate) (x - y) := by simp only [map_add, map_sub]; abel
  have regroup : bare method grid admitted c rate dt old forces (v + x) - bare method grid admitted c rate dt old forces (v + y) =
      (derivative method grid dt old (v + x) - derivative method grid dt old (v + y)) +
      (convectionStages method grid admitted c (v + x) - convectionStages method grid admitted c (v + y)) +
      (liftMap method grid (viscousMap grid admitted rate) (v + x) - liftMap method grid (viscousMap grid admitted rate) (v + y)) := by
    unfold bare
    abel
  rw [regroup, time, nonlinear, viscosity]
  unfold linearStages
  abel

theorem nonlinear_work_lower (method : Method) (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (k : ℝ) (upper : kappa grid c ≤ k)
    (z e : RootSpace method grid admitted c) :
    -(k / Real.sqrt (minimumWeight method)) * ‖z‖ * ‖e‖ ^ 2 ≤
      stagePair method grid (decode method grid admitted c e)
        (nonlinearLinear method grid admitted c (decode method grid admitted c z) (decode method grid admitted c e)) := by
  have kn : 0 ≤ k := (kappa_nonnegative grid c).trans upper
  have rootn := (Real.sqrt_pos.mpr (minimum_positive method)).le
  have each (stage : Fin (count method)) :
      -(k / Real.sqrt (minimumWeight method)) * ‖z‖ * squaredNorm grid (decode method grid admitted c e stage) ≤
        pair grid (decode method grid admitted c e stage)
          (linearPart grid admitted c (decode method grid admitted c z stage) (decode method grid admitted c e stage)) := by
    rw [strain_solenoidal grid admitted c _ _ (decode_closed method grid admitted c e stage) (decode_closed method grid admitted c z stage)]
    have h := neg_abs_le (H grid admitted c (decode method grid admitted c z stage) (decode method grid admitted c e stage))
    have bound := strain_absolute_bound grid admitted c (decode method grid admitted c z stage) (decode method grid admitted c e stage)
    rw [counted_squared] at bound
    have comp := component_minimum method grid (decode method grid admitted c z) stage
    rw [decode_norm] at comp
    have scale := mul_le_mul_of_nonneg_right
      (mul_le_mul upper comp (counted_nonnegative grid _) kn)
      (squared_nonnegative grid (decode method grid admitted c e stage))
    have regroup : k * (‖z‖ / Real.sqrt (minimumWeight method)) = (k / Real.sqrt (minimumWeight method)) * ‖z‖ := by ring
    rw [regroup] at scale
    linarith
  have sumBound := sum_le_sum (fun stage (_ : stage ∈ (univ : Finset (Fin (count method)))) =>
    mul_le_mul_of_nonneg_left (each stage) (le_of_lt (weight_positive method stage)))
  have sqid : stageSquared method grid (decode method grid admitted c e) = ‖e‖ ^ 2 := by rw [← norm_squared, decode_norm]
  change _ ≤ stagePair method grid _ _ at sumBound
  have left : (∑ stage, weight method stage *
      (-(k / Real.sqrt (minimumWeight method)) * ‖z‖ * squaredNorm grid (decode method grid admitted c e stage))) =
      (-(k / Real.sqrt (minimumWeight method)) * ‖z‖) * stageSquared method grid (decode method grid admitted c e) := by
    simp only [stageSquared, weighted, mul_sum]
    apply sum_congr rfl
    intro stage _
    ring
  rw [left, sqid] at sumBound
  exact sumBound

theorem midpoint_strong {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (alpha radius : ℝ) (lower : alpha ≤ margin estimates)
    (x y : RootSpace method grid admitted problem.c) (insideX : ‖x‖ ≤ radius) (insideY : ‖y‖ ≤ radius) :
    (alpha - variationConstant estimates * radius) * ‖x - y‖ ^ 2 ≤
      inner ℝ (x - y) (solutionMap admitted problem (center admitted problem submission + x) -
        solutionMap admitted problem (center admitted problem submission + y)) := by
  let z := (1 / 2 : ℝ) • (x + y)
  have zn : ‖z‖ ≤ radius := by
    change ‖(1 / 2 : ℝ) • (x + y)‖ ≤ radius
    rw [_root_.norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [norm_add_le x y]
  have kNonnegative : 0 ≤ variationConstant estimates := by
    exact div_nonneg estimates.kappaUpper.coe_nonneg (Real.sqrt_nonneg _)
  have nonlinear := nonlinear_work_lower method grid admitted problem.c estimates.kappaUpper estimates.kappa_bound z (x - y)
  have linear := (mul_le_mul_of_nonneg_right lower (sq_nonneg ‖x - y‖)).trans
    (center_coercivity admitted problem submission estimates (x - y))
  have identity : inner ℝ (x - y) (solutionMap admitted problem (center admitted problem submission + x) -
      solutionMap admitted problem (center admitted problem submission + y)) =
      stagePair method grid (decode method grid admitted problem.c (x - y))
        (linearStages method grid admitted problem.c problem.rate problem.dt
          (decode method grid admitted problem.c (center admitted problem submission)) (decode method grid admitted problem.c (x - y))) +
      stagePair method grid (decode method grid admitted problem.c (x - y))
        (nonlinearLinear method grid admitted problem.c (decode method grid admitted problem.c z) (decode method grid admitted problem.c (x - y))) := by
    change inner ℝ (x - y) (project method grid admitted problem.c problem.positive
      (bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
        (decode method grid admitted problem.c (center admitted problem submission + x))) -
      project method grid admitted problem.c problem.positive
      (bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
        (decode method grid admitted problem.c (center admitted problem submission + y)))) = _
    rw [← map_sub, projection_pair]
    simp only [map_add]
    rw [bare_midpoint, stagePair_add_right]
    simp only [z, map_sub, map_smul, map_add]
  change -(variationConstant estimates) * ‖z‖ * ‖x - y‖ ^ 2 ≤ _ at nonlinear
  have scaling := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left zn kNonnegative) (sq_nonneg ‖x - y‖)
  rw [identity]
  nlinarith

theorem ball_component {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (radius : ℝ)
    (x : RootSpace method grid admitted problem.c) (inside : ‖x‖ ≤ radius) (stage : Fin (count method)) :
    countedNorm grid (decode method grid admitted problem.c (center admitted problem submission + x) stage) ≤
      stageMax method (fun i => (estimates.velocity i : ℝ)) + radius / Real.sqrt (minimumWeight method) := by
  have base := (Projection.P_nonincreasing grid admitted problem.c problem.positive (submission.velocity stage)).trans
    ((estimates.velocity_bound stage).trans (le_stageMax method (fun i => (estimates.velocity i : ℝ)) stage))
  have pert := component_minimum method grid (decode method grid admitted problem.c x) stage
  rw [decode_norm] at pert
  have pertBound := pert.trans (div_le_div_of_nonneg_right inside (Real.sqrt_nonneg _))
  rw [map_add]
  change countedNorm grid (decode method grid admitted problem.c (center admitted problem submission) stage +
    decode method grid admitted problem.c x stage) ≤ _
  rw [center_decode]
  exact (counted_add grid _ _).trans (add_le_add base pertBound)

def lipschitzConstant {method : Method} {grid : ChannelLayout3} {admitted : AdmittedIntegerLayout grid}
    {problem : Problem method grid} {submission : Submission method grid admitted}
    (estimates : Estimates admitted problem submission) (radius : ℝ) : ℝ :=
  4 / problem.dt + Lambda problem.rate + 2 * estimates.kappaUpper *
    (stageMax method (fun i => (estimates.velocity i : ℝ)) + radius / Real.sqrt (minimumWeight method))

theorem local_lipschitz {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (radius : ℝ) (radius_nonnegative : 0 ≤ radius)
    (x y : RootSpace method grid admitted problem.c) (insideX : ‖x‖ ≤ radius) (insideY : ‖y‖ ≤ radius) :
    ‖solutionMap admitted problem (center admitted problem submission + x) -
      solutionMap admitted problem (center admitted problem submission + y)‖ ≤
      lipschitzConstant estimates radius * ‖x - y‖ := by
  let cap := stageMax method (fun i => (estimates.velocity i : ℝ)) + radius / Real.sqrt (minimumWeight method)
  have capn : 0 ≤ cap := by
    have first := le_stageMax method (fun i => (estimates.velocity i : ℝ)) ⟨0, by cases method <;> decide⟩
    have nonnegative := (estimates.velocity ⟨0, by cases method <;> decide⟩).coe_nonneg
    exact add_nonneg (nonnegative.trans first) (div_nonneg radius_nonnegative (Real.sqrt_nonneg _))
  have conv : stageNorm method grid
      (convectionStages method grid admitted problem.c (decode method grid admitted problem.c (center admitted problem submission + x)) -
       convectionStages method grid admitted problem.c (decode method grid admitted problem.c (center admitted problem submission + y))) ≤
      (2 * estimates.kappaUpper * cap) * stageNorm method grid (decode method grid admitted problem.c (x - y)) := by
    apply norm_stage_bound method grid _ _ _ (by positivity)
    intro stage
    have estimate := convection_lipschitz grid admitted problem.c
      (decode method grid admitted problem.c (center admitted problem submission + x) stage)
      (decode method grid admitted problem.c (center admitted problem submission + y) stage)
    have first := ball_component admitted problem submission estimates radius x insideX stage
    have second := ball_component admitted problem submission estimates radius y insideY stage
    have factor : kappa grid problem.c *
        (countedNorm grid (decode method grid admitted problem.c (center admitted problem submission + x) stage) +
         countedNorm grid (decode method grid admitted problem.c (center admitted problem submission + y) stage)) ≤
        2 * estimates.kappaUpper * cap := by
      have scaled := mul_le_mul estimates.kappa_bound (add_le_add first second)
        (add_nonneg (counted_nonnegative grid _) (counted_nonnegative grid _)) estimates.kappaUpper.coe_nonneg
      nlinarith
    have scaled := mul_le_mul_of_nonneg_right factor
      (counted_nonnegative grid (decode method grid admitted problem.c (center admitted problem submission + x) stage -
        decode method grid admitted problem.c (center admitted problem submission + y) stage))
    have difference : decode method grid admitted problem.c (center admitted problem submission + x) stage -
        decode method grid admitted problem.c (center admitted problem submission + y) stage = decode method grid admitted problem.c (x - y) stage := by
      simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply]
      abel
    change countedNorm grid (_ - _) ≤ _
    exact (estimate.trans scaled).trans_eq (by rw [difference])
  have viscosity := norm_lift_bound method grid (viscousMap grid admitted problem.rate) (Lambda problem.rate)
    (by unfold Lambda; positivity) (viscous_norm grid admitted problem.rate) (decode method grid admitted problem.c (x - y))
  have time := time_norm method grid problem.dt problem.dt_positive (decode method grid admitted problem.c (x - y))
  have difference : bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
      (decode method grid admitted problem.c (center admitted problem submission + x)) -
      bare method grid admitted problem.c problem.rate problem.dt problem.old problem.forces
      (decode method grid admitted problem.c (center admitted problem submission + y)) =
      timeLinear method grid problem.dt (decode method grid admitted problem.c (x - y)) +
      (convectionStages method grid admitted problem.c (decode method grid admitted problem.c (center admitted problem submission + x)) -
       convectionStages method grid admitted problem.c (decode method grid admitted problem.c (center admitted problem submission + y))) +
      liftMap method grid (viscousMap grid admitted problem.rate) (decode method grid admitted problem.c (x - y)) := by
    simp only [bare, derivative, map_add, map_sub]
    abel
  change ‖project method grid admitted problem.c problem.positive _ - project method grid admitted problem.c problem.positive _‖ ≤ _
  rw [← map_sub, difference]
  have total := (project_norm method grid admitted problem.c problem.positive _).trans
    ((norm_add method grid _ _).trans (add_le_add ((norm_add method grid _ _).trans (add_le_add time conv)) viscosity))
  rw [decode_norm] at total
  change _ ≤ (4 / problem.dt) * ‖x - y‖ + (2 * estimates.kappaUpper * cap) * ‖x - y‖ +
    Lambda problem.rate * ‖x - y‖ at total
  exact total.trans_eq (by dsimp [lipschitzConstant, cap]; ring)

theorem all_root_trap {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (alpha : ℝ) (positive : 0 < alpha)
    (lower : alpha ≤ margin estimates) (u : RootSpace method grid admitted problem.c)
    (solved : solutionMap admitted problem u = 0) :
    ‖u - center admitted problem submission‖ ≤ epsilon estimates / alpha := by
  apply StageBall.radius_of_nonpositive
    (fun e => solutionMap admitted problem (center admitted problem submission + e)) alpha (epsilon estimates)
    positive (Real.sqrt_nonneg _) (radial_bound admitted problem submission estimates alpha lower)
  have shift : center admitted problem submission + (u - center admitted problem submission) = u := by abel
  rw [shift, solved, inner_zero_right]

theorem all_root_unique_strict {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (alpha rho : ℝ) (positive : 0 < alpha)
    (lower : alpha ≤ margin estimates) (large : epsilon estimates / alpha ≤ rho)
    (strict : variationConstant estimates * rho < alpha)
    (u v : RootSpace method grid admitted problem.c) (us : solutionMap admitted problem u = 0)
    (vs : solutionMap admitted problem v = 0) : u = v := by
  have ui := (all_root_trap admitted problem submission estimates alpha positive lower u us).trans large
  have vi := (all_root_trap admitted problem submission estimates alpha positive lower v vs).trans large
  have monotone := midpoint_strong admitted problem submission estimates alpha rho lower
    (u - center admitted problem submission) (v - center admitted problem submission) ui vi
  have su : center admitted problem submission + (u - center admitted problem submission) = u := by abel
  have sv : center admitted problem submission + (v - center admitted problem submission) = v := by abel
  rw [su, sv, us, vs, sub_self, inner_zero_right] at monotone
  have distance : (u - center admitted problem submission) - (v - center admitted problem submission) = u - v := by abel
  rw [distance] at monotone
  have normZero : ‖u - v‖ = 0 := by
    have coefficient : 0 < alpha - variationConstant estimates * rho := sub_pos.mpr strict
    have sqZero : ‖u - v‖ ^ 2 ≤ 0 := by
      by_contra failure
      have product := mul_pos coefficient (lt_of_not_ge failure)
      linarith
    nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp normZero)

theorem lipschitz_nonnegative {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (radius : ℝ) (nonnegative : 0 ≤ radius) :
    0 ≤ lipschitzConstant estimates radius := by
  have maximum : 0 ≤ stageMax method (fun i => (estimates.velocity i : ℝ)) :=
    (estimates.velocity ⟨0, by cases method <;> decide⟩).coe_nonneg.trans
      (le_stageMax method (fun i => (estimates.velocity i : ℝ)) ⟨0, by cases method <;> decide⟩)
  unfold lipschitzConstant
  have time : 0 ≤ 4 / problem.dt := div_nonneg (by norm_num) problem.dt_positive.le
  have diffusion : 0 ≤ Lambda problem.rate := by unfold Lambda; positivity
  exact add_nonneg (add_nonneg time diffusion)
    (mul_nonneg (by positivity) (add_nonneg maximum (div_nonneg nonnegative (Real.sqrt_nonneg _))))

theorem exists_unique_strict {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (alpha rho : ℝ) (positive : 0 < alpha)
    (lower : alpha ≤ margin estimates) (large : epsilon estimates / alpha ≤ rho)
    (strict : variationConstant estimates * rho < alpha) :
    ∃ u : RootSpace method grid admitted problem.c, solutionMap admitted problem u = 0 ∧
      ‖u - center admitted problem submission‖ ≤ epsilon estimates / alpha ∧
      ∀ v : RootSpace method grid admitted problem.c, solutionMap admitted problem v = 0 → v = u := by
  let K := variationConstant estimates
  have Kn : 0 ≤ K := div_nonneg estimates.kappaUpper.coe_nonneg (Real.sqrt_nonneg _)
  have epn : 0 ≤ epsilon estimates := Real.sqrt_nonneg _
  have rhon : 0 ≤ rho := (div_nonneg epn positive.le).trans large
  let gap := alpha - K * rho
  have gp : 0 < gap := sub_pos.mpr strict
  let extra := gap / (2 * (K + 1))
  have denominator : 0 < 2 * (K + 1) := by positivity
  have extrap : 0 < extra := div_pos gp denominator
  have extra_balance : extra * (2 * (K + 1)) = gap := div_mul_cancel₀ gap (ne_of_gt denominator)
  let radius := rho + extra
  have radiusn : 0 ≤ radius := add_nonneg rhon extrap.le
  have larger : epsilon estimates / alpha < radius := by dsimp [radius]; linarith
  have strictRadius : K * radius < alpha := by
    dsimp [radius, gap] at *
    nlinarith
  let mu := alpha - K * radius
  have mup : 0 < mu := sub_pos.mpr strictRadius
  obtain ⟨e, solved, trapped⟩ := StageBall.exists_zero_strict_ball
    (fun e : RootSpace method grid admitted problem.c => solutionMap admitted problem (center admitted problem submission + e))
    alpha (epsilon estimates) radius mu (lipschitzConstant estimates radius)
    positive epn larger mup (lipschitz_nonnegative admitted problem submission estimates radius radiusn)
    (radial_bound admitted problem submission estimates alpha lower)
    (midpoint_strong admitted problem submission estimates alpha radius lower)
    (local_lipschitz admitted problem submission estimates radius radiusn)
  refine ⟨center admitted problem submission + e, solved, ?_, ?_⟩
  · simpa only [add_sub_cancel_left] using trapped
  · intro v vs
    exact all_root_unique_strict admitted problem submission estimates alpha rho positive lower large strict
      v (center admitted problem submission + e) vs solved

theorem zero_epsilon {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (zero : epsilon estimates = 0) :
    solutionMap admitted problem (center admitted problem submission) = 0 := by
  have bound := projected_residual_bound admitted problem submission estimates
  rw [zero] at bound
  exact norm_eq_zero.mp (le_antisymm bound (norm_nonneg _))

theorem zero_epsilon_all_root {method : Method} {grid : ChannelLayout3} (admitted : AdmittedIntegerLayout grid)
    (problem : Problem method grid) (submission : Submission method grid admitted)
    (estimates : Estimates admitted problem submission) (alpha : ℝ) (positive : 0 < alpha)
    (lower : alpha ≤ margin estimates) (zero : epsilon estimates = 0)
    (u : RootSpace method grid admitted problem.c) (solved : solutionMap admitted problem u = 0) :
    u = center admitted problem submission := by
  have bound := all_root_trap admitted problem submission estimates alpha positive lower u solved
  rw [zero, zero_div] at bound
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))

end
end Navier.Channel3.Certificate.StageRoot
