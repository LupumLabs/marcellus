import Navier.Channel3.Certificate.StageAlgebra
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! A projected contraction witness on the actual finite stage subspace. -/

open Set Metric
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.StageBall

open FaceTable StageAlgebra
noncomputable section

variable {method : Method} {grid : ChannelLayout3} {admitted : AdmittedIntegerLayout grid} {c : Axis3 → ℝ≥0}

local notation "E" => RootSpace method grid admitted c

def ballProjection (radius : ℝ) (nonnegative : 0 ≤ radius) (x : E) : E :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex
    (show (closedBall (0 : E) radius).Nonempty from ⟨0, by simpa using nonnegative⟩)
    isClosed_closedBall.isComplete (convex_closedBall (0 : E) radius) x)

theorem projection_spec (radius : ℝ) (nonnegative : 0 ≤ radius) (x : E) :
    ballProjection radius nonnegative x ∈ closedBall (0 : E) radius ∧
      ‖x - ballProjection radius nonnegative x‖ =
        ⨅ w : closedBall (0 : E) radius, ‖x - w‖ :=
  Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex
    (show (closedBall (0 : E) radius).Nonempty from ⟨0, by simpa using nonnegative⟩)
    isClosed_closedBall.isComplete (convex_closedBall (0 : E) radius) x)

theorem projection_norm (radius : ℝ) (nonnegative : 0 ≤ radius) (x : E) :
    ‖ballProjection radius nonnegative x‖ ≤ radius := by
  simpa only [mem_closedBall, dist_zero_right] using (projection_spec radius nonnegative x).1

theorem projection_optimal (radius : ℝ) (nonnegative : 0 ≤ radius) (x y : E) (inside : ‖y‖ ≤ radius) :
    inner ℝ (x - ballProjection radius nonnegative x) (y - ballProjection radius nonnegative x) ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero (convex_closedBall (0 : E) radius)
    (projection_spec radius nonnegative x).1).mp (projection_spec radius nonnegative x).2 y (by simpa using inside)

theorem projection_nonexpansive (radius : ℝ) (nonnegative : 0 ≤ radius) (x y : E) :
    ‖ballProjection radius nonnegative x - ballProjection radius nonnegative y‖ ≤ ‖x - y‖ := by
  let u := ballProjection radius nonnegative x
  let v := ballProjection radius nonnegative y
  have first := projection_optimal radius nonnegative x v (projection_norm radius nonnegative y)
  have second := projection_optimal radius nonnegative y u (projection_norm radius nonnegative x)
  have reverse : v - u = -(u - v) := by abel
  change inner ℝ (x - u) (v - u) ≤ 0 at first
  change inner ℝ (y - v) (u - v) ≤ 0 at second
  rw [reverse, inner_neg_right, neg_nonpos] at first
  have difference : 0 ≤ inner ℝ ((x - u) - (y - v)) (u - v) := by
    rw [inner_sub_left]
    linarith
  have regroup : (x - u) - (y - v) = (x - y) - (u - v) := by abel
  rw [regroup, inner_sub_left, real_inner_self_eq_norm_sq] at difference
  have cs := real_inner_le_norm (x - y) (u - v)
  change ‖u - v‖ ≤ ‖x - y‖
  by_cases zero : ‖u - v‖ = 0
  · rw [zero]
    exact norm_nonneg _
  · have positive : 0 < ‖u - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero)
    apply (mul_le_mul_iff_right₀ positive).mp
    nlinarith

theorem radius_of_nonpositive (F : E → E) (alpha epsilon : ℝ) (positive : 0 < alpha) (nonnegative : 0 ≤ epsilon)
    (radial : ∀ e, alpha * ‖e‖ ^ 2 - epsilon * ‖e‖ ≤ inner ℝ e (F e))
    (e : E) (nonpositive : inner ℝ e (F e) ≤ 0) : ‖e‖ ≤ epsilon / alpha := by
  apply (le_div_iff₀ positive).mpr
  by_cases zero : ‖e‖ = 0
  · simpa only [zero, zero_mul] using nonnegative
  · have normPositive : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm zero)
    have bound : (alpha * ‖e‖) * ‖e‖ ≤ epsilon * ‖e‖ := by nlinarith [radial e]
    by_contra failure
    have strict := mul_lt_mul_of_pos_right (lt_of_not_ge failure) normPositive
    nlinarith

def stepSize (mu L : ℝ) : ℝ := mu / (L ^ 2 + 2 * mu ^ 2)

theorem step_controls (mu L : ℝ) (positive : 0 < mu) :
    0 < stepSize mu L ∧ stepSize mu L * L ^ 2 ≤ mu ∧ stepSize mu L * mu ≤ 1 / 2 := by
  have denominator : 0 < L ^ 2 + 2 * mu ^ 2 := by nlinarith [sq_nonneg L]
  refine ⟨div_pos positive denominator, ?_, ?_⟩
  · unfold stepSize
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ denominator).mpr
    nlinarith [mul_nonneg positive.le (sq_nonneg mu)]
  · unfold stepSize
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ denominator).mpr
    nlinarith [sq_nonneg L]

theorem step_squared (F : E → E) (mu L : ℝ) (mu_positive : 0 < mu) (L_nonnegative : 0 ≤ L)
    (x y : E) (strong : mu * ‖x - y‖ ^ 2 ≤ inner ℝ (x - y) (F x - F y))
    (lipschitz : ‖F x - F y‖ ≤ L * ‖x - y‖) :
    ‖(x - stepSize mu L • F x) - (y - stepSize mu L • F y)‖ ^ 2 ≤
      (1 - stepSize mu L * mu) * ‖x - y‖ ^ 2 := by
  let t := stepSize mu L
  obtain ⟨t_positive, control, _⟩ := step_controls mu L mu_positive
  have regroup : (x - t • F x) - (y - t • F y) = (x - y) - t • (F x - F y) := by
    rw [smul_sub]
    abel
  have square := (sq_le_sq₀ (norm_nonneg (F x - F y)) (mul_nonneg L_nonnegative (norm_nonneg (x - y)))).mpr lipschitz
  rw [mul_pow] at square
  have scaledStrong := mul_le_mul_of_nonneg_left strong (show 0 ≤ 2 * t by positivity)
  have scaledSquare := mul_le_mul_of_nonneg_left square (sq_nonneg t)
  have scaledControl := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left control t_positive.le) (sq_nonneg ‖x - y‖)
  change ‖(x - t • F x) - (y - t • F y)‖ ^ 2 ≤ _
  rw [regroup, norm_sub_sq_real, real_inner_smul_right, _root_.norm_smul, Real.norm_eq_abs, abs_of_pos t_positive, mul_pow]
  nlinarith

theorem exists_zero_strict_ball (F : E → E) (alpha epsilon radius mu L : ℝ)
    (alpha_positive : 0 < alpha) (epsilon_nonnegative : 0 ≤ epsilon)
    (radius_large : epsilon / alpha < radius) (mu_positive : 0 < mu) (L_nonnegative : 0 ≤ L)
    (radial : ∀ e, alpha * ‖e‖ ^ 2 - epsilon * ‖e‖ ≤ inner ℝ e (F e))
    (strong : ∀ x y, ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      mu * ‖x - y‖ ^ 2 ≤ inner ℝ (x - y) (F x - F y))
    (lipschitz : ∀ x y, ‖x‖ ≤ radius → ‖y‖ ≤ radius → ‖F x - F y‖ ≤ L * ‖x - y‖) :
    ∃ e, F e = 0 ∧ ‖e‖ ≤ epsilon / alpha := by
  have radius_positive : 0 < radius := lt_of_le_of_lt (div_nonneg epsilon_nonnegative alpha_positive.le) radius_large
  let t := stepSize mu L
  obtain ⟨t_positive, _, tmu⟩ := step_controls mu L mu_positive
  have qSquared_nonnegative : 0 ≤ 1 - t * mu := by change 0 ≤ 1 - stepSize mu L * mu; linarith
  let q : ℝ≥0 := ⟨Real.sqrt (1 - t * mu), Real.sqrt_nonneg _⟩
  have qSquare : (q : ℝ) ^ 2 = 1 - t * mu := Real.sq_sqrt qSquared_nonnegative
  have qLess : q < 1 := by
    have product : 0 < t * mu := mul_pos t_positive mu_positive
    have : (q : ℝ) < 1 := by nlinarith [q.coe_nonneg]
    exact_mod_cast this
  let K := closedBall (0 : E) radius
  let phi : K → K := fun x => ⟨ballProjection radius radius_positive.le (x.val - t • F x.val),
    (projection_spec radius radius_positive.le _).1⟩
  have contraction : ContractingWith q phi := by
    refine ⟨qLess, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    have hx : ‖x.val‖ ≤ radius := by simpa only [K, mem_closedBall, dist_zero_right] using x.property
    have hy : ‖y.val‖ ≤ radius := by simpa only [K, mem_closedBall, dist_zero_right] using y.property
    change ‖ballProjection radius radius_positive.le (x.val - t • F x.val) -
      ballProjection radius radius_positive.le (y.val - t • F y.val)‖ ≤ (q : ℝ) * ‖x.val - y.val‖
    calc
      _ ≤ ‖(x.val - t • F x.val) - (y.val - t • F y.val)‖ := projection_nonexpansive radius radius_positive.le _ _
      _ ≤ _ := by
        apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg q.coe_nonneg (norm_nonneg _))).mp
        rw [mul_pow, qSquare]
        exact step_squared F mu L mu_positive L_nonnegative x.val y.val (strong _ _ hx hy) (lipschitz _ _ hx hy)
  let initial : K := ⟨0, by simpa only [K, mem_closedBall, dist_self] using radius_positive.le⟩
  obtain ⟨z, fixed, _, _⟩ := contraction.exists_fixedPoint initial (edist_ne_top initial (phi initial))
  have fixedValue : ballProjection radius radius_positive.le (z.val - t • F z.val) = z.val :=
    congrArg Subtype.val fixed
  have optimalZero := projection_optimal radius radius_positive.le (z.val - t • F z.val) 0 (by simpa using radius_positive.le)
  rw [fixedValue] at optimalZero
  have sourceDifference : (z.val - t • F z.val) - z.val = -(t • F z.val) := by abel
  rw [sourceDifference, zero_sub, inner_neg_neg, real_inner_smul_left, real_inner_comm z.val (F z.val)] at optimalZero
  have work_nonpositive : inner ℝ z.val (F z.val) ≤ 0 := by nlinarith
  have trapped := radius_of_nonpositive F alpha epsilon alpha_positive epsilon_nonnegative radial z.val work_nonpositive
  have inside : ‖z.val‖ < radius := trapped.trans_lt radius_large
  let a := (radius - ‖z.val‖) / (‖F z.val‖ + 1)
  have denominator : 0 < ‖F z.val‖ + 1 := by positivity
  have a_positive : 0 < a := div_pos (sub_pos.mpr inside) denominator
  have balance : a * (‖F z.val‖ + 1) = radius - ‖z.val‖ := by
    dsimp [a]
    exact div_mul_cancel₀ _ (ne_of_gt denominator)
  let w := z.val - a • F z.val
  have w_inside : ‖w‖ ≤ radius := by
    calc
      _ ≤ ‖z.val‖ + ‖a • F z.val‖ := norm_sub_le _ _
      _ = ‖z.val‖ + a * ‖F z.val‖ := by rw [_root_.norm_smul, Real.norm_eq_abs, abs_of_pos a_positive]
      _ ≤ radius := by nlinarith
  have optimal := projection_optimal radius radius_positive.le (z.val - t • F z.val) w w_inside
  rw [fixedValue, sourceDifference] at optimal
  have targetDifference : w - z.val = -(a • F z.val) := by dsimp [w]; abel
  rw [targetDifference, inner_neg_neg, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at optimal
  have coefficient : 0 < t * a := mul_pos t_positive a_positive
  have zeroNorm : ‖F z.val‖ = 0 := by
    have nonpositive : ‖F z.val‖ ^ 2 ≤ 0 := by
      by_contra failure
      have product := mul_pos coefficient (lt_of_not_ge failure)
      nlinarith
    nlinarith [norm_nonneg (F z.val)]
  exact ⟨z.val, norm_eq_zero.mp zeroNorm, trapped⟩

end
end Navier.Channel3.Certificate.StageBall
