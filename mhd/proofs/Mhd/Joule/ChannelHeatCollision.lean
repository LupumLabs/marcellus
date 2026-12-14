import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equal channel powers with different continuous heat

An unforced three-mode step has the same initial and backward-Euler channel
powers for two admissible channels. Their heat integrals on the unit interval differ.
-/

namespace Mhd.ChannelHeatCollision

open MeasureTheory Set

noncomputable section

abbrev State := ℝ × ℝ × ℝ

/-- The total damping matrix is `diag(1, 2, 3)` in mass coordinates. -/
def damping (x : State) : State := (x.1, 2 * x.2.1, 3 * x.2.2)

/-- The quadratic power of the total damping matrix. -/
def totalPower (x : State) : ℝ :=
  let action := damping x
  x.1 * action.1 + x.2.1 * action.2.1 + x.2.2 * action.2.2

/-- The quadratic power of `vvᵀ/6`, where `v = (1, -2, 1)`. -/
def rankOnePower (x : State) : ℝ := (x.1 - 2 * x.2.1 + x.2.2) ^ 2 / 6

def initial : State := (2, 3, 4)

def backwardEndpoint : State := (1, 1, 1)

def trajectory (t : ℝ) : State :=
  (2 * Real.exp (-t), 3 * Real.exp (-(2 * t)), 4 * Real.exp (-(3 * t)))

def powers (power : State → ℝ) : ℝ × ℝ := (power initial, power backwardEndpoint)

def heat (power : State → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, power (trajectory t)

/-- The rank-one channel is positive semidefinite and dominated by the total damping. -/
theorem rank_one_power_bounds (x : State) :
    0 ≤ rankOnePower x ∧ rankOnePower x ≤ totalPower x := by
  constructor
  · exact div_nonneg (sq_nonneg _) (by norm_num)
  · dsimp only [rankOnePower, totalPower, damping]
    nlinarith only [sq_nonneg (2 * x.1 + x.2.1), sq_nonneg (x.1 - x.2.2),
      sq_nonneg (x.2.1 + 2 * x.2.2), sq_nonneg x.2.1, sq_nonneg x.2.2]

/-- The unforced backward-Euler equation with step size one. -/
theorem unit_backward_euler : backwardEndpoint + damping backwardEndpoint = initial := by
  ext <;> norm_num [backwardEndpoint, damping, initial]

theorem trajectory_initial : trajectory 0 = initial := by
  norm_num [trajectory, initial]

private theorem hasDerivAt_mode (amplitude rate t : ℝ) :
    HasDerivAt (fun s : ℝ => amplitude * Real.exp (-rate * s))
      (-(rate * (amplitude * Real.exp (-rate * t)))) t := by
  have rateDerivative : HasDerivAt (fun s : ℝ => -rate * s) (-rate) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-rate)
  have modeDerivative := rateDerivative.exp.const_mul amplitude
  rwa [show amplitude * (Real.exp (-rate * t) * -rate) =
    -(rate * (amplitude * Real.exp (-rate * t))) by ring] at modeDerivative

theorem trajectory_solves (t : ℝ) : HasDerivAt trajectory (-damping (trajectory t)) t := by
  have first := hasDerivAt_mode 2 1 t
  have second := hasDerivAt_mode 3 2 t
  have third := hasDerivAt_mode 4 3 t
  unfold trajectory
  simpa [damping] using first.prodMk (second.prodMk third)

private theorem rank_one_powers_zero : powers rankOnePower = (0, 0) := by
  norm_num [powers, rankOnePower, initial, backwardEndpoint]

private theorem rank_one_interior_power :
    rankOnePower (trajectory (Real.log (4 / 3))) = 3 / 512 := by
  let t : ℝ := Real.log (4 / 3)
  have first : Real.exp (-t) = (3 : ℝ) / 4 := by
    dsimp only [t]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
    norm_num
  have second : Real.exp (-(2 * t)) = ((3 : ℝ) / 4) ^ 2 := by
    rw [show -(2 * t) = (2 : ℕ) * (-t) by norm_num, Real.exp_nat_mul, first]
  have third : Real.exp (-(3 * t)) = ((3 : ℝ) / 4) ^ 3 := by
    rw [show -(3 * t) = (3 : ℕ) * (-t) by norm_num, Real.exp_nat_mul, first]
  change rankOnePower (trajectory t) = _
  norm_num [rankOnePower, trajectory, first, second, third]

theorem rank_one_heat_pos : 0 < heat rankOnePower := by
  have pathContinuous : Continuous trajectory :=
    continuous_iff_continuousAt.mpr fun t => (trajectory_solves t).continuousAt
  have powerContinuous : Continuous rankOnePower := by
    unfold rankOnePower
    fun_prop
  have interior : Real.log (4 / 3) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨Real.log_pos (by norm_num), ?_⟩
    exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)).trans_lt (by norm_num)
  apply intervalIntegral.integral_pos (by norm_num)
    (powerContinuous.comp pathContinuous).continuousOn (fun t _ => (rank_one_power_bounds _).1)
  refine ⟨_, Ioo_subset_Icc_self interior, ?_⟩
  change 0 < rankOnePower (trajectory (Real.log (4 / 3)))
  rw [rank_one_interior_power]
  norm_num

/-- With a common generator, unforced trajectory and backward-Euler receipt,
the rank-one and zero channels both report zero power at each recorded state. -/
theorem zero_source_endpoint_collision :
    (∀ x, 0 ≤ rankOnePower x ∧ rankOnePower x ≤ totalPower x) ∧
    (∀ x, (0 : ℝ) ≤ totalPower x) ∧
    backwardEndpoint + damping backwardEndpoint = initial ∧
    trajectory 0 = initial ∧
    (∀ t, HasDerivAt trajectory (-damping (trajectory t)) t) ∧
    powers rankOnePower = (0, 0) ∧ powers (fun _ => 0) = (0, 0) ∧
    heat (fun _ => 0) = 0 ∧ 0 < heat rankOnePower :=
  ⟨rank_one_power_bounds, fun x => (rank_one_power_bounds x).1.trans (rank_one_power_bounds x).2,
    unit_backward_euler, trajectory_initial, trajectory_solves, rank_one_powers_zero, rfl,
    by simp [heat], rank_one_heat_pos⟩

/-- Even with the generator and the two states fixed, the power pair fails to determine heat. -/
theorem no_exact_heat_from_powers (estimate : ℝ × ℝ → ℝ) :
    ¬ (estimate (powers rankOnePower) = heat rankOnePower ∧
      estimate (powers (fun _ => 0)) = heat (fun _ => 0)) := by
  rintro ⟨rankOne, zero⟩
  rw [rank_one_powers_zero] at rankOne
  change estimate (0, 0) = heat (fun _ => 0) at zero
  simp only [heat, intervalIntegral.integral_zero] at zero
  exact rank_one_heat_pos.ne' (rankOne.symm.trans zero)

/-- info: 'Mhd.ChannelHeatCollision.zero_source_endpoint_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_source_endpoint_collision

/-- info: 'Mhd.ChannelHeatCollision.no_exact_heat_from_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_exact_heat_from_powers

end

end Mhd.ChannelHeatCollision
