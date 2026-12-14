import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact time and refinement budgets for the nonlinear comparison. -/

noncomputable section

namespace Navier.Endpoint.JointGuard.NonlinearReplay

open Finset

def tubeRadius (time : ℝ) : ℝ := 3 / 50 + (51 / 100) * time

def faceRate (radius : ℝ) : ℝ := radius ^ 2 / 8 + radius / 2

def fluxRounding : ℝ := 1 / (2 ^ (81 : ℕ))

private def facePrimitive (time : ℝ) : ℝ :=
  time * faceRate (3 / 50) + (51 / 100 : ℝ) * time ^ 2 * ((3 / 50) / 8 + 1 / 4) +
    (51 / 100 : ℝ) ^ 2 * time ^ 3 / 24

/-- A terminal difference row with variation at most `3/16` pays this charge
for finite forcing and face rounding on the full elapsed interval. -/
def differenceForcingBudget (time : ℝ) : ℝ :=
  (3 / 16) * ((1 / 20) * facePrimitive time + fluxRounding * time)

@[simp] theorem differenceForcingBudget_zero : differenceForcingBudget 0 = 0 := by
  norm_num [differenceForcingBudget, facePrimitive]

private theorem facePrimitive_step (time elapsed : ℝ) :
    facePrimitive (time + elapsed) - facePrimitive time =
      elapsed * faceRate (tubeRadius time) +
        (51 / 100 : ℝ) * elapsed ^ 2 * (tubeRadius time / 8 + 1 / 4) +
        (51 / 100 : ℝ) ^ 2 * elapsed ^ 3 / 24 := by
  unfold facePrimitive faceRate tubeRadius
  ring

theorem forcing_step_le_budget_increment {time elapsed : ℝ}
    (timeNonnegative : 0 ≤ time) (elapsedNonnegative : 0 ≤ elapsed) :
    (3 / 16) * elapsed * ((1 / 20) * faceRate (tubeRadius time) + fluxRounding) ≤
      differenceForcingBudget (time + elapsed) - differenceForcingBudget time := by
  have hRadius : 0 ≤ tubeRadius time := by unfold tubeRadius; positivity
  have hquad : 0 ≤ (51 / 100 : ℝ) * elapsed ^ 2 * (tubeRadius time / 8 + 1 / 4) := by positivity
  have hcub : 0 ≤ (51 / 100 : ℝ) ^ 2 * elapsed ^ 3 / 24 := by positivity
  have hprimitive := facePrimitive_step time elapsed
  unfold differenceForcingBudget
  linarith only [hprimitive, hquad, hcub]

/-- The final interval can be a partial step. The increment is paid for its actual
duration, and a zero-duration cut contributes no face forcing. -/
theorem forcing_partition_bound (time : ℕ → ℝ) (ordered : Monotone time) (origin : time 0 = 0)
    (n : ℕ) :
    (∑ i ∈ range n, (3 / 16 : ℝ) * (time (i + 1) - time i) *
      ((1 / 20) * faceRate (tubeRadius (time i)) + fluxRounding)) ≤
      differenceForcingBudget (time n) := by
  calc
    _ ≤ ∑ i ∈ range n, (differenceForcingBudget (time (i + 1)) -
        differenceForcingBudget (time i)) := by
      apply sum_le_sum
      intro i _
      have htime : 0 ≤ time i := origin ▸ ordered (Nat.zero_le i)
      simpa only [add_sub_cancel] using
        forcing_step_le_budget_increment htime (sub_nonneg.mpr (ordered (Nat.le_succ i)))
    _ = _ := by
      rw [sum_range_sub (fun j => differenceForcingBudget (time j)) n, origin]
      norm_num [differenceForcingBudget, facePrimitive]

theorem differenceForcingBudget_monotoneOn : MonotoneOn differenceForcingBudget (Set.Ici 0) := by
  intro s hs t _ order
  have hs' : 0 ≤ s := hs
  have hRadius : 0 ≤ tubeRadius s := by unfold tubeRadius; positivity
  have duration : 0 ≤ t - s := sub_nonneg.mpr order
  have increment := forcing_step_le_budget_increment hs duration
  rw [add_sub_cancel] at increment
  have chargeNonnegative : 0 ≤ (3 / 16 : ℝ) * (t - s) *
      ((1 / 20) * faceRate (tubeRadius s) + fluxRounding) := by
    unfold faceRate fluxRounding
    positivity
  linarith only [increment, chargeNonnegative]

theorem bracket_forcing_budget :
    differenceForcingBudget (5 / 8) = 1793457 / 2621440000 + (15 / 128) * fluxRounding := by
  norm_num [differenceForcingBudget, facePrimitive, faceRate, fluxRounding]

/-- Positive multiples of eight align both bracket endpoints with grid cuts. -/
def cellCount (blocks : ℕ+) : ℕ := 8 * (blocks : ℕ)

theorem cellCount_pos (blocks : ℕ+) : 0 < cellCount blocks :=
  Nat.mul_pos (by decide) blocks.2

def affineAllowance (blocks : ℕ+) : ℝ :=
  59 / (320 * (cellCount blocks : ℝ)) + 427 / (600 * (cellCount blocks : ℝ) ^ 2)

private theorem sum_cut_indices (m : ℕ) :
    (∑ j ∈ range m, ((j : ℝ) + 1)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem affineAllowance_eq_cut_sum (blocks : ℕ+) :
    affineAllowance blocks =
      2 / (3 * (cellCount blocks : ℝ) ^ 2) *
        (13 / 100 + 5 / 8 + ∑ j ∈ range (5 * (blocks : ℕ)),
          ((13 / 100 : ℝ) + ((j : ℝ) + 1) / (cellCount blocks : ℝ))) := by
  have count : (0 : ℝ) < (blocks : ℕ) := by exact_mod_cast blocks.2
  rw [sum_add_distrib, ← sum_div _ (fun j : ℕ => (j : ℝ) + 1) (cellCount blocks : ℝ),
    sum_cut_indices, sum_const, card_range, nsmul_eq_mul]
  unfold affineAllowance cellCount
  push_cast
  field_simp [count.ne']
  ring

/-- Charge only the remeshes that took place. Summing every permissible cut bounds
any stay/switch route, including the new trace at the closed right cut. -/
theorem affine_cut_budget (blocks : ℕ+) (cuts : Finset ℕ)
    (admitted : cuts ⊆ range (5 * (blocks : ℕ))) :
    2 / (3 * (cellCount blocks : ℝ) ^ 2) *
      (13 / 100 + 5 / 8 + ∑ j ∈ cuts,
        ((13 / 100 : ℝ) + ((j : ℝ) + 1) / (cellCount blocks : ℝ))) ≤ affineAllowance blocks := by
  rw [affineAllowance_eq_cut_sum]
  have extra : (∑ j ∈ cuts, ((13 / 100 : ℝ) + ((j : ℝ) + 1) / (cellCount blocks : ℝ))) ≤
      ∑ j ∈ range (5 * (blocks : ℕ)), ((13 / 100 : ℝ) + ((j : ℝ) + 1) / (cellCount blocks : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg admitted (fun _ _ _ => by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith only [extra]) (by positivity)

theorem affineAllowance_antitone : Antitone affineAllowance := by
  intro small large order
  have count : (cellCount small : ℝ) ≤ (cellCount large : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left 8 (show (small : ℕ) ≤ large from order))
  have posSmall : (0 : ℝ) < cellCount small := by exact_mod_cast cellCount_pos small
  unfold affineAllowance
  apply add_le_add <;> apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  · exact mul_le_mul_of_nonneg_left count (by norm_num)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ posSmall.le count 2) (by norm_num)

def physicalBridgeBudget : ℝ := 19 / 7680000

def bracketUpperError (blocks : ℕ+) : ℝ :=
  affineAllowance blocks + differenceForcingBudget (5 / 8) + physicalBridgeBudget

def bracketLowerGap (blocks : ℕ+) : ℝ :=
  79 / 8000 - affineAllowance blocks - differenceForcingBudget (5 / 8)

def bracketReserve (blocks : ℕ+) : ℝ := bracketLowerGap blocks - bracketUpperError blocks

/-- Chain signed overstatement allowances at the same history, time and side.
The lower gap concerns the numerical values before the outward error charge. -/
theorem bracket_observation_bounds (blocks : ℕ+) (affinePhysical affineNumerical physical numerical : ℝ)
    (baseGap : (79 / 8000 : ℝ) ≤ affinePhysical)
    (affineError : |affineNumerical - affinePhysical| ≤ affineAllowance blocks)
    (forcingError : |numerical - affineNumerical| ≤ differenceForcingBudget (5 / 8))
    (physicalError : |physical - affinePhysical| ≤ physicalBridgeBudget) :
    bracketLowerGap blocks ≤ numerical ∧ numerical - physical ≤ bracketUpperError blocks ∧
      bracketReserve blocks ≤ physical := by
  have affine := abs_le.mp affineError
  have forcing := abs_le.mp forcingError
  have lift := abs_le.mp physicalError
  have lower : bracketLowerGap blocks ≤ numerical := by
    unfold bracketLowerGap
    linarith only [baseGap, affine.1, forcing.1]
  have upper : numerical - physical ≤ bracketUpperError blocks := by
    unfold bracketUpperError
    linarith only [affine.2, forcing.2, lift.1]
  exact ⟨lower, upper, by unfold bracketReserve; linarith only [lower, upper]⟩

/-- A nonnegative physical correction to the leading guard spends no upper-error
allowance. Its sign here follows the numerical-minus-physical convention. -/
theorem leading_upper_error {affinePhysical affineNumerical physical numerical a q : ℝ}
    (affine : affineNumerical - affinePhysical ≤ a) (forcing : numerical - affineNumerical ≤ q)
    (physicalCorrection : affinePhysical ≤ physical) : numerical - physical ≤ a + q := by
  linarith only [affine, forcing, physicalCorrection]

def MeetsBracketTargets (blocks : ℕ+) : Prop :=
  bracketUpperError blocks ≤ 3 / 500 ∧ 7 / 1000 ≤ bracketLowerGap blocks ∧
    1 / 1000 ≤ bracketReserve blocks

/-- The first admitted order whose route-uniform reserve reaches `1/1000` is 56. -/
theorem bracket_reserve_iff (blocks : ℕ+) :
    1 / 1000 ≤ bracketReserve blocks ↔ 7 ≤ blocks := by
  have succeeds : (1 / 1000 : ℝ) ≤ bracketReserve 7 := by
    norm_num [bracketReserve, bracketLowerGap, bracketUpperError, affineAllowance,
      cellCount, bracket_forcing_budget, fluxRounding, physicalBridgeBudget]
  have fails : bracketReserve 6 < (1 / 1000 : ℝ) := by
    norm_num [bracketReserve, bracketLowerGap, bracketUpperError, affineAllowance,
      cellCount, bracket_forcing_budget, fluxRounding, physicalBridgeBudget]
  constructor
  · intro accepted
    by_contra tooSmall
    have small : (blocks : ℕ) < 7 := show blocks < 7 from lt_of_not_ge tooSmall
    have order : blocks ≤ (6 : ℕ+) := show (blocks : ℕ) ≤ 6 from Nat.le_of_lt_succ small
    have budget := affineAllowance_antitone order
    unfold bracketReserve bracketLowerGap bracketUpperError at accepted fails
    linarith only [accepted, fails, budget]
  · intro admitted
    have budget := affineAllowance_antitone admitted
    unfold bracketReserve bracketLowerGap bracketUpperError at succeeds ⊢
    linarith only [succeeds, budget]

/-- The first admitted order meeting all three route-uniform targets is 88. -/
theorem bracket_targets_iff (blocks : ℕ+) : MeetsBracketTargets blocks ↔ 11 ≤ blocks := by
  have succeeds : MeetsBracketTargets 11 := by
    norm_num [MeetsBracketTargets, bracketReserve, bracketLowerGap, bracketUpperError,
      affineAllowance, cellCount, bracket_forcing_budget, fluxRounding, physicalBridgeBudget]
  have fails : bracketLowerGap 10 < (7 / 1000 : ℝ) := by
    norm_num [bracketLowerGap, affineAllowance, cellCount, bracket_forcing_budget, fluxRounding]
  constructor
  · intro accepted
    by_contra tooSmall
    have small : (blocks : ℕ) < 11 := show blocks < 11 from lt_of_not_ge tooSmall
    have order : blocks ≤ (10 : ℕ+) := show (blocks : ℕ) ≤ 10 from Nat.le_of_lt_succ small
    have budget := affineAllowance_antitone order
    have lower := accepted.2.1
    unfold bracketLowerGap at lower fails
    linarith only [lower, fails, budget]
  · intro admitted
    have budget := affineAllowance_antitone admitted
    unfold MeetsBracketTargets bracketReserve bracketLowerGap bracketUpperError at succeeds ⊢
    exact ⟨by linarith only [succeeds.1, budget], by linarith only [succeeds.2.1, budget],
      by linarith only [succeeds.2.2, budget]⟩

end Navier.Endpoint.JointGuard.NonlinearReplay
