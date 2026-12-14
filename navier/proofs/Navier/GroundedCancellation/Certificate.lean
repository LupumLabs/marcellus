import Navier.ProbeImpedance.Certificate
import Mathlib.Analysis.Real.Sqrt

/-! A signed error certificate on the original grounded graph. Reflecting one
feasible current across its electrical part keeps its resistance energy.
Its pairing with the other feasible current is the centered cross error. -/

namespace Navier.GroundedCancellation

open LocalVelocity ProbeImpedance
open scoped BigOperators

noncomputable section

variable {V E : Type*}

/-- The squared Cauchy bound for two full-edge currents. -/
theorem transfer_sq_le [Fintype E] (G : GroundedGraph V E) (left right : E → ℝ) :
    (transfer G left right) ^ 2 ≤ G.currentEnergy left * G.currentEnergy right := by
  unfold transfer GroundedGraph.currentEnergy
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun e _ => div_nonneg (sq_nonneg _) (G.conductance_pos e).le
  · exact fun e _ => div_nonneg (sq_nonneg _) (G.conductance_pos e).le
  · intro e _
    apply le_of_eq
    field_simp [(G.conductance_pos e).ne']

/-- Reflect the circulation part of a feasible current, keeping its electrical part. -/
def reflectedCurrent (G : GroundedGraph V E) (x : V → ℝ) (flow : E → ℝ) : E → ℝ :=
  combine 2 (-1) (G.ohmicCurrent x) flow

theorem reflected_divergence [DecidableEq V] [Fintype E]
    (G : GroundedGraph V E) (x : V → ℝ) (flow : E → ℝ)
    (balance : G.divergence flow = G.apply x) :
    G.divergence (reflectedCurrent G x flow) = G.apply x := by
  rw [reflectedCurrent, divergence_combine, balance]
  funext v
  change 2 * G.apply x v + (-1) * G.apply x v = G.apply x v
  ring

theorem reflected_energy [DecidableEq V] [Fintype V] [Fintype E]
    (G : GroundedGraph V E) (x : V → ℝ) (flow : E → ℝ)
    (balance : G.divergence flow = G.apply x) :
    G.currentEnergy (reflectedCurrent G x flow) = G.currentEnergy flow := by
  rw [G.feasible_energy_eq x (reflectedCurrent G x flow) (reflected_divergence G x flow balance),
    G.feasible_energy_eq x flow balance]
  congr 1
  unfold GroundedGraph.currentEnergy
  apply Finset.sum_congr rfl
  intro e _
  have h : reflectedCurrent G x flow e - G.ohmicCurrent x e =
      -(flow e - G.ohmicCurrent x e) := by
    simp only [reflectedCurrent, combine]
    ring
  simp only [h, neg_sq]

theorem ohmic_transfer [DecidableEq V] [Fintype V] [Fintype E]
    (G : GroundedGraph V E) (x : V → ℝ) (flow : E → ℝ) :
    transfer G (G.ohmicCurrent x) flow = pairing x (G.divergence flow) := by
  rw [G.integration_by_parts]
  unfold transfer GroundedGraph.ohmicCurrent
  apply Finset.sum_congr rfl
  intro e _
  field_simp [(G.conductance_pos e).ne']

theorem reflected_transfer [DecidableEq V] [Fintype V] [Fintype E]
    (G : GroundedGraph V E) (x : V → ℝ) (left right : E → ℝ) :
    transfer G (reflectedCurrent G x left) right =
      2 * pairing x (G.divergence right) - transfer G left right := by
  rw [← ohmic_transfer]
  simp only [transfer, reflectedCurrent, combine]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by simp only [div_eq_mul_inv]; ring

/-- The exact corrected error is the electrical cross term when the original
adjoint equation also has a supplied exact solution. -/
theorem signed_goal_error_transfer [DecidableEq V] [Fintype V] [Fintype E]
    (P : Problem V E) (primal adjoint : V → ℝ)
    (primalSolves : P.graph.apply primal = P.load) (adjointSolves : P.graph.apply adjoint = P.goal) :
    P.observation primal - P.correctedCenter =
      transfer P.graph (P.graph.ohmicCurrent (fun v => primal v - P.trial v))
        (P.graph.ohmicCurrent (fun v => adjoint v - P.dualTrial v)) := by
  rw [P.signed_goal_error primal primalSolves, ohmic_transfer]
  change _ = pairing _ (P.graph.apply (fun v => adjoint v - P.dualTrial v))
  rw [P.graph.apply_sub, adjointSolves]
  rfl

/-- The original residual energy is bounded in every signed direction by the
same feasible pair. This is the two-column Gram order including singular cases. -/
theorem residual_direction_energy [DecidableEq V] [Fintype V] [Fintype E]
    (P : Problem V E) (primal adjoint : V → ℝ)
    (primalSolves : P.graph.apply primal = P.load) (adjointSolves : P.graph.apply adjoint = P.goal)
    (left right : E → ℝ)
    (leftBalance : P.graph.divergence left = P.primalResidual)
    (rightBalance : P.graph.divergence right = P.dualResidual) (a b : ℝ) :
    let x := fun v => primal v - P.trial v
    let y := fun v => adjoint v - P.dualTrial v
    0 ≤ P.graph.potentialEnergy (combine a b x y) ∧
    P.graph.potentialEnergy (combine a b x y) ≤ a ^ 2 * P.graph.currentEnergy left +
      2 * a * b * transfer P.graph left right + b ^ 2 * P.graph.currentEnergy right := by
  intro x y
  have lx : P.graph.apply x = P.primalResidual := (P.primalResidual_eq primal primalSolves).symm
  have ry : P.graph.apply y = P.dualResidual := by
    dsimp only [y]
    rw [P.graph.apply_sub, adjointSolves]
    rfl
  refine ⟨?_, simultaneous_upper P.graph P.primalResidual P.dualResidual x y left right
    lx ry leftBalance rightBalance a b⟩
  exact Finset.sum_nonneg fun e _ => mul_nonneg (P.graph.conductance_pos e).le (sq_nonneg _)

/-- The signed cross-error bound before taking square roots. Feasibility and
the exact primal equation suffice, including zero or dependent current columns. -/
theorem squared_mixed_error [DecidableEq V] [Fintype V] [Fintype E]
    (P : Problem V E) (primal : V → ℝ) (solves : P.graph.apply primal = P.load)
    (left right : E → ℝ)
    (leftBalance : P.graph.divergence left = P.primalResidual)
    (rightBalance : P.graph.divergence right = P.dualResidual) :
    (2 * (P.observation primal - P.correctedCenter) - transfer P.graph left right) ^ 2 ≤
      P.graph.currentEnergy left * P.graph.currentEnergy right := by
  let x := fun v => primal v - P.trial v
  have balance : P.graph.divergence left = P.graph.apply x :=
    leftBalance.trans (P.primalResidual_eq primal solves)
  have bound := transfer_sq_le P.graph (reflectedCurrent P.graph x left) right
  rw [reflected_energy P.graph x left balance, reflected_transfer, rightBalance] at bound
  rw [P.signed_goal_error primal solves]
  exact bound

/-- The optimal marginal Gram bound on the centered cross error. -/
theorem mixed_error_abs_le [DecidableEq V] [Fintype V] [Fintype E]
    (P : Problem V E) (primal : V → ℝ) (solves : P.graph.apply primal = P.load)
    (left right : E → ℝ)
    (leftBalance : P.graph.divergence left = P.primalResidual)
    (rightBalance : P.graph.divergence right = P.dualResidual) :
    |2 * (P.observation primal - P.correctedCenter) - transfer P.graph left right| ≤
      Real.sqrt (P.graph.currentEnergy left * P.graph.currentEnergy right) := by
  have productNonneg := mul_nonneg (P.graph.currentEnergy_nonneg left)
    (P.graph.currentEnergy_nonneg right)
  have bound := squared_mixed_error P primal solves left right leftBalance rightBalance
  rw [← Real.sq_sqrt productNonneg] at bound
  exact (sq_le_sq.mp bound).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _))

/-- Center and radius of the one-observation interval from the signed current Gram. -/
theorem observation_interval [DecidableEq V] [Fintype V] [Fintype E]
    (P : Problem V E) (primal : V → ℝ) (solves : P.graph.apply primal = P.load)
    (left right : E → ℝ)
    (leftBalance : P.graph.divergence left = P.primalResidual)
    (rightBalance : P.graph.divergence right = P.dualResidual) :
    let center := P.correctedCenter + transfer P.graph left right / 2
    let radius := Real.sqrt (P.graph.currentEnergy left * P.graph.currentEnergy right) / 2
    center - radius ≤ P.observation primal ∧ P.observation primal ≤ center + radius := by
  intro center radius
  have bound := abs_le.mp (mixed_error_abs_le P primal solves left right leftBalance rightBalance)
  dsimp only [center, radius]
  constructor <;> linarith [bound.1, bound.2]

/-- A square comparison provides a strict sign when the margin is strict. -/
theorem strict_sign_of_squared_error {q center radiusSquared : ℝ}
    (bound : (q - center) ^ 2 ≤ radiusSquared) (margin : radiusSquared < center ^ 2) :
    (0 < center → 0 < q) ∧ (center < 0 → q < 0) := by
  have less := sq_lt_sq.mp (bound.trans_lt margin)
  constructor
  · intro sign
    rw [abs_of_pos sign, abs_lt] at less
    linarith [less.1]
  · intro sign
    rw [abs_of_neg sign, abs_lt] at less
    linarith [less.2]

end

end Navier.GroundedCancellation
