import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed goal-error certificates for finite grounded conductance graphs. -/

namespace Navier.LocalVelocity

open scoped BigOperators

/-- Each edge has one orientation. `none` at its head represents the grounded vertex. -/
structure GroundedGraph (V E : Type*) where
  tail : E → V
  head : E → Option V
  conductance : E → ℝ
  conductance_pos : ∀ e, 0 < conductance e

variable {V E : Type*}

/-- Pair a potential with an active-node load. -/
def pairing [Fintype V] (x r : V → ℝ) : ℝ := ∑ v, x v * r v

namespace GroundedGraph

variable (G : GroundedGraph V E)

/-- The potential drop along an oriented edge, with ground potential zero. -/
def drop (x : V → ℝ) (e : E) : ℝ := x (G.tail e) - (G.head e).elim 0 x

/-- The current driven by a potential under Ohm's law. -/
def ohmicCurrent (x : V → ℝ) (e : E) : ℝ := G.conductance e * G.drop x e

/-- Incidence at an active vertex. Ground absorbs outgoing current. -/
def incidence [DecidableEq V] (e : E) (v : V) : ℝ :=
  (if G.tail e = v then 1 else 0) - (if G.head e = some v then 1 else 0)

/-- Net outgoing current at each active vertex. -/
def divergence [DecidableEq V] [Fintype E] (f : E → ℝ) (v : V) : ℝ :=
  ∑ e, G.incidence e v * f e

/-- The active-node operator `Dᵀ W D`. -/
def apply [DecidableEq V] [Fintype E] (x : V → ℝ) : V → ℝ :=
  G.divergence (G.ohmicCurrent x)

/-- A current's resistance-weighted squared norm, with each edge counted once. -/
noncomputable def currentEnergy [Fintype E] (f : E → ℝ) : ℝ :=
  ∑ e, f e ^ 2 / G.conductance e

/-- The potential's conductance-weighted squared norm. -/
def potentialEnergy [Fintype E] (x : V → ℝ) : ℝ :=
  ∑ e, G.conductance e * G.drop x e ^ 2

theorem currentEnergy_nonneg [Fintype E] (f : E → ℝ) : 0 ≤ G.currentEnergy f :=
  Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (G.conductance_pos e).le

theorem divergence_sub [DecidableEq V] [Fintype E] (f g : E → ℝ) :
    G.divergence (fun e => f e - g e) = fun v => G.divergence f v - G.divergence g v := by
  funext v
  simp only [divergence, mul_sub, Finset.sum_sub_distrib]

theorem apply_sub [DecidableEq V] [Fintype E] (x y : V → ℝ) :
    G.apply (fun v => x v - y v) = fun v => G.apply x v - G.apply y v := by
  have hdrop (e : E) : G.drop (fun v => x v - y v) e = G.drop x e - G.drop y e := by
    unfold drop
    cases G.head e <;> simp
    ring
  funext v
  simp only [apply, divergence, ohmicCurrent, hdrop, mul_sub, Finset.sum_sub_distrib]

theorem integration_by_parts [DecidableEq V] [Fintype V] [Fintype E]
    (x : V → ℝ) (f : E → ℝ) :
    pairing x (G.divergence f) = ∑ e, G.drop x e * f e := by
  simp only [pairing, divergence, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = (∑ v, x v * G.incidence e v) * f e := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => (mul_assoc _ _ _).symm
    _ = _ := by
      congr 1
      unfold incidence drop
      cases G.head e <;> simp [mul_sub, Finset.sum_sub_distrib, mul_ite]

theorem apply_symmetric [DecidableEq V] [Fintype V] [Fintype E] (x y : V → ℝ) :
    pairing x (G.apply y) = pairing y (G.apply x) := by
  simp only [apply, G.integration_by_parts, ohmicCurrent]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- Decomposition of a feasible current into the ohmic current and a circulation. -/
theorem feasible_energy_eq [DecidableEq V] [Fintype V] [Fintype E]
    (x : V → ℝ) (f : E → ℝ) (balance : G.divergence f = G.apply x) :
    G.currentEnergy f = G.potentialEnergy x +
      G.currentEnergy (fun e => f e - G.ohmicCurrent x e) := by
  let g : E → ℝ := fun e => f e - G.ohmicCurrent x e
  have hf (e : E) : f e = G.ohmicCurrent x e + g e := by
    simp only [g]
    ring
  have hg : G.divergence g = fun _ => 0 := by
    funext v
    simp only [g, G.divergence_sub]
    exact sub_eq_zero.mpr (congrFun balance v)
  have orthogonal : (∑ e, G.drop x e * g e) = 0 := by
    rw [← G.integration_by_parts, hg]
    simp [pairing]
  calc
    _ = ∑ e, ((G.conductance e * G.drop x e ^ 2 + g e ^ 2 / G.conductance e) +
        2 * (G.drop x e * g e)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [hf e, ohmicCurrent]
      field_simp [(G.conductance_pos e).ne']
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, orthogonal]
      simp [potentialEnergy, currentEnergy, g]

theorem potentialEnergy_le_currentEnergy [DecidableEq V] [Fintype V] [Fintype E]
    (x : V → ℝ) (f : E → ℝ) (balance : G.divergence f = G.apply x) :
    G.potentialEnergy x ≤ G.currentEnergy f := by
  rw [G.feasible_energy_eq x f balance]
  exact le_add_of_nonneg_right (G.currentEnergy_nonneg _)

theorem current_pairing_sq_le [DecidableEq V] [Fintype V] [Fintype E]
    (x : V → ℝ) (f : E → ℝ) :
    pairing x (G.divergence f) ^ 2 ≤ G.potentialEnergy x * G.currentEnergy f := by
  rw [G.integration_by_parts, potentialEnergy, currentEnergy]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun e _ => mul_nonneg (G.conductance_pos e).le (sq_nonneg _)
  · exact fun e _ => div_nonneg (sq_nonneg _) (G.conductance_pos e).le
  · intro e _
    apply le_of_eq
    field_simp [(G.conductance_pos e).ne']

end GroundedGraph

/-- The load and affine observation on one grid, with arbitrary trial potentials. -/
structure Problem (V E : Type*) where
  graph : GroundedGraph V E
  load : V → ℝ
  goal : V → ℝ
  offset : ℝ
  trial : V → ℝ
  dualTrial : V → ℝ

namespace Problem

variable (P : Problem V E)

def primalResidual [DecidableEq V] [Fintype E] (v : V) : ℝ :=
  P.load v - P.graph.apply P.trial v

def dualResidual [DecidableEq V] [Fintype E] (v : V) : ℝ :=
  P.goal v - P.graph.apply P.dualTrial v

def observation [Fintype V] (x : V → ℝ) : ℝ := P.offset + pairing x P.goal

def correctedCenter [DecidableEq V] [Fintype V] [Fintype E] : ℝ :=
  P.observation P.trial + pairing P.dualTrial P.primalResidual

theorem primalResidual_eq [DecidableEq V] [Fintype E]
    (exactPotential : V → ℝ) (solves : P.graph.apply exactPotential = P.load) :
    P.primalResidual = P.graph.apply (fun v => exactPotential v - P.trial v) := by
  rw [P.graph.apply_sub, solves]
  rfl

/-- Exact signed correction, with the dual residual tested against the primal error. -/
theorem signed_goal_error [DecidableEq V] [Fintype V] [Fintype E]
    (exactPotential : V → ℝ) (solves : P.graph.apply exactPotential = P.load) :
    P.observation exactPotential - P.correctedCenter =
      pairing (fun v => exactPotential v - P.trial v) P.dualResidual := by
  rw [correctedCenter, P.primalResidual_eq exactPotential solves, P.graph.apply_symmetric]
  simp only [observation, dualResidual, pairing, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Both current energies give a squared bound on the remainder of the signed correction. -/
theorem squared_goal_error_le [DecidableEq V] [Fintype V] [Fintype E]
    (exactPotential : V → ℝ) (solves : P.graph.apply exactPotential = P.load)
    (primalFlow dualFlow : E → ℝ)
    (primalBalance : P.graph.divergence primalFlow = P.primalResidual)
    (dualBalance : P.graph.divergence dualFlow = P.dualResidual) :
    (P.observation exactPotential - P.correctedCenter) ^ 2 ≤
      P.graph.currentEnergy primalFlow * P.graph.currentEnergy dualFlow := by
  let error : V → ℝ := fun v => exactPotential v - P.trial v
  have hprimal : P.graph.divergence primalFlow = P.graph.apply error :=
    primalBalance.trans (P.primalResidual_eq exactPotential solves)
  rw [P.signed_goal_error exactPotential solves, ← dualBalance]
  exact (P.graph.current_pairing_sq_le error dualFlow).trans
    (mul_le_mul_of_nonneg_right (P.graph.potentialEnergy_le_currentEnergy error primalFlow hprimal)
      (P.graph.currentEnergy_nonneg dualFlow))

/-- A zero residual on either side gives a singleton interval. A goal expressed as
the divergence of an observation current also handles graphs with a nullspace. -/
theorem observation_eq_correctedCenter_of_zero_residual [DecidableEq V] [Fintype V] [Fintype E]
    (exactPotential : V → ℝ) (solves : P.graph.apply exactPotential = P.load)
    (goalFlow : E → ℝ) (goalBalance : P.graph.divergence goalFlow = P.goal)
    (zeroResidual : P.primalResidual = (fun _ => 0) ∨ P.dualResidual = (fun _ => 0)) :
    P.observation exactPotential = P.correctedCenter := by
  cases zeroResidual with
  | inl primalZero =>
    let dualFlow := fun e => goalFlow e - P.graph.ohmicCurrent P.dualTrial e
    have primalBalance : P.graph.divergence (fun _ => 0) = P.primalResidual := by
      rw [primalZero]
      funext v
      simp [GroundedGraph.divergence]
    have dualBalance : P.graph.divergence dualFlow = P.dualResidual := by
      dsimp only [dualFlow]
      rw [P.graph.divergence_sub, goalBalance]
      rfl
    have h := P.squared_goal_error_le exactPotential solves (fun _ => 0) dualFlow
      primalBalance dualBalance
    have zeroEnergy : P.graph.currentEnergy (fun _ => 0) = 0 := by
      simp [GroundedGraph.currentEnergy]
    rw [zeroEnergy, zero_mul] at h
    exact sub_eq_zero.mp ((sq_nonpos_iff _).mp h)
  | inr dualZero =>
    apply sub_eq_zero.mp
    rw [P.signed_goal_error exactPotential solves, dualZero]
    simp [pairing]

end Problem

theorem interval_of_sq_error {value center radius : ℝ}
    (radiusNonneg : 0 ≤ radius) (bound : (value - center) ^ 2 ≤ radius ^ 2) :
    center - radius ≤ value ∧ value ≤ center + radius := by
  have h := (sq_le_sq.mp bound)
  rw [abs_of_nonneg radiusNonneg, abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Scale the coarse-minus-fine interval by the common nonnegative inlet speed. -/
theorem physical_difference_mem {speed coarse fine coarseLo coarseHi fineLo fineHi : ℝ}
    (speedNonneg : 0 ≤ speed)
    (coarseBounds : coarseLo ≤ coarse ∧ coarse ≤ coarseHi)
    (fineBounds : fineLo ≤ fine ∧ fine ≤ fineHi) :
    speed * (coarseLo - fineHi) ≤ speed * (coarse - fine) ∧
      speed * (coarse - fine) ≤ speed * (coarseHi - fineLo) :=
  ⟨mul_le_mul_of_nonneg_left (sub_le_sub coarseBounds.1 fineBounds.2) speedNonneg,
    mul_le_mul_of_nonneg_left (sub_le_sub coarseBounds.2 fineBounds.1) speedNonneg⟩

/-- Center the difference at coarse minus fine and add the two radii. -/
theorem physical_difference_interval {speed coarse fine coarseCenter fineCenter coarseRadius fineRadius : ℝ}
    (speedNonneg : 0 ≤ speed)
    (coarseRadiusNonneg : 0 ≤ coarseRadius) (fineRadiusNonneg : 0 ≤ fineRadius)
    (coarseError : (coarse - coarseCenter) ^ 2 ≤ coarseRadius ^ 2)
    (fineError : (fine - fineCenter) ^ 2 ≤ fineRadius ^ 2) :
    speed * (coarseCenter - fineCenter - (coarseRadius + fineRadius)) ≤ speed * (coarse - fine) ∧
      speed * (coarse - fine) ≤ speed * (coarseCenter - fineCenter + (coarseRadius + fineRadius)) := by
  obtain ⟨lo, hi⟩ := physical_difference_mem speedNonneg
    (interval_of_sq_error coarseRadiusNonneg coarseError)
    (interval_of_sq_error fineRadiusNonneg fineError)
  constructor
  · convert lo using 2
    ring
  · convert hi using 2
    ring

end Navier.LocalVelocity
