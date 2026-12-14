import Navier.LocalVelocity.Source
import Mathlib.Algebra.BigOperators.Fin

/-! Sharp examples and rejection cases for the graph and word certificates. -/

open Aeneas Aeneas.Std Result
open NavierLocalVelocitySource.local_velocity_interval

namespace Navier.LocalVelocity.Regressions

private def outlets (n : ℕ) : GroundedGraph (Fin n) (Fin n) where
  tail := id
  head := fun _ => none
  conductance := fun _ => 2
  conductance_pos := fun _ => by norm_num

private theorem outlets_divergence {n : ℕ} (flow : Fin n → ℝ) :
    (outlets n).divergence flow = flow := by
  funext v
  simp [outlets, GroundedGraph.divergence, GroundedGraph.incidence, ite_mul]

private theorem outlets_apply {n : ℕ} (potential : Fin n → ℝ) :
    (outlets n).apply potential = fun v => 2 * potential v := by
  rw [GroundedGraph.apply, outlets_divergence]
  funext v
  simp [outlets, GroundedGraph.ohmicCurrent, GroundedGraph.drop]

private def one : Problem (Fin 1) (Fin 1) :=
  ⟨outlets 1, fun _ => 2, fun _ => 2, 0, fun _ => 0, fun _ => 0⟩

private def twoPotential (v : Fin 2) : ℝ := if v = 0 then 1 else 0

private def twoFlow (v : Fin 2) : ℝ := 2 * twoPotential v

private def two : Problem (Fin 2) (Fin 2) :=
  ⟨outlets 2, twoFlow, fun v => -twoFlow v, 0, fun _ => 0, fun _ => 0⟩

private def groundRadius : U32 := 100663296#u32

private def groundEnergy : U128 := 10133099161583616#u128

private theorem groundWords :
    ∃ bounds, check_local_velocity_interval 0#i64 groundEnergy groundEnergy groundRadius =
      ok (some bounds) := by
  obtain ⟨result, called, meaning⟩ := interval_execution 0#i64 groundEnergy groundEnergy groundRadius
  cases result with
  | none =>
    have fits : ¬(2 * (groundRadius.val * scale)) ^ 2 < groundEnergy.val * groundEnergy.val := by decide
    exact (fits meaning).elim
  | some bounds => exact ⟨bounds, called⟩

private theorem one_solved : one.graph.apply (fun _ => 1) = one.load := by
  funext v
  norm_num [one, outlets_apply]

private theorem one_observation : one.observation (fun _ => 1) = 2 := by
  norm_num [one, Problem.observation, pairing, Fin.sum_univ_one]

private theorem two_observation : two.observation twoPotential = -2 := by
  norm_num [two, Problem.observation, pairing, twoFlow, twoPotential, Fin.sum_univ_two]

private theorem one_enclosed (bounds : LocalVelocityBounds)
    (called : check_local_velocity_interval 0#i64 groundEnergy groundEnergy groundRadius = ok (some bounds)) :
    endpointValue bounds.lower.val ≤ one.observation (fun _ => 1) ∧
      one.observation (fun _ => 1) ≤ endpointValue bounds.upper.val := by
  refine one.execution_encloses (fun _ => 1) one_solved (fun _ => 2) (fun _ => 2) ?_ ?_ _ _ _ _ bounds called ?_ ?_ ?_
  · funext v
    norm_num [one, outlets_divergence, Problem.primalResidual, outlets_apply]
  · funext v
    norm_num [one, outlets_divergence, Problem.dualResidual, outlets_apply]
  · norm_num [one, Problem.correctedCenter, Problem.observation, pairing, centerValue, scale]
  · norm_num [one, GroundedGraph.currentEnergy, outlets, Fin.sum_univ_one, energyValue, groundEnergy, scale]
  · norm_num [one, GroundedGraph.currentEnergy, outlets, Fin.sum_univ_one, energyValue, groundEnergy, scale]

private theorem two_enclosed (bounds : LocalVelocityBounds)
    (called : check_local_velocity_interval 0#i64 groundEnergy groundEnergy groundRadius = ok (some bounds)) :
    endpointValue bounds.lower.val ≤ two.observation twoPotential ∧
      two.observation twoPotential ≤ endpointValue bounds.upper.val := by
  refine two.execution_encloses twoPotential ?_ twoFlow (fun v => -twoFlow v) ?_ ?_ _ _ _ _ bounds called ?_ ?_ ?_
  · rw [two, outlets_apply]
    rfl
  · funext v
    norm_num [two, outlets_divergence, Problem.primalResidual, outlets_apply]
  · funext v
    norm_num [two, outlets_divergence, Problem.dualResidual, outlets_apply]
  · norm_num [two, Problem.correctedCenter, Problem.observation, pairing, centerValue, scale]
  · norm_num [two, GroundedGraph.currentEnergy, outlets, energyValue, groundEnergy, scale, twoFlow, twoPotential]
  · norm_num [two, GroundedGraph.currentEnergy, outlets, energyValue, groundEnergy, scale, twoFlow, twoPotential]

/-- Ground edges contribute half the energy of shared edges for the same current. -/
theorem ground_resistance : current_energy_twice 2#u64 true = ok (some 4#u128) ∧
    current_energy_twice 2#u64 false = ok (some 8#u128) := ⟨rfl, rfl⟩

/-- Both residuals are 2 at this node, so the radius is exactly 2 and one word less fails. -/
theorem ground_bound_is_sharp :
    (∃ bounds, check_local_velocity_interval 0#i64 groundEnergy groundEnergy groundRadius =
      ok (some bounds) ∧ one.observation (fun _ => 1) = endpointValue bounds.upper.val) ∧
    check_local_velocity_interval 0#i64 groundEnergy groundEnergy 100663295#u32 = ok none := by
  constructor
  · obtain ⟨bounds, called⟩ := groundWords
    refine ⟨bounds, called, ?_⟩
    rw [one_observation, (accepted_endpoint_values _ _ _ _ bounds called).2.2]
    norm_num [centerValue, radiusValue, groundRadius, scale]
  · apply interval_rejected
    decide

/-- A fabricated zero current gives the wrong error bound and cannot balance the residual. -/
theorem zero_current_is_infeasible :
    one.graph.divergence (fun _ => 0) ≠ one.primalResidual ∧
      one.graph.currentEnergy (fun _ => 0) * one.graph.currentEnergy (fun _ => 2) <
        (one.observation (fun _ => 1) - one.correctedCenter) ^ 2 := by
  constructor
  · intro balanced
    have atNode := congrFun balanced 0
    norm_num [one, outlets_divergence, Problem.primalResidual, outlets_apply] at atNode
  · norm_num [one, GroundedGraph.currentEnergy, outlets, Problem.correctedCenter, Problem.observation,
      pairing, Fin.sum_univ_one]

private def chainGraph : GroundedGraph (Fin 3) (Fin 3) where
  tail := id
  head := fun e => if e = 0 then some 1 else if e = 1 then some 2 else none
  conductance := fun e => if e = 2 then 2 else 1
  conductance_pos := fun e => by split <;> norm_num

private def chain : Problem (Fin 3) (Fin 3) where
  graph := chainGraph
  load := fun _ => 0
  goal := fun v => if v = 1 then 1 else if v = 2 then -1 else 0
  offset := 0
  trial := fun v => if v = 0 then 2 else if v = 1 then 1 else 0
  dualTrial := fun _ => 0

/-- The observed interior face has unit error with zero residual at the middle node
and zero total residual. The two neighboring loads carry opposite defects. -/
theorem balanced_local_residual_hides_face_error :
    chain.graph.apply (fun _ => 0) = chain.load ∧
    chain.primalResidual 1 = 0 ∧
    chain.primalResidual 0 + chain.primalResidual 1 + chain.primalResidual 2 = 0 ∧
    chain.observation chain.trial - chain.observation (fun _ => 0) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have dropZero (e : Fin 3) : chainGraph.drop (fun _ => 0) e = 0 := by
      unfold GroundedGraph.drop
      cases chainGraph.head e <;> simp
    funext v
    simp [chain, GroundedGraph.apply, GroundedGraph.divergence, GroundedGraph.ohmicCurrent, dropZero]
  all_goals
    norm_num [chain, chainGraph, Problem.primalResidual, GroundedGraph.apply, GroundedGraph.divergence,
      GroundedGraph.ohmicCurrent, GroundedGraph.drop, GroundedGraph.incidence, Problem.observation,
      pairing, Fin.sum_univ_three, show (2 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide]

private def negative : Problem (Fin 1) (Fin 1) :=
  { one with goal := fun _ => -2, offset := 1, dualTrial := fun _ => -1 }

/-- A negative correction moves the positive trial observation to the exact negative singleton. -/
theorem signed_correction_crosses_zero : negative.observation negative.trial = 1 ∧
    ∃ bounds, exact_local_velocity_interval (-2533274790395904)#i64 = ok bounds ∧
      endpointValue bounds.lower.val = -1 ∧ endpointValue bounds.upper.val = -1 := by
  constructor
  · norm_num [negative, one, Problem.observation, pairing, Fin.sum_univ_one]
  · obtain ⟨bounds, called, _, _⟩ := exact_interval_execution (-2533274790395904)#i64
    have centerEq : negative.correctedCenter = centerValue (-2533274790395904)#i64 := by
      norm_num [negative, one, Problem.correctedCenter, Problem.observation, Problem.primalResidual,
        outlets_apply, pairing, Fin.sum_univ_one, centerValue, scale]
    have observed : negative.observation (fun _ => 1) = -1 := by
      norm_num [negative, one, Problem.observation, pairing, Fin.sum_univ_one]
    have zeroDual : negative.dualResidual = fun _ => 0 := by
      funext v
      norm_num [negative, one, Problem.dualResidual, outlets_apply]
    have balance : negative.graph.divergence (fun _ => -2) = negative.goal := by
      exact outlets_divergence _
    have h := negative.exact_execution_encloses (fun _ => 1) one_solved (fun _ => -2)
      balance (Or.inr zeroDual) _ bounds called centerEq
    exact ⟨bounds, called, h.1.trans observed, h.2.trans observed⟩

/-- Opposite errors on differently sized graphs attain the sum of the two physical radii. -/
theorem different_graph_radii_add :
    ∃ bounds, check_local_velocity_interval 0#i64 groundEnergy groundEnergy groundRadius =
      ok (some bounds) ∧
      3 * endpointValue (bounds.lower.val - bounds.upper.val) ≤ 12 ∧
      3 * (one.observation (fun _ => 1) - two.observation twoPotential) = 12 ∧
      3 * endpointValue (bounds.upper.val - bounds.lower.val) = 12 := by
  obtain ⟨bounds, called⟩ := groundWords
  have enclosed := physical_difference_of_bounds one two (fun _ => 1) twoPotential 3 (by norm_num)
    bounds bounds (one_enclosed bounds called) (two_enclosed bounds called)
  have observations : 3 * (one.observation (fun _ => 1) - two.observation twoPotential) = 12 := by
    rw [one_observation, two_observation]
    norm_num
  obtain ⟨_, lower, upper⟩ := accepted_endpoint_values _ _ _ _ bounds called
  refine ⟨bounds, called, enclosed.1.trans_eq observations, observations, ?_⟩
  rw [endpointValue, Int.cast_sub, sub_div]
  change 3 * (endpointValue bounds.upper.val - endpointValue bounds.lower.val) = 12
  rw [upper, lower]
  norm_num [centerValue, radiusValue, groundRadius, scale]

/-- The asymmetric signed interval checks both subtraction direction and crossed endpoints. -/
theorem pair_subtraction_order :
    subtract_local_velocity_bounds ⟨(-4)#i128, 2#i128⟩ ⟨5#i128, 9#i128⟩ =
      ok ⟨(-13)#i128, (-3)#i128⟩ := rfl

/-- Large energy words must be rejected even when multiplying them would overflow a word. -/
theorem overflowing_energy_product_rejected : check_local_velocity_interval 0#i64
    core.num.U128.MAX core.num.U128.MAX core.num.U32.MAX = ok none := by
  apply interval_rejected
  decide

end Navier.LocalVelocity.Regressions
