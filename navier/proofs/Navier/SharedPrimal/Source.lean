import Navier.SharedPrimal.Paths
import Navier.LocalVelocity.Source

/-! The shared bound and the executed local velocity interval kernels. -/

open Aeneas Aeneas.Std Result
open NavierLocalVelocitySource.local_velocity_interval

namespace Navier.SharedPrimal

open LocalVelocity
open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The native tree traversal, represented on the active vertices of the grounded graph. -/
structure PathPreparation {G : GroundedGraph V E} (T : GroundedForest G) (bound : U64) where
  order : List V
  nodup : order.Nodup
  parents : T.ParentFirst order
  complete : ∀ v, v ∈ order
  execution : T.preparePathBound order = ok (some bound)

/-- The active traversal of the candidate residual loop may differ from the tree order.
`scaled` identifies the magnitudes of its recomputed residual words. -/
structure ResidualPreparation (r : V → ℝ) (bound : U64) (energy : U128) where
  order : List V
  nodup : order.Nodup
  complete : ∀ v, v ∈ order
  magnitude : V → U128
  scaled : ∀ v, |r v| = ((magnitude v).val : ℝ) / (scale : ℝ)
  execution : prepareResidualEnergy bound (order.map magnitude) = ok (some energy)

theorem ResidualPreparation.energy_value {r : V → ℝ} {bound : U64} {energy : U128}
    (prepared : ResidualPreparation r bound energy) :
    energyValue energy = ((bound.val : ℝ) / 2) * ∑ v, r v ^ 2 := by
  have covers : prepared.order.toFinset = Finset.univ := by
    ext v
    simp [prepared.complete v]
  have words := prepare_residual_energy_accepted bound (prepared.order.map prepared.magnitude)
    energy prepared.execution
  rw [List.map_map, ← List.sum_toFinset _ prepared.nodup, covers] at words
  have square (v : V) : r v ^ 2 = (((prepared.magnitude v).val : ℝ) ^ 2) / (scale : ℝ) ^ 2 := by
    rw [← sq_abs (r v), prepared.scaled v, div_pow]
  rw [energyValue, words, Nat.cast_mul, Nat.cast_sum]
  simp_rw [square, div_eq_mul_inv, ← Finset.sum_mul, Function.comp_apply, Nat.cast_pow]
  have positive : (0 : ℝ) < scale := by norm_num [scale]
  field_simp [positive.ne']

theorem tree_energy_le_prepared {G : GroundedGraph V E} (T : GroundedForest G)
    (conductance : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1)
    (r : V → ℝ) (bound : U64) (energy : U128)
    (path : PathPreparation T bound) (residual : ResidualPreparation r bound energy) :
    G.currentEnergy (T.treeCurrent r) ≤ energyValue energy := by
  have boundEq := T.prepare_path_bound_accepted path.order bound path.nodup path.parents path.complete path.execution
  have bounds (v : V) : T.pathWeight v ≤ (bound.val : ℝ) / 2 := by
    rw [T.pathWeight_eq_half_pathBoundTwice conductance, boundEq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast T.pathBoundTwice_le_max v path.order (path.complete v))
      (by norm_num)
  rw [residual.energy_value]
  exact (T.treeEnergy_bound r).trans (T.path_sum_le_sharedBound r ((bound.val : ℝ) / 2) bounds)

/-- Correspondence for the direct observation row. The two evaluated faces supply the
nonzero currents and terms. Edges outside the row have zero current and zero contribution. -/
structure CheckedObservation (P : Problem V E) (center : I64) (energy : U128) where
  flow : E → ℝ
  balance : P.graph.divergence flow = P.goal
  center_eq : P.observation P.trial = centerValue center
  magnitude : E → U64
  terms : E → U128
  scaled : ∀ e, |flow e| = ((magnitude e).val : ℝ) / (scale : ℝ)
  term_checks : ∀ e, current_energy_twice (magnitude e) (P.graph.head e).isNone = ok (some (terms e))
  total : (∑ e, (terms e).val) = energy.val

omit [DecidableEq E] in
private theorem correctedCenter_of_zero_dual (P : Problem V E)
    (zero : P.dualTrial = fun _ => 0) : P.correctedCenter = P.observation P.trial := by
  simp [Problem.correctedCenter, pairing, zero]

omit [DecidableEq E] [Fintype V] in
private theorem dualResidual_of_zero_dual (P : Problem V E)
    (zero : P.dualTrial = fun _ => 0) : P.dualResidual = P.goal := by
  have drop (e : E) : P.graph.drop (fun _ => 0) e = 0 := by
    cases h : P.graph.head e <;> simp [GroundedGraph.drop, h]
  funext v
  simp [Problem.dualResidual, zero, GroundedGraph.apply, GroundedGraph.divergence,
    GroundedGraph.ohmicCurrent, drop]

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
private theorem current_zero_of_energy_nonpos (G : GroundedGraph V E) (flow : E → ℝ)
    (zero : G.currentEnergy flow ≤ 0) : flow = fun _ => 0 := by
  funext e
  have one : flow e ^ 2 / G.conductance e ≤ G.currentEnergy flow :=
    Finset.single_le_sum (fun i _ => div_nonneg (sq_nonneg _) (G.conductance_pos i).le) (Finset.mem_univ e)
  have square := (div_le_iff₀ (G.conductance_pos e)).mp (one.trans zero)
  exact (sq_nonpos_iff _).mp (by simpa using square)

omit [DecidableEq E] [Fintype V] in
private theorem zero_divergence (G : GroundedGraph V E) :
    G.divergence (fun _ => 0) = fun _ => 0 := by
  funext v
  simp [GroundedGraph.divergence]

/-- A checked shared primal word and direct observation word enclose the exact normalized
observation when the interval kernel accepts. The graph, traversal and row correspondences
identify the data at the boundary of the captured arithmetic. -/
theorem observation_execution_encloses (P : Problem V E) (T : GroundedForest P.graph)
    (conductance : ∀ e, P.graph.conductance e = if (P.graph.head e).isNone then 2 else 1)
    (exactPotential : V → ℝ) (solves : P.graph.apply exactPotential = P.load)
    (zeroDual : P.dualTrial = fun _ => 0) (bound : U64) (primal goalEnergy : U128)
    (path : PathPreparation T bound) (residual : ResidualPreparation P.primalResidual bound primal)
    (center : I64) (row : CheckedObservation P center goalEnergy) (radius : U32)
    (bounds : LocalVelocityBounds)
    (called : check_local_velocity_interval center primal goalEnergy radius = ok (some bounds)) :
    endpointValue bounds.lower.val ≤ P.observation exactPotential ∧
      P.observation exactPotential ≤ endpointValue bounds.upper.val := by
  have primalFits := tree_energy_le_prepared T conductance P.primalResidual bound primal path residual
  have goalFits := P.graph.currentEnergy_eq_word row.flow row.magnitude row.terms goalEnergy
    conductance row.scaled row.term_checks row.total
  exact P.execution_encloses exactPotential solves (T.treeCurrent P.primalResidual) row.flow
    (T.treeCurrent_feasible _) (row.balance.trans (dualResidual_of_zero_dual P zeroDual).symm)
    center primal goalEnergy radius bounds called
    ((correctedCenter_of_zero_dual P zeroDual).trans row.center_eq) primalFits goalFits.le

/-- The exact shortcut is sound with either a zero goal word or a zero shared primal word.
A zero goal needs no successfully prepared primal energy word. -/
theorem exact_observation_execution_encloses (P : Problem V E) (T : GroundedForest P.graph)
    (conductance : ∀ e, P.graph.conductance e = if (P.graph.head e).isNone then 2 else 1)
    (exactPotential : V → ℝ) (solves : P.graph.apply exactPotential = P.load)
    (zeroDual : P.dualTrial = fun _ => 0) (bound : U64) (path : PathPreparation T bound)
    (goalEnergy : U128) (center : I64) (row : CheckedObservation P center goalEnergy)
    (zero : goalEnergy.val = 0 ∨
      ∃ (primal : U128) (_ : ResidualPreparation P.primalResidual bound primal), primal.val = 0)
    (bounds : LocalVelocityBounds) (called : exact_local_velocity_interval center = ok bounds) :
    endpointValue bounds.lower.val = P.observation exactPotential ∧
      endpointValue bounds.upper.val = P.observation exactPotential := by
  have residualZero : P.primalResidual = (fun _ => 0) ∨ P.dualResidual = (fun _ => 0) := by
    rcases zero with goalZero | ⟨primal, residual, primalZero⟩
    · right
      have energy := P.graph.currentEnergy_eq_word row.flow row.magnitude row.terms goalEnergy
        conductance row.scaled row.term_checks row.total
      have flowZero := current_zero_of_energy_nonpos P.graph row.flow
        (by simp [energy, energyValue, goalZero])
      rw [dualResidual_of_zero_dual P zeroDual, ← row.balance, flowZero, zero_divergence]
    · left
      have primalFits := tree_energy_le_prepared T conductance P.primalResidual bound primal path residual
      have flowZero := current_zero_of_energy_nonpos P.graph (T.treeCurrent P.primalResidual)
        (by simpa [energyValue, primalZero] using primalFits)
      rw [← T.treeCurrent_feasible P.primalResidual, flowZero, zero_divergence]
  exact P.exact_execution_encloses exactPotential solves row.flow row.balance residualZero center bounds called
    ((correctedCenter_of_zero_dual P zeroDual).trans row.center_eq)

end Navier.SharedPrimal
