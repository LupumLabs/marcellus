import Navier.ProbeImpedance.Kernel
import Navier.SharedPrimal.Source

/-! Captured impedance words and the interval selection used by prepared primal probes. -/

namespace Navier.ProbeImpedance

open LocalVelocity Aeneas Aeneas.Std Result
open NavierLocalVelocitySource.local_velocity_interval
open NavierProbeImpedanceSource.local_velocity.impedance_words
open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- The sparse native traversal counts each listed real edge once, with zero words
on every unlisted edge. These identities specify the meaning of its final Gram fields. -/
structure GramCorrespondence {G : GroundedGraph V E} (columns : CurrentColumns G)
    (gram : ImpedanceGramWords) : Prop where
  lower : gram.lower.val = gramWord G columns.left columns.left
  cross : gram.cross.val = gramWord G columns.left columns.right
  upper : gram.upper.val = gramWord G columns.right columns.right

def GoalEnergyWitness (P : Problem V E) (word : U128) : Prop :=
  ∃ current : E → ℝ, P.graph.divergence current = P.dualResidual ∧
    P.graph.currentEnergy current ≤ energyValue word

/-- The checked interpolation bounds the selected physical load after the graph and
row correspondences identify its two face columns and its exact signed coefficients. -/
theorem impedance_goal_witness (P : Problem V E)
    (conductance : ∀ e, P.graph.conductance e = if (P.graph.head e).isNone then 2 else 1)
    (columns : CurrentColumns P.graph) (gram : ImpedanceGramWords) (checked : GramCorrespondence columns gram)
    (fraction : U32) (sign : ℝ) (unit : sign ^ 2 = 1)
    (row : P.dualResidual = combine (sign * lowerWeight fraction.val) (sign * upperWeight fraction.val)
      (decodeLoad columns.leftLoad) (decodeLoad columns.rightLoad))
    (result : Option U128) (called : interpolate_goal_energy gram fraction = ok result) :
    ∀ energy, result = some energy → GoalEnergyWitness P energy := by
  intro energy accepted
  have execution := called.trans (congrArg Result.ok accepted)
  have outward := (interpolate_goal_energy_accepted gram fraction energy execution).2.2
  rw [checked.lower, checked.cross, checked.upper] at outward
  refine ⟨combine (sign * lowerWeight fraction.val) (sign * upperWeight fraction.val)
    (decodeCurrent columns.left) (decodeCurrent columns.right), ?_, ?_⟩
  · rw [divergence_combine, divergence_decodeCurrent, divergence_decodeCurrent,
      columns.leftBalance, columns.rightBalance, row]
  · exact interpolation_energy_le_word P.graph columns.left columns.right conductance
      fraction.val sign unit energy outward

/-- A refused impedance leaves the direct word available. When both are available,
the interval uses whichever word is smaller. -/
def selectGoalEnergy (direct : U128) (impedance : Option U128) : U128 :=
  match impedance with
  | none => direct
  | some word => if word ≤ direct then word else direct

theorem selected_goal_witness (P : Problem V E) (direct : U128) (impedance : Option U128)
    (directWitness : GoalEnergyWitness P direct)
    (impedanceWitness : ∀ word, impedance = some word → GoalEnergyWitness P word) :
    GoalEnergyWitness P (selectGoalEnergy direct impedance) := by
  cases impedance with
  | none => exact directWitness
  | some word =>
    by_cases smaller : word ≤ direct
    · simpa only [selectGoalEnergy, if_pos smaller] using impedanceWitness word rfl
    · simpa only [selectGoalEnergy, if_neg smaller] using directWitness

variable [Fintype V]

/-- The direct fallback uses the same graph row and trial centre as the impedance route. -/
theorem direct_goal_witness (P : Problem V E) (center : I64) (direct : U128)
    (conductance : ∀ e, P.graph.conductance e = if (P.graph.head e).isNone then 2 else 1)
    (row : SharedPrimal.CheckedObservation P center direct) (zeroDual : P.dualTrial = fun _ => 0) :
    GoalEnergyWitness P direct ∧ P.correctedCenter = centerValue center := by
  have zeroDrop (e : E) : P.graph.drop (fun _ => 0) e = 0 := by
    cases h : P.graph.head e <;> simp [GroundedGraph.drop, h]
  have balance : P.dualResidual = P.goal := by
    funext v
    simp [Problem.dualResidual, zeroDual, GroundedGraph.apply, GroundedGraph.divergence,
      GroundedGraph.ohmicCurrent, zeroDrop]
  refine ⟨⟨row.flow, row.balance.trans balance.symm, ?_⟩, ?_⟩
  · exact (P.graph.currentEnergy_eq_word row.flow row.magnitude row.terms direct
      conductance row.scaled row.term_checks row.total).le
  · simpa [Problem.correctedCenter, zeroDual, pairing] using row.center_eq

/-- The captured interval kernel encloses the exact observation when the caller
supplies the selected word and its prepared primal word. -/
theorem selected_interval_encloses [DecidableEq E] (P : Problem V E) (T : SharedPrimal.GroundedForest P.graph)
    (conductance : ∀ e, P.graph.conductance e = if (P.graph.head e).isNone then 2 else 1)
    (exactPotential : V → ℝ) (solves : P.graph.apply exactPotential = P.load)
    (bound : U64) (primal : U128) (path : SharedPrimal.PathPreparation T bound)
    (residual : SharedPrimal.ResidualPreparation P.primalResidual bound primal)
    (center : I64) (centerEq : P.correctedCenter = centerValue center) (direct : U128) (impedance : Option U128)
    (directWitness : GoalEnergyWitness P direct)
    (impedanceWitness : ∀ word, impedance = some word → GoalEnergyWitness P word)
    (radius : U32) (bounds : LocalVelocityBounds)
    (called : check_local_velocity_interval center primal (selectGoalEnergy direct impedance) radius =
      ok (some bounds)) :
    endpointValue bounds.lower.val ≤ P.observation exactPotential ∧
      P.observation exactPotential ≤ endpointValue bounds.upper.val := by
  obtain ⟨current, balance, cap⟩ := selected_goal_witness P direct impedance directWitness impedanceWitness
  exact P.execution_encloses exactPotential solves (T.treeCurrent P.primalResidual) current
    (T.treeCurrent_feasible _) balance center primal (selectGoalEnergy direct impedance) radius bounds
    called centerEq (SharedPrimal.tree_energy_le_prepared T conductance P.primalResidual bound primal path residual) cap

/-- The selected zero-energy word or exact primal residual justifies returning a
point interval. The independent direct row supplies the uncorrected goal's current. -/
theorem selected_exact_interval_encloses (P : Problem V E) (exactPotential : V → ℝ)
    (solves : P.graph.apply exactPotential = P.load)
    (center : I64) (centerEq : P.correctedCenter = centerValue center) (direct : U128) (impedance : Option U128)
    (directWitness : GoalEnergyWitness P direct)
    (impedanceWitness : ∀ word, impedance = some word → GoalEnergyWitness P word)
    (directCurrent : E → ℝ) (directBalance : P.graph.divergence directCurrent = P.goal)
    (zero : P.primalResidual = (fun _ => 0) ∨ (selectGoalEnergy direct impedance).val = 0)
    (bounds : LocalVelocityBounds) (called : exact_local_velocity_interval center = ok bounds) :
    endpointValue bounds.lower.val = P.observation exactPotential ∧
      endpointValue bounds.upper.val = P.observation exactPotential := by
  have zeroResidual : P.primalResidual = (fun _ => 0) ∨ P.dualResidual = (fun _ => 0) := by
    rcases zero with primalZero | goalZero
    · exact Or.inl primalZero
    · right
      obtain ⟨current, balance, cap⟩ := selected_goal_witness P direct impedance directWitness impedanceWitness
      have zeroEnergy : P.graph.currentEnergy current ≤ 0 := by simpa [energyValue, goalZero] using cap
      have zeroCurrent (e : E) : current e = 0 := by
        have part : current e ^ 2 / P.graph.conductance e ≤ P.graph.currentEnergy current :=
          Finset.single_le_sum (fun x _ => div_nonneg (sq_nonneg _) (P.graph.conductance_pos x).le)
            (Finset.mem_univ e)
        have squared := (div_le_iff₀ (P.graph.conductance_pos e)).mp (part.trans zeroEnergy)
        exact (sq_nonpos_iff _).mp (by simpa using squared)
      funext v
      rw [← balance]
      simp [GroundedGraph.divergence, zeroCurrent]
  exact P.exact_execution_encloses exactPotential solves directCurrent directBalance zeroResidual center bounds
    called centerEq

end Navier.ProbeImpedance
