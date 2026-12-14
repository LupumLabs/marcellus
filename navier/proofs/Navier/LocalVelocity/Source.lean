import Navier.LocalVelocity.Certificate
import Navier.LocalVelocity.Kernel

/-! Decode accepted source executions and apply the finite-graph certificate. -/

open Aeneas Aeneas.Std Result
open NavierLocalVelocitySource.local_velocity_interval

namespace Navier.LocalVelocity

open scoped BigOperators

noncomputable def centerValue (center : I64) : ℝ := (center.val : ℝ) / (scale : ℝ) ^ 2

noncomputable def radiusValue (radius : U32) : ℝ := (radius.val : ℝ) / (scale : ℝ)

noncomputable def energyValue (energy : U128) : ℝ := (energy.val : ℝ) / (2 * (scale : ℝ) ^ 2)

noncomputable def endpointValue (numerator : Int) : ℝ := (numerator : ℝ) / (scale : ℝ) ^ 2

private theorem scale_pos : (0 : ℝ) < scale := by norm_num [scale]

private theorem energyValue_nonneg (energy : U128) : 0 ≤ energyValue energy :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))

theorem accepted_endpoint_values (center : I64) (primal dual : U128) (radius : U32)
    (bounds : LocalVelocityBounds)
    (called : check_local_velocity_interval center primal dual radius = ok (some bounds)) :
    energyValue primal * energyValue dual ≤ radiusValue radius ^ 2 ∧
      endpointValue bounds.lower.val = centerValue center - radiusValue radius ∧
      endpointValue bounds.upper.val = centerValue center + radiusValue radius := by
  obtain ⟨cap, lower, upper⟩ := interval_accepted center primal dual radius bounds called
  have capReal : (primal.val : ℝ) * (dual.val : ℝ) ≤ (2 * ((radius.val : ℝ) * (scale : ℝ))) ^ 2 := by
    exact_mod_cast cap
  have extent : (((radius.val * scale : ℕ) : Int) : ℝ) / (scale : ℝ) ^ 2 = radiusValue radius := by
    simp only [Nat.cast_mul, radiusValue]
    field_simp [scale_pos.ne']
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold energyValue radiusValue
    rw [div_mul_div_comm, ← pow_two (2 * (scale : ℝ) ^ 2), div_pow]
    have denPos : (0 : ℝ) < (2 * (scale : ℝ) ^ 2) ^ 2 :=
      pow_pos (mul_pos (by norm_num) (pow_pos scale_pos _)) _
    apply (div_le_div_iff₀ denPos (pow_pos scale_pos _)).mpr
    calc
      _ ≤ (2 * ((radius.val : ℝ) * (scale : ℝ))) ^ 2 * (scale : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right capReal (sq_nonneg _)
      _ = _ := by ring
  · rw [endpointValue, lower, Int.cast_sub, sub_div, extent]
    rfl
  · rw [endpointValue, upper, Int.cast_add, add_div, extent]
    rfl

/-- The word returned by the edge-energy kernel decodes to the resistance-weighted term. -/
theorem edge_energy_value (magnitude : U64) (ground : Bool) (current : ℝ) (word : U128)
    (scaled : |current| = (magnitude.val : ℝ) / (scale : ℝ))
    (called : current_energy_twice magnitude ground = ok (some word)) :
    energyValue word = current ^ 2 / (if ground then 2 else 1) := by
  have meaning := edge_energy_accepted magnitude ground word called
  have currentSq : current ^ 2 = ((magnitude.val : ℝ) / (scale : ℝ)) ^ 2 := by
    rw [← scaled, sq_abs]
  cases ground <;> simp only [Bool.false_eq_true, if_false, if_true] at meaning ⊢
  · rw [energyValue, meaning, currentSq, div_pow]
    push_cast
    field_simp [scale_pos.ne']
  · rw [energyValue, meaning, currentSq, div_pow]
    push_cast
    field_simp [scale_pos.ne']

/-- Successful edge contributions and their exact sum decode to the graph current energy. -/
theorem GroundedGraph.currentEnergy_eq_word {V E : Type*} [Fintype E]
    (G : GroundedGraph V E) (flow : E → ℝ) (magnitude : E → U64) (words : E → U128) (total : U128)
    (conductances : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1)
    (scaled : ∀ e, |flow e| = ((magnitude e).val : ℝ) / (scale : ℝ))
    (calls : ∀ e, current_energy_twice (magnitude e) (G.head e).isNone = ok (some (words e)))
    (total_eq : (∑ e, (words e).val) = total.val) : G.currentEnergy flow = energyValue total := by
  calc
    G.currentEnergy flow = ∑ e, energyValue (words e) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [conductances]
      exact (edge_energy_value (magnitude e) (G.head e).isNone (flow e) (words e) (scaled e) (calls e)).symm
    _ = _ := by simp only [energyValue, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, total_eq]

namespace Problem

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

/-- From an actual successful kernel execution and the checked graph data, the returned
normalized endpoints enclose the exact velocity observation. -/
theorem execution_encloses (P : Problem V E)
    (exactPotential : V → ℝ) (solves : P.graph.apply exactPotential = P.load)
    (primalFlow dualFlow : E → ℝ)
    (primalBalance : P.graph.divergence primalFlow = P.primalResidual)
    (dualBalance : P.graph.divergence dualFlow = P.dualResidual)
    (center : I64) (primal dual : U128) (radius : U32) (bounds : LocalVelocityBounds)
    (called : check_local_velocity_interval center primal dual radius = ok (some bounds))
    (centerEq : P.correctedCenter = centerValue center)
    (primalEnergy : P.graph.currentEnergy primalFlow ≤ energyValue primal)
    (dualEnergy : P.graph.currentEnergy dualFlow ≤ energyValue dual) :
    endpointValue bounds.lower.val ≤ P.observation exactPotential ∧
      P.observation exactPotential ≤ endpointValue bounds.upper.val := by
  obtain ⟨cap, lower, upper⟩ := accepted_endpoint_values center primal dual radius bounds called
  have graphError := P.squared_goal_error_le exactPotential solves primalFlow dualFlow primalBalance dualBalance
  have decodedEnergy := mul_le_mul primalEnergy dualEnergy
    (P.graph.currentEnergy_nonneg dualFlow) (energyValue_nonneg primal)
  rw [lower, upper, ← centerEq]
  exact interval_of_sq_error (div_nonneg (Nat.cast_nonneg _) scale_pos.le)
    (graphError.trans (decodedEnergy.trans cap))

/-- The executed zero-residual shortcut returns the exact observation at both endpoints. -/
theorem exact_execution_encloses (P : Problem V E)
    (exactPotential : V → ℝ) (solves : P.graph.apply exactPotential = P.load)
    (goalFlow : E → ℝ) (goalBalance : P.graph.divergence goalFlow = P.goal)
    (zeroResidual : P.primalResidual = (fun _ => 0) ∨ P.dualResidual = (fun _ => 0))
    (center : I64) (bounds : LocalVelocityBounds)
    (called : exact_local_velocity_interval center = ok bounds)
    (centerEq : P.correctedCenter = centerValue center) :
    endpointValue bounds.lower.val = P.observation exactPotential ∧
      endpointValue bounds.upper.val = P.observation exactPotential := by
  obtain ⟨result, ran, lower, upper⟩ := exact_interval_execution center
  have same := Result.ok.inj (ran.symm.trans called)
  subst result
  rw [P.observation_eq_correctedCenter_of_zero_residual exactPotential solves goalFlow goalBalance zeroResidual,
    centerEq, lower, upper]
  exact ⟨rfl, rfl⟩

end Problem

/-- Subtract the endpoints in the order used by the physical coarse-minus-fine query.
Each observation comes from its own graph and its own exact potential. -/
theorem physical_difference_of_bounds {VC EC VF EF : Type*} [Fintype VC] [Fintype VF]
    (coarse : Problem VC EC) (fine : Problem VF EF)
    (coarseExact : VC → ℝ) (fineExact : VF → ℝ)
    (speed : ℝ) (speedNonneg : 0 ≤ speed)
    (coarseBounds fineBounds : LocalVelocityBounds)
    (coarseEnclosed : endpointValue coarseBounds.lower.val ≤ coarse.observation coarseExact ∧
      coarse.observation coarseExact ≤ endpointValue coarseBounds.upper.val)
    (fineEnclosed : endpointValue fineBounds.lower.val ≤ fine.observation fineExact ∧
      fine.observation fineExact ≤ endpointValue fineBounds.upper.val) :
    speed * endpointValue (coarseBounds.lower.val - fineBounds.upper.val) ≤
        speed * (coarse.observation coarseExact - fine.observation fineExact) ∧
      speed * (coarse.observation coarseExact - fine.observation fineExact) ≤
        speed * endpointValue (coarseBounds.upper.val - fineBounds.lower.val) := by
  simpa only [endpointValue, Int.cast_sub, sub_div] using
    physical_difference_mem speedNonneg coarseEnclosed fineEnclosed

/-- The executed pair subtraction returns an enclosure after multiplying by the common speed. -/
theorem physical_difference_execution_encloses {VC EC VF EF : Type*} [Fintype VC] [Fintype VF]
    (coarse : Problem VC EC) (fine : Problem VF EF)
    (coarseExact : VC → ℝ) (fineExact : VF → ℝ) (speed : ℝ) (speedNonneg : 0 ≤ speed)
    (coarseBounds fineBounds : LocalVelocityBounds)
    (coarseFits : BoundsInRange coarseBounds) (fineFits : BoundsInRange fineBounds)
    (coarseEnclosed : endpointValue coarseBounds.lower.val ≤ coarse.observation coarseExact ∧
      coarse.observation coarseExact ≤ endpointValue coarseBounds.upper.val)
    (fineEnclosed : endpointValue fineBounds.lower.val ≤ fine.observation fineExact ∧
      fine.observation fineExact ≤ endpointValue fineBounds.upper.val) :
    ∃ bounds, subtract_local_velocity_bounds coarseBounds fineBounds = ok bounds ∧
      speed * endpointValue bounds.lower.val ≤ speed * (coarse.observation coarseExact - fine.observation fineExact) ∧
      speed * (coarse.observation coarseExact - fine.observation fineExact) ≤ speed * endpointValue bounds.upper.val := by
  obtain ⟨bounds, ran, lower, upper⟩ := difference_execution coarseBounds fineBounds coarseFits fineFits
  refine ⟨bounds, ran, ?_⟩
  rw [lower, upper]
  exact physical_difference_of_bounds coarse fine coarseExact fineExact speed speedNonneg
    coarseBounds fineBounds coarseEnclosed fineEnclosed

end Navier.LocalVelocity
