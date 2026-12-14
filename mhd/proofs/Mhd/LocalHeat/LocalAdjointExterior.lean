import Mhd.LocalHeat.LocalHeatAdjoint
import Mathlib.Data.Fin.VecNotation

/-! # Exterior flow evidence on a retained trace -/

namespace Mhd.LocalHeatAdjoint

open Matrix

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- Exterior balance makes the flow's work depend only on the retained trace. -/
theorem Graph.trace_work (G : Graph Vertex Edge) (interface : Set Vertex)
    (flow : Edge → ℝ) (trace extension : Vertex → ℝ)
    (balanced : ∀ v ∉ interface, G.divergence flow v = 0)
    (agrees : ∀ v ∈ interface, extension v = trace v) :
    G.energyPair flow (G.gradient extension) = G.divergence flow ⬝ᵥ trace := by
  classical
  rw [G.pair_gradient]
  apply Finset.sum_congr rfl
  intro v _
  by_cases member : v ∈ interface
  · rw [agrees v member]
  · simp [balanced v member]

/-- Any balanced exterior trial flow gives a lower bound for every trace extension. -/
theorem Graph.trace_energy_lower (G : Graph Vertex Edge) (interface : Set Vertex)
    (flow : Edge → ℝ) (trace extension : Vertex → ℝ)
    (balanced : ∀ v ∉ interface, G.divergence flow v = 0)
    (agrees : ∀ v ∈ interface, extension v = trace v) :
    2 * (G.divergence flow ⬝ᵥ trace) - G.energy flow ≤ G.energy (G.gradient extension) := by
  have distance := G.energy_nonneg (G.gradient extension - flow)
  rw [G.energy_eq_norm_sq, map_sub, norm_sub_sq_real, ← G.energyPair_eq_inner, G.energyPair_comm,
    G.trace_work interface flow trace extension balanced agrees,
    ← G.energy_eq_norm_sq, ← G.energy_eq_norm_sq] at distance
  linarith only [distance]

namespace ExteriorControls

private def circuit : Graph (Fin 3) (Fin 3) where
  tail := ![0, 1, 1]
  head := ![1, 2, 2]
  resistance _ := 1
  resistance_pos _ := zero_lt_one

private def terminals : Set (Fin 3) := {0, 2}

private def trace : Fin 3 → ℝ := ![0, 0, 1]

private def extension : Fin 3 → ℝ := ![0, 2 / 3, 1]

private def first : Fin 3 → ℝ := ![1, 1, 0]

private def second : Fin 3 → ℝ := ![1, 0, 1]

private def shared : Fin 3 → ℝ := ![2 / 3, 1 / 3, 1 / 3]

private theorem extension_gradient : circuit.gradient extension = shared := by
  funext e
  fin_cases e <;>
    norm_num (config := { decide := true }) [Graph.gradient, Graph.incidence, circuit, extension, shared,
      Fin.sum_univ_three, mulVec, dotProduct, transpose_apply, head_cons, tail_cons, cons_val_two]

private theorem shared_divergence : circuit.divergence shared = ![-2 / 3, 0, 2 / 3] := by
  funext v
  fin_cases v <;>
    norm_num (config := { decide := true }) [Graph.divergence, Graph.incidence, circuit, shared,
      Fin.sum_univ_three, mulVec, dotProduct, head_cons, tail_cons, cons_val_two]

private theorem trace_agrees : ∀ v ∈ terminals, extension v = trace v := by
  intro v member
  fin_cases v
  · norm_num [extension, trace, cons_val, cons_val_two]
  · have outside : (1 : Fin 3) ∉ terminals := by
      rw [terminals, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    exact (outside member).elim
  · norm_num [extension, trace, cons_val, cons_val_two]

private theorem balance : ∀ v ∉ terminals, circuit.divergence shared v = 0 := by
  intro v outside
  rw [shared_divergence]
  fin_cases v
  · exact (outside (by simp [terminals])).elim
  · norm_num [cons_val, cons_val_two]
  · exact (outside (by
      change (2 : Fin 3) ∈ terminals
      simp [terminals])).elim

theorem path_balances :
    circuit.divergence first = ![-1, 0, 1] ∧ circuit.divergence second = ![-1, 0, 1] := by
  constructor <;> funext v <;> fin_cases v <;>
    norm_num (config := { decide := true }) [Graph.divergence, Graph.incidence, circuit, first, second,
      Fin.sum_univ_three, mulVec, dotProduct, head_cons, tail_cons, cons_val_two]

theorem shared_combination : shared = (1/3 : ℝ) • first + (1/3 : ℝ) • second := by
  funext e
  fin_cases e <;> norm_num [shared, first, second, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    head_cons, tail_cons, cons_val, cons_val_two]

/-- The overlapping paths have off-diagonal Gram entry one and determinant three. -/
theorem path_energies :
    circuit.energy first = 2 ∧ circuit.energy second = 2 ∧ circuit.energyPair first second = 1 ∧
      circuit.energy first * circuit.energy second - (circuit.energyPair first second)^2 = 3 := by
  norm_num [Graph.energy, Graph.energyPair, circuit, first, second, Fin.sum_univ_three,
    head_cons, tail_cons, cons_val_two]

/-- The shared-flow lower bound attains the extension energy of the unit trace. -/
theorem minimum_trace_energy :
    (∀ p, (∀ v ∈ terminals, p v = trace v) → (2 / 3 : ℝ) ≤ circuit.energy (circuit.gradient p)) ∧
      (∀ v ∈ terminals, extension v = trace v) ∧ circuit.energy (circuit.gradient extension) = 2 / 3 := by
  have exactEnergy : circuit.energy shared = 2 / 3 := by
    norm_num [Graph.energy, Graph.energyPair, circuit, shared, Fin.sum_univ_three,
      head_cons, tail_cons, cons_val_two]
  refine ⟨?_, trace_agrees, by rw [extension_gradient, exactEnergy]⟩
  intro p agrees
  have bound := circuit.trace_energy_lower terminals shared trace p balance agrees
  rw [shared_divergence, exactEnergy] at bound
  norm_num [trace, dotProduct, Fin.sum_univ_three, head_cons, tail_cons, cons_val_two] at bound
  exact bound

/-- Adding the two individual path conductances exceeds the actual minimum trace energy. -/
theorem overlapping_paths_overstate_response :
    circuit.energy (circuit.gradient extension) <
      (circuit.energy first)⁻¹ + (circuit.energy second)⁻¹ := by
  rw [minimum_trace_energy.2.2, path_energies.1, path_energies.2.1]
  norm_num

end ExteriorControls

end

/-- info: 'Mhd.LocalHeatAdjoint.Graph.trace_energy_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.trace_energy_lower

/-- info: 'Mhd.LocalHeatAdjoint.ExteriorControls.minimum_trace_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorControls.minimum_trace_energy

/-- info: 'Mhd.LocalHeatAdjoint.ExteriorControls.overlapping_paths_overstate_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorControls.overlapping_paths_overstate_response

end Mhd.LocalHeatAdjoint
