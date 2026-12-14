import Mhd.LocalHeat.LocalHeatAdjoint
import Mathlib.Data.Fin.VecNotation

/-! # Independent flow and potential trials for one frozen correction -/

namespace Mhd.LocalHeatAdjoint.WitnessFusion

open Matrix
open scoped InnerProductSpace

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
variable {G : Graph Vertex Edge} {b : Vertex → ℝ}

omit [Fintype Edge] in
private theorem gradient_add_smul (G : Graph Vertex Edge) (p q : Vertex → ℝ) (s : ℝ) :
    G.gradient (p + s • q) = G.gradient p + s • G.gradient q := by
  funext e
  simp only [Graph.gradient, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_div, mul_div_assoc]

omit [Fintype Vertex] in
private theorem flow_difference_cycle (w0 w1 : Witness G b) :
    G.divergence (w1.flow - w0.flow) = 0 := by
  rw [G.divergence_sub, w1.feasible, w0.feasible, sub_self]

/-- Combine feasible flows and trial potentials with independent coefficients. -/
def combine (w0 w1 : Witness G b) (t s : ℝ) : Witness G b where
  flow := w0.flow + t • (w1.flow - w0.flow)
  potential := w0.potential + s • (w1.potential - w0.potential)
  feasible := by
    change G.incidence *ᵥ (w0.flow + t • (w1.flow - w0.flow)) = b
    rw [mulVec_add, mulVec_smul]
    change G.divergence w0.flow + t • G.divergence (w1.flow - w0.flow) = b
    rw [w0.feasible, flow_difference_cycle w0 w1, smul_zero, add_zero]

/-- A flow difference is orthogonal to every potential gradient on the same graph. -/
theorem gap (w0 w1 : Witness G b) (t s : ℝ) :
    let d := w0.flow - w0.gradient
    let a := w1.flow - w0.flow
    let c := w1.gradient - w0.gradient
    (combine w0 w1 t s).gapSq =
      G.energy d + 2 * t * G.energyPair d a + t ^ 2 * G.energy a -
        2 * s * G.energyPair d c + s ^ 2 * G.energy c := by
  intro d a c
  have ortho : G.energyPair a c = 0 := by
    change G.energyPair (w1.flow - w0.flow)
      (G.gradient w1.potential - G.gradient w0.potential) = 0
    rw [← G.gradient_sub]
    exact G.cycle_orthogonal_gradient (flow_difference_cycle w0 w1) _
  have residual : (combine w0 w1 t s).flow - (combine w0 w1 t s).gradient = d + t • a - s • c := by
    change w0.flow + t • a -
      G.gradient (w0.potential + s • (w1.potential - w0.potential)) = _
    rw [gradient_add_smul, G.gradient_sub]
    change w0.flow + t • a - (w0.gradient + s • c) = (w0.flow - w0.gradient) + t • a - s • c
    abel
  have orthoInner : ⟪G.toEnergySpace a, G.toEnergySpace c⟫_ℝ = 0 := by
    rwa [← G.energyPair_eq_inner]
  have orthoInnerReversed : ⟪G.toEnergySpace c, G.toEnergySpace a⟫_ℝ = 0 := by
    rwa [real_inner_comm]
  rw [Witness.gapSq, residual]
  simp only [Graph.energy, G.energyPair_eq_inner, map_sub, map_add, map_smul, inner_sub_left,
    inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (G.toEnergySpace a) (G.toEnergySpace d),
    real_inner_comm (G.toEnergySpace c) (G.toEnergySpace d),
    orthoInner, orthoInnerReversed]
  ring

theorem gap_separates (w0 w1 : Witness G b) (t s : ℝ) :
    (combine w0 w1 t s).gapSq =
      (combine w0 w1 t 0).gapSq + (combine w0 w1 0 s).gapSq - w0.gapSq := by
  rw [gap, gap, gap, Witness.gapSq]
  ring

theorem gap_le_base_of_component_steps (w0 w1 : Witness G b) {t s : ℝ}
    (flowImprovement : (combine w0 w1 t 0).gapSq ≤ w0.gapSq)
    (potentialImprovement : (combine w0 w1 0 s).gapSq ≤ w0.gapSq) :
    (combine w0 w1 t s).gapSq ≤ w0.gapSq := by
  rw [gap_separates]
  linarith only [flowImprovement, potentialImprovement]

namespace ParallelControl

private def parallelEdges : Graph (Fin 2) (Fin 2) where
  tail _ := 0
  head _ := 1
  resistance _ := 1
  resistance_pos _ := zero_lt_one

private theorem parallel_divergence (x : Fin 2 → ℝ) :
    parallelEdges.divergence x = ![-(x 0 + x 1), x 0 + x 1] := by
  funext v
  fin_cases v <;>
    norm_num [parallelEdges, Graph.divergence, Graph.incidence, mulVec, dotProduct, Fin.sum_univ_two]

private theorem parallel_gradient (p : Fin 2 → ℝ) :
    parallelEdges.gradient p = fun _ ↦ p 1 - p 0 := by
  funext e
  norm_num [parallelEdges, Graph.gradient, Graph.incidence, mulVec, dotProduct, Fin.sum_univ_two,
    transpose_apply]
  ring

private def witness0 : Witness parallelEdges ![-2, 2] where
  flow := ![3, -1]
  potential := ![0, 0]
  feasible := by rw [parallel_divergence]; norm_num

private def witness1 : Witness parallelEdges ![-2, 2] where
  flow := ![0, 2]
  potential := ![0, 2]
  feasible := by rw [parallel_divergence]; norm_num

private theorem parallel_gap (t s : ℝ) :
    (combine witness0 witness1 t s).gapSq = 2 * (2 - 3 * t) ^ 2 + 2 * (1 - 2 * s) ^ 2 := by
  unfold Witness.gapSq Witness.gradient
  rw [parallel_gradient]
  norm_num [combine, witness0, witness1, Graph.energy, Graph.energyPair, parallelEdges, Fin.sum_univ_two,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem independent_coefficients_exact : (combine witness0 witness1 (2 / 3) (1 / 2)).gapSq = 0 := by
  rw [parallel_gap]
  norm_num

theorem shared_coefficient_strict_bound (t : ℝ) :
    2 / 13 ≤ (combine witness0 witness1 t t).gapSq := by
  rw [parallel_gap, show 2 * (2 - 3 * t) ^ 2 + 2 * (1 - 2 * t) ^ 2 =
      26 * (t - 8 / 13) ^ 2 + 2 / 13 by ring]
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _))

theorem shared_coefficient_attains_bound :
    (combine witness0 witness1 (8 / 13) (8 / 13)).gapSq = 2 / 13 := by
  rw [parallel_gap]
  norm_num

private def changedParallelEdges : Graph (Fin 2) (Fin 2) where
  tail := parallelEdges.tail
  head := parallelEdges.head
  resistance := ![1, 2]
  resistance_pos e := by fin_cases e <;> norm_num

private theorem changed_gradient (p : Fin 2 → ℝ) :
    changedParallelEdges.gradient p = ![p 1 - p 0, (p 1 - p 0) / 2] := by
  funext e
  fin_cases e <;>
    norm_num [changedParallelEdges, parallelEdges, Graph.gradient, Graph.incidence, mulVec,
      dotProduct, Fin.sum_univ_two, transpose_apply] <;> ring

theorem changed_resistance_cross_term :
    parallelEdges.energyPair (![0, 2] - ![1, 1]) (changedParallelEdges.gradient ![0, 4 / 3]) =
      -2 / 3 := by
  rw [changed_gradient]
  norm_num [Graph.energyPair, parallelEdges, Fin.sum_univ_two, Pi.sub_apply]

end ParallelControl

/-- info: 'Mhd.LocalHeatAdjoint.WitnessFusion.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gap

/-- info: 'Mhd.LocalHeatAdjoint.WitnessFusion.gap_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gap_separates

/-- info: 'Mhd.LocalHeatAdjoint.WitnessFusion.gap_le_base_of_component_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gap_le_base_of_component_steps

/-- info: 'Mhd.LocalHeatAdjoint.WitnessFusion.ParallelControl.independent_coefficients_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ParallelControl.independent_coefficients_exact

/-- info: 'Mhd.LocalHeatAdjoint.WitnessFusion.ParallelControl.shared_coefficient_strict_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ParallelControl.shared_coefficient_strict_bound

/-- info: 'Mhd.LocalHeatAdjoint.WitnessFusion.ParallelControl.shared_coefficient_attains_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ParallelControl.shared_coefficient_attains_bound

/-- info: 'Mhd.LocalHeatAdjoint.WitnessFusion.ParallelControl.changed_resistance_cross_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ParallelControl.changed_resistance_cross_term

end

end Mhd.LocalHeatAdjoint.WitnessFusion
