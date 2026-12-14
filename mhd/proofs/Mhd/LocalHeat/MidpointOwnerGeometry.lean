import Mhd.LocalHeat.LocalHeatProjection
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Owner weights and localization of the complementary energy identity

An edge weight preserves circulations when multiplying each edge current by its
weight preserves zero divergence. This condition can be tested independently
of resistance and duration. For nonnegative owner weights it gives a one-sided
heat bound whose width is at most the local heat of the witness defect.
-/

namespace Mhd.LocalHeatAdjoint

open Matrix

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
variable {G : Graph Vertex Edge} {b : Vertex → ℝ}

namespace Graph

/-- Diagonal multiplication by the edge weights maps the circulation space into itself. -/
def PreservesCirculations (G : Graph Vertex Edge) (weight : Edge → ℝ) : Prop :=
  ∀ x, G.divergence x = 0 → G.aggregateLoad weight x = 0

/-- The localized cycle–gradient pairing vanishes universally precisely for invariant weights. -/
theorem preservesCirculations_iff_orthogonal (G : Graph Vertex Edge) (weight : Edge → ℝ) :
    G.PreservesCirculations weight ↔ ∀ x, G.divergence x = 0 →
      ∀ p, G.regionCross weight x (G.gradient p) = 0 := by
  constructor
  · intro invariant x cycle p
    rw [G.aggregate_gradient_pairing, invariant x cycle, zero_dotProduct]
  · intro orthogonal x cycle
    apply dotProduct_eq_zero
    intro p
    rw [← G.aggregate_gradient_pairing]
    exact orthogonal x cycle p

/-- Restrict a current to the edges with one specified weight. -/
def weightGroup (weight : Edge → ℝ) (value : ℝ) (x : Edge → ℝ) : Edge → ℝ :=
  fun e ↦ if weight e = value then x e else 0

omit [Fintype Vertex] in
private theorem divergence_smul (G : Graph Vertex Edge) (s : ℝ) (x : Edge → ℝ) :
    G.divergence (s • x) = s • G.divergence x := mulVec_smul ..

omit [Fintype Vertex] in
private theorem shifted_weight_cycle (weight : Edge → ℝ) (invariant : G.PreservesCirculations weight)
    (a b : ℝ) {x : Edge → ℝ} (cycle : G.divergence x = 0) :
    G.divergence (fun e ↦ (weight e - b) / (a - b) * x e) = 0 := by
  have factor : (fun e ↦ (weight e - b) / (a - b) * x e) =
      (a - b)⁻¹ • (weightedCurrent weight x - b • x) := by
    funext e
    simp only [weightedCurrent, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have weighted : G.divergence (weightedCurrent weight x) = 0 := invariant x cycle
  rw [factor, G.divergence_smul, G.divergence_sub, weighted, G.divergence_smul, cycle,
    smul_zero, sub_zero, smul_zero]

omit [Fintype Vertex] in
/-- For finitely many edges, invariance is equivalent to invariance under every
equal-weight mask. Interpolation constructs each mask from the diagonal weight;
the reverse direction adds back the weighted masked currents. -/
theorem preservesCirculations_iff_weight_groups (G : Graph Vertex Edge) (weight : Edge → ℝ) :
    G.PreservesCirculations weight ↔ ∀ a x, G.divergence x = 0 →
      G.divergence (weightGroup weight a x) = 0 := by
  classical
  let levels := Finset.univ.image weight
  have contains (e : Edge) : weight e ∈ levels := Finset.mem_image_of_mem weight (Finset.mem_univ e)
  constructor
  · intro invariant a x cycle
    have interpolate (s : Finset ℝ) :
        G.divergence (fun e ↦ (∏ b ∈ s, (weight e - b) / (a - b)) * x e) = 0 := by
      induction s using Finset.induction_on with
      | empty => simpa using cycle
      | @insert b s fresh ih =>
        simpa only [Finset.prod_insert fresh, mul_assoc] using
          shifted_weight_cycle weight invariant a b ih
    let other := levels.erase a
    have mask : (fun e ↦ (∏ b ∈ other, (weight e - b) / (a - b)) * x e) =
        weightGroup weight a x := by
      funext e
      by_cases same : weight e = a
      · have atLevel : (∏ b ∈ other, (weight e - b) / (a - b)) = 1 := by
          apply Finset.prod_eq_one
          intro b hb
          rw [same, div_self (sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm)]
        rw [atLevel]
        simp [weightGroup, same]
      · have member : weight e ∈ other := Finset.mem_erase.mpr ⟨same, contains e⟩
        have offLevel : (∏ b ∈ other, (weight e - b) / (a - b)) = 0 :=
          Finset.prod_eq_zero member (by simp)
        rw [offLevel]
        simp [weightGroup, same]
    rw [← mask]
    exact interpolate other
  · intro masks x cycle
    have decompose : weightedCurrent weight x = ∑ a ∈ levels, a • weightGroup weight a x := by
      funext e
      rw [Finset.sum_apply, Finset.sum_eq_single (weight e)]
      · simp [weightedCurrent, weightGroup]
      · intro a _ different
        simp [weightGroup, different.symm]
      · exact fun absent ↦ False.elim (absent (contains e))
    unfold aggregateLoad divergence
    rw [decompose, mulVec_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [mulVec_smul, show G.incidence *ᵥ weightGroup weight a x = 0 from masks a x cycle, smul_zero]

omit [Fintype Vertex] in
private theorem regionHeat_add (G : Graph Vertex Edge) (weight : Edge → ℝ)
    (duration : ℝ) (x y : Edge → ℝ) :
    G.regionHeat weight duration (x + y) = G.regionHeat weight duration x +
      2 * duration * G.regionCross weight x y + G.regionHeat weight duration y := by
  simpa [regionHeat, regionCross, energyPair, weightedCurrent, Finset.sum_neg_distrib] using
    G.regionHeat_sub weight duration x (-y)

/-- Split a feasible flow minus a trial gradient into its localized orthogonal errors. -/
theorem regionHeat_feasible_split (weight : Edge → ℝ) (invariant : G.PreservesCirculations weight)
    {x : Edge → ℝ} (feasible : G.divergence x = b) (c : Correction G b)
    (p : Vertex → ℝ) (duration : ℝ) :
    G.regionHeat weight duration (x - G.gradient p) =
      G.regionHeat weight duration (x - c.current) +
        G.regionHeat weight duration (c.current - G.gradient p) := by
  have cycle : G.divergence (x - c.current) = 0 := by
    rw [c.corrected_divergence, feasible, sub_self]
  have orthogonal := (G.preservesCirculations_iff_orthogonal weight).mp invariant
    (x - c.current) cycle (c.potential - p)
  rw [G.gradient_sub] at orthogonal
  have split : x - G.gradient p = (x - c.current) + (c.current - G.gradient p) := by abel
  rw [split, G.regionHeat_add]
  change G.regionCross weight (x - c.current) (c.current - G.gradient p) = 0 at orthogonal
  rw [orthogonal, mul_zero, add_zero]

end Graph

/-- The trial gradient gives the upper endpoint. Clamping the lower endpoint to zero
keeps the interval width within the local witness defect. -/
theorem Witness.localized_heat_interval (j : Edge → ℝ) (w : Witness G (G.divergence j))
    (weight : Edge → ℝ) (invariant : G.PreservesCirculations weight) {duration : ℝ}
    (time : 0 ≤ duration) (nonneg : ∀ e, 0 ≤ weight e) :
    let T := G.regionHeat weight duration (j - w.gradient)
    let A := G.regionHeat weight duration (w.flow - w.gradient)
    G.regionHeat weight duration (j - w.exactCorrection.current) ∈ Set.Icc (max 0 (T - A)) T ∧
      T - max 0 (T - A) ≤ A := by
  let c := w.exactCorrection
  have source := Graph.regionHeat_feasible_split weight invariant (x := j) rfl c w.potential duration
  have witness := Graph.regionHeat_feasible_split weight invariant w.feasible c w.potential duration
  change G.regionHeat weight duration (j - w.gradient) =
    G.regionHeat weight duration (j - c.current) +
      G.regionHeat weight duration (c.current - w.gradient) at source
  change G.regionHeat weight duration (w.flow - w.gradient) =
    G.regionHeat weight duration (w.flow - c.current) +
      G.regionHeat weight duration (c.current - w.gradient) at witness
  dsimp only
  refine ⟨⟨max_le (G.regionHeat_nonneg weight time nonneg _) ?_, ?_⟩, ?_⟩
  · linarith only [source, witness, G.regionHeat_nonneg weight time nonneg (w.flow - c.current)]
  · linarith only [source, G.regionHeat_nonneg weight time nonneg (c.current - w.gradient)]
  · linarith only [le_max_right 0 (G.regionHeat weight duration (j - w.gradient) -
      G.regionHeat weight duration (w.flow - w.gradient))]

namespace Graph

omit [Fintype Edge] in
private theorem gradient_smul (G : Graph Vertex Edge) (s : ℝ) (p : Vertex → ℝ) :
    G.gradient (s • p) = s • G.gradient p := by
  funext e
  simp only [gradient, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- A violating circulation itself can serve as source and feasible witness flow.
Taking the weighted divergence as a trial potential and scaling it makes the
reported upper endpoint strictly smaller than the corrected heat. -/
theorem upper_violation_of_aggregateLoad_ne_zero (weight : Edge → ℝ)
    (nonneg : ∀ e, 0 ≤ weight e) {x : Edge → ℝ} (cycle : G.divergence x = 0)
    (violation : G.aggregateLoad weight x ≠ 0) :
    ∃ w : Witness G (G.divergence x), w.flow = x ∧
      G.regionHeat weight 1 (x - w.gradient) <
        G.regionHeat weight 1 (x - w.exactCorrection.current) := by
  let p := G.aggregateLoad weight x
  let d := p ⬝ᵥ p
  have dpos : 0 < d := lt_of_le_of_ne
    (Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (p v))
    (fun h ↦ violation (dotProduct_self_eq_zero.mp h.symm))
  let Q := G.regionHeat weight 1 (G.gradient p)
  have qnonneg : 0 ≤ Q := G.regionHeat_nonneg weight zero_le_one nonneg _
  let s := d / (Q + 1)
  have denom : 0 < Q + 1 := by linarith only [qnonneg]
  have spos : 0 < s := div_pos dpos denom
  have sd : s * (Q + 1) = d := div_mul_cancel₀ d denom.ne'
  let w : Witness G (G.divergence x) := ⟨x, s • p, rfl⟩
  let c : Correction G (G.divergence x) := ⟨0, by
    rw [G.gradient_zero, cycle]
    exact mulVec_zero _⟩
  have exactZero : w.exactCorrection.current = 0 :=
    (w.exactCorrection.current_unique c).trans G.gradient_zero
  have cross : G.regionCross weight x w.gradient = s * d := by
    change G.regionCross weight x (G.gradient (s • p)) = s * d
    rw [G.aggregate_gradient_pairing, dotProduct_smul]
    rfl
  have trial : G.regionHeat weight 1 w.gradient = s ^ 2 * Q := by
    change G.regionHeat weight 1 (G.gradient (s • p)) =
      s ^ 2 * G.regionHeat weight 1 (G.gradient p)
    rw [G.gradient_smul, G.regionHeat_eq_norm_sq weight zero_le_one nonneg, map_smul,
      norm_smul, Real.norm_eq_abs, abs_of_pos spos, mul_pow,
      G.regionHeat_eq_norm_sq weight zero_le_one nonneg]
  have saving : 2 * 1 * (s * d) - s ^ 2 * Q = s ^ 2 * (Q + 2) := by
    rw [← sd]
    ring
  refine ⟨w, rfl, ?_⟩
  rw [exactZero, sub_zero, G.regionHeat_sub, cross, trial]
  linarith only [saving, mul_pos (sq_pos_of_pos spos) (show 0 < Q + 2 by linarith only [qnonneg])]

/-- Universal validity of even the upper endpoint at unit duration forces invariance. -/
theorem preservesCirculations_iff_heat_upper (G : Graph Vertex Edge) (weight : Edge → ℝ)
    (nonneg : ∀ e, 0 ≤ weight e) :
    G.PreservesCirculations weight ↔ ∀ j (w : Witness G (G.divergence j)),
      G.regionHeat weight 1 (j - w.exactCorrection.current) ≤
        G.regionHeat weight 1 (j - w.gradient) := by
  constructor
  · intro invariant j w
    exact (w.localized_heat_interval j weight invariant zero_le_one nonneg).1.2
  · intro upper x cycle
    by_contra violation
    obtain ⟨w, _, strict⟩ := upper_violation_of_aggregateLoad_ne_zero weight nonneg cycle violation
    exact (not_lt_of_ge (upper x w)) strict

private theorem zero_demand_current (c : Correction G 0) : c.current = 0 := by
  let z : Correction G 0 := ⟨0, by rw [G.gradient_zero]; exact mulVec_zero _⟩
  exact (c.current_unique z).trans G.gradient_zero

/-- On any fixed graph a zero-source real witness can realize any chosen midpoint.
Split twice that midpoint into the exact gradient current for its demand and
its complementary circulation. -/
theorem exists_zero_source_midpoint (G : Graph Vertex Edge) (x : Edge → ℝ) :
    ∃ w : Witness G 0, w.midpoint = x ∧ w.gapSq = 4 * G.energy x := by
  let y := (2 : ℝ) • x
  let c : Correction G (G.divergence y) := G.correctionOfFeasible (x := y) rfl
  let w : Witness G 0 := ⟨y - c.current, c.potential, by rw [c.corrected_divergence, sub_self]⟩
  have midpoint : w.midpoint = x := by
    funext e
    change 1 / 2 * ((2 * x e - c.current e) + c.current e) = x e
    ring
  have radius := w.midpoint_radius_sq w.exactCorrection
  rw [zero_demand_current, midpoint, zero_sub, G.energy_eq_norm_sq, map_neg, norm_neg,
    ← G.energy_eq_norm_sq] at radius
  exact ⟨w, midpoint, by linarith only [radius]⟩

/-- Even at zero source, a uniform coefficient for the local squared midpoint
error must dominate every edge weight. A midpoint supported on one edge tests
each coefficient separately, including on graphs with bridges or loops. -/
theorem zero_source_midpoint_radius_factor_iff (G : Graph Vertex Edge) (weight : Edge → ℝ)
    (cap : ℝ) :
    (∀ w : Witness G 0, G.regionHeat weight 1 (w.exactCorrection.current - w.midpoint) ≤
      cap * w.gapSq / 4) ↔ ∀ e, weight e ≤ cap := by
  classical
  constructor
  · intro uniform e
    let unit : Edge → ℝ := fun a ↦ if a = e then 1 else 0
    obtain ⟨w, midpoint, gap⟩ := G.exists_zero_source_midpoint unit
    have power : G.energy unit = G.resistance e := by
      unfold energy energyPair
      rw [Finset.sum_eq_single e]
      · simp [unit]
      · intro a _ different
        simp [unit, different]
      · simp
    have heat : G.regionHeat weight 1 (-unit) = G.resistance e * weight e := by
      unfold regionHeat regionCross energyPair weightedCurrent
      rw [one_mul, Finset.sum_eq_single e]
      · simp [unit]
      · intro a _ different
        simp [unit, different]
      · simp
    have bound := uniform w
    rw [zero_demand_current, midpoint, zero_sub, heat, gap, power] at bound
    apply (le_of_mul_le_mul_left _ (G.resistance_pos e))
    linarith only [bound]
  · intro capBound w
    simpa only [one_mul, w.midpoint_radius_sq w.exactCorrection, mul_div_assoc] using
      G.regionHeat_le_scaled_energy weight zero_le_one capBound (w.exactCorrection.current - w.midpoint)

end Graph

namespace OwnerTriangle

/-- Coherently oriented unit-resistance triangle. -/
def graph : Graph (Fin 3) (Fin 3) where
  tail := id
  head := ![1, 2, 0]
  resistance := fun _ ↦ 1
  resistance_pos := fun _ ↦ zero_lt_one

/-- The full two-slot owner at vertex zero has half of both incident edges. -/
def weight : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]

/-- Unit source on the opposite edge, from vertex one to vertex two. -/
def impulse : Fin 3 → ℝ := ![0, 1, 0]

def witness : Witness graph (graph.divergence impulse) := ⟨impulse, 0, rfl⟩

private theorem divergence_coordinates (x : Fin 3 → ℝ) :
    graph.divergence x = ![x 2 - x 0, x 0 - x 1, x 1 - x 2] := by
  funext v
  fin_cases v <;> norm_num (config := { decide := true }) [Graph.divergence, Graph.incidence,
    graph, mulVec, dotProduct, Fin.sum_univ_three, cons_val] <;> ring

private theorem gradient_coordinates (p : Fin 3 → ℝ) :
    graph.gradient p = ![p 1 - p 0, p 2 - p 1, p 0 - p 2] := by
  funext e
  fin_cases e <;> norm_num (config := { decide := true }) [Graph.gradient, Graph.incidence,
    graph, transpose_apply, mulVec, dotProduct, Fin.sum_univ_three, cons_val] <;> ring

private def correction : Correction graph (graph.divergence impulse) where
  potential := ![0, -(1 / 3), 1 / 3]
  feasible := by
    rw [gradient_coordinates, divergence_coordinates, divergence_coordinates]
    funext v
    fin_cases v <;> norm_num [impulse, cons_val, cons_val_two]

/-- The unweighted opposite edge makes both trial readings zero, while the corrected
circulation carries one third of an ampere on each incident edge. -/
theorem opposite_edge_heat :
    witness.flow = impulse ∧ witness.gradient = 0 ∧
      graph.regionHeat weight 1 (impulse - witness.gradient) = 0 ∧
      graph.regionHeat weight 1 (witness.flow - witness.gradient) = 0 ∧
      graph.regionHeat weight 1 (impulse - witness.exactCorrection.current) = 1 / 9 ∧
      ¬ graph.PreservesCirculations weight := by
  have gradientZero : witness.gradient = 0 := graph.gradient_zero
  have trial : graph.regionHeat weight 1 (impulse - witness.gradient) = 0 := by
    rw [gradientZero, sub_zero]
    norm_num [Graph.regionHeat, Graph.regionCross, Graph.energyPair, Graph.weightedCurrent,
      graph, weight, impulse, Fin.sum_univ_succ, cons_val]
  have actual : graph.regionHeat weight 1 (impulse - witness.exactCorrection.current) = 1 / 9 := by
    rw [witness.exactCorrection.current_unique correction, Correction.current, gradient_coordinates]
    norm_num [Graph.regionHeat, Graph.regionCross, Graph.energyPair, Graph.weightedCurrent,
      correction, graph, weight, impulse, Fin.sum_univ_three, cons_val_two]
  refine ⟨rfl, gradientZero, trial, trial, actual, ?_⟩
  intro invariant
  have upper := (graph.preservesCirculations_iff_heat_upper weight
    (fun e ↦ by fin_cases e <;> norm_num [weight, cons_val])).mp invariant impulse witness
  rw [actual, trial] at upper
  norm_num at upper

end OwnerTriangle

/-- info: 'Mhd.LocalHeatAdjoint.Graph.preservesCirculations_iff_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.preservesCirculations_iff_orthogonal

/-- info: 'Mhd.LocalHeatAdjoint.Graph.preservesCirculations_iff_weight_groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.preservesCirculations_iff_weight_groups

/-- info: 'Mhd.LocalHeatAdjoint.Graph.regionHeat_feasible_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.regionHeat_feasible_split

/-- info: 'Mhd.LocalHeatAdjoint.Witness.localized_heat_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.localized_heat_interval

/-- info: 'Mhd.LocalHeatAdjoint.Graph.upper_violation_of_aggregateLoad_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.upper_violation_of_aggregateLoad_ne_zero

/-- info: 'Mhd.LocalHeatAdjoint.Graph.preservesCirculations_iff_heat_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.preservesCirculations_iff_heat_upper

/-- info: 'Mhd.LocalHeatAdjoint.Graph.exists_zero_source_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.exists_zero_source_midpoint

/-- info: 'Mhd.LocalHeatAdjoint.Graph.zero_source_midpoint_radius_factor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.zero_source_midpoint_radius_factor_iff

/-- info: 'Mhd.LocalHeatAdjoint.OwnerTriangle.opposite_edge_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OwnerTriangle.opposite_edge_heat

end

end Mhd.LocalHeatAdjoint
