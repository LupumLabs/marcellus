import Mhd.LocalHeat.LocalHeatProjection
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.VecNotation

/-!
# Current transfer after edge deletion

When surviving edges retain their incidence and resistance, restricting and
repairing the old current gives the projection of the restricted drive. The
retained total energy drops by the repair energy. A single owner's heat can rise.
-/

namespace Mhd.LocalHeatAdjoint

open Matrix

noncomputable section

namespace Graph

variable {Vertex Edge Kept : Type*}

/-- Keep the incidences and resistances of the surviving edges. -/
def restrictEdges (G : Graph Vertex Edge) (keep : Kept ↪ Edge) : Graph Vertex Kept where
  tail := G.tail ∘ keep
  head := G.head ∘ keep
  resistance := G.resistance ∘ keep
  resistance_pos e := G.resistance_pos (keep e)

variable [Fintype Vertex]

theorem gradient_restrictEdges (G : Graph Vertex Edge) (keep : Kept ↪ Edge) (p : Vertex → ℝ) :
    (G.restrictEdges keep).gradient p = G.gradient p ∘ keep := rfl

variable [Fintype Edge]

/-- Remove the minimum-energy correction for the current's own divergence. -/
def projectCurrent (G : Graph Vertex Edge) (j : Edge → ℝ) : Edge → ℝ :=
  j - (G.correctionOfFeasible (x := j) rfl).current

theorem projectCurrent_conserved (G : Graph Vertex Edge) (j : Edge → ℝ) :
    G.divergence (G.projectCurrent j) = 0 := by
  rw [projectCurrent, Correction.corrected_divergence, sub_self]

/-- A gradient removal that makes the current conserved realizes the projection. -/
theorem projectCurrent_eq_sub_gradient (G : Graph Vertex Edge) {j : Edge → ℝ} {p : Vertex → ℝ}
    (conserved : G.divergence (j - G.gradient p) = 0) :
    G.projectCurrent j = j - G.gradient p := by
  rw [G.divergence_sub] at conserved
  let c : Correction G (G.divergence j) := ⟨p, (sub_eq_zero.mp conserved).symm⟩
  exact congrArg (j - ·) ((G.correctionOfFeasible (x := j) rfl).current_unique c)

theorem projectCurrent_of_conserved (G : Graph Vertex Edge) {j : Edge → ℝ}
    (conserved : G.divergence j = 0) : G.projectCurrent j = j := by
  simpa using G.projectCurrent_eq_sub_gradient (p := 0) (by simpa using conserved)

theorem projectCurrent_sub_gradient (G : Graph Vertex Edge) (j : Edge → ℝ) (p : Vertex → ℝ) :
    G.projectCurrent (j - G.gradient p) = G.projectCurrent j := by
  let c := G.correctionOfFeasible (x := j) rfl
  have split : j - G.gradient p - G.gradient (c.potential - p) = G.projectCurrent j := by
    rw [G.gradient_sub]
    change j - G.gradient p - (G.gradient c.potential - G.gradient p) =
      j - G.gradient c.potential
    abel
  have conserved : G.divergence (j - G.gradient p - G.gradient (c.potential - p)) = 0 := by
    rw [split, G.projectCurrent_conserved]
  exact (G.projectCurrent_eq_sub_gradient conserved).trans split

variable [Fintype Kept]

/-- Repairing the restricted old projection gives the projection of the restricted drive. -/
theorem projectCurrent_after_deletion (G : Graph Vertex Edge) (keep : Kept ↪ Edge) (j : Edge → ℝ) :
    (G.restrictEdges keep).projectCurrent (G.projectCurrent j ∘ keep) =
      (G.restrictEdges keep).projectCurrent (j ∘ keep) := by
  let c := G.correctionOfFeasible (x := j) rfl
  have restricted : G.projectCurrent j ∘ keep =
      j ∘ keep - (G.restrictEdges keep).gradient c.potential := by
    rw [G.gradient_restrictEdges keep c.potential]
    rfl
  rw [restricted, projectCurrent_sub_gradient]

/-- The loss of retained total energy equals the energy of the exact repair. -/
theorem retained_energy_drop (G : Graph Vertex Edge) (keep : Kept ↪ Edge) (j : Edge → ℝ) :
    let K := G.restrictEdges keep
    let x := G.projectCurrent j ∘ keep
    K.energy x - K.energy (K.projectCurrent (j ∘ keep)) =
      K.energy (K.correctionOfFeasible (x := x) rfl).current := by
  intro K x
  let c := K.correctionOfFeasible (x := x) rfl
  have split := c.feasible_energy_gap (x := x) rfl
  change K.energy x - K.energy c.current = K.energy (K.projectCurrent x) at split
  rw [show K.projectCurrent x = K.projectCurrent (j ∘ keep) from
    G.projectCurrent_after_deletion keep j] at split
  linarith only [split]

omit [Fintype Vertex] in
open Classical in
private theorem divergence_split_deleted (G : Graph Vertex Edge) (keep : Kept ↪ Edge)
    (x : Edge → ℝ) (v : Vertex) :
    (∑ e ∈ (Finset.univ.map keep)ᶜ, G.incidence v e * x e) +
      (G.restrictEdges keep).divergence (x ∘ keep) v = G.divergence x v := by
  change _ + (∑ e, G.incidence v (keep e) * x (keep e)) = ∑ e, G.incidence v e * x e
  simpa only [Finset.sum_map] using
    Finset.sum_compl_add_sum (Finset.univ.map keep) (fun e ↦ G.incidence v e * x e)

omit [Fintype Vertex] in
open Classical in
/-- With head-minus-tail incidence, repair demand is minus the deleted net inflow. -/
theorem repairDemand_eq_neg_deletedNetInflow (G : Graph Vertex Edge) (keep : Kept ↪ Edge)
    {x : Edge → ℝ} (conserved : G.divergence x = 0) (v : Vertex) :
    (G.restrictEdges keep).divergence (x ∘ keep) v =
      -(∑ e ∈ (Finset.univ.map keep)ᶜ, G.incidence v e * x e) := by
  have split := G.divergence_split_deleted keep x v
  rw [conserved, Pi.zero_apply] at split
  linarith only [split]

omit [Fintype Vertex] in
private theorem exists_old_cycle_of_surviving_cycle (G : Graph Vertex Edge) (keep : Kept ↪ Edge)
    {y : Kept → ℝ} (conserved : (G.restrictEdges keep).divergence y = 0) :
    ∃ z : Edge → ℝ, G.divergence z = 0 ∧ z ∘ keep = y := by
  classical
  let z := Function.extend keep y 0
  have restricted : z ∘ keep = y := funext (keep.injective.extend_apply y 0)
  refine ⟨z, ?_, restricted⟩
  funext v
  have deleted_zero : (∑ e ∈ (Finset.univ.map keep)ᶜ, G.incidence v e * z e) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have outside : ¬ ∃ s, keep s = e := by simpa using he
    rw [show z e = 0 from Function.extend_apply' y (0 : Edge → ℝ) e outside, mul_zero]
  rw [← G.divergence_split_deleted keep z v, restricted, conserved, deleted_zero, zero_add]

omit [Fintype Vertex] [Fintype Kept] in
private theorem divergence_add_smul (G : Graph Vertex Edge) (x y : Edge → ℝ) (t : ℝ) :
    G.divergence (x + t • y) = G.divergence x + t • G.divergence y := by
  simp only [divergence, mulVec_add, mulVec_smul]

omit [Fintype Vertex] [Fintype Edge] in
private theorem regionCross_add_smul (K : Graph Vertex Kept) (weight x y c : Kept → ℝ) (t : ℝ) :
    K.regionCross weight (x + t • y) c =
      K.regionCross weight x c + t * K.regionCross weight y c := by
  unfold regionCross energyPair weightedCurrent
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- At unit duration, regional heat never rises on old conserved traces exactly
when their repairs are regionally orthogonal to every surviving cycle. -/
theorem regionHeat_no_increase_iff (G : Graph Vertex Edge) (keep : Kept ↪ Edge)
    (weight : Kept → ℝ) (nonneg : ∀ e, 0 ≤ weight e) :
    let K := G.restrictEdges keep
    (∀ x : Edge → ℝ, G.divergence x = 0 →
      K.regionHeat weight 1 (K.projectCurrent (x ∘ keep)) ≤ K.regionHeat weight 1 (x ∘ keep)) ↔
    (∀ x : Edge → ℝ, G.divergence x = 0 → ∀ y : Kept → ℝ, K.divergence y = 0 →
      K.regionCross weight y (x ∘ keep - K.projectCurrent (x ∘ keep)) = 0) := by
  intro K
  constructor
  · intro noIncrease x hx y hy
    obtain ⟨z, hz, hkeep⟩ := G.exists_old_cycle_of_surviving_cycle keep hy
    let r := x ∘ keep
    let c := K.correctionOfFeasible (x := r) rfl
    have balance (t : ℝ) : K.divergence (r + t • y - K.gradient c.potential) = 0 := by
      rw [K.divergence_sub, divergence_add_smul, hy, smul_zero, add_zero, c.feasible, sub_self]
    have all (t : ℝ) : 0 ≤ 2 * t * K.regionCross weight y c.current +
        (2 * K.regionCross weight r c.current - K.regionHeat weight 1 c.current) := by
      have oldBalance : G.divergence (x + t • z) = 0 := by
        rw [divergence_add_smul, hx, hz, smul_zero, add_zero]
      have trace : (x + t • z) ∘ keep = r + t • y := by
        rw [← hkeep]
        rfl
      have h := noIncrease (x + t • z) oldBalance
      rw [trace, K.projectCurrent_eq_sub_gradient (balance t)] at h
      change K.regionHeat weight 1 (r + t • y - c.current) ≤ _ at h
      rw [K.regionHeat_sub, regionCross_add_smul, mul_one] at h
      linarith only [h]
    change K.regionCross weight y (r - (r - c.current)) = 0
    rw [sub_sub_cancel]
    by_contra nonzero
    have bad := all (-(2 * K.regionCross weight r c.current - K.regionHeat weight 1 c.current + 1) /
      (2 * K.regionCross weight y c.current))
    field_simp [nonzero] at bad
    nlinarith only [bad]
  · intro orthogonal x hx
    let r := x ∘ keep
    let y := K.projectCurrent r
    let c := r - y
    have orth : K.regionCross weight y c = 0 :=
      orthogonal x hx y (K.projectCurrent_conserved r)
    have split : r = c + (1 : ℝ) • y := by
      rw [one_smul]
      exact (sub_add_cancel r y).symm
    have pair : K.regionCross weight r c = K.regionHeat weight 1 c := by
      rw [split, regionCross_add_smul, orth, mul_zero, add_zero, regionHeat, one_mul]
    have expand := K.regionHeat_sub weight 1 r c
    rw [show r - c = y from sub_sub_cancel r y, pair, mul_one] at expand
    exact (show K.regionHeat weight 1 y ≤ K.regionHeat weight 1 r by
      linarith only [expand, K.regionHeat_nonneg weight zero_le_one nonneg c])

end Graph

namespace DeletionCurrentTransfer

/-- Give each endpoint half the heat of an incident edge. -/
def ownerWeight {Vertex Edge : Type*} [DecidableEq Vertex]
    (G : Graph Vertex Edge) (v : Vertex) (e : Edge) : ℝ :=
  (if G.tail e = v then 1 / 2 else 0) + (if G.head e = v then 1 / 2 else 0)

namespace SharedTriangles

/-- Two triangles share the first edge. The last two edges give a spectator cycle. -/
def oldGraph : Graph (Fin 5) (Fin 7) where
  tail := ![0, 1, 2, 1, 3, 0, 0]
  head := ![1, 2, 0, 3, 0, 4, 4]
  resistance _ := 1
  resistance_pos _ := zero_lt_one

def survivingGraph : Graph (Fin 5) (Fin 6) := oldGraph.restrictEdges (Fin.succEmb 6)

def first : Fin 7 → ℝ := ![1, 0, 0, 1, 1, 2, -2]
def second : Fin 7 → ℝ := ![1, 2, 2, -1, -1, 0, 0]

def repaired (x : Fin 7 → ℝ) : Fin 6 → ℝ :=
  survivingGraph.projectCurrent (oldGraph.projectCurrent x ∘ Fin.succEmb 6)

private def potential : Fin 5 → ℝ := ![1, 0, 1 / 2, 1 / 2, 1]

private theorem repair_values :
    survivingGraph.gradient potential = ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0, 0] := by
  funext e
  fin_cases e <;>
    norm_num (config := {decide := true}) [survivingGraph, Graph.restrictEdges, oldGraph,
      Fin.succEmb, Graph.gradient, Graph.incidence, mulVec, dotProduct, transpose_apply,
      Fin.sum_univ_succ, potential]
  all_goals norm_num [Finset.filter_singleton, Fin.ext_iff]

/-- Both histories are conserved currents of the old graph. -/
theorem old_currents_conserved : oldGraph.divergence first = 0 ∧ oldGraph.divergence second = 0 := by
  constructor
  all_goals
    funext v
    fin_cases v <;>
      norm_num (config := {decide := true}) [first, second, oldGraph, Graph.divergence,
        Graph.incidence, mulVec, dotProduct, Fin.sum_univ_succ]

/-- Both deleted edge currents produce the same signed demand. -/
theorem repair_demands_agree :
    survivingGraph.divergence (first ∘ Fin.succEmb 6) =
      survivingGraph.divergence (second ∘ Fin.succEmb 6) := by
  classical
  funext v
  unfold survivingGraph
  rw [oldGraph.repairDemand_eq_neg_deletedNetInflow _ old_currents_conserved.1 v,
    oldGraph.repairDemand_eq_neg_deletedNetInflow _ old_currents_conserved.2 v]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro e he
  have outside : ¬ ∃ k, (Fin.succEmb 6) k = e := by simpa using he
  have deleted : e = 0 := by simpa only [Fin.coe_succEmb, Fin.exists_succ_eq, not_not] using outside
  subst e
  rfl

private theorem repaired_eq_of_conserved (x : Fin 7 → ℝ) {y : Fin 6 → ℝ}
    (values : x ∘ Fin.succEmb 6 - survivingGraph.gradient potential = y)
    (conserved : survivingGraph.divergence y = 0) : repaired x = y := by
  have balance : survivingGraph.divergence (x ∘ Fin.succEmb 6 - survivingGraph.gradient potential) = 0 :=
    values.symm ▸ conserved
  calc
    repaired x = survivingGraph.projectCurrent (x ∘ Fin.succEmb 6) :=
      oldGraph.projectCurrent_after_deletion (Fin.succEmb 6) x
    _ = y := (survivingGraph.projectCurrent_eq_sub_gradient balance).trans values

/-- The same potential supplies the exact repair to both old currents. -/
theorem repaired_current_values :
    repaired first = ![-1 / 2, -1 / 2, 1 / 2, 1 / 2, 2, -2] ∧
    repaired second = ![3 / 2, 3 / 2, -3 / 2, -3 / 2, 0, 0] := by
  constructor <;> apply repaired_eq_of_conserved
  · rw [repair_values]
    funext e
    fin_cases e <;> norm_num [first, Pi.sub_apply, Function.comp_apply, Fin.succEmb,
      Matrix.cons_val_two]
  · funext v
    fin_cases v <;>
      norm_num (config := {decide := true}) [survivingGraph, Graph.restrictEdges, oldGraph,
        Fin.succEmb, Graph.divergence, Graph.incidence, mulVec, dotProduct, Fin.sum_univ_succ]
  · rw [repair_values]
    funext e
    fin_cases e <;> norm_num [second, Pi.sub_apply, Function.comp_apply, Fin.succEmb,
      Matrix.cons_val_two]
  · funext v
    fin_cases v <;>
      norm_num (config := {decide := true}) [survivingGraph, Graph.restrictEdges, oldGraph,
        Fin.succEmb, Graph.divergence, Graph.incidence, mulVec, dotProduct, Fin.sum_univ_succ]

/-- Deleted current and old owner heat agree, as do both total energies before and after repair.
The new owner heats at vertex 3 are different. -/
theorem same_summary_distinct_owner_heat :
    first 0 = 1 ∧ second 0 = 1 ∧
    oldGraph.energy first = 11 ∧ oldGraph.energy second = 11 ∧
    oldGraph.regionHeat (ownerWeight oldGraph 3) 1 first = 1 ∧
    oldGraph.regionHeat (ownerWeight oldGraph 3) 1 second = 1 ∧
    survivingGraph.energy (repaired first) = 9 ∧ survivingGraph.energy (repaired second) = 9 ∧
    survivingGraph.regionHeat (ownerWeight survivingGraph 3) 1 (repaired first) = 1 / 4 ∧
    survivingGraph.regionHeat (ownerWeight survivingGraph 3) 1 (repaired second) = 9 / 4 := by
  rw [repaired_current_values.1, repaired_current_values.2]
  norm_num (config := {decide := true}) [first, second, ownerWeight, oldGraph, survivingGraph,
    Graph.restrictEdges, Fin.succEmb, Graph.energy, Graph.regionHeat, Graph.regionCross,
    Graph.energyPair, Graph.weightedCurrent, Fin.sum_univ_succ]

end SharedTriangles

namespace SquareWithChord

/-- The chord from vertex 0 to vertex 2 is the first edge and is deleted. -/
def oldGraph : Graph (Fin 4) (Fin 5) where
  tail := ![0, 0, 1, 2, 3]
  head := ![2, 1, 2, 3, 0]
  resistance _ := 1
  resistance_pos _ := zero_lt_one

def survivingGraph : Graph (Fin 4) (Fin 4) := oldGraph.restrictEdges (Fin.succEmb 4)

private theorem trace_shape {x : Fin 5 → ℝ} (balance : oldGraph.divergence x = 0) :
    x ∘ Fin.succEmb 4 = ![x 1, x 1, x 3, x 3] := by
  have atB := congrFun balance (1 : Fin 4)
  have atD := congrFun balance (3 : Fin 4)
  norm_num (config := {decide := true}) [oldGraph, Graph.divergence, Graph.incidence, mulVec,
    dotProduct, Fin.sum_univ_succ] at atB atD
  funext e
  fin_cases e
  · rfl
  · exact (sub_eq_zero.mp atB).symm
  · rfl
  · exact (sub_eq_zero.mp atD).symm

private theorem project_eq_mean (x : Fin 4 → ℝ) :
    let m := (x 0 + x 1 + x 2 + x 3) / 4
    survivingGraph.projectCurrent x = fun _ ↦ m := by
  intro m
  let p : Fin 4 → ℝ := ![0, x 0 - m, x 0 + x 1 - 2 * m, x 0 + x 1 + x 2 - 3 * m]
  have gradient : survivingGraph.gradient p = x - (fun _ ↦ m) := by
    funext e
    fin_cases e <;>
      norm_num (config := {decide := true}) [survivingGraph, Graph.restrictEdges, oldGraph,
        Fin.succEmb, Graph.gradient, Graph.incidence, mulVec, dotProduct, transpose_apply,
        Fin.sum_univ_succ, p, Pi.sub_apply]
    all_goals norm_num [Finset.filter_singleton, Fin.ext_iff, Matrix.cons_val_two, m]
    all_goals ring1!
  have repaired : x - survivingGraph.gradient p = fun _ ↦ m := by rw [gradient, sub_sub_cancel]
  have conserved : survivingGraph.divergence (x - survivingGraph.gradient p) = 0 := by
    rw [repaired]
    funext v
    fin_cases v <;>
      norm_num (config := {decide := true}) [survivingGraph, Graph.restrictEdges, oldGraph,
        Fin.succEmb, Graph.divergence, Graph.incidence, mulVec, dotProduct, Fin.sum_univ_succ]
  exact (survivingGraph.projectCurrent_eq_sub_gradient conserved).trans repaired

private theorem endpoint_heat (x : Fin 4 → ℝ) :
    survivingGraph.regionHeat (ownerWeight survivingGraph 0) 1 x = (x 0 ^ 2 + x 3 ^ 2) / 2 := by
  norm_num (config := {decide := true}) [survivingGraph, Graph.restrictEdges, oldGraph, Fin.succEmb,
    ownerWeight, Graph.regionHeat, Graph.regionCross, Graph.energyPair, Graph.weightedCurrent,
    Fin.sum_univ_succ]
  ring1!

/-- Every trace of an old conserved current has nonincreasing heat at vertex 0. -/
theorem extendable_traces_do_not_increase (x : Fin 5 → ℝ) (balance : oldGraph.divergence x = 0) :
    survivingGraph.regionHeat (ownerWeight survivingGraph 0) 1
        (survivingGraph.projectCurrent (x ∘ Fin.succEmb 4)) ≤
      survivingGraph.regionHeat (ownerWeight survivingGraph 0) 1 (x ∘ Fin.succEmb 4) := by
  rw [trace_shape balance, project_eq_mean, endpoint_heat, endpoint_heat]
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three]
  nlinarith only [sq_nonneg (x 1 - x 3)]

/-- An ambient surviving current outside the old trace space has increased heat. -/
theorem ambient_trace_increases :
    let r : Fin 4 → ℝ := ![0, 2, 2, 0]
    survivingGraph.regionHeat (ownerWeight survivingGraph 0) 1 r = 0 ∧
      survivingGraph.regionHeat (ownerWeight survivingGraph 0) 1 (survivingGraph.projectCurrent r) = 1 ∧
      ¬ ∃ x : Fin 5 → ℝ, oldGraph.divergence x = 0 ∧ x ∘ Fin.succEmb 4 = r := by
  intro r
  have before : survivingGraph.regionHeat (ownerWeight survivingGraph 0) 1 r = 0 := by
    rw [endpoint_heat]
    norm_num [r, Matrix.cons_val_three]
  have after :
      survivingGraph.regionHeat (ownerWeight survivingGraph 0) 1 (survivingGraph.projectCurrent r) = 1 := by
    rw [project_eq_mean, endpoint_heat]
    norm_num [r, Matrix.cons_val_two, Matrix.cons_val_three]
  refine ⟨before, after, ?_⟩
  rintro ⟨x, balance, trace⟩
  have bound := extendable_traces_do_not_increase x balance
  rw [trace, before, after] at bound
  norm_num at bound

end SquareWithChord

end DeletionCurrentTransfer

/-- info: 'Mhd.LocalHeatAdjoint.Graph.projectCurrent_after_deletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.projectCurrent_after_deletion

/-- info: 'Mhd.LocalHeatAdjoint.Graph.retained_energy_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.retained_energy_drop

/-- info: 'Mhd.LocalHeatAdjoint.Graph.repairDemand_eq_neg_deletedNetInflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.repairDemand_eq_neg_deletedNetInflow

/-- info: 'Mhd.LocalHeatAdjoint.Graph.regionHeat_no_increase_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.regionHeat_no_increase_iff

/-- info: 'Mhd.LocalHeatAdjoint.DeletionCurrentTransfer.SharedTriangles.old_currents_conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionCurrentTransfer.SharedTriangles.old_currents_conserved

/-- info: 'Mhd.LocalHeatAdjoint.DeletionCurrentTransfer.SharedTriangles.repair_demands_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionCurrentTransfer.SharedTriangles.repair_demands_agree

/-- info: 'Mhd.LocalHeatAdjoint.DeletionCurrentTransfer.SharedTriangles.repaired_current_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionCurrentTransfer.SharedTriangles.repaired_current_values

/-- info: 'Mhd.LocalHeatAdjoint.DeletionCurrentTransfer.SharedTriangles.same_summary_distinct_owner_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionCurrentTransfer.SharedTriangles.same_summary_distinct_owner_heat

/-- info: 'Mhd.LocalHeatAdjoint.DeletionCurrentTransfer.SquareWithChord.extendable_traces_do_not_increase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionCurrentTransfer.SquareWithChord.extendable_traces_do_not_increase

/-- info: 'Mhd.LocalHeatAdjoint.DeletionCurrentTransfer.SquareWithChord.ambient_trace_increases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeletionCurrentTransfer.SquareWithChord.ambient_trace_increases

end

end Mhd.LocalHeatAdjoint
