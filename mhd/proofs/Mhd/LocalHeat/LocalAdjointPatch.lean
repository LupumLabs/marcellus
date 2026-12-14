import Mhd.LocalHeat.LocalHeatProjection
import Mathlib.Data.Fin.VecNotation

/-! # Signed local adjoints with a checked load projection -/

namespace Mhd.LocalHeatAdjoint

open Matrix

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
variable {G : Graph Vertex Edge} {b : Vertex → ℝ}

/-- The oriented demand of one unit of current on the probe edge. -/
def Graph.edgeLoad (G : Graph Vertex Edge) (e : Edge) : Vertex → ℝ :=
  fun v ↦ G.incidence v e

omit [Fintype Edge] in
theorem Graph.edgeLoad_work (G : Graph Vertex Edge) (e : Edge) (p : Vertex → ℝ) :
    G.edgeLoad e ⬝ᵥ p = G.resistance e * G.gradient p e := by
  rw [Graph.gradient, mul_comm (G.resistance e), div_mul_cancel₀ _ (G.resistance_pos e).ne']
  simp only [edgeLoad, mulVec, dotProduct, transpose_apply]

omit [Fintype Edge] in
private theorem Graph.patch_gradient_add (G : Graph Vertex Edge) (p q : Vertex → ℝ) :
    G.gradient (p + q) = G.gradient p + G.gradient q := by
  funext e
  simp only [Graph.gradient, mulVec_add, Pi.add_apply, add_div]

omit [Fintype Vertex] in
private theorem Graph.abs_pair_le_energy (G : Graph Vertex Edge) (x y : Edge → ℝ) :
    |G.energyPair x y| ≤ Real.sqrt (G.energy x * G.energy y) := by
  rw [G.energyPair_eq_inner, G.energy_eq_norm_sq x, G.energy_eq_norm_sq y, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm ..

/-- Use another potential for the same feasible flow and demand. -/
def Witness.withLoadTrial (w : Witness G b) (q : Vertex → ℝ) : Witness G b where
  flow := w.flow
  potential := w.potential + q
  feasible := w.feasible

/-- Divergence of the feasible flow minus the trial gradient. -/
def Witness.loadDefect (w : Witness G b) : Vertex → ℝ :=
  G.divergence (w.flow - w.gradient)

theorem Witness.withLoadTrial_gap (w : Witness G b) (q : Vertex → ℝ) :
    (w.withLoadTrial q).gapSq =
      w.gapSq - 2 * (w.loadDefect ⬝ᵥ q) + G.energy (G.gradient q) := by
  have flowChange : (w.withLoadTrial q).flow - (w.withLoadTrial q).gradient =
      w.flow - w.gradient - G.gradient q := by
    change w.flow - G.gradient (w.potential + q) = _
    rw [G.patch_gradient_add]
    change w.flow - (w.gradient + G.gradient q) = _
    abel
  unfold gapSq
  rw [flowChange, G.energy_eq_norm_sq, map_sub, norm_sub_sq_real,
    ← G.energy_eq_norm_sq, ← G.energy_eq_norm_sq, ← G.energyPair_eq_inner, G.pair_gradient]
  rfl

theorem Witness.withLoadTrial_budget (w : Witness G b) (q : Vertex → ℝ) {budget : ℝ}
    (energyBound : w.gapSq ≤ budget) :
    (w.withLoadTrial q).gapSq ≤
      budget - 2 * (w.loadDefect ⬝ᵥ q) + G.energy (G.gradient q) := by
  rw [w.withLoadTrial_gap]
  linarith only [energyBound]

private theorem work_eq_of_support (patch : Set Vertex) (q x y : Vertex → ℝ)
    (support : ∀ v ∉ patch, q v = 0) (agree : ∀ v ∈ patch, x v = y v) :
    x ⬝ᵥ q = y ⬝ᵥ q := by
  classical
  apply Finset.sum_congr rfl
  intro v _
  by_cases member : v ∈ patch
  · rw [agree v member]
  · simp [support v member]

/-- A checked solve on the support captures exactly its gradient energy. -/
theorem Witness.withLocalSolve_gap (w : Witness G b) (patch : Set Vertex) (q : Vertex → ℝ)
    (support : ∀ v ∉ patch, q v = 0)
    (balance : ∀ v ∈ patch, G.divergence (G.gradient q) v = w.loadDefect v) :
    (w.withLoadTrial q).gapSq = w.gapSq - G.energy (G.gradient q) := by
  have work := work_eq_of_support patch q _ _ support balance
  rw [← G.pair_gradient] at work
  change G.energy (G.gradient q) = w.loadDefect ⬝ᵥ q at work
  rw [w.withLoadTrial_gap, ← work]
  ring

/-- A second subtraction uses the defect remaining after the first solve. -/
theorem Witness.withTwoLocalSolves_gap (w : Witness G b) (first second : Set Vertex)
    (q t : Vertex → ℝ) (qSupport : ∀ v ∉ first, q v = 0) (tSupport : ∀ v ∉ second, t v = 0)
    (qMatches : ∀ v ∈ first, G.divergence (G.gradient q) v = w.loadDefect v)
    (tMatches : ∀ v ∈ second, G.divergence (G.gradient t) v = (w.withLoadTrial q).loadDefect v) :
    ((w.withLoadTrial q).withLoadTrial t).gapSq =
      w.gapSq - G.energy (G.gradient q) - G.energy (G.gradient t) := by
  rw [(w.withLoadTrial q).withLocalSolve_gap second t tSupport tMatches,
    w.withLocalSolve_gap first q qSupport qMatches]

/-- Combining two trials against the original load has a cross term. -/
theorem Witness.withLoadTrials_gap (w : Witness G b) (q t : Vertex → ℝ) :
    (w.withLoadTrial (q + t)).gapSq = (w.withLoadTrial q).gapSq + (w.withLoadTrial t).gapSq -
      w.gapSq + 2 * G.energyPair (G.gradient q) (G.gradient t) := by
  rw [w.withLoadTrial_gap, w.withLoadTrial_gap q, w.withLoadTrial_gap t,
    dotProduct_add, G.patch_gradient_add, G.energy_eq_norm_sq (G.gradient q + G.gradient t), map_add,
    norm_add_sq_real, ← G.energyPair_eq_inner, ← G.energy_eq_norm_sq, ← G.energy_eq_norm_sq]
  ring

/-- Estimate of the correction current at a probe using the same signed defect. -/
def Witness.edgeTrial (w : Witness G b) (e : Edge) (p : Vertex → ℝ) : ℝ :=
  w.gradient e + (w.loadDefect ⬝ᵥ p) / G.resistance e

theorem Witness.edgeTrial_error_identity (w : Witness G b) (e : Edge)
    (probe : Witness G (G.edgeLoad e)) :
    G.resistance e * (w.exactCorrection.current e - w.edgeTrial e probe.potential) =
      G.energyPair (w.flow - w.gradient) (probe.exactCorrection.current - probe.gradient) := by
  have exactWork : G.energyPair (w.flow - w.gradient) probe.exactCorrection.current =
      G.resistance e * (w.exactCorrection.current e - w.gradient e) := by
    rw [G.energyPair_sub_left,
      w.exactCorrection.pair_of_feasible probe.exactCorrection w.feasible,
      ← G.energyPair_sub_left, G.energyPair_comm]
    change G.energyPair probe.exactCorrection.current
      (G.gradient w.exactCorrection.potential - G.gradient w.potential) = _
    rw [← G.gradient_sub, G.pair_gradient, probe.exactCorrection.current_feasible,
      G.edgeLoad_work, G.gradient_sub]
    rfl
  rw [G.energyPair_sub_right, exactWork]
  simp only [Witness.gradient, G.pair_gradient]
  change G.resistance e * (w.exactCorrection.current e -
      (w.gradient e + (w.loadDefect ⬝ᵥ probe.potential) / G.resistance e)) =
    G.resistance e * (w.exactCorrection.current e - w.gradient e) - (w.loadDefect ⬝ᵥ probe.potential)
  rw [sub_add_eq_sub_sub, mul_sub, mul_comm (G.resistance e) (_ / G.resistance e),
    div_mul_cancel₀ _ (G.resistance_pos e).ne']

theorem Witness.edgeTrial_error (w : Witness G b) (e : Edge)
    (probe : Witness G (G.edgeLoad e)) {delta gamma : ℝ} (mainBound : w.gapSq ≤ delta)
    (probeBound : probe.gapSq ≤ gamma) :
    |w.exactCorrection.current e - w.edgeTrial e probe.potential| ≤
      Real.sqrt (delta * gamma) / G.resistance e := by
  have exactProbe : G.energy (probe.exactCorrection.current - probe.gradient) ≤ gamma := by
    have gap := probe.gap_identity probe.exactCorrection
    linarith only [gap, G.energy_nonneg (probe.flow - probe.exactCorrection.current), probeBound]
  have bound := G.abs_pair_le_energy (w.flow - w.gradient)
    (probe.exactCorrection.current - probe.gradient)
  have energy : G.energy (w.flow - w.gradient) * G.energy (probe.exactCorrection.current - probe.gradient)
      ≤ delta * gamma :=
    mul_le_mul mainBound exactProbe (G.energy_nonneg _) ((G.energy_nonneg _).trans mainBound)
  apply (le_div_iff₀ (G.resistance_pos e)).2
  have scaled := congrArg abs (w.edgeTrial_error_identity e probe)
  rw [abs_mul, abs_of_pos (G.resistance_pos e), mul_comm] at scaled
  exact scaled.le.trans (bound.trans (Real.sqrt_le_sqrt energy))

/-- A correction interval translates to a signed restored-current interval. -/
theorem Witness.certified_edge_current {j : Edge → ℝ} (w : Witness G (G.divergence j))
    (e : Edge) (probe : Witness G (G.edgeLoad e)) {delta gamma : ℝ}
    (mainBound : w.gapSq ≤ delta) (probeBound : probe.gapSq ≤ gamma) :
    let center := j e - w.edgeTrial e probe.potential
    let radius := Real.sqrt (delta * gamma) / G.resistance e
    j e - w.exactCorrection.current e ∈ Set.Icc (center - radius) (center + radius) := by
  obtain ⟨lower, upper⟩ := abs_le.mp (w.edgeTrial_error e probe mainBound probeBound)
  exact ⟨by linarith only [upper], by linarith only [lower]⟩

/-- The center changes by the probe defect paired with the new load potential. -/
theorem Witness.edgeTrial_change (w : Witness G b) (e : Edge) (p q : Vertex → ℝ) :
    G.resistance e * ((w.withLoadTrial q).edgeTrial e p - w.edgeTrial e p) =
      (G.edgeLoad e - G.divergence (G.gradient p)) ⬝ᵥ q := by
  have changed : (w.withLoadTrial q).loadDefect = w.loadDefect - G.divergence (G.gradient q) := by
    change G.divergence (w.flow - G.gradient (w.potential + q)) =
      G.divergence (w.flow - w.gradient) - G.divergence (G.gradient q)
    rw [G.patch_gradient_add]
    change G.divergence (w.flow - (w.gradient + G.gradient q)) =
      G.divergence (w.flow - w.gradient) - G.divergence (G.gradient q)
    rw [show w.flow - (w.gradient + G.gradient q) = w.flow - w.gradient - G.gradient q by abel,
      G.divergence_sub]
  have crossWork : G.divergence (G.gradient q) ⬝ᵥ p = G.divergence (G.gradient p) ⬝ᵥ q := by
    rw [← G.pair_gradient, ← G.pair_gradient, G.energyPair_comm]
  unfold edgeTrial
  rw [changed, sub_dotProduct, crossWork, sub_dotProduct, G.edgeLoad_work]
  change G.resistance e * (G.gradient (w.potential + q) e +
    ((w.loadDefect ⬝ᵥ p) - (G.divergence (G.gradient p) ⬝ᵥ q)) / G.resistance e -
    (w.gradient e + (w.loadDefect ⬝ᵥ p) / G.resistance e)) =
      G.resistance e * G.gradient q e - G.divergence (G.gradient p) ⬝ᵥ q
  rw [G.patch_gradient_add]
  change G.resistance e * (w.gradient e + G.gradient q e +
    ((w.loadDefect ⬝ᵥ p) - (G.divergence (G.gradient p) ⬝ᵥ q)) / G.resistance e -
    (w.gradient e + (w.loadDefect ⬝ᵥ p) / G.resistance e)) =
      G.resistance e * G.gradient q e - G.divergence (G.gradient p) ⬝ᵥ q
  field_simp [(G.resistance_pos e).ne']
  ring

/-- A probe matched on the common support permits the previous center to be reused. -/
theorem Witness.edgeTrial_with_supported_match (w : Witness G b) (patch : Set Vertex)
    (e : Edge) (p q : Vertex → ℝ) (support : ∀ v ∉ patch, q v = 0)
    (balance : ∀ v ∈ patch, G.edgeLoad e v = G.divergence (G.gradient p) v) :
    (w.withLoadTrial q).edgeTrial e p = w.edgeTrial e p := by
  have work := work_eq_of_support patch q _ _ support balance
  have changeCenter := w.edgeTrial_change e p q
  rw [sub_dotProduct, work, sub_self] at changeCenter
  exact sub_eq_zero.mp ((mul_eq_zero.mp changeCenter).resolve_left (G.resistance_pos e).ne')

namespace PatchControls

private def unitEdge : Graph (Fin 2) (Fin 1) where
  tail _ := 0
  head _ := 1
  resistance _ := 1
  resistance_pos _ := zero_lt_one

private theorem gradient (p : Fin 2 → ℝ) :
    unitEdge.gradient p = fun _ ↦ p 1 - p 0 := by
  funext e
  fin_cases e
  norm_num (config := { decide := true }) [Graph.gradient, Graph.incidence, unitEdge,
    mulVec, dotProduct, transpose_apply, Fin.sum_univ_two]
  ring

private theorem energy (x : Fin 1 → ℝ) : unitEdge.energy x = (x 0)^2 := by
  simp [Graph.energy, Graph.energyPair, unitEdge, pow_two]

private def flow : Fin 1 → ℝ := fun _ ↦ 1

private def start : Witness unitEdge (unitEdge.divergence flow) := ⟨flow, 0, rfl⟩

private def left : Fin 2 → ℝ := ![-1, 0]

private def right : Fin 2 → ℝ := ![0, 1]

private theorem left_gradient : unitEdge.gradient left = flow := by
  rw [gradient]
  norm_num [left, flow, cons_val_two, cons_val]
  rfl

private theorem right_gradient : unitEdge.gradient right = flow := by
  rw [gradient]
  norm_num [right, flow, cons_val_two, cons_val]
  rfl

private theorem defect : start.loadDefect = unitEdge.divergence flow := by
  change unitEdge.divergence (flow - unitEdge.gradient 0) = _
  rw [unitEdge.gradient_zero, sub_zero]

private theorem trial_gap (p : Fin 2 → ℝ) :
    (start.withLoadTrial p).gapSq = (1 - (p 1 - p 0))^2 := by
  change unitEdge.energy (flow - unitEdge.gradient (0+p)) = _
  rw [zero_add, energy, gradient]
  rfl

/-- Both local solves capture the same edge despite their disjoint vertex supports. -/
theorem disjoint_load_trials :
    Disjoint ({0} : Set (Fin 2)) {1} ∧
      (∀ v ∉ ({0} : Set (Fin 2)), left v = 0) ∧
      (∀ v ∉ ({1} : Set (Fin 2)), right v = 0) ∧
      unitEdge.divergence (unitEdge.gradient left) = start.loadDefect ∧
      unitEdge.divergence (unitEdge.gradient right) = start.loadDefect ∧
      start.gapSq = 1 ∧ (start.withLoadTrial left).gapSq = 0 ∧
      (start.withLoadTrial right).gapSq = 0 ∧ (start.withLoadTrial (left+right)).gapSq = 1 := by
  refine ⟨by simp, ?_, ?_, by rw [left_gradient, defect], by rw [right_gradient, defect],
    ?_, ?_, ?_, ?_⟩
  · intro v outside
    fin_cases v
    · exact (outside (by simp)).elim
    · norm_num [left, cons_val, cons_val_two]
  · intro v outside
    fin_cases v
    · norm_num [right, cons_val, cons_val_two]
    · exact (outside (by simp)).elim
  · change unitEdge.energy (flow - unitEdge.gradient 0) = 1
    rw [unitEdge.gradient_zero, sub_zero, energy]
    norm_num [flow]
  all_goals rw [trial_gap]
  all_goals norm_num [left, right, Pi.add_apply, cons_val, cons_val_two]

private def point : Correction unitEdge (unitEdge.divergence flow) where
  potential := left
  feasible := by rw [left_gradient]

private def probe : Witness unitEdge (unitEdge.edgeLoad 0) where
  potential := 0
  flow := flow
  feasible := by
    funext v
    simp [Graph.divergence, Graph.edgeLoad, mulVec, dotProduct, flow]

/-- An approximate probe can have a different center after a zero-gap refinement. -/
theorem stale_center_after_projection :
    start.edgeTrial 0 probe.potential = 0 ∧ (start.withLoadTrial left).gapSq = 0 ∧
    (start.withLoadTrial left).edgeTrial 0 probe.potential = 1 ∧
    flow 0 - start.exactCorrection.current 0 ∉
      Set.Icc (flow 0 - start.edgeTrial 0 probe.potential) (flow 0 - start.edgeTrial 0 probe.potential) := by
  have exactPoint : start.exactCorrection.current = flow := by
    rw [start.exactCorrection.current_unique point]
    exact left_gradient
  have initial : start.edgeTrial 0 probe.potential = 0 := by
    change unitEdge.gradient 0 0 + (start.loadDefect ⬝ᵥ 0) / unitEdge.resistance 0 = 0
    rw [unitEdge.gradient_zero, dotProduct_zero]
    simp
  refine ⟨initial, ?_, ?_, ?_⟩
  · rw [trial_gap]
    norm_num [left, cons_val, cons_val_two]
  · change unitEdge.gradient (0 + left) 0 +
      ((start.withLoadTrial left).loadDefect ⬝ᵥ 0) / unitEdge.resistance 0 = 1
    rw [zero_add, left_gradient, dotProduct_zero]
    simp [flow]
  · rw [exactPoint, initial]
    norm_num [flow]

end PatchControls

end

/-- info: 'Mhd.LocalHeatAdjoint.Witness.withTwoLocalSolves_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.withTwoLocalSolves_gap

/-- info: 'Mhd.LocalHeatAdjoint.Witness.withLoadTrials_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.withLoadTrials_gap

/-- info: 'Mhd.LocalHeatAdjoint.Witness.certified_edge_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.certified_edge_current

/-- info: 'Mhd.LocalHeatAdjoint.Witness.edgeTrial_with_supported_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Witness.edgeTrial_with_supported_match

/-- info: 'Mhd.LocalHeatAdjoint.PatchControls.disjoint_load_trials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PatchControls.disjoint_load_trials

/-- info: 'Mhd.LocalHeatAdjoint.PatchControls.stale_center_after_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PatchControls.stale_center_after_projection

end Mhd.LocalHeatAdjoint
