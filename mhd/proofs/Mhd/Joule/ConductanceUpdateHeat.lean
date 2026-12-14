import Mhd.LocalHeat.LocalHeatProjection
import Mathlib.Data.Fin.VecNotation

/-! # Routed energy certificates for conductance changes -/

namespace Mhd.ConductanceUpdateHeat

open LocalHeatAdjoint Matrix

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- Current displacement caused by changing only the represented conductances. -/
def materialShift (old next : Graph Vertex Edge) (potential : Vertex → ℝ) : Edge → ℝ :=
  fun e ↦ ((next.resistance e)⁻¹ - (old.resistance e)⁻¹) * (old.incidenceᵀ *ᵥ potential) e

omit [Fintype Edge] in
theorem gradient_sub_eq_materialShift (old next : Graph Vertex Edge)
    (same : old.incidence = next.incidence) (potential : Vertex → ℝ) :
    next.gradient potential - old.gradient potential = materialShift old next potential := by
  funext e
  simp only [Pi.sub_apply, Graph.gradient, ← same, materialShift, div_eq_mul_inv]
  ring

variable {old next : Graph Vertex Edge} {j trial : Edge → ℝ}

/-- Subtract the old response to the trial edit strengths from the old demand response. -/
def implicitPotential (anchor : Correction old (old.divergence j))
    (response : Correction old (old.divergence trial)) : Vertex → ℝ :=
  anchor.potential - response.potential

/-- The direct route for operator times trial potential minus original demand. -/
def residualRoute (old next : Graph Vertex Edge) (potential : Vertex → ℝ)
    (trial : Edge → ℝ) : Edge → ℝ := materialShift old next potential - trial

omit [Fintype Edge] in
/-- The displacement and trial terms vanish off their respective supports. -/
theorem residualRoute_off_support (old next : Graph Vertex Edge) (potential : Vertex → ℝ)
    (trial : Edge → ℝ) (e : Edge) (unchanged : next.resistance e = old.resistance e)
    (inactive : trial e = 0) :
    residualRoute old next potential trial e = 0 := by
  simp [residualRoute, materialShift, unchanged, inactive]

/-- The implicit trial's entire new residual is the divergence of the direct route. -/
theorem implicit_residual (same : old.incidence = next.incidence)
    (anchor : Correction old (old.divergence j))
    (response : Correction old (old.divergence trial)) :
    let p := implicitPotential anchor response
    next.divergence (next.gradient p) - next.divergence j =
      next.divergence (residualRoute old next p trial) := by
  let p := implicitPotential anchor response
  have oldBalance : old.divergence (old.gradient p) =
      old.divergence j - old.divergence trial := by
    dsimp only [p, implicitPotential]
    rw [old.gradient_sub, old.divergence_sub]
    exact congrArg₂ (· - ·) anchor.feasible response.feasible
  have shift := gradient_sub_eq_materialShift old next same p
  calc
    _ = next.divergence (next.gradient p - old.gradient p) +
        (old.divergence (old.gradient p) - old.divergence j) := by
      rw [next.divergence_sub]
      unfold Graph.divergence
      rw [same]
      abel
    _ = next.divergence (materialShift old next p) - next.divergence trial := by
      rw [shift, oldBalance]
      unfold Graph.divergence
      rw [same]
      abel
    _ = _ := (next.divergence_sub _ _).symm

omit [Fintype Vertex] in
private theorem energy_neg (G : Graph Vertex Edge) (x : Edge → ℝ) :
    G.energy (-x) = G.energy x := by
  simp only [Graph.energy_eq_norm_sq, map_neg, norm_neg]

/-- Any verified route for the new residual bounds the trial error. -/
theorem error_energy_le (correction : Correction next (next.divergence j))
    (potential : Vertex → ℝ) (route : Edge → ℝ)
    (balance : next.divergence route =
      next.divergence (next.gradient potential) - next.divergence j) :
    next.energy (correction.current - next.gradient potential) ≤ next.energy route := by
  have feasible : next.divergence (-route) =
      next.divergence j - next.divergence (next.gradient potential) := by
    unfold Graph.divergence at *
    rw [mulVec_neg, balance, neg_sub]
  simpa only [Correction.residual_current, energy_neg] using
    (correction.residual potential).minimizes feasible

/-- A single routed energy allowance bounds the heat of the complete requested owner. -/
theorem routed_heat_interval (correction : Correction next (next.divergence j))
    (potential : Vertex → ℝ) (route weight : Edge → ℝ)
    (balance : next.divergence route =
      next.divergence (next.gradient potential) - next.divergence j)
    {duration cap energyUpper : ℝ} (time : 0 ≤ duration) (capNonneg : 0 ≤ cap)
    (weights : ∀ e, 0 ≤ weight e) (capBound : ∀ e, weight e ≤ cap)
    (energyBound : next.energy route ≤ energyUpper) :
    let q := next.regionHeat weight duration (j - next.gradient potential)
    let w := duration * cap * energyUpper
    next.regionHeat weight duration (j - correction.current) ∈
      Set.Icc ((max 0 (Real.sqrt q - Real.sqrt w))^2) ((Real.sqrt q + Real.sqrt w)^2) := by
  have diff : (j - correction.current) - (j - next.gradient potential) =
      -(correction.current - next.gradient potential) := by abel
  apply next.region_heat_interval_of_error_heat weight time weights
  rw [diff]
  apply (next.regionHeat_le_scaled_energy weight time capBound _).trans
  rw [energy_neg]
  exact mul_le_mul_of_nonneg_left ((error_energy_le correction potential route balance).trans energyBound)
    (mul_nonneg time capNonneg)

/-- The new heat can be checked using an old signed response and a bounded routed residual. -/
theorem certified_implicit_heat (same : old.incidence = next.incidence)
    (anchor : Correction old (old.divergence j))
    (response : Correction old (old.divergence trial)) (weight : Edge → ℝ)
    {duration cap energyUpper : ℝ} (time : 0 ≤ duration) (capNonneg : 0 ≤ cap)
    (weights : ∀ e, 0 ≤ weight e) (capBound : ∀ e, weight e ≤ cap)
    (energyBound : next.energy (residualRoute old next (implicitPotential anchor response) trial)
      ≤ energyUpper) :
    let p := implicitPotential anchor response
    let q := next.regionHeat weight duration (j - next.gradient p)
    let w := duration * cap * energyUpper
    let exact := next.correctionOfFeasible (x := j) rfl
    next.regionHeat weight duration (j - exact.current) ∈
      Set.Icc ((max 0 (Real.sqrt q - Real.sqrt w))^2) ((Real.sqrt q + Real.sqrt w)^2) :=
  routed_heat_interval (next.correctionOfFeasible (x := j) rfl) (implicitPotential anchor response)
    (residualRoute old next (implicitPotential anchor response) trial) weight
    (implicit_residual same anchor response).symm time capNonneg weights capBound energyBound

namespace ParallelControl

private def pair (r : ℝ) (positive : 0 < r) : Graph (Fin 2) (Fin 2) where
  tail _ := 0
  head _ := 1
  resistance e := if e = 0 then 1 else r
  resistance_pos e := by split <;> positivity

private def oldGraph := pair 1 (by norm_num)

private def newGraph := pair (8 / 9) (by norm_num)

private def current : Fin 2 → ℝ := ![1, 0]

private theorem pair_divergence (r : ℝ) (positive : 0 < r) (x : Fin 2 → ℝ) :
    (pair r positive).divergence x = ![-(x 0 + x 1), x 0 + x 1] := by
  funext v
  fin_cases v <;>
    norm_num (config := { decide := true }) [Graph.divergence, Graph.incidence, pair, mulVec,
      dotProduct, Fin.sum_univ_two, cons_val, cons_val_two]

private theorem pair_gradient (r : ℝ) (positive : 0 < r) (p : Fin 2 → ℝ) :
    (pair r positive).gradient p = ![p 1 - p 0, (p 1 - p 0) / r] := by
  funext e
  fin_cases e <;>
    norm_num (config := { decide := true }) [Graph.gradient, Graph.incidence, pair, mulVec,
      transpose_apply, dotProduct, Fin.sum_univ_two, cons_val, cons_val_two] <;> ring

private def anchor : Correction oldGraph (oldGraph.divergence current) where
  potential := ![0, 1 / 2]
  feasible := by
    change (pair 1 _).divergence ((pair 1 _).gradient ![0, 1 / 2]) = (pair 1 _).divergence current
    rw [pair_gradient, pair_divergence, pair_divergence]
    congr 1 <;> norm_num [current, cons_val, cons_val_two]

private def zeroResponse : Correction oldGraph (oldGraph.divergence (0 : Fin 2 → ℝ)) :=
  ⟨0, by rw [oldGraph.gradient_zero]⟩

private def newPoint : Correction newGraph (newGraph.divergence current) where
  potential := ![0, 8 / 17]
  feasible := by
    change (pair (8 / 9) _).divergence ((pair (8 / 9) _).gradient ![0, 8 / 17]) =
      (pair (8 / 9) _).divergence current
    rw [pair_gradient, pair_divergence, pair_divergence]
    congr 1 <;> norm_num [current, cons_val, cons_val_two]

private theorem potential_eq : implicitPotential anchor zeroResponse = ![0, 1 / 2] := by
  change (![0, 1 / 2] : Fin 2 → ℝ) - 0 = _
  simp

private theorem energy_eq :
    newGraph.energy (residualRoute oldGraph newGraph (implicitPotential anchor zeroResponse) 0) =
      1 / 288 := by
  rw [potential_eq]
  norm_num (config := { decide := true }) [Graph.energy, Graph.energyPair, residualRoute,
    materialShift, oldGraph, newGraph, pair, Graph.incidence, mulVec, dotProduct, transpose_apply,
    Fin.sum_univ_two, cons_val, cons_val_two]

private theorem trial_heat :
    newGraph.regionHeat (fun _ ↦ 1 / 2) 1 (current - newGraph.gradient
      (implicitPotential anchor zeroResponse)) = 17 / 64 := by
  rw [potential_eq]
  change (pair (8 / 9) _).regionHeat (fun _ ↦ 1 / 2) 1
    (current - (pair (8 / 9) _).gradient ![0, 1 / 2]) = _
  rw [pair_gradient]
  norm_num (config := { decide := true }) [Graph.regionHeat, Graph.regionCross, Graph.energyPair,
    Graph.weightedCurrent, pair, current, Pi.sub_apply, Fin.sum_univ_two, cons_val, cons_val_two]

/-- The zero trial certifies both half-slots after one conductance increase. -/
theorem whole_owner_update :
    let heat := newGraph.regionHeat (fun _ ↦ 1 / 2) 1
      (current - (newGraph.correctionOfFeasible (x := current) rfl).current)
    heat ∈ Set.Icc 0 (1 / 3) ∧ heat = 9 / 34 := by
  have enclosure := certified_implicit_heat (old := oldGraph) (next := newGraph)
    (duration := 1) (cap := 1 / 2) (energyUpper := 1 / 288) rfl anchor zeroResponse
    (fun _ ↦ 1 / 2) zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) energy_eq.le
  dsimp only at enclosure
  rw [trial_heat, show (1 : ℝ) * (1 / 2) * (1 / 288) = 1 / 576 by norm_num] at enclosure
  have upper : (Real.sqrt (17 / 64) + Real.sqrt (1 / 576))^2 ≤ (1 / 3 : ℝ) :=
    (midpoint_upper_test_iff (q := 17 / 64) (W := 1 / 576) (upper := 1 / 3)
      (by norm_num) (by norm_num)).2 (by constructor <;> norm_num)
  refine ⟨⟨(sq_nonneg _).trans enclosure.1, enclosure.2.trans upper⟩, ?_⟩
  rw [(newGraph.correctionOfFeasible (x := current) rfl).current_unique newPoint]
  change (pair (8 / 9) _).regionHeat (fun _ ↦ 1 / 2) 1
    (current - (pair (8 / 9) _).gradient ![0, 8 / 17]) = _
  rw [pair_gradient]
  norm_num (config := { decide := true }) [Graph.regionHeat, Graph.regionCross, Graph.energyPair,
    Graph.weightedCurrent, pair, current, Pi.sub_apply, Fin.sum_univ_two, cons_val, cons_val_two]

end ParallelControl

end

/-- info: 'Mhd.ConductanceUpdateHeat.implicit_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicit_residual

/-- info: 'Mhd.ConductanceUpdateHeat.certified_implicit_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certified_implicit_heat

/-- info: 'Mhd.ConductanceUpdateHeat.ParallelControl.whole_owner_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ParallelControl.whole_owner_update

end Mhd.ConductanceUpdateHeat
