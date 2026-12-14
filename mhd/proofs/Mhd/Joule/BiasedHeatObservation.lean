import Mhd.LocalHeat.LocalHeatProjection
import Mathlib.Data.Fin.VecNotation

/-! # Same-state biased heat on two unit triangles

The triangles share vertex `0` and have disjoint edges. The two readings apply opposite
circulations to the same frozen current. Their difference reads one signed combination
of the two cycle currents. Integer bounds make that combination injective on the box.
-/

namespace Mhd.BiasedHeatObservation

open LocalHeatAdjoint Matrix

noncomputable section

/-- The orientations are `0 → 1 → 2 → 0` and `0 → 3 → 4 → 0`. -/
def graph : Graph (Fin 5) (Fin 6) where
  tail := ![0, 1, 2, 0, 3, 4]
  head := ![1, 2, 0, 3, 4, 0]
  resistance _ := 1
  resistance_pos _ := zero_lt_one

/-- The two oriented circulation amplitudes. -/
def current (x y : ℝ) : Fin 6 → ℝ := ![x, x, x, y, y, y]

private theorem divergence_entries (j : Fin 6 → ℝ) :
    graph.divergence j = ![j 2 + j 5 - j 0 - j 3, j 0 - j 1, j 1 - j 2,
      j 3 - j 4, j 4 - j 5] := by
  have e3 : (2 : Fin 5).succ = (3 : Fin 6) := rfl
  have e4 : (2 : Fin 4).succ.succ = (4 : Fin 6) := rfl
  have e5 : (2 : Fin 3).succ.succ.succ = (5 : Fin 6) := rfl
  funext v
  fin_cases v <;> norm_num (config := { decide := true }) [Graph.divergence, Graph.incidence, graph,
    mulVec, dotProduct, Fin.sum_univ_succ, cons_val_two, e3, e4, e5]
  all_goals ring

theorem current_conserved (x y : ℝ) : graph.divergence (current x y) = 0 := by
  rw [divergence_entries]
  funext v
  fin_cases v
  · change x + y - x - y = 0
    ring
  · exact sub_self x
  · exact sub_self x
  · exact sub_self y
  · exact sub_self y

/-- The graph's balanced currents are exactly the two circulation coordinates. -/
theorem divergence_zero_iff (j : Fin 6 → ℝ) :
    graph.divergence j = 0 ↔ ∃ x y : ℝ, j = current x y := by
  constructor
  · intro balanced
    rw [divergence_entries] at balanced
    have h01 : j 0 = j 1 := sub_eq_zero.mp (congrFun balanced 1)
    have h12 : j 1 = j 2 := sub_eq_zero.mp (congrFun balanced 2)
    have h34 : j 3 = j 4 := sub_eq_zero.mp (congrFun balanced 3)
    have h45 : j 4 = j 5 := sub_eq_zero.mp (congrFun balanced 4)
    refine ⟨j 0, j 3, ?_⟩
    funext e
    fin_cases e <;> simp [current, cons_val_two, ← h01, ← h12, ← h34, ← h45]
  · rintro ⟨x, y, rfl⟩
    exact current_conserved x y

def bias : Fin 6 → ℝ := current 1 5

/-- The positive and negative probes have the same divergence as the unperturbed current. -/
theorem biased_demands (j : Fin 6 → ℝ) :
    graph.divergence (j + bias) = graph.divergence j ∧
      graph.divergence (j - bias) = graph.divergence j := by
  have h : graph.incidence *ᵥ bias = 0 := current_conserved 1 5
  simp [Graph.divergence, mulVec_add, mulVec_sub, h]

/-- Unit duration with the whole graph as the heat region. -/
def heat (j : Fin 6 → ℝ) : ℝ := graph.regionHeat (fun _ ↦ 1) 1 j

theorem current_heat (x y : ℝ) : heat (current x y) = 3 * (x ^ 2 + y ^ 2) := by
  simp [heat, Graph.regionHeat, Graph.regionCross, Graph.energyPair, Graph.weightedCurrent, graph,
    current, Fin.sum_univ_succ]
  ring

private theorem current_add (x y u v : ℝ) :
    current x y + current u v = current (x + u) (y + v) := by
  funext e
  fin_cases e <;> rfl

private theorem current_sub (x y u v : ℝ) :
    current x y - current u v = current (x - u) (y - v) := by
  funext e
  fin_cases e <;> rfl

/-- Two counterfactual heats evaluated from one frozen state. -/
def readings (j : Fin 6 → ℝ) : ℝ × ℝ := (heat (j + bias), heat (j - bias))

/-- Correcting the two counterfactuals uses the same exact correction current as the frozen state. -/
theorem exact_readings_share_correction (j : Fin 6 → ℝ)
    (c : Correction graph (graph.divergence j)) :
    let plus := graph.correctionOfFeasible (x := j + bias) rfl
    let minus := graph.correctionOfFeasible (x := j - bias) rfl
    (heat (j + bias - plus.current), heat (j - bias - minus.current)) = readings (j - c.current) := by
  intro plus minus
  obtain ⟨plusDemand, minusDemand⟩ := biased_demands j
  have plusCurrent : plus.current = c.current :=
    plus.current_unique ⟨c.potential, c.feasible.trans plusDemand.symm⟩
  have minusCurrent : minus.current = c.current :=
    minus.current_unique ⟨c.potential, c.feasible.trans minusDemand.symm⟩
  simp only [plusCurrent, minusCurrent, readings]
  rw [show j + bias - c.current = j - c.current + bias by abel,
    show j - bias - c.current = j - c.current - bias by abel]

def difference (j : Fin 6 → ℝ) : ℝ := (readings j).1 - (readings j).2

theorem difference_eq (x y : ℝ) : difference (current x y) = 12 * (x + 5 * y) := by
  simp only [difference, readings, bias, current_add, current_sub, current_heat]
  ring

/-- The signed difference recovers both integer amplitudes when the first lies in `[-2,2]`. -/
theorem same_state_identifies {x y x' y' : ℤ} (hx₀ : -2 ≤ x) (hx₁ : x ≤ 2)
    (hx'₀ : -2 ≤ x') (hx'₁ : x' ≤ 2)
    (equal : difference (current x y) = difference (current x' y')) : x = x' ∧ y = y' := by
  rw [difference_eq, difference_eq] at equal
  have signed : x + 5 * y = x' + 5 * y' := by
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (12 : ℝ) ≠ 0) equal)
  omega

abbrev State := Fin 5 × Fin 5

/-- Map the two `Fin 5` coordinates to integer currents between `-2` and `2`. -/
def stateCurrent (s : State) : Fin 6 → ℝ :=
  current (((s.1.val : ℤ) - 2 : ℤ) : ℝ) (((s.2.val : ℤ) - 2 : ℤ) : ℝ)

theorem identifies_twenty_five_states :
    Fintype.card State = 25 ∧ Function.Injective (fun s : State ↦ difference (stateCurrent s)) := by
  refine ⟨by decide, fun s t h ↦ ?_⟩
  have ss := s.1.isLt
  have ts := t.1.isLt
  have equal : (s.1.val : ℤ) - 2 = (t.1.val : ℤ) - 2 ∧
      (s.2.val : ℤ) - 2 = (t.2.val : ℤ) - 2 :=
    same_state_identifies (by omega) (by omega) (by omega) (by omega) h
  obtain ⟨first, second⟩ := equal
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Readings from the two opposite snapshots mimic the zero snapshot even as raw heats.
Both snapshots have unbiased heat `12`, and the zero snapshot has heat `0`. -/
theorem mixed_snapshot_collision :
    (heat (current (-2) 0 + bias), heat (current 2 0 - bias)) = readings (current 0 0) ∧
      readings (current 0 0) = (78, 78) ∧ heat (current (-2) 0) = 12 ∧
      heat (current 2 0) = 12 ∧ heat (current 0 0) = 0 := by
  norm_num [readings, bias, current_add, current_sub, current_heat]

end

/-- info: 'Mhd.BiasedHeatObservation.divergence_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms divergence_zero_iff

/-- info: 'Mhd.BiasedHeatObservation.exact_readings_share_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_readings_share_correction

/-- info: 'Mhd.BiasedHeatObservation.identifies_twenty_five_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms identifies_twenty_five_states

/-- info: 'Mhd.BiasedHeatObservation.mixed_snapshot_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_snapshot_collision

end Mhd.BiasedHeatObservation
