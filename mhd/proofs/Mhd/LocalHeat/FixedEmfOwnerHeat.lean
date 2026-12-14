import Mhd.LocalHeat.LocalHeatAdjoint
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Positivity

/-! # Recovering owner heat from two total energies at fixed electromotive force -/

namespace Mhd.LocalHeatAdjoint

open Matrix
open scoped InnerProductSpace

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- Change only the resistance, scaling each edge by its owner weight. -/
def Graph.raisedResistance (G : Graph Vertex Edge) (weight : Edge → ℝ) (h : ℝ)
    (stepNonneg : 0 ≤ h) (weightNonneg : ∀ e, 0 ≤ weight e) : Graph Vertex Edge where
  tail := G.tail
  head := G.head
  resistance e := G.resistance e * (1 + h * weight e)
  resistance_pos e := mul_pos (G.resistance_pos e) (by
    linarith only [mul_nonneg stepNonneg (weightNonneg e)])

omit [Fintype Vertex] in
private theorem energy_sub (G : Graph Vertex Edge) (x y : Edge → ℝ) :
    G.energy (x - y) = G.energy x - 2 * G.energyPair x y + G.energy y := by
  rw [G.energy_eq_norm_sq, map_sub, norm_sub_sq_real, ← G.energy_eq_norm_sq,
    ← G.energy_eq_norm_sq, ← G.energyPair_eq_inner]

omit [Fintype Vertex] in
private theorem raised_energy (G : Graph Vertex Edge) (weight : Edge → ℝ) {h : ℝ}
    (step : 0 ≤ h) (nonneg : ∀ e, 0 ≤ weight e) (x : Edge → ℝ) :
    (G.raisedResistance weight h step nonneg).energy x =
      G.energy x + h * G.regionHeat weight 1 x := by
  simp only [Graph.energy, Graph.energyPair, Graph.regionHeat, Graph.regionCross,
    Graph.weightedCurrent, Graph.raisedResistance, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem corrected_pair {G : Graph Vertex Edge} {j z : Edge → ℝ}
    (c : Correction G (G.divergence j)) (cycle : G.divergence z = 0) :
    G.energyPair (j - c.current) z = G.energyPair j z := by
  rw [G.energyPair_sub_left, G.energyPair_comm c.current z]
  change G.energyPair j z - G.energyPair z (G.gradient c.potential) = _
  rw [G.cycle_orthogonal_gradient cycle, sub_zero]

private theorem scalar_bound {r w cap h : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) (hc : w ≤ cap)
    (hh : 0 ≤ h) (x y : ℝ) :
    h * (r * w * x ^ 2) ≤ (1 + h * cap) * (r * (x - y) ^ 2 + h * (r * w * y ^ 2)) := by
  calc
    _ ≤ (1 + h * w) * (r * (x - y) ^ 2 + h * (r * w * y ^ 2)) := by
      nlinarith only [mul_nonneg hr (sq_nonneg (x - (1 + h * w) * y))]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hc hh]) (by positivity)

/-- The corrected-current energy drop bounds the original unit-duration owner
heat after division by a positive step. -/
theorem Graph.fixed_emf_owner_heat (G : Graph Vertex Edge) (weight : Edge → ℝ) {h cap : ℝ}
    (step : 0 ≤ h) (weightNonneg : ∀ e, 0 ≤ weight e) (weightBound : ∀ e, weight e ≤ cap)
    {j nextDrive : Edge → ℝ} (old : Correction G (G.divergence j))
    (next : let raised := G.raisedResistance weight h step weightNonneg
      Correction raised (raised.divergence nextDrive))
    (sameEmf : ∀ e, G.resistance e * j e =
      (G.raisedResistance weight h step weightNonneg).resistance e * nextDrive e) :
    let raised := G.raisedResistance weight h step weightNonneg
    let x := j - old.current
    let y := nextDrive - next.current
    let drop := G.energy x - raised.energy y
    let heat := G.regionHeat weight 1 x
    drop ≤ h * heat ∧ h * heat ≤ (1 + h * cap) * drop := by
  intro raised x y drop heat
  have oldCycle : G.divergence x = 0 := by
    rw [show x = j - old.current by rfl, old.corrected_divergence, sub_self]
  have nextCycle : raised.divergence y = 0 := by
    rw [show y = nextDrive - next.current by rfl, next.corrected_divergence, sub_self]
  have oldCycleRaised : raised.divergence x = 0 := oldCycle
  have nextCycleOld : G.divergence y = 0 := nextCycle
  have drive_pair (z : Edge → ℝ) : G.energyPair j z = raised.energyPair nextDrive z := by
    apply Finset.sum_congr rfl
    intro e _
    rw [sameEmf e]
  have xy : G.energyPair x y = raised.energy y := by
    change G.energyPair (j - old.current) y = raised.energyPair (nextDrive - next.current) y
    rw [corrected_pair old nextCycleOld, corrected_pair next nextCycle, drive_pair]
  have yx : raised.energyPair y x = G.energy x := by
    change raised.energyPair (nextDrive - next.current) x = G.energyPair (j - old.current) x
    rw [corrected_pair next oldCycleRaised, corrected_pair old oldCycle, drive_pair]
  have split : drop = G.energy (x - y) + h * G.regionHeat weight 1 y := by
    have raisedY : raised.energy y = G.energy y + h * G.regionHeat weight 1 y :=
      raised_energy G weight step weightNonneg y
    rw [energy_sub, xy]
    dsimp only [drop]
    linarith only [raisedY]
  have slack : h * heat - drop = raised.energy (y - x) := by
    have raisedX : raised.energy x = G.energy x + h * heat :=
      raised_energy G weight step weightNonneg x
    rw [energy_sub, yx]
    dsimp only [drop]
    linarith only [raisedX]
  constructor
  · linarith only [slack, raised.energy_nonneg (y - x)]
  · rw [split]
    simp only [heat, Graph.regionHeat, Graph.regionCross, Graph.weightedCurrent, Graph.energy,
      Graph.energyPair, one_mul, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    simpa only [pow_two, mul_assoc] using
      scalar_bound (G.resistance_pos e).le (weightNonneg e) (weightBound e) step (x e) (y e)

namespace FixedEmfTriangle

private def triangle : Graph (Fin 3) (Fin 3) where
  tail := ![0, 1, 2]
  head := ![1, 2, 0]
  resistance _ := 1
  resistance_pos _ := zero_lt_one

private def weight : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
private theorem weight_nonneg (e : Fin 3) : 0 ≤ weight e := by
  fin_cases e <;> norm_num [weight]

private def raised : Graph (Fin 3) (Fin 3) :=
  triangle.raisedResistance weight 1 zero_le_one weight_nonneg

private theorem triangle_divergence (x : Fin 3 → ℝ) :
    triangle.divergence x = ![x 2 - x 0, x 0 - x 1, x 1 - x 2] := by
  funext v
  fin_cases v <;>
    norm_num (config := {decide := true}) [triangle, Graph.divergence, Graph.incidence, mulVec,
      dotProduct, Fin.sum_univ_three, cons_val_two] <;> ring

private theorem triangle_gradient (p : Fin 3 → ℝ) :
    triangle.gradient p = ![p 1 - p 0, p 2 - p 1, p 0 - p 2] := by
  funext e
  fin_cases e <;>
    norm_num (config := {decide := true}) [triangle, Graph.gradient, Graph.incidence, transpose_apply,
      mulVec, dotProduct, Fin.sum_univ_three, cons_val_two] <;> ring

private theorem raised_gradient (p : Fin 3 → ℝ) :
    raised.gradient p = ![(p 1 - p 0) / (3 / 2), p 2 - p 1, (p 0 - p 2) / (3 / 2)] := by
  funext e
  fin_cases e <;>
    norm_num (config := {decide := true}) [raised, triangle, weight, Graph.raisedResistance,
      Graph.gradient, Graph.incidence, transpose_apply, mulVec, dotProduct, Fin.sum_univ_three,
      cons_val_two] <;> ring

private def drive : Fin 3 → ℝ := ![1, 0, 0]
private def adjustedDrive : Fin 3 → ℝ := ![2 / 3, 0, 0]

private def old : Correction triangle (triangle.divergence drive) where
  potential := ![0, 2 / 3, 1 / 3]
  feasible := by
    rw [triangle_gradient, triangle_divergence, triangle_divergence]
    norm_num [drive, cons_val_two]

private def adjusted : Correction raised (raised.divergence adjustedDrive) where
  potential := ![0, 5 / 8, 3 / 8]
  feasible := by
    change triangle.divergence (raised.gradient _) = triangle.divergence adjustedDrive
    rw [raised_gradient, triangle_divergence, triangle_divergence]
    norm_num [adjustedDrive, cons_val_two]

private def frozen : Correction raised (raised.divergence drive) where
  potential := ![0, 15 / 16, 9 / 16]
  feasible := by
    change triangle.divergence (raised.gradient _) = triangle.divergence drive
    rw [raised_gradient, triangle_divergence, triangle_divergence]
    norm_num [drive, cons_val_two]

private theorem old_current : drive - old.current = fun _ ↦ 1 / 3 := by
  rw [Correction.current, triangle_gradient]
  funext e
  fin_cases e <;> norm_num [drive, old, Pi.sub_apply, cons_val_two]

private theorem adjusted_current : adjustedDrive - adjusted.current = fun _ ↦ 1 / 4 := by
  rw [Correction.current, raised_gradient]
  funext e
  fin_cases e <;> norm_num [adjustedDrive, adjusted, Pi.sub_apply, cons_val_two]

private theorem frozen_current : drive - frozen.current = fun _ ↦ 3 / 8 := by
  rw [Correction.current, raised_gradient]
  funext e
  fin_cases e <;> norm_num [drive, frozen, Pi.sub_apply, cons_val_two]

theorem fixed_emf_exact :
    (∀ e, triangle.resistance e * drive e = raised.resistance e * adjustedDrive e) ∧
    triangle.energy (drive - old.current) = 1 / 3 ∧
    raised.energy (adjustedDrive - adjusted.current) = 1 / 4 ∧
    triangle.regionHeat weight 1 (drive - old.current) = 1 / 9 := by
  rw [old_current, adjusted_current]
  constructor
  · intro e
    fin_cases e <;> norm_num [triangle, raised, Graph.raisedResistance, weight, drive, adjustedDrive]
  · norm_num [triangle, raised, Graph.raisedResistance, weight, Graph.energy, Graph.energyPair,
      Graph.regionHeat, Graph.regionCross, Graph.weightedCurrent, Fin.sum_univ_succ]

theorem frozen_raw_drive_negative_drop :
    triangle.energy (drive - old.current) - raised.energy (drive - frozen.current) = -11 / 48 := by
  rw [old_current, frozen_current]
  norm_num [triangle, raised, Graph.raisedResistance, weight, Graph.energy, Graph.energyPair,
    Fin.sum_univ_succ]

end FixedEmfTriangle

/-- info: 'Mhd.LocalHeatAdjoint.Graph.fixed_emf_owner_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Graph.fixed_emf_owner_heat

/-- info: 'Mhd.LocalHeatAdjoint.FixedEmfTriangle.fixed_emf_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FixedEmfTriangle.fixed_emf_exact

/-- info: 'Mhd.LocalHeatAdjoint.FixedEmfTriangle.frozen_raw_drive_negative_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FixedEmfTriangle.frozen_raw_drive_negative_drop

end

end Mhd.LocalHeatAdjoint
