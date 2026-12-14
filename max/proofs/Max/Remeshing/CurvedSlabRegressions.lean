import Max.Remeshing.CurvedSlabActions

/-! Exact rejections for misleading substitutes for the curved metrics and signed owner ledger. -/

namespace Max.CurvedSlabRegressions

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferConstructor Max.MixedPairingFixtureBox
open Matrix MeasureTheory Max.MixedPairing Max.MixedPairingAction
open Max.CurvedSlabMetrics Max.CurvedSlabActions
open Max.CurvedSlabGeometry (chart physicalRetained physicalOmitted integral_chart)
open Max.RetainedBoxActions (nativeCurrentMap nativeRawFieldMap)
open Max.RetainedBoxPhysical (Point)

set_option autoImplicit false

noncomputable section

private def diagonalVolume : Matrix (Fin 2) (Fin 2) ℝ := !![88 / 45, 0; 0, 2 / 3]

private theorem diagonal_volume_eq (e : Fin 2 → ℝ) :
    energy diagonalVolume e = (88 / 45) * (e 0)^2 + (2 / 3) * (e 1)^2 := by
  simp [diagonalVolume, mixed, dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- Keeping the correct diagonal entries yields a sharp certificate for the
surrogate Gram. Its claimed squared bound fails on the physical strong probe. -/
theorem diagonal_shortcut_rejected :
    UniformBound RetainedBoxPhysical.mask currentMetric diagonalVolume (531 / 2816) ∧
    (mixed RetainedBoxPhysical.mask ![1] ![15, 44])^2 =
      (531 / 2816 : ℝ) * energy currentMetric ![1] * energy diagonalVolume ![15, 44] ∧
    ¬ UniformBound RetainedBoxPhysical.mask currentMetric volumeMetric (531 / 2816) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e
    rw [mask_coordinates, current_metric_eq, diagonal_volume_eq]
    have slack : (531 / 2816 : ℝ) * ((8 / 3) * (i 0)^2) *
        ((88 / 45) * (e 0)^2 + (2 / 3) * (e 1)^2) -
        (-(i 0 * (e 0 + e 1)) / 2)^2 = (i 0 * (44 * e 0 - 15 * e 1))^2 / 2640 := by
      ring
    exact sub_nonneg.mp (slack.symm ▸ (div_nonneg (sq_nonneg _) (by norm_num)))
  · norm_num [mask_coordinates, current_metric_eq, diagonal_volume_eq]
  · intro checked
    have tested := checked ![1] ![45, 103]
    norm_num [mask_coordinates, current_metric_eq, volume_metric_eq] at tested

/-- The integer graph extremizer violates the same budget tested on
physical volume energy alone. -/
theorem graph_as_volume_rejected :
    UniformBound RetainedBoxPhysical.mask currentMetric fieldMetric (1071 / 11024) ∧
    ¬ UniformBound RetainedBoxPhysical.mask currentMetric volumeMetric (1071 / 11024) := by
  refine ⟨graph_mask_bound, ?_⟩
  intro checked
  have tested := checked ![1] ![135, 103]
  norm_num [mask_coordinates, current_metric_eq, volume_metric_eq] at tested

/-- Keeping the upper owner omits the same volume. Its signed ledger fails
on a physical gradient probe of the successful retained native registration. -/
theorem swapped_owner_rejected :
    (volume : Measure Point).real (parentIntersection .lower) = 1 ∧
    (volume : Measure Point).real (parentIntersection .upper) = 1 ∧
    ∃ (self : BoxTransfer) (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12),
      BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
        (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self) ∧
      let i : Fin 1 → ℝ := ![1]
      let e : Fin 2 → ℝ := ![1, 0]
      let stored := admittedStored self (nativeCurrentMap faceCount) (nativeRawFieldMap edgeCount)
      ledgerAction [.upper] i e = 1 / 2 ∧
      mixed (stored - RetainedBoxPhysical.reference) i e = -1 / 2 ∧
      ledgerAction [.upper] i e ≠ mixed (stored - RetainedBoxPhysical.reference) i e := by
  have cell_volume (c d : ℝ) (order : c ≤ d) :
      (volume : Measure Point).real (chart '' RetainedBoxPhysical.cell c d) = d - c := by
    have transported := integral_chart (RetainedBoxPhysical.cell c d) (fun _ => (1 : ℝ))
    simpa only [setIntegral_const, smul_eq_mul, mul_one, RetainedBoxPhysical.cell_volume order]
      using transported
  have lowerVolume : (volume : Measure Point).real (parentIntersection .lower) = 1 := by
    rw [lower_intersection, physicalRetained, RetainedBoxPhysical.retained, cell_volume 0 1 (by norm_num)]
    norm_num
  have upperVolume : (volume : Measure Point).real (parentIntersection .upper) = 1 := by
    rw [upper_intersection, physicalOmitted, RetainedBoxPhysical.omitted, cell_volume 1 2 (by norm_num)]
    norm_num
  have swappedLower : ownerDefect [.upper] .lower = -1 := by decide
  have swappedUpper : ownerDefect [.upper] .upper = 0 := by decide
  have swapped : ledgerAction [.upper] ![1] ![1, 0] = 1 / 2 := by
    rw [ledgerAction, swappedLower, swappedUpper, lower_action, RetainedBoxPhysical.raw_eq]
    norm_num [mixed, dotProduct, mulVec, Fin.sum_univ_two]
  obtain ⟨self, built, faces, edges, _, _⟩ := unitBox
  have actual : mixed (admittedStored self (nativeCurrentMap faces) (nativeRawFieldMap edges) -
      RetainedBoxPhysical.reference) ![1] ![1, 0] = -1 / 2 := by
    rw [(native_ownership self built faces edges ![1] ![1, 0]).2, signed_ledger_action,
      mask_coordinates]
    norm_num
  refine ⟨lowerVolume, upperVolume, self, faces, edges, built, swapped, actual, ?_⟩
  rw [swapped, actual]
  norm_num

end

end Max.CurvedSlabRegressions

/-- info: 'Max.CurvedSlabRegressions.diagonal_shortcut_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabRegressions.diagonal_shortcut_rejected

/-- info: 'Max.CurvedSlabRegressions.graph_as_volume_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabRegressions.graph_as_volume_rejected

/-- info: 'Max.CurvedSlabRegressions.swapped_owner_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabRegressions.swapped_owner_rejected
