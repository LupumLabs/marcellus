import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Controls.Fixtures
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Vacuum

/-! The tied ledger cannot be realized by physical RT₀ momentum on its patch. -/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Controls

open MeasureTheory Set
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces Side)

/-- In every admissible prefix the west cell is dry. Its actual RT₀ east trace
therefore integrates to zero, contradicting the submitted east subface total. -/
theorem obstruction_no_physical_realization {lo hi : ℝ} {cumulative : ℝ → Ledger ℝ}
    {faces : ℝ → Cell → Faces} {density : ℝ → Cell → ℂ → ℝ} {velocity : ℝ → Cell → ℂ → ℂ}
    (admitted : ∀ᵐ t ∂volume.restrict (Ioo lo hi), PrefixOf obstructionLedger (cumulative t))
    (realizes : ∀ᵐ t ∂volume.restrict (Ioo lo hi), ∀ c,
      RealizesCell (physicalSquare false c) (faces t c) (massAfter obstructionStart (cumulative t) c)
        (density t c) (velocity t c))
    (transfer : (∫ t in Ioo lo hi,
      length (R := ℝ) 2 * (segment 2).axis.departSide.normal (faces t (segment 2).depart)) =
        obstructionLedger 2) : False := by
  have trace_zero : (fun t => length (R := ℝ) 2 *
      (segment 2).axis.departSide.normal (faces t (segment 2).depart))
      =ᵐ[volume.restrict (Ioo lo hi)] 0 := by
    filter_upwards [admitted, realizes] with t ht data
    have mass_nonneg (c : Cell) : 0 ≤ massAfter obstructionStart (cumulative t) c := by
      rw [← (data c).total]
      exact integral_nonneg_of_ae (data c).nonneg
    have dry := (obstruction_forces_vacuum ht mass_nonneg).1
    have w := data 0
    have faces_zero := rt0_faces_eq_zero_of_mass_zero _ w.integrable w.nonneg
      (w.total.trans dry) w.momentum
    change length (R := ℝ) 2 * Side.east.normal (faces t 0) = 0
    simp [faces_zero, Side.normal]
  rw [integral_congr_ae trace_zero, obstruction_ledger_eq] at transfer
  simp only [Pi.zero_apply, integral_zero] at transfer
  change (0 : ℝ) = (-1 : ℝ) / 2 at transfer
  norm_num at transfer

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Controls
