import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Vacuum
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.WetStates.Convex

/-! Physical wet times yield a common wet ledger in the same convex feasible set. -/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger

open MeasureTheory Set WetStates
open Navier.HangingFaceFlux.FrozenTrace (Square)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces Side)

/-- The feasible set can include a strict affine guard throughout the open
window. The nonzero totals and mass traces must belong to that same window. -/
theorem exists_wet_ledger_of_rt0_window {Cell L : Type*} [AddCommGroup L] [Module ℝ L]
    (B : L →ₗ[ℝ] (Cell → ℝ)) (start : Cell → ℝ) (active : Finset Cell)
    (geometry : Cell → Square) {lo hi : ℝ} {S : Set L}
    (convex : Convex ℝ S) (feasible : S.Nonempty)
    (nonnegative : ∀ y ∈ S, 0 ≤ amounts B start y)
    {cumulative : ℝ → L} {faces : Cell → ℝ → Faces}
    {ρ : Cell → ℝ → ℂ → ℝ} {velocity : Cell → ℝ → ℂ → ℂ}
    (admitted : ∀ t ∈ Ioo lo hi, cumulative t ∈ S)
    (realizes : ∀ k ∈ active, ∀ᵐ t ∂volume.restrict (Ioo lo hi),
      RealizesCell (geometry k) (faces k t) (amounts B start (cumulative t) k) (ρ k t) (velocity k t))
    (used : ∀ k ∈ active, ∃ (side : Side) (length : ℝ),
      (∫ t in Ioo lo hi, length * side.normal (faces k t)) ≠ 0) :
    ∃ y ∈ S, Wet active (amounts B start y) := by
  apply (exists_wet_iff_each B start active convex feasible nonnegative).mpr
  intro k hk
  obtain ⟨side, length, transfer⟩ := used k hk
  obtain ⟨t, ht, wet⟩ := exists_wet_time_of_nonzero_transfer (geometry k) side length
    (realizes k hk) transfer
  exact ⟨cumulative t, admitted t ht, wet⟩

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger
