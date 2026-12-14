import Mhd.Bridges.HallCorrectionArithmetic
import Mhd.Hall.HallCorrectionEnclosure

/-! Outward scalar bounds for a correction on the exact curl sector. -/

namespace Mhd.HallCorrection

open Mhd.Generated.HallCorrection
open HallMidpoint NativeHallGuide
open HallAdjoint (Triple)
open HallGuideCovariance (exactSector)
open HallTerminalObservation (nativeSize)

/-- The two coefficients that vary with the half-step are rounded after scaling. -/
structure Outward (w : Bounds) (h α η ε b σ : ℝ) : Prop where
  residual : η ≤ value w w.residual
  defect : ε ≤ value w w.defect
  quadratic : |h / 2| * b ≤ value w w.quadratic
  margin : value w w.margin ≤ α
  loss : |h / 2| * σ / 2 ≤ value w w.loss

/-- A successful run with bounds on the same trial certifies the total-field endpoint. -/
theorem endpoint {Site : Type*} [Fintype Site] {grid : Grid Site} {k : Site → ℝ}
    {guide : Triple} {h : ℝ} {x₀ c : Density Site} {X : AddGroupNorm (exactSector grid)}
    {R : Module.End ℝ (exactSector grid)} {α η ε b σ EX : ℝ} {w : Bounds}
    (cert : CorrectionBounds grid k guide h x₀ c X R α η ε b σ EX)
    (covers : Outward w h α η ε b σ) (run : check w = Aeneas.Std.Result.ok (.Ok ())) :
    ∃ y, faradayResidual grid k h (x₀ + constant guide) y = 0 ∧
      nativeSize grid (y - ((2 : ℝ) • c - x₀ + constant guide)) ≤
        2 * min (EX * value w w.radius) (nativeSize grid (midpointResidual grid k guide h x₀ c) / α) ∧
      ∀ v, faradayResidual grid k h (x₀ + constant guide) v = 0 → v = y := by
  obtain ⟨_, hr, hlt, hself, hmargin⟩ := accepted run
  obtain ⟨hη, hε, hb, hα, hσ⟩ := covers
  apply correction_enclosure cert hr (hε.trans_lt hlt)
  · exact (add_le_add (add_le_add hη (mul_le_mul_of_nonneg_right hε hr.le))
      (mul_le_mul_of_nonneg_right hb (sq_nonneg _))).trans hself
  · linarith only [mul_le_mul_of_nonneg_right hσ hr.le, hmargin, hα]

end Mhd.HallCorrection
