import Mhd.Bridges.HallFluxNorm
import Mhd.Hall.HallTemporalCertificate

/-! # Captured flux sums to local time accuracy for the native Hall ODE -/

namespace Mhd.HallTemporal

open HallDirectional HallMidpoint NativeHallGuide

variable {Site : Type*} [Fintype Site] {n : ℕ}

/-- Each measurement uses independent axis scales and the same site order.
The common bound M may be the maximum of the four individual bounds. -/
structure Runs (m : Grid Site) (e : Fin n ≃ Site) (k : Site → ℝ) (h : ℝ)
    (a x : Density Site) (M R : ℝ) where
  quarter : ResidualRuns m e (temporalDefect m k h a x (1 / 4)) M
  half : ResidualRuns m e (temporalDefect m k h a x (1 / 2)) M
  threeQuarters : ResidualRuns m e (temporalDefect m k h a x (3 / 4)) M
  full : ResidualRuns m e (temporalDefect m k h a x 1) M
  faraday : ResidualRuns m e (faradayResidual m k h a x) R

/-- Conditional on sample coverage and outward enclosures, the error
bound applies to the unique ODE endpoint regardless of the proposal. -/
theorem Runs.endpoint {m : Grid Site} {e : Fin n ≃ Site} {k : Site → ℝ}
    {h M R E : ℝ} {a x : Density Site}
    (runs : Runs m e k h a x M R) (cert : TemporalCertificate m k h a x 65536 M R E) :
    ∃ b, FlowEndpoint m k h a b ∧ densityL2 (x - b) ≤ E ∧
      ∀ z, FlowEndpoint m k h a z → z = b := by
  obtain ⟨b, hb, hu⟩ := flowEndpoint_unique m k h a
  refine ⟨b, hb, ?_, hu⟩
  obtain ⟨y, hy, rfl, hode⟩ := hb
  exact cert.endpoint runs.quarter.densityL2_le runs.half.densityL2_le
    runs.threeQuarters.densityL2_le runs.full.densityL2_le runs.faraday.densityL2_le hy hode

/-- info: 'Mhd.HallTemporal.Runs.endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Runs.endpoint

end Mhd.HallTemporal
