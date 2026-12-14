import Mhd.Bridges.HallFluxNorm
import Mhd.Hall.HallDirectionalCertificate

namespace Mhd.HallDirectional

open HallMidpoint NativeHallGuide

variable {Site : Type*} [Fintype Site] {n : ℕ} {e : Fin n ≃ Site}

/-- Conditional on outward floating-point premises, the three captured
accumulations suffice to certify the exact discrete endpoint. -/
theorem ResidualRuns.endpoint {grid : Grid Site} {k : Site → ℝ} {h R E : ℝ}
    {x₀ x : Density Site}
    (runs : ResidualRuns grid e (faradayResidual grid k h x₀ x) R)
    (cert : DirectionalCertificate grid k h x₀ x R E) :
    ∃ y, faradayResidual grid k h x₀ y = 0 ∧
      densityL2 (x - y) ≤ E ∧ ∀ v, faradayResidual grid k h x₀ v = 0 → v = y :=
  cert.endpoint runs.densityL2_le

/-- info: 'Mhd.HallDirectional.ResidualRuns.endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ResidualRuns.endpoint

end Mhd.HallDirectional
