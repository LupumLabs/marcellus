import Mhd.Hall.HallCurrentStress
import Mhd.Hall.HallDirectionalBall

/-! # Outward premises for a directional Hall step -/

namespace Mhd.HallMidpoint

open NativeHallGuide HallCurrentStress

variable {Site : Type*} [Fintype Site]

/-- The residual norm bound is supplied separately so the same theorem
can consume a real estimate or a captured integer accumulation. -/
structure DirectionalCertificate (grid : Grid Site) (k : Site → ℝ) (h : ℝ)
    (x₀ x : Density Site) (R E : ℝ) where
  K : ℝ
  J : ℝ
  D : Fin 3 → Fin 3 → ℝ
  loss : ℝ
  α : ℝ
  U : ℝ
  Q : ℝ
  hK : 0 ≤ K
  hk : ∀ p, |k p| ≤ K
  hJ : 0 ≤ J
  hc : GatheredCurrentBound grid k (midpoint x₀ x) J
  hD : CurrentDifferenceBound grid k (midpoint x₀ x) D
  hloss : |h| * currentStressCap grid D / 4 ≤ loss
  hα : 0 < α
  hmargin : α ≤ 1 - loss
  hU : 0 ≤ U
  hU2 : 1 + (|h / 2| * Real.sqrt (frozenCurlSq grid) * J) ^ 2 ≤ U ^ 2
  hfactor : |h / 2| * K * frozenCurlSq grid * (U * (R / 2)) ≤ Q * α ^ 2
  hQ : Q < 1
  hE : 0 ≤ E
  hE2 : R ^ 2 + (U * R / α) ^ 2 ≤ E ^ 2

theorem DirectionalCertificate.endpoint {grid : Grid Site} {k : Site → ℝ} {h R E : ℝ}
    {x₀ x : Density Site} (cert : DirectionalCertificate grid k h x₀ x R E)
    (hres : densityL2 (faradayResidual grid k h x₀ x) ≤ R) :
    ∃ y, faradayResidual grid k h x₀ y = 0 ∧
      densityL2 (x - y) ≤ E ∧ ∀ v, faradayResidual grid k h x₀ v = 0 → v = y := by
  have hlt := cert.hfactor.trans_lt (mul_lt_of_lt_one_left (sq_pos_of_pos cert.hα) cert.hQ)
  obtain ⟨y, hy, he, hu⟩ := directional_ball_endpoint grid k h x₀ x
    cert.hK cert.hk cert.hJ cert.hc cert.hα
    (directionalCoercive_of_loss cert.hD cert.hloss cert.hmargin)
    cert.hU cert.hU2 hres hlt
  exact ⟨y, hy, le_of_sq_le_sq (he.trans cert.hE2) cert.hE, hu⟩

/-- info: 'Mhd.HallMidpoint.DirectionalCertificate.endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DirectionalCertificate.endpoint

end Mhd.HallMidpoint
