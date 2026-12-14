import Mhd.Bridges.HallFluxNorm
import Mhd.Hall.HallResidualSplit

/-! Keep the normal and radical errors in the endpoint budget only. -/

namespace Mhd.HallDirectional

open HallMidpoint NativeHallGuide

variable {Site : Type*} [Fintype Site] {n : ℕ} {e : Fin n ≃ Site}

/-- The residual stream measures the vector sum after cancellation.
All three runs are in midpoint units and share the site enumeration. -/
theorem ResidualRuns.split_endpoint {grid : Grid Site} {k : Site → ℝ}
    {h K α N Z ρ : ℝ} {a x normal radical : Density Site}
    (reduced : ResidualRuns grid e (reducedResidual grid k h (midpoint a x) normal radical
      ((1 / 2 : ℝ) • faradayResidual grid k h a x)) ρ)
    (normalRun : ResidualRuns grid e normal N) (radicalRun : ResidualRuns grid e radical Z)
    (split : HallResidualSplit grid a (midpoint a x) normal radical)
    (hK : 0 ≤ K) (hk : ∀ p, |k p| ≤ K) (hα : 0 < α)
    (coercive : DirectionalCoercive grid k h (midpoint a x) α)
    (small : |h / 2| * K * frozenCurlSq grid * ρ < α ^ 2) :
    ∃ y, faradayResidual grid k h a y = 0 ∧
      densityL2 (x - y) ^ 2 ≤ 4 * (N ^ 2 + Z ^ 2 + (ρ / α) ^ 2) ∧
      ∀ v, faradayResidual grid k h a v = 0 → v = y := by
  obtain ⟨y, hy, he, hu⟩ := directional_split_endpoint grid k h a x normal radical
    hK hk hα coercive split reduced.densityL2_le small
  refine ⟨y, hy, he.trans ?_, hu⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) normalRun.densityL2_le 2)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) radicalRun.densityL2_le 2)) le_rfl) (by norm_num)

end Mhd.HallDirectional
