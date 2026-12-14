import Mhd.Bridges.HallFluxNorm
import Mhd.Hall.InterfaceCut

/-! A full residual check independent of how the trial field was produced. -/

namespace Mhd.InterfaceReduction.Native

open HallAdjoint HallMidpoint NativeHallGuide HallDirectional
open scoped RealInnerProductSpace

variable {Site : Type*} [Fintype Site] {n : ℕ} {e : Fin n ≃ Site}

theorem density_norm (x : Faces Site) : densityL2 (density x) = ‖x‖ := by
  rw [densityL2, ← faces_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The three streams enclose the evaluated residual. The allowance covers
its discrepancy from the true stencil on the reconstructed field. -/
theorem checked_absolute {grid : Grid Site} {k : Site → ℝ} {guide : Triple} {h R δ : ℝ}
    {f u measured : Faces Site}
    (runs : ResidualRuns grid e (density measured) R)
    (evaluation : ‖f - system grid guide h k u - measured‖ ≤ δ) :
    ‖f - system grid guide h k u‖ ≤ R + δ ∧
      ‖u - resolvent (system_work grid guide h k) f‖ ≤ R + δ := by
  have hm := runs.densityL2_le
  rw [density_norm] at hm
  have hr : ‖f - system grid guide h k u‖ ≤ R + δ :=
    (norm_le_norm_add_norm_sub' _ measured).trans (add_le_add hm evaluation)
  refine ⟨hr, ((system_work grid guide h k).expansive _).trans ?_⟩
  rw [map_sub, resolvent_spec, norm_sub_rev]
  exact hr

/-- Relative budgets use the same absolute evaluation allowance. -/
theorem checked_residual {grid : Grid Site} {k : Site → ℝ} {guide : Triple} {h R δ ε : ℝ}
    {f u measured : Faces Site}
    (runs : ResidualRuns grid e (density measured) R)
    (evaluation : ‖f - system grid guide h k u - measured‖ ≤ δ)
    (budget : R + δ ≤ ε * ‖f‖) :
    ‖f - system grid guide h k u‖ ≤ ε * ‖f‖ ∧
      ‖u - resolvent (system_work grid guide h k) f‖ ≤ ε * ‖f‖ := by
  obtain ⟨hr, he⟩ := checked_absolute runs evaluation
  exact ⟨hr.trans budget, he.trans budget⟩

end Mhd.InterfaceReduction.Native
