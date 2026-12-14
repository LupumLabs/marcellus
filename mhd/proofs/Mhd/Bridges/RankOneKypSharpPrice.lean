import Mhd.Bridges.RankOneKypMomentResults
import Mhd.Bridges.RankOneKypOptimality
import Mhd.Bridges.RankOneKypWitnessAeneasBridge
import Mhd.Bridges.RankOneKypWideWitnessBridge

/-! Global price, attainment and strict bounds for the two extracted witness checkers. -/

namespace Mhd.RankOneKypSharpPrice

open RankOneKypCollisionBase RankOneKypOptimality RankOneKypMomentCover
open RankOneKypLowerCertificates RankOneKypTailBounds RankOneKypOuterProjection
open RankOneKypRecoveryArcs RankOneKypSparseChart RankOneKypTraceGap RankOneKypRecoveryBounds

/-- The isolated collision root fixes the price without numerical approximation. -/
noncomputable def price := RankOneKypCollisionBase.root.point.cost

theorem price_bounds :
    22926890750208923 / 10^14 < price ∧ price < 22926890750208924 / 10^14 :=
  root.cost_bounds

theorem terminal_range : terminalCosts = Set.Ici price :=
  terminalCosts_eq (Separator.outer ℝ) root

theorem strict_range : strictCosts = Set.Ioi price :=
  strictCosts_eq (Separator.outer ℝ) root

theorem terminal_minimum : IsLeast terminalCosts price :=
  terminal_isLeast (Separator.outer ℝ) root

theorem strict_infimum : IsGLB strictCosts price ∧ price ∉ strictCosts :=
  ⟨strict_isGLB (Separator.outer ℝ) root, strict_not_mem (Separator.outer ℝ) root⟩

/-- At either sign of each rotation, equality fixes the entire storage. -/
theorem terminal_minimizers {U : Mat4} {a b W ρ : ℝ} :
    (TerminalFeasible U a b W ρ ∧ 32 * W ^ 2 * ρ * (7 - 5 * ρ) ≤ price) ↔
      U = storage (ofStorage U a b W ρ) ∧ signFold (ofStorage U a b W ρ) = root.point :=
  terminal_orbit_iff (Separator.outer ℝ) root

/-- Distinct frequencies force a strict gap even without storage bounds. -/
theorem distinct {U : Mat4} {a b W ρ t : ℝ} (hU : U.IsSymm) (hW : 0 < W)
    (hl : 1 < ρ) (ht : 1 < t) (hu : t ≤ 4 / 3)
    (h₁ : (pencil U a b W t).PosSemidef) (hρ : (pencil U a b (ρ * W) t).PosSemidef) :
    price < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_lt_of_pencils (Separator.outer ℝ) root hU hW hl ht hu h₁ hρ

open Generated.RankOneKypWitness.grid_witness.kernel RankOneKypWitnessAeneasBridge in
theorem grid_cost {w : Witness} {audit : WitnessAudit}
    (h : verify_witness w = .ok (.Ok audit)) : price < ratioValue audit.objective := by
  obtain ⟨hf, _, he⟩ := verify_witness_sound h
  rw [he]
  exact cost_lt_of_strict (Separator.outer ℝ) root hf

open Generated.RankOneKypWideWitness.grid_witness.kernel
    Generated.RankOneKypWideWitness.wide_witness.kernel RankOneKypWideWitness in
theorem wide_cost {w : Witness} (h : verify_witness w = .ok (.Ok ())) :
    price < 32 * ratioValue w.w ^ 2 * ratioValue w.rho * (7 - 5 * ratioValue w.rho) :=
  cost_lt_of_strict (Separator.outer ℝ) root (RankOneKypWideWitnessBridge.verify_witness_sound h)

end Mhd.RankOneKypSharpPrice
