import Mhd.Bridges.RankOneKypGramReplay
import Mhd.Frontiers.RankOneKypLocalGrowth

/-! Local growth at the exact collision from an accepted Gram factor. -/

namespace Mhd.RankOneKypGramGrowthBridge

open Aeneas Aeneas.Std Result Matrix
open Mhd.Generated.RankOneKypWideWitness.wide_witness
open RankOneKypTraceGap (pencil)
open RankOneKypRecoveryBounds (Mat4 pencil_terminal_of_posSemidef)
open RankOneKypRecoveryArcs (TerminalFeasible)
open RankOneKypLowerCertificates (ofStorage)
open RankOneKypLocalGrowth (physicalDistSq physical_growth_of_replay)
open RankOneKypCollisionBase (root)
open RankOneKypWitness (StrictFeasible)
open RankOneKypGramReplay (verify_factor_sound)

/-- A successful replay certifies growth on the full physical-coordinate ball. -/
theorem acceptance_implies_local_growth {factor : Array (Array I128 7#usize) 7#usize}
    (h : gram.verify_factor factor = ok (.Ok ())) {U : Mat4} {a b W ρ : ℝ}
    (hf : TerminalFeasible U a b W ρ)
    (hball : physicalDistSq root U a b W ρ ≤ (1 / 10000 : ℝ)^2) :
    3 * trace (pencil U a b W (4 / 3)) + 6 * (ρ - 1) +
      physicalDistSq root U a b W ρ / 160 ≤ (ofStorage U a b W ρ).cost - root.point.cost :=
  physical_growth_of_replay root (verify_factor_sound h) hf hball

/-- The same bound applies to strict feasible points using their terminal trace. -/
theorem acceptance_implies_strict_local_growth {factor : Array (Array I128 7#usize) 7#usize}
    (h : gram.verify_factor factor = ok (.Ok ())) {U : Mat4} {a b W ρ t m : ℝ}
    (hf : StrictFeasible U a b W ρ t m)
    (hball : physicalDistSq root U a b W ρ ≤ (1 / 10000 : ℝ)^2) :
    3 * trace (pencil U a b W (4 / 3)) + 6 * (ρ - 1) +
      physicalDistSq root U a b W ρ / 160 ≤ (ofStorage U a b W ρ).cost - root.point.cost :=
  acceptance_implies_local_growth h
    ⟨hf.w_pos, hf.rho_lower.le, hf.rho_upper, hf.storage_lower.posSemidef,
      hf.storage_upper.posSemidef,
      pencil_terminal_of_posSemidef hf.t_lower hf.t_upper.le hf.pencil_w_posSemidef,
      pencil_terminal_of_posSemidef hf.t_lower hf.t_upper.le hf.pencil_v_posSemidef⟩ hball

end Mhd.RankOneKypGramGrowthBridge
