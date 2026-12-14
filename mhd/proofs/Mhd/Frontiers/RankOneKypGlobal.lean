import Mhd.Frontiers.RankOneKypReplaySound
import Mhd.Frontiers.RankOneKypCoverData

/-! Global exclusion through cost 220, including the terminal collision. -/

namespace Mhd.RankOneKypGlobal

open RankOneKypLowerCertificates RankOneKypTailBounds RankOneKypOuterProjection
open RankOneKypCostSaturation RankOneKypSparseLift RankOneKypThreshold
open RankOneKypRecoveryArcs RankOneKypReplay RankOneKypTraceGap

/-- Every counterexample survives the leaf on its path through the cover. -/
theorem cost_gt_of_cover {cap : Nat} (hcap : cap ≤ 220) (tree : Covered cap root)
    {p : ReducedPoint} (h : OuterFeasible p) : (cap : ℝ) < p.cost := by
  by_contra! hc
  have hf := h.fold_feasible
  have hj : (signFold p).cost ≤ cap := hc
  have hp : Candidate cap (ScaledStorage.encode (signFold p))
      (a (signFold p)) (b (signFold p)) (signFold p).ρ :=
    ⟨cap_box hf h.fold_A_pos h.fold_B_pos (hj.trans (by exact_mod_cast hcap)),
      RankOneKypCapped.candidate_of_outer hf (mul_div_cancel₀ _ hf.W_pos.ne').symm
        (mul_div_cancel₀ _ hf.W_pos.ne').symm hj⟩
  exact tree.excludes hp.inside hp

theorem cost_gt_220_of_outer {p : ReducedPoint} (h : OuterFeasible p) : 220 < p.cost := by
  simpa using cost_gt_of_cover (by decide) root_covered h

theorem cost_gt_200_of_outer {p : ReducedPoint} (h : OuterFeasible p) : 200 < p.cost :=
  lt_trans (by norm_num) (cost_gt_220_of_outer h)

variable {U : Matrix (Fin 4) (Fin 4) ℝ} {a b W ρ t m : ℝ}

theorem cost_gt_220_of_terminal (h : TerminalFeasible U a b W ρ) :
    220 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_gt_220_of_outer (outer_of_terminal h)

theorem cost_gt_220_of_strict (h : RankOneKypWitness.StrictFeasible U a b W ρ t m) :
    220 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_gt_220_of_outer (outer_of_strict h)

theorem cost_gt_200_of_terminal (h : TerminalFeasible U a b W ρ) :
    200 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_gt_200_of_outer (outer_of_terminal h)

theorem cost_gt_200_of_strict (h : RankOneKypWitness.StrictFeasible U a b W ρ t m) :
    200 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) :=
  cost_gt_200_of_outer (outer_of_strict h)

/-- The extra cost test used during replay follows from the two endpoints on the exact box. -/
theorem bounded_empty {s : ScaledStorage} (hb : SearchBox s a b ρ) : ¬ At200 s a b ρ := by
  intro ht
  obtain ⟨_, _, _, _, _, hf, hc⟩ := terminal_iff_bounded.mpr ⟨s, a, b, ρ, hb, ht⟩
  exact (cost_gt_200_of_terminal hf).not_ge hc

open RankOneKypRecoveryBounds RankOneKypSparseChart in
/-- No storage bounds, rotation guard or positive margin are needed for the two pencils. -/
theorem cost_gt_220_of_pencils (hU : U.IsSymm) (hW : 0 < W) (hl : 1 ≤ ρ)
    (ht : 1 < t) (hu : t ≤ 4 / 3)
    (h₁ : (pencil U a b W t).PosSemidef) (hρ : (pencil U a b (ρ * W) t).PosSemidef) :
    220 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) := by
  have hr : ρ < 7 / 5 := by
    have hc := cost_gt_147_of_pencils hU ht hu hl h₁ hρ
    by_contra! h
    have hpos : 0 < ρ := by linarith
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 32 * W ^ 2 * ρ by positivity)
      (show 7 - 5 * ρ ≤ 0 by linarith)
    linarith
  obtain ⟨d, f, g⟩ := projected_blocks (ρ := ρ) (r := 1) hU hW
    (by simpa using pencil_terminal_of_posSemidef ht hu h₁)
  obtain ⟨d', f', g'⟩ := projected_blocks (ρ := ρ) hU hW
    (pencil_terminal_of_posSemidef ht hu hρ)
  exact cost_gt_220_of_terminal (terminal_of_endpoints (p := ofStorage U a b W ρ)
    hW hl hr ⟨d, f, g⟩ ⟨d', f', g'⟩)

open RankOneKypRecoveryBounds RankOneKypSparseChart in
/-- No storage bounds, rotation guard or positive margin are needed for the two pencils. -/
theorem cost_gt_200_of_pencils (hU : U.IsSymm) (hW : 0 < W) (hl : 1 ≤ ρ)
    (ht : 1 < t) (hu : t ≤ 4 / 3)
    (h₁ : (pencil U a b W t).PosSemidef) (hρ : (pencil U a b (ρ * W) t).PosSemidef) :
    200 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) := by
  exact lt_trans (by norm_num) (cost_gt_220_of_pencils hU hW hl ht hu h₁ hρ)

end Mhd.RankOneKypGlobal
