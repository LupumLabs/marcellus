import Mhd.Bridges.RankOneKypMomentNormalized
import Mhd.Bridges.RankOneKypMomentConstant
import Mhd.Bridges.RankOneKypMomentSeparatorChecks

/-! Exact moment exclusion and trace-normalized bounds for the two certificates. -/

namespace Mhd.RankOneKypMomentCover.Separator

open RankOneKypMomentRigidity Continuation Survivors RankOneKypCollisionBase
open RankOneKypCompetitor

theorem outer (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Outer E :=
  outer_of_checks E positive

theorem no_competitor (r : Root) (ρ : ℝ) : ¬ Competitor r ρ :=
  (outer ℝ).no_competitor r ρ

theorem exact_price {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Moments E} {ρ t C : ℝ} {c : Root} (h : Chart ρ t)
    (hC : 0 < C) (hc : C ≤ c.point.cost) (hs : s.Nine (pivot C ρ) ρ t) :
    C = c.point.cost ∧ ρ = 1 ∧ t = c.w/c.z ∧ s.Evaluates (collision c) :=
  (outer E).exact_price h hC hc hs

theorem bound {n : Fin 11} {ρ t : ℝ} (hi : Inside (boxes n) ρ t) (x : Fin 8 → ℝ) :
    (∑ i, x i ^ 2) / 20000 ≤ field ρ t x :=
  bound_of_checks (positive n) hi x

theorem constant_bound {ρ t : ℝ} (hi : Inside pilot ρ t) (x : Fin 8 → ℝ) :
    1367 / 100000000 * (∑ i, x i ^ 2) ≤ normalized constant ρ t x := by
  have hd := (Affine.bounds (c := pilot) (by decide +kernel) hi).1
  have hp := Bernstein.checked_nonneg (cell := pilot) (by decide +kernel) hi hd constant_checks x
  rw [Sparse.shifted_eval, Replay.shifted_response, constantRows, response_scale] at hp
  rw [normalized, budgets.2.2]
  norm_num [constantShift] at hp ⊢
  linarith only [hp]

end Mhd.RankOneKypMomentCover.Separator
