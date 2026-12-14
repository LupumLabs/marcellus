import Mhd.Bridges.RankOneKypMomentAffineCover
import Mhd.Bridges.RankOneKypMomentMargin

/-! Recover the trace-normalized margin for every homogeneous vector. -/

namespace Mhd.RankOneKypMomentCover.Separator

open Mhd.Certificates.PositiveDefinite

theorem response_scale (k : ℕ) (rs : List Row) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    Replay.response (scale k rs) ρ t x = k * Replay.response rs ρ t x := by
  rw [Replay.response, Replay.response, mul_neg, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (finCongr (show (scale k rs).length = rs.length by simp [scale])) _ _
    (fun i => ?_)
  simp [scale, mul_assoc]
  exact Or.inl rfl

noncomputable def normalized (rs : List Row) (ρ t : ℝ) (x : Fin 8 → ℝ) : ℝ :=
  Replay.response rs ρ t x / budget rs

noncomputable def field (ρ t : ℝ) (x : Fin 8 → ℝ) : ℝ :=
  ((7-15*t) * normalized left ρ t x + (15*t-3) * normalized right ρ t x) / 4

theorem bound_of_checks {n : Fin 11} {ρ t : ℝ}
    (checks : ∀ i j, check (Affine.coeff (boxes n) first last i j) = true)
    (hi : Inside (boxes n) ρ t) (x : Fin 8 → ℝ) :
    (∑ i, x i ^ 2) / 20000 ≤ field ρ t x := by
  have hc := domains n
  have hd := (Affine.bounds hc hi).1
  simp only [Affine.domain, decide_eq_true_eq] at hc
  have hp := Affine.checked_nonneg hc.2.2.2.2 hi hd checks x
  rw [first, last, Sparse.shifted_eval, Sparse.shifted_eval, Replay.shifted_response,
    Replay.shifted_response, leftRows, rightRows, response_scale, response_scale] at hp
  rw [field, normalized, normalized, budgets.1, budgets.2.1]
  norm_num [margin, leftMass, rightMass] at hp ⊢
  linarith only [hp]

end Mhd.RankOneKypMomentCover.Separator
