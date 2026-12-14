import Mhd.Bridges.RankOneKypMomentSparse

/-! Homogeneous margins for weighted dual controls. -/

namespace Mhd.RankOneKypMomentCover

open Bernstein

/-- Negative weighted sum before clearing the common denominator. -/
noncomputable def Replay.response (rs : List Row) (ρ t : ℝ) (x : Fin 8 → ℝ) : ℝ :=
  -(∑ i : Fin rs.length, ((rs.get i).weight : ℝ) *
    Contraction.homogeneous ρ t x (rs.get i).direction)

theorem Replay.shifted_response (rs : List Row) (m : ℕ) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    eval (Replay.shifted rs m) ρ t x =
      50 * (Replay.response rs ρ t x - m * ∑ i, x i ^ 2) := by
  have hn : eval (∑ i : Fin 8, product (atom 0 i) (atom 0 i)) ρ t x =
      2 * ∑ i, x i ^ 2 := by
    simp only [eval_sum, eval_product, value_atom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show scalar ρ t 0 = 1 by rfl]
    ring
  rw [Replay.shifted, eval_sub, eval_smul]
  erw [hn]
  simp only [eval_sum, eval_smul, Contraction.eval_homogeneous, Replay.response]
  push_cast
  have he (a b : ℝ) : a * (50 * b) = 50 * (a * b) := by ring
  simp only [he, ← Finset.mul_sum]
  ring

/-- Physical units of the fixed-denominator cover. -/
noncomputable def Replay.dual (rs : List Row) (ρ t : ℝ) (x : Fin 8 → ℝ) : ℝ :=
  Replay.response rs ρ t x / 10^24

theorem Replay.shifted_homogeneous (rs : List Row) (m : ℕ) (ρ t : ℝ) (x : Fin 8 → ℝ) :
    eval (Replay.shifted rs m) ρ t x =
      50 * (10^24 * Replay.dual rs ρ t x - m * ∑ i, x i ^ 2) := by
  rw [Replay.shifted_response, Replay.dual]
  ring

end Mhd.RankOneKypMomentCover
