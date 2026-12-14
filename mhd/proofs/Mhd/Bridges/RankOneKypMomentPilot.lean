import Mhd.Bridges.RankOneKypMomentPilotCongruence
import Mhd.Bridges.RankOneKypMomentMargin

/-! From the actual signed contractions to a uniform homogeneous margin. -/

namespace Mhd.RankOneKypMomentCover

open Bernstein

namespace Pilot

theorem table_eq : ∀ k l i j, Sparse.shifted rows (10^17) k l i j = table k l i j := by
  decide +kernel

theorem table_eval (ρ t : ℝ) (x : Fin 8 → ℝ) :
    eval table ρ t x = eval (Replay.shifted rows (10^17)) ρ t x :=
  Sparse.shifted_upper_eval rows (10^17) table (fun k l i j _ => table_eq k l i j) ρ t x

theorem excludes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Excludes E cell :=
  Replay.excludes (rows := rows) (margin := 10^17) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) table_eval pilot_check

/-- Applies even when the homogeneous coordinate is zero. -/
theorem bound {ρ t : ℝ} (hr : 503/500 ≤ ρ ∧ ρ ≤ 1013/1000)
    (ht : 3/10 ≤ t ∧ t ≤ 31/100) (x : Fin 8 → ℝ) :
    1 / 10^7 * (∑ i, x i ^ 2) ≤ Replay.dual rows ρ t x := by
  have hi : Inside cell ρ t := by
    norm_num [Inside, Contains, cell]
    and_intros <;> linarith
  have hd : 0 < 120*ρ*(7-5*ρ) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hp := checked_nonneg (cell := cell) (by decide +kernel) hi hd pilot_check x
  rw [table_eval, Replay.shifted_homogeneous] at hp
  push_cast at hp
  linarith only [hp]

theorem missing_sign : Sparse.shifted rows.tail (10^17) 0 0 1 1 ≠ table 0 0 1 1 := by
  decide +kernel

theorem wrong_shift : Sparse.shifted rows (10^17 + 1) 0 0 0 0 ≠ table 0 0 0 0 := by
  decide +kernel

private def transposeMixed (r : Row) : Row :=
  match r.direction with
  | .mixed v => ⟨r.weight, .mixed (fun i => v i.swap)⟩
  | _ => r

/-- Swapping the two mixed factors makes the lower-corner form negative. -/
theorem transposed_corner :
    let a := coeff cell (Sparse.shifted (rows.map transposeMixed) (10^17)) 0 0
    let v : Fin 8 → ℤ := ![62, -4, -29, 8, 72, -7, -6, 1]
    (∑ i, ∑ j, a (min i j) (max i j) * v i * v j) < 0 := by
  decide +kernel

end Pilot
end Mhd.RankOneKypMomentCover
