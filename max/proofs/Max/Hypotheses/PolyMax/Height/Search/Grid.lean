import Max.Hypotheses.PolyMax.Height.Peak
import Max.Hypotheses.PolyMax.Height.Gap

/-! # Exact zero testing by a finite mesh

Rounding a zero changes the value by less than the lower bound
for a strictly positive polynomial on the cube.
-/

namespace Max.Hypotheses.PolyMax.Height.Search

open Sampling

set_option autoImplicit false

variable {σ : Type} [Fintype σ] {P : Poly σ} {d b : ℕ}

def precision (m d b : ℕ) : ℕ := (b+d+8) * radius (m+1) d ^ 2

theorem reachable (deg : P.totalDegree ≤ d) (size : weight P ≤ 2^b)
    {x : σ → ℝ} (inside : ‖x‖ ≤ 1) (zero : value P x = 0) :
    let N := gridSize (Fintype.card σ) d b
    ∃ u : σ → ℤ, (∀ i, (u i).natAbs ≤ N) ∧
      (2:ℝ)^precision (Fintype.card σ) d b * value P (grid u N) < 1 := by
  classical
  let N := gridSize (Fintype.card σ) d b
  obtain ⟨u,small,within,near⟩ := grid_near inside (gridSize_pos _ d b)
  refine ⟨u,small,lt_of_not_ge fun bad => ?_⟩
  let D := Metric.closedBall (0 : σ → ℝ) 1
  let B : ℝ := ((d*2^b : ℕ) : ℝ)
  have bd (y) (hy : y ∈ D) : ‖fderiv ℝ (value P) y‖ ≤ (Fintype.card σ : ℝ) * B := by
    refine norm_le_of_entries (by unfold B; positivity) fun i => ?_
    exact (abs_fderiv_value_single_le P (by simpa [D,Metric.mem_closedBall] using hy) i).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul deg size))
  have hx : x ∈ D := by simpa [D,Metric.mem_closedBall] using inside
  have hg : grid u N ∈ D := by simpa [D,Metric.mem_closedBall] using within
  have cv : Convex ℝ D := convex_closedBall _ _
  have le := cv.norm_image_sub_le_of_norm_fderiv_le
    (f := value P) (fun y _ => differentiable_value P y) bd hx hg
  rw [zero,sub_zero,Real.norm_eq_abs] at le
  apply (gridSize_room (m := Fintype.card σ) (d := d) (b := b) bad).not_ge
  rw [← mul_one_div]
  exact ((le_abs_self _).trans le).trans
    (mul_le_mul_of_nonneg_left near (by unfold B; positivity))

theorem grid_inside {u : σ → ℤ} {N : ℕ} (hn : 0 < N) (small : ∀ i, (u i).natAbs ≤ N) :
    ‖grid u N‖ ≤ 1 := by
  have pos : (0 : ℝ) < N := by exact_mod_cast hn
  refine cube.mpr fun i => ?_
  rw [grid,abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul]
  have h : |u i| ≤ (N : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast small i
  exact_mod_cast h

end Max.Hypotheses.PolyMax.Height.Search
