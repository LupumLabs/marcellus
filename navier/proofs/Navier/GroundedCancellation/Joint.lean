import Navier.GroundedCancellation.Certificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The returned four-node weighted path and its one-parameter threshold.
The original-row equations identify a joint error direction on this fixed
passive graph. Interval arithmetic along that direction preserves the decision. -/

namespace Navier.GroundedCancellation.Joint

open LocalVelocity ProbeImpedance
open scoped BigOperators

noncomputable section

private def vector {α : Type} (values : List α) : Fin values.length → α := values.get

private theorem noHead {α : Type} (v : α) : none ≠ some v := (Option.some_ne_none v).symm

private theorem sum_seven (f : Fin 7 → ℝ) :
    (∑ e, f e) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private def graph : GroundedGraph (Fin 4) (Fin 7) where
  tail := vector [0, 1, 2, 0, 1, 2, 3]
  head := vector [some 1, some 2, some 3, none, none, none, none]
  conductance := vector [1, 1, 1, 1799 / 2201, 555301 / 500000, 489898 / 505051, 505051 / 500000]
  conductance_pos e := by fin_cases e <;> norm_num [vector, List.get]

private def solved : Fin 4 → ℝ := vector [2201 / 2000, 1, 505051 / 500000, 1]
private def trial : Fin 4 → ℝ := vector [11 / 10, 1, 505001 / 500000, 1]
private def direction : Fin 4 → ℝ := vector [1, 0, 1 / 5, 0]

/-- The four original rows hold with unit forcing, and the residual of the
trial is exactly `1/2000` times the original action on the joint direction. -/
theorem path_joint_residual :
    graph.apply solved = (fun _ => 1) ∧
    (fun v => 1 - graph.apply trial v) = fun v => (1 / 2000) * graph.apply direction v := by
  have solves : graph.apply solved = (fun _ => 1) := by
    funext v
    simp only [GroundedGraph.apply, GroundedGraph.divergence, sum_seven]
    fin_cases v <;>
      norm_num [graph, solved, GroundedGraph.incidence, GroundedGraph.ohmicCurrent,
        GroundedGraph.drop, vector, List.get, Fin.ext_iff] <;> norm_num [noHead]
  have e : (fun v => solved v - trial v) = combine (1 / 2000) 0 direction direction := by
    funext v
    fin_cases v <;> norm_num [solved, trial, combine, direction, vector, List.get]
  refine ⟨solves, ?_⟩
  calc
    _ = fun v => graph.apply solved v - graph.apply trial v := by
      funext v
      rw [congrFun solves v]
    _ = _ := by
      rw [← graph.apply_sub, e, apply_combine]
      funext v
      simp [combine]

/-- The two protected drops on the fixed weighted path have the supplied joint error. -/
theorem path_joint_observation :
    solved 0 - solved 1 = (1 / 10) + 1 / 2000 ∧
    solved 2 - solved 3 = (5001 / 500000) + (1 / 2000) / 5 ∧
    (solved 2 - solved 3) - (solved 0 - solved 1) ^ 2 = 7 / 4000000 := by
  norm_num [solved, vector, List.get]

/-- The whole joint enclosure gives a strict quadratic sign and the
scale-qualified upper bound, even with the exact parameter hidden. -/
theorem joint_threshold (θ : ℝ) (range : |θ| ≤ 1 / 1000) :
    let q₁ := (1 / 10 : ℝ) + θ
    let q₂ := (5001 / 500000 : ℝ) + θ / 5
    1 / 1000000 ≤ q₂ - q₁ ^ 2 ∧ q₂ - q₁ ^ 2 ≤ 1 / 500000 ∧
    q₁ ^ 2 ≤ q₂ ∧ q₂ ≤ (1001 / 1000) * q₁ ^ 2 := by
  intro q₁ q₂
  have θsq : θ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
    apply sq_le_sq.mpr
    rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
  have gap : q₂ - q₁ ^ 2 = 1 / 500000 - θ ^ 2 := by dsimp only [q₁, q₂]; ring
  have qlo : (99 / 1000 : ℝ) ≤ q₁ := by
    dsimp only [q₁]
    linarith [(abs_le.mp range).1]
  have qsq : (99 / 1000 : ℝ) ^ 2 ≤ q₁ ^ 2 := by
    apply sq_le_sq.mpr
    rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 99 / 1000),
      abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 99 / 1000).trans qlo)]
  refine ⟨by linarith, by linarith [sq_nonneg θ], by linarith, ?_⟩
  linarith [sq_nonneg θ]

/-- The given marginal intervals enclose every parameter value of the joint family. -/
theorem joint_mem_marginals (θ : ℝ) (range : |θ| ≤ 1 / 1000) :
    let q₁ := (1 / 10 : ℝ) + θ
    let q₂ := (5001 / 500000 : ℝ) + θ / 5
    99 / 1000 ≤ q₁ ∧ q₁ ≤ 101 / 1000 ∧ 4901 / 500000 ≤ q₂ ∧ q₂ ≤ 5101 / 500000 := by
  intro q₁ q₂
  obtain ⟨lo, hi⟩ := abs_le.mp range
  dsimp only [q₁, q₂]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The Cartesian product of the marginals permits a negative quadratic threshold. -/
theorem marginals_admit_negative :
    ∃ q₁ q₂ : ℝ, 99 / 1000 ≤ q₁ ∧ q₁ ≤ 101 / 1000 ∧
      4901 / 500000 ≤ q₂ ∧ q₂ ≤ 5101 / 500000 ∧ q₂ - q₁ ^ 2 = -399 / 1000000 := by
  exact ⟨101 / 1000, 4901 / 500000, by norm_num⟩

/-- The opposite corner of those marginals permits a positive threshold. -/
theorem marginals_admit_positive :
    ∃ q₁ q₂ : ℝ, 99 / 1000 ≤ q₁ ∧ q₁ ≤ 101 / 1000 ∧
      4901 / 500000 ≤ q₂ ∧ q₂ ≤ 5101 / 500000 ∧ q₂ - q₁ ^ 2 = 401 / 1000000 := by
  exact ⟨99 / 1000, 5101 / 500000, by norm_num⟩

end

end Navier.GroundedCancellation.Joint
