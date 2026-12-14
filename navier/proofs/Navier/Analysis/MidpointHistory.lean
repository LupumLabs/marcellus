import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! A finite sum of midpoint stage energies with an exact terminal residual. -/

namespace Navier.Analysis.Relaxation

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If R inverts I + tA, this is the midpoint step of length 2t for -A. -/
def step (R : E →L[ℝ] E) : E →L[ℝ] E := (2 : ℝ) • R - 1

/-- Reading the stages with R on the right requires only a left inverse. -/
def history (R : E →L[ℝ] E) (n : ℕ) : E →L[ℝ] E :=
  ∑ j ∈ Finset.range n, adjoint (step R ^ j * R) * (step R ^ j * R)

theorem history_pair (R : E →L[ℝ] E) (n : ℕ) (x y : E) :
    ⟪history R n x, y⟫_ℝ =
      ∑ j ∈ Finset.range n, ⟪(step R ^ j) (R x), (step R ^ j) (R y)⟫_ℝ := by
  simp only [history, sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact adjoint_inner_left (step R ^ j * R) y ((step R ^ j * R) x)

theorem history_selfAdjoint (R : E →L[ℝ] E) (n : ℕ) :
    IsSelfAdjoint (history R n) := by
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff]
  intro x y
  rw [history_pair, real_inner_comm _ x, history_pair]
  exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

/-- One telescoping identity replaces the two-time Gramian. -/
theorem history_balance {R : E →L[ℝ] E} {t : ℝ} (n : ℕ) (x y : E)
    (solve : R (x + t • y) = x) :
    4 * t * ⟪history R n x, y⟫_ℝ = ‖x‖ ^ 2 - ‖(step R ^ n) x‖ ^ 2 := by
  have next : R (x - t • y) = step R x := by
    rw [show x - t • y = (2 : ℝ) • x - (x + t • y) by module,
      map_sub, map_smul, solve]
    rfl
  rw [history_pair, Finset.mul_sum]
  have h (j : ℕ) :
      4 * t * ⟪(step R ^ j) (R x), (step R ^ j) (R y)⟫_ℝ =
      ‖(step R ^ j) x‖ ^ 2 - ‖(step R ^ (j + 1)) x‖ ^ 2 := by
    rw [pow_succ]
    change _ = ‖(step R ^ j) x‖ ^ 2 - ‖(step R ^ j) (step R x)‖ ^ 2
    rw [← next]
    conv => rhs; lhs; rw [← solve]
    simp only [map_add, map_sub, map_smul, norm_add_sq_real, norm_sub_sq_real,
      real_inner_smul_right]
    ring
  simp_rw [h]
  rw [Finset.sum_range_sub', pow_zero]
  rfl

theorem history_bounds (R : E →L[ℝ] E) (n : ℕ) (hn : 0 < n) (x : E) :
    ‖R x‖ ^ 2 ≤ ⟪history R n x, x⟫_ℝ ∧
    ⟪history R n x, x⟫_ℝ ≤
      (∑ j ∈ Finset.range n, ‖step R ^ j * R‖ ^ 2) * ‖x‖ ^ 2 := by
  simp only [history_pair, real_inner_self_eq_norm_sq, Finset.sum_mul]
  constructor
  · have low := Finset.single_le_sum
      (f := fun j => ‖(step R ^ j) (R x)‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr hn)
    rw [pow_zero] at low
    exact low
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((step R ^ j * R).le_opNorm x) 2

end
end Navier.Analysis.Relaxation

/-- info: 'Navier.Analysis.Relaxation.history_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.history_pair

/-- info: 'Navier.Analysis.Relaxation.history_selfAdjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.history_selfAdjoint

/-- info: 'Navier.Analysis.Relaxation.history_balance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.history_balance

/-- info: 'Navier.Analysis.Relaxation.history_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Relaxation.history_bounds
