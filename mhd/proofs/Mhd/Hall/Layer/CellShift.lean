import Mhd.Hall.Layer.CellGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Translations on the physical circuit

Integrating the velocity energy over a moving window charges its width
times one period of energy. The argument uses only a continuous primitive.
-/

namespace Mhd.HallLayer.Cell.PeriodicH1

open MeasureTheory

variable {L d : ℝ} {f v : ℝ → ℂ}

private theorem integral_shift_difference {F : ℝ → ℝ} (hF : Continuous F) (L d : ℝ) :
    (∫ x in (0 : ℝ)..L, F (x + d) - F x) =
      ∫ x in (0 : ℝ)..d, F (x + L) - F x := by
  have hc (s : ℝ) : Continuous (fun x ↦ F (x + s)) := hF.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_sub ((hc d).intervalIntegrable _ _) (hF.intervalIntegrable _ _),
    intervalIntegral.integral_sub ((hc L).intervalIntegrable _ _) (hF.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right,
    zero_add, zero_add, add_comm L d, intervalIntegral.integral_interval_sub_interval_comm'
      (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]

/-- In particular, taking d = ε / 2 costs at most half a cell in the L² norm. -/
theorem shift_le (h : PeriodicH1 L f v) (hL : 0 ≤ L) (hd : 0 ≤ d) :
    (∫ x in (0 : ℝ)..L, ‖f (x + d) - f x‖ ^ 2) ≤
      d ^ 2 * ∫ x in (0 : ℝ)..L, ‖v x‖ ^ 2 := by
  let F (x : ℝ) := ∫ t in (0 : ℝ)..x, ‖v t‖ ^ 2
  have hF : Continuous F := intervalIntegral.continuous_primitive h.square 0
  have hp : Function.Periodic (fun x ↦ ‖v x‖ ^ 2) L := fun x ↦ by dsimp; rw [h.velocity x]
  have hperiod (x : ℝ) : F (x + L) - F x = F L := by
    unfold F
    rw [hp.intervalIntegral_add_eq_add 0 x h.square, zero_add, add_sub_cancel_left]
  have hi : Continuous (fun x ↦ ‖f (x + d) - f x‖ ^ 2) :=
    ((h.continuous.comp (continuous_id.add continuous_const)).sub h.continuous).norm.pow _
  have hj : Continuous (fun x ↦ F (x + d) - F x) :=
    (hF.comp (continuous_id.add continuous_const)).sub hF
  calc
    _ ≤ ∫ x in (0 : ℝ)..L, d * (F (x + d) - F x) := by
      refine intervalIntegral.integral_mono hL (hi.intervalIntegrable _ _)
        ((hj.intervalIntegrable _ _).const_mul _) fun x ↦ ?_
      have hx := h.increment_le (le_add_of_nonneg_right hd : x ≤ x + d)
      rw [add_sub_cancel_left] at hx
      unfold F
      rw [intervalIntegral.integral_interval_sub_left (h.square _ _) (h.square _ _)]
      exact hx
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_shift_difference hF]
      simp_rw [hperiod]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc, ← sq]

theorem shift_back_le (h : PeriodicH1 L f v) (hL : 0 ≤ L) (hd : 0 ≤ d) :
    (∫ x in (0 : ℝ)..L, ‖f x - f (x - d)‖ ^ 2) ≤
      d ^ 2 * ∫ x in (0 : ℝ)..L, ‖v x‖ ^ 2 := by
  let g (x : ℝ) := ‖f (x + d) - f x‖ ^ 2
  have hp : Function.Periodic g L := by
    intro x
    unfold g
    rw [add_right_comm x L d, h.periodic, h.periodic]
  calc
    _ = ∫ x in (0 : ℝ)..L, g (x - d) := by simp only [g, sub_add_cancel]
    _ = ∫ x in (0 : ℝ)..L, g x := by
      rw [intervalIntegral.integral_comp_sub_right, show L - d = 0 - d + L by ring,
        hp.intervalIntegral_add_eq _ 0, zero_add]
    _ ≤ _ := h.shift_le hL hd

end Mhd.HallLayer.Cell.PeriodicH1
