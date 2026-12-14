import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.ModeCoefficients
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Eval

/-! Conversion from the compact physical Legendre coefficients to the padded five-cell
monomial layout. Each rational conversion column evaluates to its actual measured tensor mode. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate

open Matrix Finset MeasureTheory PhysicalRTk PhysicalRTk.Analytic
open RectangularSweep (Cell)
open Polynomial

def componentNumber {k : ℕ} : Component k → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The old layout uses C0, K00, K01, K10, K11. `rk` translates the sweep cell before the
tensor product is placed in one of the two components. -/
def legendreToPadded (k : ℕ) : Matrix (Fin (fieldSize five.rects.length k)) (Slot k) ℚ :=
  fun j s => match decodeField k j.val with
    | (r, c, a, b) =>
      if r = rk s.1 ∧ c = componentNumber s.2 then
        modeCoeff (degrees s.2).1 a * modeCoeff (degrees s.2).2 b
      else 0

theorem fc_conversion {k : ℕ} (s : Slot k) {r c a b : ℕ}
    (hr : r < 5) (hc : c < 2) (ha : a < k + 2) (hb : b < k + 2) :
    fc ((legendreToPadded k).col s) r c a b =
      if r = rk s.1 ∧ c = componentNumber s.2 then
        modeCoeff (degrees s.2).1 a * modeCoeff (degrees s.2).2 b else 0 := by
  simp [fc, hr, hc, ha, hb, legendreToPadded, decodeField_encode]

private theorem rk_injective : Function.Injective rk := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private theorem degree_bounds {k : ℕ} (d : Component k) :
    (degrees d).1 < k + 2 ∧ (degrees d).2 < k + 2 := by
  rcases d with ⟨i, j⟩ | ⟨i, j⟩ <;> simp only [degrees] <;> omega

private theorem fieldPoly_conversion {k : ℕ} (s : Slot k) (i : Cell) (c : ℕ) (hc : c < 2)
    (x y : ℝ) : fieldPoly k ((legendreToPadded k).col s) (rk i) c x y =
      if i = s.1 ∧ c = componentNumber s.2 then
        mode (degrees s.2).1 x * mode (degrees s.2).2 y else 0 := by
  have hterm (a : ℕ) (ha : a ∈ range (k + 2)) (b : ℕ) (hb : b ∈ range (k + 2)) :=
    fc_conversion s (rk_lt i) hc (mem_range.mp ha) (mem_range.mp hb)
  unfold fieldPoly
  by_cases h : i = s.1 ∧ c = componentNumber s.2
  · rw [if_pos h, mode_eq_sum _ _ (degree_bounds s.2).1, mode_eq_sum _ _ (degree_bounds s.2).2,
      Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [hterm a ha b hb, if_pos ⟨congrArg rk h.1, h.2⟩, Rat.cast_mul]
    ring
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    rw [hterm a ha b hb, if_neg (fun hh => h ⟨rk_injective hh.1, hh.2⟩)]
    simp

/-- Equality in the five-cell broken L² space for every rational basis column. -/
theorem evalRTk_column (k : ℕ) (s : Slot k) :
    evalRTk k ((legendreToPadded k).col s) = basisField s := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  by_cases hi : i = s.1
  · subst i
    filter_upwards [evalRTk_ae k ((legendreToPadded k).col s) s.1, basisField_on_cell s] with z h g
    rw [h, g]
    unfold cellField
    rw [fieldPoly_conversion _ _ 0 (by decide), fieldPoly_conversion _ _ 1 (by decide)]
    rcases s with ⟨c, ⟨i, j⟩ | ⟨i, j⟩⟩ <;>
      apply Complex.ext <;> simp [componentNumber, componentAxis, cellMode, locX, locY]
  · rw [basisField_off_cell s hi]
    filter_upwards [evalRTk_ae k ((legendreToPadded k).col s) i,
      Lp.coeFn_zero ℂ 2 (volume.restrict (RectangularSweep.Reflection.square i).cell)] with z h g
    rw [h, g]
    unfold cellField
    rw [fieldPoly_conversion _ _ 0 (by decide), fieldPoly_conversion _ _ 1 (by decide)]
    simp [hi]
    rfl

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate
