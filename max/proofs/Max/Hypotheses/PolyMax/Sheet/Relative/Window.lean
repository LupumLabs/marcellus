import Max.Hypotheses.PolyMax.Bidegree.Truncated.Window.Tail
import Max.Hypotheses.PolyMax.Sheet.Relative.Budget

/-! # Truncated dimensions relative to the full two-block budget

The cubic terms cancel at twice the truncated dimension. The remaining
cost grows linearly with the order of the multiplier, uniformly in that
order and including the single-site case.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Relative

open Bidegree.Truncated

set_option autoImplicit false

variable {n : ℕ}

/-- Integer estimate retaining the separate central and boundary terms. -/
theorem window_budget_sharp (j : Fin n) (k : ℕ) :
    32 * window (n-1) k ≤ 16 * Bidegree.budget (degrees j) 4 +
      2^n * ((210*(n.sqrt+1) + 3456)*n^2 + 14112*n + 32864 +
        (120*(n.sqrt+1) + 3888)*n^2*k) := by
  have pos : 0 < n := j.pos
  have bound := window_le (n-1) k
  rw [Nat.sub_add_cancel pos, envelope] at bound
  have full := budget_eq_add j
  rw [pow_succ] at full
  linarith only [bound, full, Nat.mul_le_mul_left (2^n) (show 2 ≤ 9*n by omega)]

private theorem uniform_error (k : ℕ) (pos : 0 < n) :
    (210*(n.sqrt+1) + 3456)*n^2 + 14112*n + 32864 +
      (120*(n.sqrt+1) + 3888)*n^2*k ≤ 25600*n^2*(n.sqrt+1)*(k+1) := by
  have lower := Nat.sqrt_pos.mpr pos
  have sq : n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_left n pos
  have start : 210*(n.sqrt+1) + 3456 + 14112 + 32864 ≤ 25600*(n.sqrt+1) := by omega
  have step : 120*(n.sqrt+1) + 3888 ≤ 25600*(n.sqrt+1) := by omega
  linarith only [Nat.mul_le_mul_right (n^2) start, Nat.mul_le_mul_right (n^2*k) step, sq, pos]

/-- Scale-free estimate for arbitrary multiplier order. -/
theorem window_budget (j : Fin n) (k : ℕ) :
    2 * window (n-1) k ≤ Bidegree.budget (degrees j) 4 +
      1600 * 2^n * n^2 * (n.sqrt+1) * (k+1) := by
  linarith only [window_budget_sharp j k, Nat.mul_le_mul_left (2^n) (uniform_error k j.pos)]

end Max.Hypotheses.PolyMax.Sheet.Relative
