import Max.Hypotheses.PolyMax.Sheet.Packing.Metric

/-! # Positive rational weights at the reference sites -/

namespace Max.Hypotheses.PolyMax.Sheet.Packing

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space} {t : ℝ} {j : Fin n} {a : Fin n → ℝ}

/-- The anchor has no scale factor. Other reference sites receive a factor
from their insertion scales a in a greedy ordering. -/
def weight (p : Fin n → Space) (j : Fin n) (a : Fin n → ℝ) (t : ℝ) (x : Space) (i : Fin n) :=
  (1 / Soft.square p t x i ^ 8) *
    (if i = j then 1 else (a i ^ 2 / (Soft.square p t x i + a i ^ 2)) ^ 2)

theorem weight_nonneg (i : Fin n) : 0 ≤ weight p j a t x i := by
  unfold weight
  split <;> positivity

theorem weight_pos (ht : 0 < t) (i : Fin n) (ha : i ≠ j → 0 < a i) :
    0 < weight p j a t x i := by
  have := Soft.square_pos p ht.ne' x i
  unfold weight
  split
  · positivity
  · rename_i ne
    have := ha ne
    positivity

end
end Max.Hypotheses.PolyMax.Sheet.Packing
