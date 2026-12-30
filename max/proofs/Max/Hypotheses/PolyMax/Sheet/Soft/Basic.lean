import Max.Hypotheses.PolyMax.Basic

/-! # A softened Coulomb field with a distinguished site

The correction vanishes quadratically at the anchor. This preserves the
pole-scale limit even there. At infinity it produces one additional simple
zero when the total charge is nonzero.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Soft

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- Squared distance with softening parameter t. -/
def square (p : Fin n → Space) (t : ℝ) (x : Space) (i : Fin n) :=
  dist x (p i) ^ 2 + t ^ 2

/-- The denominator of the correction uses the distinguished site j. -/
def soft (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (t : ℝ) (x : Space) : Space :=
  (∑ i, (q i / (Real.sqrt (square p t x i)) ^ 3) • (x - p i)) -
    (t * ‖x - p j‖ ^ 2 / (Real.sqrt (square p t x j)) ^ 3) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

theorem square_pos (p : Fin n → Space) {t : ℝ} (ht : t ≠ 0) (x : Space) (i : Fin n) :
    0 < square p t x i := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ht)

theorem soft_zero (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) :
    soft p q j 0 = field p q := by
  ext x
  simp [soft, square, Real.sqrt_sq dist_nonneg, field, weight]

end
end Max.Hypotheses.PolyMax.Sheet.Soft
