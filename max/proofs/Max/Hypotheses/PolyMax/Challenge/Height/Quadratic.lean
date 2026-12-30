import Max.Hypotheses.PolyMax.Height.Quadratic

/-! # The common height budget of the Maxwell chambers

The box search and all spectrum representatives use one computable
denominator. Both the coefficient budget and the sampling denominator
are bounded by their earlier values.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Chamber

open Height

set_option autoImplicit false

/-- The interpolated determinant sets the grid spacing. -/
def budget (n : ℕ) := Quadratic.denominator (4*n) (Size.D n) (Size.B n)

theorem budget_pos (n : ℕ) : 0 < budget n := Quadratic.denominator_pos ..

theorem budget_le_grid (n : ℕ) : budget n ≤ gridSize (4*n) (Size.D n) (Size.B n) :=
  Quadratic.denominator_le_grid ..

/-- Comparison with the previous grid, including the old coefficient estimate. -/
theorem budget_le_original (n : ℕ) :
    budget n ≤ gridSize (4*n) (Size.D n)
      ((64*n^3+8) * radius (4*n) (10*n)^2 + n*n + 5*n + n*2^n) := by
  refine (budget_le_grid n).trans (gridSize_mono le_rfl le_rfl ?_)
  unfold Size.B
  have h := Nat.mul_le_mul_left (64*n^3+8)
    (Nat.pow_le_pow_left (Dependence.Simplex.width_le (4*n) (10*n)) 2)
  omega

variable {n : ℕ}

theorem budget_quadratic (hn : 0 < n) : budget n ≤ 2^(2^(500*n^2)) := Quadratic.bound hn

theorem budget_cubic (hn : 0 < n) : budget n ≤ 2^(2^(2000*n^3)) :=
  (budget_le_grid n).trans (Size.bound_cubic hn)

theorem budget_log (hn : 0 < n) :
    budget n ≤ 2^(2^(7700 * n^4 * (Nat.clog 2 n + 1))) :=
  (budget_le_grid n).trans (Size.bound_log hn)

theorem budget_le (hn : 0 < n) : budget n ≤ 2^(2^(7700 * n^5)) :=
  (budget_le_grid n).trans (Size.bound hn)

end Max.Hypotheses.PolyMax.Challenge.Chamber
