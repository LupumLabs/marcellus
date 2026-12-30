import Max.Hypotheses.PolyMax.Height.Dependence.Simplex.Basic

/-! # Explicit parameters for the integer grid -/

namespace Max.Hypotheses.PolyMax.Height

set_option autoImplicit false

/-- A denominator large enough for sampling in `m` variables with degree
at most `d` and coefficient weight at most `2 ^ b`. -/
def gridSize (m d b : ℕ) : ℕ :=
  m * d * 2 ^ b * 2 ^ ((b + d + 8) * radius (m + 1) d ^ 2) + 1

namespace Size

/-- Degree budget of the discriminant with boundary and signed-mass factors. -/
def D (n : ℕ) : ℕ :=
  2 * (4*n * Dependence.Simplex.side (4*n) (10*n)) + n * n + 9 * n + 1 + 2 ^ n

/-- Binary exponent for its coefficient weight. -/
def B (n : ℕ) : ℕ :=
  (64 * n ^ 3 + 8) * Dependence.Simplex.width (4 * n) (10 * n) ^ 2 + n * n + 5 * n + n * 2 ^ n

end Size
end Max.Hypotheses.PolyMax.Height
