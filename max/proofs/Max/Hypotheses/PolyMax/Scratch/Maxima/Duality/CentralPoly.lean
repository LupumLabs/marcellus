import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PackedBox

/-! # A candidate separator with two symmetric contacts

Write h = r² for the contact parameter, u for its first angular coordinate,
and z = k² for the test parameter. The second coordinate v satisfies v² = 1-u².
Both matrices use coefficients a, rv b, c. The two linear coefficients in the
compact expression are L and rv N. The free choices L,N are fixed first, then
the equations of zero value and zero angular and radial derivatives at the
contact give a,b,c by polynomial division. For positivity we add a multiple
of the angular constraint with multiplier shift.

These definitions can be evaluated either as real polynomials or as syntax
for kernel checking. No polynomial positivity or contact is assumed here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.CentralPoly

set_option autoImplicit false

variable {α : Type} [Add α] [Sub α] [Mul α] [Neg α] [Pow α ℕ] [∀ n, OfNat α n]

/-- Even diagonal weight. -/
def even (z : α) := 1 + 10 * z + 5 * z ^ 2

/-- Odd mixed weight after removing k. -/
def odd (z : α) := 5 + 10 * z + z ^ 2

/-- Even linear weight. -/
def lin (z : α) := (1 + 3 * z) * (1 - z)

/-- Odd linear weight after removing k. -/
def cross (z : α) := (3 + z) * (1 - z)

/-- Constant term weight. -/
def flat (z : α) := (1 - z) ^ 2

/-- Factor in the determinant of the three contact equations. -/
def H (h u : α) :=
  5 * h ^ 4 * u ^ 2 + 5 * h ^ 3 - 30 * h ^ 2 * u ^ 2 + 53 * h ^ 2 +
    40 * h * u ^ 2 + 55 * h - 15 * u ^ 2 + 15

/-- First linear coefficient including the diagonal contribution. -/
def L (h u : α) :=
  4 * H h u * (2 * h * odd h * (h + 3) * (1 - u ^ 2))

/-- Second linear coefficient including the mixed contribution, divided by rv. -/
def N (h u : α) :=
  4 * H h u * (4 * (5 * h + 3) * (1 - h) -
    (4 * h ^ 3 + 68 * h ^ 2 + 44 * h + 12 + h * (1 - h) ^ 3) * u)

/-- Common fourth- and fifth-order angular coefficients of the two diagonals. -/
def high (h u : α) :=
  u ^ 4 * (-120 + 260 * h + 340 * h ^ 2 - 1420 * h ^ 3 + 1300 * h ^ 4 -
    180 * h ^ 5 - 260 * h ^ 6 + 60 * h ^ 7 + 20 * h ^ 8) +
  u ^ 5 * (-30 + 185 * h - 460 * h ^ 2 + 560 * h ^ 3 - 280 * h ^ 4 -
    70 * h ^ 5 + 140 * h ^ 6 - 40 * h ^ 7 - 10 * h ^ 8 + 5 * h ^ 9)

/-- First diagonal coefficient. -/
def a (h u : α) :=
  180 + 2100 * h + 10116 * h ^ 2 + 22468 * h ^ 3 + 22300 * h ^ 4 +
    7964 * h ^ 5 + 428 * h ^ 6 - 20 * h ^ 7 +
  u * (-330 - 1655 * h - 1276 * h ^ 2 + 2656 * h ^ 3 + 3296 * h ^ 4 + 234 * h ^ 5 -
    2340 * h ^ 6 - 600 * h ^ 7 + 10 * h ^ 8 + 5 * h ^ 9) +
  u ^ 2 * (-60 - 2360 * h - 10456 * h ^ 2 - 21048 * h ^ 3 - 23600 * h ^ 4 -
    7784 * h ^ 5 - 168 * h ^ 6 - 40 * h ^ 7 - 20 * h ^ 8) +
  u ^ 3 * (360 + 1470 * h + 1736 * h ^ 2 - 3216 * h ^ 3 - 3016 * h ^ 4 -
    164 * h ^ 5 + 2200 * h ^ 6 + 640 * h ^ 7 - 10 * h ^ 9) +
  high h u

/-- Mixed coefficient divided by rv. -/
def b (h u : α) :=
  360 + 2160 * h + 3512 * h ^ 2 - 352 * h ^ 3 - 4008 * h ^ 4 -
    1552 * h ^ 5 - 120 * h ^ 6 +
  u * (-720 - 5040 * h - 16672 * h ^ 2 - 25184 * h ^ 3 - 15120 * h ^ 4 - 2800 * h ^ 5) +
  u ^ 2 * (360 + 2880 * h + 1460 * h ^ 2 - 7656 * h ^ 3 - 1460 * h ^ 4 +
    3408 * h ^ 5 + 1068 * h ^ 6 - 40 * h ^ 7 - 20 * h ^ 8)

/-- Second diagonal coefficient. -/
def c (h u : α) :=
  180 + 660 * h + 36 * h ^ 2 - 1660 * h ^ 3 - 420 * h ^ 4 +
    1276 * h ^ 5 - 52 * h ^ 6 - 20 * h ^ 7 +
  u * (-330 - 2015 * h - 5656 * h ^ 2 - 5076 * h ^ 3 + 4804 * h ^ 4 +
    7366 * h ^ 5 + 1064 * h ^ 6 - 148 * h ^ 7 - 10 * h ^ 8 + h ^ 9) +
  u ^ 2 * (-60 + 2680 * h + 9704 * h ^ 2 + 22072 * h ^ 3 + 23760 * h ^ 4 +
    6440 * h ^ 5 + 920 * h ^ 6 + 40 * h ^ 7 - 20 * h ^ 8) +
  u ^ 3 * (360 - 1770 * h - 3964 * h ^ 2 + 1844 * h ^ 3 + 11604 * h ^ 4 -
    5744 * h ^ 5 - 2708 * h ^ 6 + 300 * h ^ 7 + 84 * h ^ 8 - 6 * h ^ 9) +
  high h u

/-- Interpolating correction for the prescribed multiplier at z = h. -/
def q (h u : α) :=
  -4 * (h - 1) ^ 3 * (h + 3) * (u - 1) * (u + 1) *
    (h ^ 2 * u + h * u + 2 * h - 2 * u + 2) * H h u

/-- Multiplier of the unit-circle equation. -/
def shift (h u z : α) :=
  flat z * (L h u - a h u) + z * q h u +
  z * (z - h) * (-48 * h * H h u * u * (1 - u ^ 2) * (1 - h) ^ 2 * (1 - z))

/-- Shifted first diagonal. -/
def X (h u z : α) := even z * a h u + shift h u z

/-- Shifted second diagonal. -/
def Y (h u z : α) := even z * c h u + shift h u z

/-- Shifted last diagonal. -/
def F (h u z : α) := (2 * L h u - a h u) * flat z - shift h u z

/-- Mixed angle coefficient divided by krv. -/
def Z (h u z : α) := odd z * b h u

/-- Negative first linear coefficient. -/
def U (h u z : α) := lin z * L h u

/-- Negative second linear coefficient divided by krv. -/
def V (h u z : α) := cross z * N h u

/-- Square of the common off-diagonal factor. -/
def scale (h u z : α) := h * z * (1 - u ^ 2)

/-- Schur pivot of the shifted matrix. -/
def pivot (h u z : α) :=
  F h u z * (X h u z + Y h u z) - U h u z ^ 2 - scale h u z * V h u z ^ 2

/-- Determinant of the shifted matrix. -/
def det (h u z : α) :=
  (X h u z * Y h u z - scale h u z * Z h u z ^ 2) * F h u z -
    (Y h u z * U h u z ^ 2 - 2 * scale h u z * Z h u z * U h u z * V h u z +
      X h u z * scale h u z * V h u z ^ 2)

end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.CentralPoly
