import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PackedExpr

/-! # Curvature polynomials for the observation segment

Write r for the ratio of a marked point between the observations, and t for
the variable source ratio. The scalar majorant is a sum of squares divided
by positive cubics. These polynomials encode the curvature with respect to
the fifth power of t. The real differential interpretation is proved separately.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentPoly

set_option autoImplicit false

/-- Value and first two derivatives with respect to t. -/
structure Triple (α : Type) where
  val : α
  d : α
  e : α

variable {α : Type} [Add α] [Sub α] [Mul α] [Neg α] [Pow α ℕ] [∀ n, OfNat α n]

/-- Common denominator for the two axial weights. -/
def D (r : α) := 3 * r ^ 2 * (1 + r) ^ 2

/-- Numerator of the first axial weight. -/
def A (r : α) := 2 * r ^ 3 * (r ^ 3 + 3 * r + 2)

/-- Numerator of the second axial weight. -/
def B (r : α) := 2 * (2 * r ^ 3 + 3 * r ^ 2 + 1)

/-- Constant in the other axial factor. -/
def C (r : α) := 2 * r * (r ^ 3 + 3 * r + 2)

/-- Middle coefficient in the other axial factor. -/
def J (r : α) := 2 * (r ^ 4 + 2 * r ^ 3 + 2 * r + 1)

/-- The positive cubic after removing the double root at one. -/
def U (r t : α) : Triple α :=
  ⟨A r + 2 * D r * t + 2 * D r * t ^ 2 + B r * t ^ 3,
    2 * D r + 4 * D r * t + 3 * B r * t ^ 2, 4 * D r + 6 * B r * t⟩

/-- The positive cubic after removing the double root at r. -/
def V (r t : α) : Triple α :=
  ⟨(1 + t) * (C r + J r * t + B r * t ^ 2),
    C r + J r + 2 * (J r + B r) * t + 3 * B r * t ^ 2,
    2 * (J r + B r) + 6 * B r * t⟩

/-- Divided difference of the fourth power. -/
def G (r t : α) : Triple α :=
  ⟨t ^ 3 + r * t ^ 2 + r ^ 2 * t + r ^ 3, 3 * t ^ 2 + 2 * r * t + r ^ 2, 6 * t + 2 * r⟩

/-- Gradient term of the first square. -/
def E (r t : α) : Triple α :=
  ⟨r ^ 4 - r - (1 + r) * (t + t ^ 2 + t ^ 3),
    -((1 + r) * (1 + 2 * t + 3 * t ^ 2)), -((1 + r) * (2 + 6 * t))⟩

/-- Mixed term of the first square. -/
def F (r t : α) : Triple α :=
  ⟨(1 + r) * (r ^ 4 + t ^ 4), 4 * (1 + r) * t ^ 3, 12 * (1 + r) * t ^ 2⟩

/-- Gradient term of the second square. -/
def L (r t : α) : Triple α :=
  ⟨1 + r ^ 4 - (1 + r) * (G r t).val, -((1 + r) * (G r t).d), -((1 + r) * (G r t).e)⟩

/-- Mixed term of the second square. -/
def M (r t : α) : Triple α :=
  ⟨-((1 + r) * (1 + t) * (G r t).val),
    -((1 + r) * ((G r t).val + (1 + t) * (G r t).d)),
    -((1 + r) * (2 * (G r t).d + (1 + t) * (G r t).e))⟩

/-- Determinant of the two free angular equations. -/
def solve (r t : α) := (E r t).val * (M r t).val - (F r t).val * (L r t).val

/-- Polarization of the curvature numerator for a quotient of a square. -/
def form (t : α) (p x y : Triple α) :=
  p.val ^ 2 * (4 * (x.d * y.val + x.val * y.d) -
    t * (x.e * y.val + 2 * x.d * y.d + x.val * y.e)) +
  p.val * ((t * p.e - 4 * p.d) * x.val * y.val +
    2 * t * p.d * (x.d * y.val + x.val * y.d)) -
  2 * t * p.d ^ 2 * x.val * y.val

/-- First diagonal of the sum of curvatures. -/
def left (r t : α) :=
  form t (U r t) (E r t) (E r t) * (V r t).val ^ 3 +
  form t (V r t) (L r t) (L r t) * (U r t).val ^ 3

/-- Mixed entry. -/
def mixed (r t : α) :=
  form t (U r t) (E r t) (F r t) * (V r t).val ^ 3 +
  form t (V r t) (L r t) (M r t) * (U r t).val ^ 3

/-- Second diagonal. -/
def right (r t : α) :=
  form t (U r t) (F r t) (F r t) * (V r t).val ^ 3 +
  form t (V r t) (M r t) (M r t) * (U r t).val ^ 3

/-- Determinant of the sum. -/
def det (r t : α) := left r t * right r t - mixed r t ^ 2

end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentPoly
