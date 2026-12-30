import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentPoly

/-! # Coupling the two axial squares

The new mixed entry is chosen so the remaining transverse term is
a positive combination of 1 + t⁵ and t² + t³, for every marked ratio r.
The determinant and curvature expressions below only involve polynomials.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanPoly

open SegmentPoly

set_option autoImplicit false

variable {α : Type} [Add α] [Sub α] [Mul α] [Neg α] [Pow α ℕ] [∀ n, OfNat α n]

def plus (x y : Triple α) : Triple α := ⟨x.val + y.val,x.d + y.d,x.e + y.e⟩

def scale (a : α) (x : Triple α) : Triple α := ⟨a * x.val,a * x.d,a * x.e⟩

def prod (x y : Triple α) : Triple α :=
  ⟨x.val * y.val, x.d * y.val + x.val * y.d, x.e * y.val + 2 * x.d * y.d + x.val * y.e⟩

def T (r : α) := 1 + r + r ^ 2

def H (r : α) := r ^ 3 * (r ^ 2 + 4 * r + 1)

def K (r : α) := 2 * (1 + r) * (r ^ 4 + 4 * r ^ 2 + 1)

def X (r t : α) := scale (T r) (U r t)

def Y (r t : α) := scale (T r) (V r t)

def Z (r t : α) : Triple α :=
  scale (K r) ⟨(1 + t) * (t ^ 2 + r * t + r ^ 2),
    3 * t ^ 2 + 2 * (1 + r) * t + r + r ^ 2, 6 * t + 2 * (1 + r)⟩

/-- Determinant of the positive axial block. The actual mixed term is −Z. -/
def Q (r t : α) :=
  plus (prod (X r t) (Y r t)) (scale (-1) (prod (Z r t) (Z r t)))

/-- Polarized numerator of the transverse rational cost. -/
def N (r t : α) (x y a b : Triple α) :=
  plus (plus (prod (Y r t) (prod x a)) (prod (X r t) (prod y b)))
    (prod (Z r t) (plus (prod x b) (prod y a)))

/-- Numerator of 4f′ − tf″ for f = x/p, with denominator p³. -/
def curv (t : α) (p x : Triple α) :=
  p.val ^ 2 * (4 * x.d - t * x.e) +
    p.val * ((t * p.e - 4 * p.d) * x.val + 2 * t * p.d * x.d) -
    2 * t * p.d ^ 2 * x.val

def first (r t : α) := curv t (Q r t) (N r t (E r t) (L r t) (E r t) (L r t))

def mixed (r t : α) := curv t (Q r t) (N r t (E r t) (L r t) (F r t) (M r t))

def last (r t : α) := curv t (Q r t) (N r t (F r t) (M r t) (F r t) (M r t))

def determinant (r t : α) := first r t * last r t - mixed r t ^ 2

end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanPoly
