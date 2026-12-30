import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentSupport
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Angular

/-! # Two unequal angular squares

On the observation axis the two scalar values have known double zeros
at ratios one and r. Split the off-axis mixed terms between these two
values. Polynomial division leaves the interpolation entries X,Y and the
two positive cubic factors U,V, without any division by t−1 or t−r.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentSquares

open SegmentPoly SegmentSupport
open Jet (radius dot)
open Angular (Weights twist test)

set_option autoImplicit false
noncomputable section

/-- Two parameters to interpolate, then two to support the scalar cost. -/
structure Data where
  n : ℝ
  v : ℝ
  c : ℝ
  w : ℝ

/-- The physical mixed coefficient forced by the zero at the axial mark. -/
def blend (r n v : ℝ) := (r ^ 4 - r) * n + (1 + r) * r ^ 4 * v

/-- All coefficients with the axial common denominator removed. -/
def weights (r : ℝ) (Z : Data) : Weights :=
  ⟨-D r,(1 + r) * Z.n,A r,blend r Z.n Z.v,Z.c,B r,(1 + r) * Z.v,Z.w⟩

/-- Axial value in the direction of the anchor. -/
def above (r t : ℝ) := (t - 1) ^ 2 * (U r t).val

/-- Axial value in the direction of the marked site. -/
def below (r t : ℝ) := (t - r) ^ 2 * (V r t).val

/-- Scalar test split into the two axial contributions. -/
def raw (Z : Data) (r t x y : ℝ) :=
  above r t * (1 + x) / 2 + below r t * (1 - x) / 2 +
    (t - 1) * (X r Z.n Z.v t).val * (1 + x) * y +
    (t - r) * (Y r Z.n Z.v t).val * (1 - x) * y +
    (Z.c + Z.w * t ^ 5 - (A r + B r * t ^ 5)) * y ^ 2

variable {r t x y : ℝ} {d θ : Jet.V}

theorem below_eq (r t : ℝ) :
    below r t = (t + 1) ^ 2 * (A r + B r * t ^ 3) - 2 * D r * t * (t + 1) * (1 + t ^ 2) := by
  simp only [below,V,A,B,C,D,J]
  ring

private theorem first (r t n v : ℝ) :
    (t - 1) * (X r n v t).val =
    blend r n v * (t - 1) + (1 + r) * n * (t - t ^ 4) + (1 + r) * v * t ^ 4 * (t - 1) := by
  simp only [X, SegmentCurves.mix, E,F,blend]
  ring

private theorem second (r t n v : ℝ) :
    (t - r) * (Y r n v t).val =
    blend r n v * (t + 1) + (1 + r) * n * (t - t ^ 4) - (1 + r) * v * t ^ 4 * (t + 1) := by
  simp only [Y, SegmentCurves.mix, L,M,G,blend]
  ring

/-- Exact action on the inverted physical source. -/
theorem evaluated (Z : Data) (hd : d ≠ 0) (r t : ℝ) (hθ : radius d * radius θ = 1) :
    Pencil.radial d (test d (weights r Z)) t θ =
      raw Z r t (dot d θ) (dot (twist d) θ) := by
  rw [Angular.expand hd,raw,below_eq,first,second]
  simp only [weights,above,U]
  linear_combination (A r + B r * t ^ 5) * Angular.unit hθ

/-- Each square is linear in the remaining two free coefficients. -/
def top (Z : Data) (r t x y : ℝ) :=
  (t - 1) * (U r t).val * (1 + x) + 2 * (X r Z.n Z.v t).val * y

/-- The other linear form. -/
def bottom (Z : Data) (r t x y : ℝ) :=
  (t - r) * (V r t).val * (1 - x) + 2 * (Y r Z.n Z.v t).val * y

private theorem one_square (p q w : ℝ) (hp : 0 < p) (u : x ^ 2 + y ^ 2 = 1) :
    w ^ 2 * p * (1 + x) / 2 + w * q * (1 + x) * y =
    (w * p * (1 + x) + 2 * q * y) ^ 2 / (4 * p) + (w ^ 2 * p / 4 - q ^ 2 / p) * y ^ 2 := by
  field_simp
  linarith only [congrArg (fun c => w ^ 2 * p ^ 2 * c) u]

private theorem cost_eq (r t n v : ℝ) :
    cost r n v t = A r + B r * t ^ 5 - (above r t + below r t) / 4 + rational r n v t := by
  rw [cost,below_eq]
  simp only [above,U]
  ring

theorem squares (Z : Data) (hr : 0 < r) (ht : 0 < t) (u : x ^ 2 + y ^ 2 = 1) :
    raw Z r t x y = top Z r t x y ^ 2 / (4 * (U r t).val) +
      bottom Z r t x y ^ 2 / (4 * (V r t).val) +
      (Z.c + Z.w * t ^ 5 - cost r Z.n Z.v t) * y ^ 2 := by
  have a := one_square _ (X r Z.n Z.v t).val (t - 1) (U_pos hr ht) u
  have b := one_square _ (Y r Z.n Z.v t).val (t - r) (V_pos hr ht)
    (x := -x) (y := y) (by rw [neg_sq]; exact u)
  rw [show 1 + -x = 1 - x by ring] at b
  rw [cost_eq]
  unfold raw top bottom above below rational SegmentCalculus.square
  linear_combination a + b

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentSquares
