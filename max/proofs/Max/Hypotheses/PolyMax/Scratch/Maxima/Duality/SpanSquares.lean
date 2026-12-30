import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanSupport
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentSquares

/-! # Completing the two coupled angular squares

The mixed term is chosen to give the scalar cost in SpanSupport. Clearing
the positive determinant keeps the identity valid at both axial ratios.
Vanishing of the two linear forms is sufficient for contact there as well.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanSquares

open SegmentPoly SegmentSquares SpanPoly SpanSupport

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

/-- Adjugate of the coupled matrix, evaluated on two real arguments. -/
def adj (r t a b : ℝ) :=
  (Y r t).val * a ^ 2 + 2 * (Z r t).val * a * b + (X r t).val * b ^ 2

def p (t x : ℝ) := (t - 1) * (1 + x)

def q (r t x : ℝ) := (t - r) * (1 - x)

/-- Top row of the coupled matrix times the two axial factors. -/
def top (r t x : ℝ) := (X r t).val * p t x - (Z r t).val * q r t x

/-- Bottom row. -/
def bottom (r t x : ℝ) := (Y r t).val * q r t x - (Z r t).val * p t x

def left (w : Data) (r t x y : ℝ) :=
  top r t x + 2 * T r * (SegmentSupport.X r w.n w.v t).val * y

def right (w : Data) (r t x y : ℝ) :=
  bottom r t x + 2 * T r * (SegmentSupport.Y r w.n w.v t).val * y

def base (r t : ℝ) := H r * (1 + t ^ 5) + (D r * T r - H r) * (t ^ 2 + t ^ 3)

variable {r t x y a b : ℝ}

theorem Q_eq (r t : ℝ) :
    (Q r t).val = (X r t).val * (Y r t).val - (Z r t).val ^ 2 := by
  simp only [Q,plus,prod,scale]
  ring

theorem adj_nonnegative (hr : 0 < r) (ht : 0 < t) (a b : ℝ) : 0 ≤ adj r t a b := by
  have e : (X r t).val * adj r t a b =
      (Q r t).val * a ^ 2 + ((Z r t).val * a + (X r t).val * b) ^ 2 := by
    rw [Q_eq,adj]
    ring
  have g : 0 < (X r t).val := mul_pos (T_pos hr) (SegmentSupport.U_pos hr ht)
  apply nonneg_of_mul_nonneg_right _ g
  rw [e]
  have := SpanCheck.Q_pos hr ht
  positivity

theorem base_eq (r t : ℝ) : 4 * base r t =
    4 * T r * (A r + B r * t ^ 5) - T r * (above r t + below r t) -
      2 * (Z r t).val * (t - 1) * (t - r) := by
  rw [below_eq]
  simp only [base,above,U,Z,scale,H,K,T,A,B,D]
  ring

private theorem split (w : Data) (r t : ℝ) (u : x ^ 2 + y ^ 2 = 1) :
    4 * T r * raw w r t x y =
      (X r t).val * p t x ^ 2 + (Y r t).val * q r t x ^ 2 -
        2 * (Z r t).val * p t x * q r t x +
      4 * T r * ((SegmentSupport.X r w.n w.v t).val * p t x +
        (SegmentSupport.Y r w.n w.v t).val * q r t x) * y +
      (4 * T r * (w.c + w.w * t ^ 5) - 4 * base r t) * y ^ 2 := by
  rw [base_eq]
  simp only [raw,above,below,X,Y,scale,p,q]
  linear_combination
    (-(t - 1) ^ 2 * T r * (U r t).val - (t - r) ^ 2 * T r * (V r t).val -
      2 * (Z r t).val * (t - 1) * (t - r)) * u

private theorem joint (r t x y e l : ℝ) :
    adj r t (top r t x + 2 * T r * e * y) (bottom r t x + 2 * T r * l * y) =
      (Q r t).val * ((X r t).val * p t x ^ 2 + (Y r t).val * q r t x ^ 2 -
        2 * (Z r t).val * p t x * q r t x +
        4 * T r * (e * p t x + l * q r t x) * y) +
      4 * T r ^ 2 * adj r t e l * y ^ 2 := by
  rw [Q_eq]
  unfold adj top bottom
  ring

private theorem numerator (r n v t : ℝ) :
    (num r n v t).val =
      adj r t (SegmentSupport.X r n v t).val (SegmentSupport.Y r n v t).val := by
  simp only [num,N,adj,plus,prod]
  ring

theorem squares (w : Data) (hr : 0 < r) (ht : 0 < t) (u : x ^ 2 + y ^ 2 = 1) :
    (Q r t).val * (4 * T r * raw w r t x y) =
      adj r t (left w r t x y) (right w r t x y) +
      4 * (Q r t).val * (T r * (w.c + w.w * t ^ 5) - cost r w.n w.v t) * y ^ 2 := by
  have e : (Q r t).val * rational r w.n w.v t = (num r w.n w.v t).val :=
    mul_div_cancel₀ _ (SpanCheck.Q_pos hr ht).ne'
  rw [split w r t u,left,right,joint,← numerator]
  change _ = _ + 4 * (Q r t).val *
    (T r * (w.c + w.w * t ^ 5) - (base r t + T r ^ 2 * rational r w.n w.v t)) * y ^ 2
  linear_combination 4 * T r ^ 2 * y ^ 2 * e

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanSquares
