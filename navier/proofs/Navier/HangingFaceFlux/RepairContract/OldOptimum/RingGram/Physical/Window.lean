import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Tensor
import Navier.HangingFaceFlux.RepairContract.PolynomialCauchy.Physical.Bubbles
import Navier.HangingFaceFlux.RepairContract.TargetGap.RotatedTests

/-! Smooth, compactly supported tensor tests for the one-ring quotient. -/

open Set MeasureTheory InnerProductSpace

namespace Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram

open TargetGap (rotatedField rotatedGradient unitSquare)
open FrozenTrace (dot)
open PhysicalRT0 (tensor tensor_gradient)
open PolynomialCauchy (window window_smooth window_zero)

noncomputable section

/-- The three physical axis shapes are extended by zero across both endpoints. -/
def axisWindow (m : Fin 3) (x : ℝ) : ℝ := window 0 1 x * (2*x-1)^m.val

theorem axisWindow_smooth (m : Fin 3) : ContDiff ℝ 2 (axisWindow m) := by
  apply (window_smooth 0 1).mul
  fun_prop

theorem axisWindow_slope_continuous (m : Fin 3) : Continuous (deriv (axisWindow m)) :=
  (axisWindow_smooth m).continuous_deriv (by norm_num)

def stream (m n : Fin 3) : ℂ → ℝ := tensor (axisWindow m) (axisWindow n)

theorem stream_smooth (m n : Fin 3) : ContDiff ℝ 2 (stream m n) :=
  ((axisWindow_smooth m).comp Complex.reCLM.contDiff).mul
    ((axisWindow_smooth n).comp Complex.imCLM.contDiff)

theorem stream_support (m n : Fin 3) {z : ℂ} (hz : z ∉ unitSquare.interior) :
    stream m n z = 0 := by
  rw [PolynomialCauchy.mem_unitSquare] at hz
  rcases not_and_or.mp hz with hx | hy
  · simp [stream, tensor, axisWindow, window_zero hx]
  · simp [stream, tensor, axisWindow, window_zero hy]

theorem stream_rotatedGradient (m n : Fin 3) (z : ℂ) :
    rotatedGradient (stream m n) z =
      ⟨axisWindow m z.re * deriv (axisWindow n) z.im,
        -(deriv (axisWindow m) z.re * axisWindow n z.im)⟩ := by
  rw [rotatedGradient, stream, tensor_gradient ((axisWindow_smooth m).of_le (by norm_num))
    ((axisWindow_smooth n).of_le (by norm_num))]

/-- The broken inner product of two global rotated tensor tests factors over the unit square. -/
theorem stream_inner (m n p q : Fin 3) :
    ⟪rotatedField (stream m n) (stream_smooth m n),
      rotatedField (stream p q) (stream_smooth p q)⟫_ℝ =
    (∫ x : ℝ in 0..1, deriv (axisWindow m) x * deriv (axisWindow p) x) *
      (∫ y : ℝ in 0..1, axisWindow n y * axisWindow q y) +
    (∫ x : ℝ in 0..1, axisWindow m x * axisWindow p x) *
      (∫ y : ℝ in 0..1, deriv (axisWindow n) y * deriv (axisWindow q) y) := by
  let a (r s : Fin 3) (x : ℝ) := axisWindow r x * axisWindow s x
  let d (r s : Fin 3) (x : ℝ) := deriv (axisWindow r) x * deriv (axisWindow s) x
  have ha (r s) : Continuous (a r s) := (axisWindow_smooth r).continuous.mul
    (axisWindow_smooth s).continuous
  have hd (r s) : Continuous (d r s) := (axisWindow_slope_continuous r).mul
    (axisWindow_slope_continuous s)
  let f := tensor (d m p) (a n q)
  let g := tensor (a m p) (d n q)
  have hf : Continuous f := ((hd m p).comp Complex.continuous_re).mul
    ((ha n q).comp Complex.continuous_im)
  have hg : Continuous g := ((ha m p).comp Complex.continuous_re).mul
    ((hd n q).comp Complex.continuous_im)
  have he (z) : dot (rotatedGradient (stream m n) z) (rotatedGradient (stream p q) z) =
      f z + g z := by
    simp only [stream_rotatedGradient, dot, f, g, tensor, a, d]
    ring
  simp only [rotatedField, TargetGap.inner_field, he]
  rw [← TargetGap.integral_square_sum (f := fun z => f z + g z) (hf.add hg),
    integral_add (unitSquare.integrable_cell hf.continuousOn)
      (unitSquare.integrable_cell hg.continuousOn)]
  dsimp only [f, g, tensor]
  rw [unitSquare.integral_separated (d m p) (a n q),
    unitSquare.integral_separated (a m p) (d n q)]
  simp [unitSquare, FrozenTrace.Square.right, FrozenTrace.Square.top, d, a]

end
end Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram
