import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustProblem
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowTail

/-! # The radial equation is forced at a contact

Expand the angular value to first order in the compact radius. A contact
with vanishing last row cancels the derivative of the height. The matrix
derivative alone must vanish, since both signs of the step are available.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustRadial

open WindowBlock WindowTail TrustRay Schur Filter Topology

set_option autoImplicit false
noncomputable section

variable {k x y : ℝ} {W : Data} {z : Ray}

/-- Admissible polar coordinates. -/
structure Valid (z : Ray) : Prop where
  interior : z.1 ∈ Set.Ioo (-1 : ℝ) 1
  unit : z.2.1 ^ 2 + z.2.2 ^ 2 = 1

theorem Valid.height_pos (h : Valid z) : 0 < height z.1 := by
  have := mul_pos (sub_pos.mpr h.interior.2) (sub_pos.mpr h.interior.1)
  unfold height
  nlinarith

/-- Last matrix row at a ray. -/
def last (B : Block) (x y h : ℝ) : ℝ := B.p * x + B.q * y + B.c * h

/-- First difference quotient without division by the step. -/
def diff (W : Data) (k x y d : ℝ) :=
  let B := matrix W (k + d)
  let h := height k
  let u := height (k + d)
  form (plus (slope W k) d (tail W k d)) x y h -
    (2 * k + d) * (last B x y u + last B x y h)

private theorem change_height (B : Block) (x y w v : ℝ) :
    form B x y v = form B x y w + (v - w) * (last B x y v + last B x y w) := by
  unfold form last
  ring

private theorem change_block (A B : Block) (x y w d : ℝ) :
    form (plus A d B) x y w = form A x y w + d * form B x y w := by
  simp only [form, plus]
  ring

theorem expansion (W : Data) (k x y d : ℝ) :
    form (matrix W (k + d)) x y (height (k + d)) =
      form (matrix W k) x y (height k) + d * diff W k x y d := by
  rw [change_height _ _ _ (height k),
    show height (k + d) - height k = -d * (2 * k + d) by unfold height; ring]
  unfold diff
  rw [WindowTail.expansion, change_block]
  ring

theorem continuous (W : Data) (k x y : ℝ) : Continuous (diff W k x y) := by
  unfold diff
  simp only [form, plus, last, matrix, tail, offset, height]
  fun_prop

private theorem vanish (g : ℝ → ℝ) (c : Continuous g)
    (b : ∀ᶠ d in 𝓝 (0 : ℝ), 0 ≤ d * g d) : g 0 = 0 := by
  apply le_antisymm
  · apply le_of_tendsto (c.continuousWithinAt (s := Set.Iio 0) (x := 0))
    filter_upwards [b.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with d hd hn
    exact nonpos_of_mul_nonneg_right hd (show d < 0 from hn)
  apply ge_of_tendsto (c.continuousWithinAt (s := Set.Ioi 0) (x := 0))
  filter_upwards [b.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with d hd hp
  exact nonneg_of_mul_nonneg_right hd (show 0 < d from hp)

/-- A true scalar contact with vanishing last matrix row forces the fourth
linear equation in the compact interpolation system. -/
theorem slope_zero (hz : Valid z) (t : Test W) (h : Touch W z)
    (l : last (matrix W z.1) z.2.1 z.2.2 (height z.1) = 0) :
    form (slope W z.1) z.2.1 z.2.2 (height z.1) = 0 := by
  have b : ∀ᶠ d in 𝓝 (0 : ℝ), 0 ≤ d * diff W z.1 z.2.1 z.2.2 d := by
    have c : Continuous (fun d : ℝ => z.1 + d) := by fun_prop
    have op := isOpen_Ioo.mem_nhds (show z.1 + 0 ∈ Set.Ioo (-1 : ℝ) 1 by
      simpa using hz.interior)
    filter_upwards [c.continuousAt.preimage_mem_nhds op] with d hd
    have e := test_iff.mp t _ hd _ _ hz.unit
    unfold Touch at h
    rw [expansion, h, zero_add] at e
    exact e
  have e := vanish _ (continuous W z.1 z.2.1 z.2.2) b
  simpa [diff, plus, l, form] using e

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustRadial
