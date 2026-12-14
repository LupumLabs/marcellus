import Max.Hypotheses.Electrostatics.KernelJetsThreshold
import Max.Hypotheses.Electrostatics.KernelJetsOctic
import Max.Hypotheses.Electrostatics.KernelThreeLayer

/-! # Two meridians and a strip of squared height at most 1/9

The degree-eight correction makes the full sum smallest on a meridian
at every height in the strip. The partial sum through degree six can
instead attain its minimum on a diagonal. Both signs are needed for
the radial argument when an extra factor has repeated zeros.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic
open scoped RealInnerProductSpace

def stripFour (u : Ambient) : ℝ := 72 * P₄ (u 2)

def stripSix (u : Ambient) : ℝ :=
  16 * P₆ (u 2) + 22 * (11 * u 2 ^ 2 - 1) * R u

def stripEight (u : Ambient) : ℝ := 7 * octicFour u

private def north : UnitNode Ambient := ⟨EuclideanSpace.single 2 1, by simp⟩

theorem stripFour_layer : Band.Layer 3 stripFour := by
  unfold stripFour
  simpa [north, EuclideanSpace.inner_single_left, Pi.smul_def] using (P₄_layer north).smul 72

theorem stripSix_layer : Band.Layer 5 stripSix := by
  have eq : stripSix = (16 : ℝ) • (fun z => P₆ ⟪north.val,z⟫) + (22/7 : ℝ) • trailing := by
    funext u
    simp [north, EuclideanSpace.inner_single_left, stripSix, trailing]
    ring
  rw [eq]
  exact ((P₆_layer north).smul _).add (trailing_layer.smul _)

theorem stripEight_layer : Band.Layer 7 stripEight := octicFour_layer.smul 7

private theorem partial_bound (z r : ℝ) (small : z ^ 2 ≤ 1/9)
    (lo : -(1 - z ^ 2) ^ 2 ≤ r) (hi : r ≤ (1 - z ^ 2) ^ 2) :
    0 ≤ 72 * P₄ z + (16 * P₆ z + 22 * (11 * z ^ 2 - 1) * r) := by
  unfold P₄ P₆
  rcases le_total (11 * z ^ 2 - 1) 0 with h | h
  · have q : 0 ≤ 43 * z ^ 4 - 46 * z ^ 2 + 11 := by nlinarith [sq_nonneg (z ^ 2)]
    linarith only [mul_le_mul_of_nonpos_left hi h, mul_nonneg (sq_nonneg z) q]
  · let v := 1/9 - z ^ 2
    have hv : 0 ≤ v := sub_nonneg.mpr small
    have q : 0 ≤ 11 * v ^ 3 + 1507/3 * v ^ 2 + 9152/27 * v + 88/729 := by positivity
    unfold v at q
    linarith only [mul_le_mul_of_nonneg_left lo h, q]

/-- The two shorter partial sums on every possible singular direction. -/
theorem strip_partial (u : UnitNode Ambient) (site : u.val 2 ^ 2 = 1 ∨ u.val 2 ^ 2 ≤ 1/9) :
    8/9 ≤ stripFour u.val ∧ 0 ≤ stripFour u.val + stripSix u.val := by
  obtain ⟨lo, hi⟩ := horizontal_bounds u
  rcases site with h | h
  · rw [h] at lo hi
    have zero : R u.val = 0 := by linarith
    unfold stripFour stripSix P₄ P₆
    rw [show u.val 2 ^ 6 = (u.val 2 ^ 2) ^ 3 by ring,
      show u.val 2 ^ 4 = (u.val 2 ^ 2) ^ 2 by ring, h, zero]
    norm_num
  · refine ⟨?_, partial_bound _ _ h lo hi⟩
    unfold stripFour P₄
    linarith [sq_nonneg (1/9 - u.val 2 ^ 2)]

/-- The meridian minimum occurs at squared height 5/13. Everywhere
else in the strip the longitude term can only increase the sum. -/
theorem strip_bound (u : UnitNode Ambient) (site : xy u.val = 0 ∨ u.val 2 ^ 2 ≤ 1/9) :
    504/2197 ≤ stripFour u.val + stripSix u.val + stripEight u.val := by
  let t := u.val 2 ^ 2
  let d := t - 5/13
  have q : 0 ≤ 455 * d ^ 2 + 81 * d + 125/13 := by nlinarith only [sq_nonneg (910 * d + 81)]
  have angular : 0 ≤ (3 - 12 * t - 91 * t ^ 2) * (xy u.val) ^ 2 := by
    rcases site with h | h
    · simp [h]
    · have ht : 0 ≤ t := sq_nonneg _
      have hs : t ≤ 1/9 := h
      exact mul_nonneg (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hs)]) (sq_nonneg _)
  have eq : stripFour u.val + stripSix u.val + stripEight u.val = 504/2197 +
      d ^ 2 * (455 * d ^ 2 + 81 * d + 125/13) +
      40 * ((3 - 12 * t - 91 * t ^ 2) * (xy u.val) ^ 2) := by
    simp only [stripFour, stripSix, stripEight, octicFour, P₄, P₆, R, t, d, xy, Pi.mul_apply, coord]
    ring
  rw [eq]
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg d) q)).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) angular))

variable {ι κ : Type*} {x : κ → UnitNode Ambient} {y : ι → UnitNode Ambient}
  {w : κ → ℝ} {v : ι → ℝ} {r : ℝ} {D n : ℕ} {F : Ambient → ℝ}

/-- Balance through eight detects any extra factor with all its sphere
zeros in the strip, independently of their multiplicities. -/
theorem strip_detection [Fintype ι] [Fintype κ] (mom : TwoRadius x y w v r D)
    (budget : 8 ≤ D) (hF : F ∈ space Ambient n)
    (strip : ∀ u : UnitNode Ambient, F u.val = 0 → u.val 2 ^ 2 ≤ 1/9)
    (outer : ∀ i, 0 < w i → (xy * F) (x i).val = 0) :
    ∃ i, 0 < v i ∧ firstJet y (2+n) (restrict (mul_mem xy_mem hF)) i ≠ 0 := by
  have bound (u : UnitNode Ambient) (zero : (xy * F) u.val = 0) :=
    strip_bound u ((mul_eq_zero.mp zero).imp_right (strip u))
  by_contra! hj
  refine mom.three_layer_obstruction stripFour_layer stripSix_layer stripEight_layer
    (by decide) (by decide) (by omega) (show (0:ℝ) < 504/2197 by norm_num)
    (fun i hi => bound _ (outer i hi)) ?_
  intro i hi
  have jet := hj i hi
  obtain ⟨four, six⟩ := strip_partial (y i) ((singular_site hF i jet).imp_right (strip _))
  exact ⟨(by norm_num : (0:ℝ) ≤ 8/9).trans four, six, bound _ (congrArg Prod.fst jet)⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
