import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The Poisson profile averaged over a latitude circle -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle

set_option autoImplicit false
noncomputable section

open Set

/-- Dot product of the two points with longitude separation `φ`. -/
def dot (c t φ : ℝ) := c*t + Real.sqrt (1-c^2)*Real.sqrt (1-t^2)*Real.cos φ

/-- The three-dimensional Poisson kernel as a function of the dot product. -/
def poisson (r s : ℝ) := (1-r^2) / (Real.sqrt (1+r^2-2*r*s))^3

/-- Normalized angular average. -/
def average (f : ℝ → ℝ) := (∫ φ in (0:ℝ)..2*Real.pi, f φ) / (2*Real.pi)

/-- Apply the circular averaging operator at height `t`. -/
def mean (c : ℝ) (f : ℝ → ℝ) (t : ℝ) := average fun φ => f (dot c t φ)

/-- Normalized circular average at height `t`. -/
def profile (r c : ℝ) := mean c (poisson r)

variable {c t r s : ℝ}

theorem dot_mem (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1) (φ : ℝ) :
    dot c t φ ∈ Icc (-1:ℝ) 1 := by
  have h₁ := Real.sq_sqrt (show 0 ≤ 1-c^2 by nlinarith [hc.1, hc.2])
  have h₂ := Real.sq_sqrt (show 0 ≤ 1-t^2 by nlinarith [ht.1, ht.2])
  have hp : 0 ≤ Real.sqrt (1-c^2)*Real.sqrt (1-t^2) := by positivity
  unfold dot
  constructor
  · nlinarith only [h₁, h₂, sq_nonneg (c+t),
      sq_nonneg (Real.sqrt (1-c^2) - Real.sqrt (1-t^2)),
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φ) hp]
  · nlinarith only [h₁, h₂, sq_nonneg (c-t),
      sq_nonneg (Real.sqrt (1-c^2) - Real.sqrt (1-t^2)),
      mul_le_mul_of_nonneg_left (Real.cos_le_one φ) hp]

theorem denom_pos (hr : 0 < r) (hr' : r < 1) (hs : s ≤ 1) :
    0 < 1+r^2-2*r*s := by
  nlinarith [mul_le_mul_of_nonneg_left hs hr.le, sq_pos_of_ne_zero (sub_ne_zero.mpr hr'.ne)]

theorem poisson_cont (hr : 0 < r) (hr' : r < 1) :
    ContinuousOn (poisson r) (Icc (-1) 1) := by
  refine continuousOn_const.div (ContinuousOn.pow (ContinuousOn.sqrt ?_) _) ?_
  · fun_prop
  · exact fun s hs => pow_ne_zero _ (Real.sqrt_pos.2 (denom_pos hr hr' hs.2)).ne'

end

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle
