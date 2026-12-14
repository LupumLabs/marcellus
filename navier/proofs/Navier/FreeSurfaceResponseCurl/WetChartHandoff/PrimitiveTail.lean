import Navier.FreeSurfaceResponseCurl.GraphMechanical.Bounds
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Interval

/-! Finite binomial remainder for the refreshed B5 volume moments. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open ReciprocalGraph (Bounds)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def primitiveTerm (m j : ℕ) : ℝ := (m.choose j : ℝ) / m

def primitivePrefix (m maxOrder : ℕ) (height : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), if j ≤ maxOrder then primitiveTerm m j * height ^ j else 0

def primitiveTail (m maxOrder : ℕ) (heightCap : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), if maxOrder < j then primitiveTerm m j * heightCap ^ j else 0

theorem primitiveTail_nonneg (m maxOrder : ℕ) {b : ℝ} (nonnegative : 0 ≤ b) :
    0 ≤ primitiveTail m maxOrder b := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact mul_nonneg (by unfold primitiveTerm; positivity) (pow_nonneg nonnegative _)
  · exact le_rfl

private theorem primitive_eq_sum (m : ℕ) (height : ℝ) :
    (1 + height) ^ m / (m : ℝ) = ∑ j ∈ Finset.range (m + 1), primitiveTerm m j * height ^ j := by
  rw [add_comm, add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [one_pow, mul_one, primitiveTerm]
  ring

/-- For any signed normalized graph height, the native truncated primitive
encloses the complete exact power after adding the omitted binomial tail. -/
theorem primitiveTail_sound (m maxOrder : ℕ) {height heightCap : ℝ} (bound : |height| ≤ heightCap) :
    |(1 + height) ^ m / (m : ℝ) - primitivePrefix m maxOrder height| ≤
      primitiveTail m maxOrder heightCap := by
  rw [primitive_eq_sum]
  unfold primitivePrefix primitiveTail
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  by_cases kept : j ≤ maxOrder
  · simp [kept, not_lt.mpr kept]
  · have nonnegative : 0 ≤ primitiveTerm m j := by unfold primitiveTerm; positivity
    simp only [if_neg kept, if_pos (lt_of_not_ge kept), sub_zero, abs_mul,
      abs_of_nonneg nonnegative, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) bound _) nonnegative

/-- A uniform pointwise tail gives a weighted phase-moment tail. The input
weight has bounded mean absolute value, which is one for a product of two
unit-RMS basis phases by Cauchy–Schwarz. -/
theorem primitiveMoment_tail (p : Parameters) (m maxOrder : ℕ)
    (height weight : Horizontal → ℝ) (hcont : Continuous height) (wcont : Continuous weight)
    {heightCap weightCap : ℝ} (heightBound : ∀ x, |height x| ≤ heightCap)
    (weightBound : normalizedMean p (fun x => |weight x|) ≤ weightCap) :
    |normalizedMean p (fun x => weight x * ((1 + height x) ^ m / (m : ℝ))) -
      normalizedMean p (fun x => weight x * primitivePrefix m maxOrder (height x))| ≤
      weightCap * primitiveTail m maxOrder heightCap := by
  let tail := primitiveTail m maxOrder heightCap
  let exactMoment : Horizontal → ℝ := fun x => weight x * ((1 + height x) ^ m / (m : ℝ))
  let approxMoment : Horizontal → ℝ := fun x => weight x * primitivePrefix m maxOrder (height x)
  have nonnegative : 0 ≤ tail := primitiveTail_nonneg _ _
    ((abs_nonneg _).trans (heightBound 0))
  have prefixCont : Continuous (fun x => primitivePrefix m maxOrder (height x)) := by
    unfold primitivePrefix
    apply continuous_finsetSum
    intro j _
    split_ifs
    · exact (hcont.pow j).const_mul _
    · exact continuous_const
  have exactCont : Continuous exactMoment := wcont.mul (((continuous_const.add hcont).pow m).div_const _)
  have approxCont : Continuous approxMoment := wcont.mul prefixCont
  have difference (x : Horizontal) :
      |exactMoment x - approxMoment x| ≤ |weight x| * tail := by
    change |weight x * _ - weight x * _| ≤ _
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (primitiveTail_sound m maxOrder (heightBound x)) (abs_nonneg _)
  have upper : normalizedMean p (fun x => |weight x| * tail) ≤ weightCap * tail := by
    simpa only [mul_comm _ tail, GraphKinetic.normalizedMean_const_mul] using
      mul_le_mul_of_nonneg_left weightBound nonnegative
  rw [← GraphKinetic.normalizedMean_sub p exactCont approxCont, abs_le]
  have cont := exactCont.sub approxCont
  have capCont : Continuous (fun x => |weight x| * tail) := wcont.abs.mul_const tail
  constructor
  · have lower := GraphMechanical.normalizedMean_mono p capCont.neg cont
      (fun x => (abs_le.mp (difference x)).1)
    rw [show (fun x => -(|weight x| * tail)) = fun x => (-1 : ℝ) * (|weight x| * tail) by
      funext x; ring, GraphKinetic.normalizedMean_const_mul, neg_one_mul] at lower
    linarith
  · exact (GraphMechanical.normalizedMean_mono p cont capCont
      (fun x => (abs_le.mp (difference x)).2)).trans upper

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff
