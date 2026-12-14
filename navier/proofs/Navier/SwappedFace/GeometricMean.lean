import Navier.ZeroNormalFace.Calibration
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp

/-! Physical-time comparison for two shifted affine coordinates with opposite selectors. -/

open Filter MeasureTheory Set

namespace Navier.SwappedFace

private theorem ac_sqrt_of_pos_lower_bound {f : ℝ → ℝ} {a b lower : ℝ}
    (ac : AbsolutelyContinuousOnInterval f a b) (lowerPos : 0 < lower)
    (bounded : ∀ t ∈ uIcc a b, lower ≤ f t) :
    AbsolutelyContinuousOnInterval (fun t ↦ √(f t)) a b := by
  let constant := (2 * √lower)⁻¹
  have rootPos := Real.sqrt_pos.2 lowerPos
  have constantPos : 0 < constant := by positivity
  have distance (s t : ℝ) (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
      dist (√(f s)) (√(f t)) ≤ constant * dist (f s) (f t) := by
    have rootS := Real.sqrt_le_sqrt (bounded s hs)
    have rootT := Real.sqrt_le_sqrt (bounded t ht)
    have denominator : 0 < √(f s) + √(f t) := by linarith
    have factor : (√(f s) - √(f t)) * (√(f s) + √(f t)) = f s - f t := by
      nlinarith only [Real.sq_sqrt (lowerPos.le.trans (bounded s hs)),
        Real.sq_sqrt (lowerPos.le.trans (bounded t ht))]
    rw [Real.dist_eq, Real.dist_eq, ← factor, abs_mul, abs_of_pos denominator]
    calc
      |√(f s) - √(f t)| = constant * (|√(f s) - √(f t)| * (2 * √lower)) := by
        dsimp only [constant]
        field_simp [rootPos.ne']
      _ ≤ constant * (|√(f s) - √(f t)| * (√(f s) + √(f t))) := by
        gcongr
        linarith
  rw [absolutelyContinuousOnInterval_iff] at ac ⊢
  intro ε εPos
  obtain ⟨δ, δPos, small⟩ := ac (ε / constant) (div_pos εPos constantPos)
  refine ⟨δ, δPos, fun intervals inInterval totalLength ↦ ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range intervals.1,
         constant * dist (f (intervals.2 i).1) (f (intervals.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact distance _ _ (inInterval.1 i hi).1 (inInterval.1 i hi).2
    _ = constant * ∑ i ∈ Finset.range intervals.1,
        dist (f (intervals.2 i).1) (f (intervals.2 i).2) := by rw [Finset.mul_sum]
    _ < constant * (ε / constant) := mul_lt_mul_of_pos_left
      (small intervals inInterval totalLength) constantPos
    _ = _ := by field_simp [constantPos.ne']

private theorem geometric_defect {x y : ℝ} (xPos : 0 < x) (yPos : 0 < y) :
    let defect := (x + y) / (2 * √(x * y)) - 1
    0 ≤ defect ∧ (defect = 0 ↔ x = y) := by
  have rootPos := Real.sqrt_pos.2 (mul_pos xPos yPos)
  have rootSq := Real.sq_sqrt (mul_nonneg xPos.le yPos.le)
  have bound : 2 * √(x * y) ≤ x + y := by
    have rootLe : √(x * y) ≤ (x + y) / 2 := by
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith only [sq_nonneg (x - y)]
    linarith
  refine ⟨sub_nonneg.2 ((le_div_iff₀ (by positivity)).2 (by linarith)), ?_⟩
  rw [sub_eq_zero, div_eq_iff (by positivity : 2 * √(x * y) ≠ 0), one_mul]
  constructor
  · intro eq
    have zeroSquare : (x - y) ^ 2 = 0 := by
      nlinarith only [rootSq, congrArg (fun t : ℝ ↦ t ^ 2) eq]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp zeroSquare)
  · rintro rfl
    rw [Real.sqrt_mul_self xPos.le]
    ring

/-- Opposite selector coefficients cancel in the product. When the constant term is
negative, the geometric mean is bounded above by the equal-coordinate reference.
An equality at positive time forces equality of the coordinates throughout. -/
theorem geometricMean_comparison {x y reference selector : ℝ → ℝ}
    {stop lower slope forcing : ℝ} (stopPos : 0 < stop) (lowerPos : 0 < lower)
    (forcingNonpos : forcing ≤ 0)
    (acX : AbsolutelyContinuousOnInterval x 0 stop)
    (acY : AbsolutelyContinuousOnInterval y 0 stop)
    (acReference : AbsolutelyContinuousOnInterval reference 0 stop)
    (bounds : ∀ t ∈ Icc 0 stop, lower ≤ x t ∧ lower ≤ y t)
    (startX : x 0 = reference 0) (startY : y 0 = reference 0)
    (dynamics : ∀ᵐ t ∂volume.restrict (Ioo 0 stop),
      HasDerivAt x (forcing + (slope + selector t) * x t) t ∧
      HasDerivAt y (forcing + (slope - selector t) * y t) t ∧
      HasDerivAt reference (forcing + slope * reference t) t) :
    √(x stop * y stop) ≤ reference stop ∧
      (forcing < 0 → √(x stop * y stop) = reference stop →
        ∀ t ∈ Icc 0 stop, x t = y t) := by
  let geometric := fun t ↦ √(x t * y t)
  let damping := fun t ↦ Real.exp (-slope * t)
  let weighted := fun t ↦ damping t * (geometric t - reference t)
  let loss := fun t ↦ damping t * (-forcing) * ((x t + y t) / (2 * geometric t) - 1)
  have rootPos (t : ℝ) (ht : t ∈ Icc 0 stop) : 0 < geometric t :=
    Real.sqrt_pos.mpr (mul_pos (lowerPos.trans_le (bounds t ht).1)
      (lowerPos.trans_le (bounds t ht).2))
  have acGeometric : AbsolutelyContinuousOnInterval geometric 0 stop := by
    apply ac_sqrt_of_pos_lower_bound (acX.fun_mul acY) (mul_pos lowerPos lowerPos)
    intro t ht
    rw [uIcc_of_le stopPos.le] at ht
    exact mul_le_mul (bounds t ht).1 (bounds t ht).2 lowerPos.le
      (lowerPos.le.trans (bounds t ht).1)
  have dampingSmooth : ContDiff ℝ 1 damping := by unfold damping; fun_prop
  have acWeighted : AbsolutelyContinuousOnInterval weighted 0 stop :=
    dampingSmooth.contDiffOn.absolutelyContinuousOnInterval.fun_mul
      (acGeometric.fun_sub acReference)
  have derivative : ∀ᵐ t ∂volume.restrict (Ioo 0 stop), HasDerivAt weighted (-loss t) t := by
    filter_upwards [dynamics, ae_restrict_mem measurableSet_Ioo] with t laws interior
    have inside := Ioo_subset_Icc_self interior
    have productPos := mul_pos (lowerPos.trans_le (bounds t inside).1)
      (lowerPos.trans_le (bounds t inside).2)
    have rootSquare : geometric t ^ 2 = x t * y t := Real.sq_sqrt productPos.le
    have geomDerivative : HasDerivAt geometric
        (slope * geometric t + forcing * ((x t + y t) / (2 * geometric t))) t := by
      refine ((laws.1.mul laws.2.1).sqrt productPos.ne').congr_deriv ?_
      change ((forcing + (slope + selector t) * x t) * y t +
        x t * (forcing + (slope - selector t) * y t)) / (2 * geometric t) = _
      field_simp [(rootPos t inside).ne']
      linear_combination -2 * slope * rootSquare
    have dampingDerivative : HasDerivAt damping (damping t * (-slope)) t := by
      simpa only [damping, Function.comp_def, mul_one] using
        (Real.hasDerivAt_exp (-slope * t)).comp t ((hasDerivAt_id t).const_mul (-slope))
    apply (dampingDerivative.fun_mul (geomDerivative.sub laws.2.2)).congr_deriv
    simp only [loss, Pi.sub_apply]
    ring
  have initial : 0 ∈ Icc (0 : ℝ) stop := ⟨le_rfl, stopPos.le⟩
  have refPos := lowerPos.trans_le ((startX ▸ (bounds 0 initial).1) : lower ≤ reference 0)
  have weightedStart : weighted 0 = 0 := by
    simp [weighted, geometric, startX, startY, Real.sqrt_mul_self refPos.le]
  have lossNonneg (t : ℝ) (ht : t ∈ Icc 0 stop) : 0 ≤ loss t :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (neg_nonneg.mpr forcingNonpos))
      (geometric_defect (lowerPos.trans_le (bounds t ht).1)
        (lowerPos.trans_le (bounds t ht).2)).1
  have xContinuous : ContinuousOn x (Icc 0 stop) := by
    simpa only [uIcc_of_le stopPos.le] using acX.continuousOn
  have yContinuous : ContinuousOn y (Icc 0 stop) := by
    simpa only [uIcc_of_le stopPos.le] using acY.continuousOn
  have geomContinuous : ContinuousOn geometric (Icc 0 stop) := by
    simpa only [uIcc_of_le stopPos.le] using acGeometric.continuousOn
  have lossContinuous : ContinuousOn loss (Icc 0 stop) :=
    (dampingSmooth.continuous.continuousOn.mul continuousOn_const).mul
      (((xContinuous.add yContinuous).div (continuousOn_const.mul geomContinuous)
        (fun t ht ↦ mul_ne_zero (by norm_num) (rootPos t ht).ne')).sub continuousOn_const)
  have balance := ZeroNormalFace.integral_eq_endpoints_of_ae_hasDerivAt stopPos.le acWeighted
    derivative
  rw [intervalIntegral.integral_neg, weightedStart, sub_zero] at balance
  have integralNonneg := intervalIntegral.integral_nonneg (μ := volume)
    stopPos.le lossNonneg
  have referenceBound : geometric stop ≤ reference stop := by
    have weightedNonpos : weighted stop ≤ 0 := by linarith
    have weightedLe : damping stop * (geometric stop - reference stop) ≤ damping stop * 0 := by
      simpa only [mul_zero] using weightedNonpos
    exact sub_nonpos.mp ((mul_le_mul_iff_right₀ (Real.exp_pos _)).mp weightedLe)
  refine ⟨referenceBound, fun forcingNeg endEq t ht ↦ ?_⟩
  by_contra distinct
  have defect := geometric_defect (lowerPos.trans_le (bounds t ht).1)
    (lowerPos.trans_le (bounds t ht).2)
  have lossPos : 0 < loss t := mul_pos (mul_pos (Real.exp_pos _) (neg_pos.mpr forcingNeg))
    (lt_of_le_of_ne defect.1 (Ne.symm fun eq ↦ distinct (defect.2.mp eq)))
  have positive : 0 < ∫ s in 0..stop, loss s := by
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt stopPos
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 stop))
        lossContinuous (fun s hs ↦ lossNonneg s (Ioc_subset_Icc_self hs)) ⟨t, ht, lossPos⟩
  have weightedEnd : weighted stop = 0 := by simp [weighted, geometric, endEq]
  linarith

end Navier.SwappedFace
