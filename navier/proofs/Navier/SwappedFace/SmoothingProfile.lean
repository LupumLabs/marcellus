import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Centered conservative smoothing profiles for a stationary face. -/

open Function MeasureTheory Set intervalIntegral
open scoped ContDiff

namespace Navier.SwappedFace.SmoothingProfile

noncomputable section

/-- A nonnegative smooth probability density for the unit half-width layer. -/
structure Kernel where
  density : ℝ → ℝ
  smooth : ContDiff ℝ ∞ density
  nonneg : ∀ s, 0 ≤ density s
  zero_outside : ∀ s, s ≤ -1 ∨ 1 ≤ s → density s = 0
  mass : (∫ s in (-1 : ℝ)..1, density s) = 1

namespace Kernel

theorem support_subset (K : Kernel) : support K.density ⊆ Ioc (-1 : ℝ) 1 := by
  intro s hs
  exact ⟨lt_of_not_ge fun h ↦ hs (K.zero_outside s (.inl h)),
    le_of_not_ge fun h ↦ hs (K.zero_outside s (.inr h))⟩

theorem hasCompactSupport (K : Kernel) : HasCompactSupport K.density := by
  exact isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (K.support_subset.trans Ioc_subset_Icc_self) isClosed_Icc)

theorem integrable (K : Kernel) : Integrable K.density :=
  K.smooth.continuous.integrable_of_hasCompactSupport K.hasCompactSupport

theorem integral_density (K : Kernel) : (∫ s : ℝ, K.density s) = 1 :=
  (integral_eq_integral_of_support_subset K.support_subset).symm.trans K.mass

/-- The weight of the upper trace at rescaled normal coordinate s. -/
def cumulative (K : Kernel) (s : ℝ) : ℝ := ∫ r in (-1 : ℝ)..s, K.density r

theorem cumulative_hasDerivAt (K : Kernel) (s : ℝ) :
    HasDerivAt K.cumulative (K.density s) s :=
  integral_hasDerivAt_right (K.smooth.continuous.intervalIntegrable _ _)
    K.smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    K.smooth.continuous.continuousAt

theorem cumulative_contDiff (K : Kernel) : ContDiff ℝ ∞ K.cumulative := by
  rw [contDiff_infty_iff_deriv, show deriv K.cumulative = K.density from
    funext fun s ↦ (K.cumulative_hasDerivAt s).deriv]
  exact ⟨fun s ↦ (K.cumulative_hasDerivAt s).differentiableAt, K.smooth⟩

theorem cumulative_mono (K : Kernel) : Monotone K.cumulative := by
  intro a b hab
  have int := K.smooth.continuous.intervalIntegrable (μ := volume)
  have split := integral_add_adjacent_intervals (int (-1) a) (int a b)
  change K.cumulative a + (∫ r in a..b, K.density r) = K.cumulative b at split
  rw [← split]
  exact le_add_of_nonneg_right (integral_nonneg_of_forall hab K.nonneg)

theorem cumulative_eq_zero (K : Kernel) {s : ℝ} (hs : s ≤ -1) : K.cumulative s = 0 := by
  have backwards : (∫ r in s..(-1 : ℝ), K.density r) = 0 := by
    apply integral_zero_ae
    exact Filter.Eventually.of_forall fun r hr ↦ K.zero_outside r (.inl (uIoc_of_le hs ▸ hr).2)
  rw [cumulative, integral_symm s (-1), backwards, neg_zero]

theorem cumulative_eq_one (K : Kernel) {s : ℝ} (hs : 1 ≤ s) : K.cumulative s = 1 := by
  rw [cumulative, integral_eq_integral_of_support_subset, K.integral_density]
  exact K.support_subset.trans fun _ h ↦ ⟨h.1, h.2.trans hs⟩

theorem cumulative_mem_Icc (K : Kernel) (s : ℝ) : K.cumulative s ∈ Icc (0 : ℝ) 1 := by
  exact ⟨K.cumulative_eq_zero (min_le_right s (-1)) ▸ K.cumulative_mono (min_le_left s (-1)),
    K.cumulative_eq_one (le_max_right s 1) ▸ K.cumulative_mono (le_max_left s 1)⟩

/-- The first moment is computed across the support of the kernel. -/
def firstMoment (K : Kernel) : ℝ := ∫ s in (-1 : ℝ)..1, s * K.density s

theorem integrable_firstMoment (K : Kernel) : Integrable (fun s ↦ s * K.density s) :=
  (continuous_id.mul K.smooth.continuous).integrable_of_hasCompactSupport
    K.hasCompactSupport.mul_left

theorem integral_firstMoment (K : Kernel) :
    (∫ s : ℝ, s * K.density s) = K.firstMoment := by
  apply (integral_eq_integral_of_support_subset _).symm
  exact fun s hs ↦ K.support_subset fun hz ↦ hs (mul_eq_zero_of_right s hz)

/-- Whole-layer conservation of the trace interpolation is a first-moment condition. -/
theorem integral_cumulative (K : Kernel) :
    (∫ s in (-1 : ℝ)..1, K.cumulative s) = 1 - K.firstMoment := by
  have parts := integral_mul_deriv_eq_deriv_mul
    (a := (-1 : ℝ)) (b := 1) (fun s _ ↦ hasDerivAt_id s)
    (fun s _ ↦ K.cumulative_hasDerivAt s)
    (continuous_const.intervalIntegrable _ _) (K.smooth.continuous.intervalIntegrable _ _)
  change K.firstMoment =
    1 * K.cumulative 1 - (-1) * K.cumulative (-1) -
      ∫ s in (-1 : ℝ)..1, 1 * K.cumulative s at parts
  simp only [K.cumulative_eq_zero le_rfl, K.cumulative_eq_one le_rfl, one_mul,
    mul_zero, sub_zero] at parts
  linarith

/-- Reflection preserves the transition layer and reverses its asymmetry. -/
def reflect (K : Kernel) : Kernel where
  density s := K.density (-s)
  smooth := K.smooth.comp contDiff_id.neg
  nonneg s := K.nonneg (-s)
  zero_outside s hs := K.zero_outside (-s) (hs.elim
    (fun h ↦ .inr (by linarith)) fun h ↦ .inl (by linarith))
  mass := by simpa using (integral_comp_neg K.density (a := (-1 : ℝ)) (b := 1)).trans (by
    simpa using K.mass)

theorem firstMoment_reflect (K : Kernel) : K.reflect.firstMoment = -K.firstMoment := by
  have reflected := integral_comp_neg (fun s : ℝ ↦ s * K.density s) (a := (-1 : ℝ)) (b := 1)
  rw [show (fun s : ℝ ↦ -s * K.density (-s)) = fun s ↦ -(s * K.reflect.density s) from
    funext fun s ↦ neg_mul s (K.density (-s)), intervalIntegral.integral_neg] at reflected
  have h : -K.reflect.firstMoment = K.firstMoment := by
    simpa [firstMoment] using reflected
  linarith

theorem cumulative_reflect_zero (K : Kernel) :
    K.reflect.cumulative 0 = 1 - K.cumulative 0 := by
  have reflected := integral_comp_neg K.density (a := (-1 : ℝ)) (b := 0)
  have int := K.smooth.continuous.intervalIntegrable (μ := volume)
  have split := integral_add_adjacent_intervals (int (-1) 0) (int 0 1)
  simp only [neg_zero, neg_neg, K.mass] at reflected split
  change K.reflect.cumulative 0 = _ at reflected
  change K.cumulative 0 + _ = 1 at split
  linarith

theorem cumulative_zero_of_even (K : Kernel) (even : ∀ s, K.density (-s) = K.density s) :
    K.cumulative 0 = 1 / 2 := by
  have equal : K.reflect.cumulative 0 = K.cumulative 0 :=
    intervalIntegral.integral_congr (fun s _ ↦ even s)
  linarith [K.cumulative_reflect_zero]

end Kernel

private def bump (center radius : ℝ) (positive : 0 < radius) : ContDiffBump center :=
  ⟨radius / 2, radius, by linarith, by linarith⟩

private theorem bump_support {center radius a b : ℝ} (positive : 0 < radius)
    (lower : a ≤ center - radius) (upper : center + radius ≤ b) :
    support ((bump center radius positive).normed volume) ⊆ Ioc a b := by
  intro s hs
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  change -radius < s - center ∧ s - center < radius at hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private def bumpKernel (center radius : ℝ) (positive : 0 < radius)
    (lower : -1 ≤ center - radius) (upper : center + radius ≤ 1) : Kernel where
  density := (bump center radius positive).normed volume
  smooth := ContDiffBump.contDiff_normed _
  nonneg := ContDiffBump.nonneg_normed _
  zero_outside s hs := by
    by_contra hn
    have supported := mem_support.mpr hn
    have inside := bump_support positive lower upper supported
    rcases hs with h | h
    · exact inside.1.not_ge h
    · rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at supported
      change -radius < s - center ∧ s - center < radius at supported
      linarith [supported.2]
  mass := (integral_eq_integral_of_support_subset (bump_support positive lower upper)).trans
    (ContDiffBump.integral_normed _)

private theorem bumpKernel_firstMoment (center radius : ℝ) (positive : 0 < radius)
    (lower : -1 ≤ center - radius) (upper : center + radius ≤ 1) :
    (bumpKernel center radius positive lower upper).firstMoment = center := by
  let K := bumpKernel center radius positive lower upper
  let displacement : ℝ → ℝ := fun s ↦ (s - center) * K.density s
  have odd : ∀ s, displacement (2 * center - s) = -displacement s := by
    intro s
    have symm : K.density (2 * center - s) = K.density s := by
      change (bump center radius positive).normed volume (2 * center - s) =
        (bump center radius positive).normed volume s
      convert (bump center radius positive).normed_sub (μ := volume) (s - center) using 2 <;> ring
    dsimp [displacement]
    rw [symm]
    ring
  have localIntegral : (∫ s in (center - radius)..(center + radius), displacement s) = 0 := by
    have substituted := integral_comp_sub_left displacement (2 * center)
      (a := center - radius) (b := center + radius)
    simp only [odd, intervalIntegral.integral_neg, show 2 * center - (center + radius) =
      center - radius by ring, show 2 * center - (center - radius) = center + radius by ring]
      at substituted
    linarith
  have supported : support displacement ⊆ support K.density :=
    fun _ hs hz ↦ hs (mul_eq_zero_of_right _ hz)
  have centeredIntegral : (∫ s in (-1 : ℝ)..1, displacement s) = 0 := by
    rw [integral_eq_integral_of_support_subset (supported.trans K.support_subset),
      ← integral_eq_integral_of_support_subset (supported.trans (bump_support positive le_rfl
        le_rfl)), localIntegral]
  have prod : Continuous fun s ↦ s * K.density s := continuous_id.mul K.smooth.continuous
  have constProd : Continuous fun s ↦ center * K.density s :=
    continuous_const.mul K.smooth.continuous
  simp only [displacement, sub_mul] at centeredIntegral
  rw [intervalIntegral.integral_sub (prod.intervalIntegrable _ _)
    (constProd.intervalIntegrable _ _), intervalIntegral.integral_const_mul, K.mass, mul_one,
    sub_eq_zero] at centeredIntegral
  exact centeredIntegral

private def broadKernel : Kernel := bumpKernel 0 1 (by norm_num) (by norm_num) (by norm_num)

private def lowerNarrowKernel : Kernel :=
  bumpKernel (-1 / 4) (1 / 16) (by norm_num) (by norm_num) (by norm_num)

private def upperNarrowKernel : Kernel :=
  bumpKernel (1 / 2) (1 / 16) (by norm_num) (by norm_num) (by norm_num)

private def mixture (f g h : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * f s + (1 / 3) * g s + (1 / 6) * h s

private theorem integral_mixture {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (a b : ℝ) :
    (∫ s in a..b, mixture f g h s) =
      (1 / 2) * (∫ s in a..b, f s) + (1 / 3) * (∫ s in a..b, g s) +
        (1 / 6) * (∫ s in a..b, h s) := by
  have fInt : IntervalIntegrable (fun s ↦ (1 / 2) * f s) volume a b :=
    (continuous_const.mul hf).intervalIntegrable a b
  have gInt : IntervalIntegrable (fun s ↦ (1 / 3) * g s) volume a b :=
    (continuous_const.mul hg).intervalIntegrable a b
  have hInt : IntervalIntegrable (fun s ↦ (1 / 6) * h s) volume a b :=
    (continuous_const.mul hh).intervalIntegrable a b
  unfold mixture
  rw [integral_add (fInt.add gInt) hInt, integral_add fInt gInt]
  simp only [intervalIntegral.integral_const_mul]

/-- An even broad half-bump plus narrow bumps of mass one third at -1/4 and one sixth at 1/2. -/
def centeredKernel : Kernel where
  density := mixture broadKernel.density lowerNarrowKernel.density upperNarrowKernel.density
  smooth := (contDiff_const.mul broadKernel.smooth).add
    (contDiff_const.mul lowerNarrowKernel.smooth) |>.add
    (contDiff_const.mul upperNarrowKernel.smooth)
  nonneg s := by
    dsimp [mixture]
    have := broadKernel.nonneg s
    have := lowerNarrowKernel.nonneg s
    have := upperNarrowKernel.nonneg s
    positivity
  zero_outside s hs := by
    simp [mixture, broadKernel.zero_outside s hs, lowerNarrowKernel.zero_outside s hs,
      upperNarrowKernel.zero_outside s hs]
  mass := by
    rw [integral_mixture broadKernel.smooth.continuous lowerNarrowKernel.smooth.continuous
      upperNarrowKernel.smooth.continuous, broadKernel.mass, lowerNarrowKernel.mass,
      upperNarrowKernel.mass]
    norm_num

theorem centeredKernel_firstMoment : centeredKernel.firstMoment = 0 := by
  have broad : broadKernel.firstMoment = 0 := bumpKernel_firstMoment _ _ _ _ _
  have lower : lowerNarrowKernel.firstMoment = -1 / 4 := bumpKernel_firstMoment _ _ _ _ _
  have upper : upperNarrowKernel.firstMoment = 1 / 2 := bumpKernel_firstMoment _ _ _ _ _
  change (∫ s in (-1 : ℝ)..1, s * mixture broadKernel.density lowerNarrowKernel.density
    upperNarrowKernel.density s) = 0
  calc
    _ = ∫ s in (-1 : ℝ)..1, mixture (fun r ↦ r * broadKernel.density r)
          (fun r ↦ r * lowerNarrowKernel.density r) (fun r ↦ r * upperNarrowKernel.density r) s := by
      apply intervalIntegral.integral_congr
      intro s _
      unfold mixture
      ring
    _ = _ := by
      rw [integral_mixture (f := fun r ↦ r * broadKernel.density r)
        (g := fun r ↦ r * lowerNarrowKernel.density r)
        (h := fun r ↦ r * upperNarrowKernel.density r)
        (continuous_id.mul broadKernel.smooth.continuous)
        (continuous_id.mul lowerNarrowKernel.smooth.continuous)
        (continuous_id.mul upperNarrowKernel.smooth.continuous)]
      change (1 / 2) * broadKernel.firstMoment + (1 / 3) * lowerNarrowKernel.firstMoment +
        (1 / 6) * upperNarrowKernel.firstMoment = 0
      rw [broad, lower, upper]
      norm_num

theorem reflectedCenteredKernel_firstMoment : centeredKernel.reflect.firstMoment = 0 := by
  rw [Kernel.firstMoment_reflect, centeredKernel_firstMoment, neg_zero]

theorem centeredKernel_cumulative_zero : centeredKernel.cumulative 0 = 7 / 12 := by
  have broad : broadKernel.cumulative 0 = 1 / 2 :=
    broadKernel.cumulative_zero_of_even ((bump 0 1 (by norm_num)).normed_neg (μ := volume))
  have lower : lowerNarrowKernel.cumulative 0 = 1 :=
    (integral_eq_integral_of_support_subset
      (bump_support (center := (-1 / 4 : ℝ)) (radius := 1 / 16)
        (by norm_num) (by norm_num) (by norm_num))).trans lowerNarrowKernel.integral_density
  have upper : upperNarrowKernel.cumulative 0 = 0 := by
    apply integral_zero_ae
    refine Filter.Eventually.of_forall fun s hs ↦ notMem_support.mp fun supp ↦ ?_
    rw [uIoc_of_le (show (-1 : ℝ) ≤ 0 by norm_num)] at hs
    have above := bump_support (center := (1 / 2 : ℝ)) (radius := 1 / 16)
      (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num) supp
    exact above.1.not_ge hs.2
  change (∫ s in (-1 : ℝ)..0, mixture broadKernel.density lowerNarrowKernel.density
    upperNarrowKernel.density s) = 7 / 12
  rw [integral_mixture broadKernel.smooth.continuous lowerNarrowKernel.smooth.continuous
    upperNarrowKernel.smooth.continuous]
  change (1 / 2) * broadKernel.cumulative 0 + (1 / 3) * lowerNarrowKernel.cumulative 0 +
    (1 / 6) * upperNarrowKernel.cumulative 0 = 7 / 12
  rw [broad, lower, upper]
  norm_num

theorem reflectedCenteredKernel_cumulative_zero : centeredKernel.reflect.cumulative 0 = 5 / 12 := by
  rw [Kernel.cumulative_reflect_zero, centeredKernel_cumulative_zero]
  norm_num

private theorem integral_mix {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (weight a b : ℝ) :
    (∫ s in a..b, (1 - weight) * f s + weight * g s) =
      (1 - weight) * (∫ s in a..b, f s) + weight * (∫ s in a..b, g s) := by
  have fInt : IntervalIntegrable (fun s ↦ (1 - weight) * f s) volume a b :=
    (continuous_const.mul hf).intervalIntegrable a b
  have gInt : IntervalIntegrable (fun s ↦ weight * g s) volume a b :=
    (continuous_const.mul hg).intervalIntegrable a b
  rw [integral_add fInt gInt, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

namespace Kernel

/-- A convex mixture of smooth probability kernels on the same layer. -/
def mix (K L : Kernel) (weight : ℝ) (convex : weight ∈ Icc (0 : ℝ) 1) : Kernel where
  density s := (1 - weight) * K.density s + weight * L.density s
  smooth := (contDiff_const.mul K.smooth).add (contDiff_const.mul L.smooth)
  nonneg s := add_nonneg (mul_nonneg (sub_nonneg.mpr convex.2) (K.nonneg s))
    (mul_nonneg convex.1 (L.nonneg s))
  zero_outside s hs := by simp [K.zero_outside s hs, L.zero_outside s hs]
  mass := by
    rw [integral_mix K.smooth.continuous L.smooth.continuous, K.mass, L.mass,
      mul_one, mul_one, sub_add_cancel]

theorem cumulative_mix (K L : Kernel) (weight : ℝ) (convex : weight ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    (K.mix L weight convex).cumulative s = (1 - weight) * K.cumulative s + weight * L.cumulative s :=
  integral_mix K.smooth.continuous L.smooth.continuous weight (-1) s

theorem firstMoment_mix (K L : Kernel) (weight : ℝ) (convex : weight ∈ Icc (0 : ℝ) 1) :
    (K.mix L weight convex).firstMoment = (1 - weight) * K.firstMoment + weight * L.firstMoment := by
  calc
    _ = ∫ s in (-1 : ℝ)..1, (1 - weight) * (s * K.density s) +
          weight * (s * L.density s) := by
      apply intervalIntegral.integral_congr
      intro s _
      change s * ((1 - weight) * K.density s + weight * L.density s) =
        (1 - weight) * (s * K.density s) + weight * (s * L.density s)
      ring
    _ = _ := integral_mix (f := fun s ↦ s * K.density s) (g := fun s ↦ s * L.density s)
      (continuous_id.mul K.smooth.continuous) (continuous_id.mul L.smooth.continuous) weight (-1) 1

end Kernel

/-- Smooth centered kernels realize all center weights between the two exact examples. -/
def centeredKernelForWeight (p : ℝ) (hp : p ∈ Icc (5 / 12 : ℝ) (7 / 12)) : Kernel :=
  centeredKernel.reflect.mix centeredKernel (6 * (p - 5 / 12))
    ⟨by linarith [hp.1], by linarith [hp.2]⟩

theorem centeredKernelForWeight_cumulative_zero (p : ℝ) (hp : p ∈ Icc (5 / 12 : ℝ) (7 / 12)) :
    (centeredKernelForWeight p hp).cumulative 0 = p := by
  rw [centeredKernelForWeight, Kernel.cumulative_mix, centeredKernel_cumulative_zero,
    reflectedCenteredKernel_cumulative_zero]
  ring

theorem centeredKernelForWeight_firstMoment (p : ℝ) (hp : p ∈ Icc (5 / 12 : ℝ) (7 / 12)) :
    (centeredKernelForWeight p hp).firstMoment = 0 := by
  rw [centeredKernelForWeight, Kernel.firstMoment_mix, centeredKernel_firstMoment,
    reflectedCenteredKernel_firstMoment, mul_zero, mul_zero, add_zero]

/-- The coefficient of the upper trace in the discontinuous outer field. -/
def step : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun _ ↦ 1)

private theorem step_intervalIntegrable (a b : ℝ) : IntervalIntegrable step volume a b := by
  have constant : IntervalIntegrable (fun _ ↦ (1 : ℝ)) volume a b := intervalIntegrable_const
  exact ⟨constant.1.indicator measurableSet_Ioi, constant.2.indicator measurableSet_Ioi⟩

private theorem integral_step {ε : ℝ} (positive : 0 < ε) :
    (∫ z in -ε..ε, step z) = ε := by
  have sets : Ioi (0 : ℝ) ∩ Ioc (-ε) ε = Ioc 0 ε := by
    ext z
    constructor
    · exact fun h ↦ ⟨h.1, h.2.2⟩
    · exact fun h ↦ ⟨h.1, (neg_neg_of_pos positive).trans h.1, h.2⟩
  rw [integral_of_le (neg_le_self positive.le), step,
    MeasureTheory.integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, sets, ← integral_of_le positive.le]
  simp

/-- Normal-coordinate integration of a fixed tangential jump multiplied by the change of weight. -/
theorem Kernel.integral_tangential_correction (K : Kernel) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ε : ℝ} (positive : 0 < ε) (jump : E) :
    (∫ z in -ε..ε, (K.cumulative (z / ε) - step z) • jump) = (-(ε * K.firstMoment)) • jump := by
  have cont : Continuous fun z ↦ K.cumulative (z / ε) :=
    K.cumulative_contDiff.continuous.comp (continuous_id.div_const ε)
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_sub
    (cont.intervalIntegrable _ _) (step_intervalIntegrable _ _), integral_step positive,
    intervalIntegral.integral_comp_div K.cumulative positive.ne']
  simp only [neg_div, div_self positive.ne', K.integral_cumulative, smul_eq_mul]
  congr 1
  ring

/-- At any positive half-width, centered probability kernels preserve the whole-layer correction
while allowing distinct weights at the invariant center plane. -/
theorem centered_kernels_different_center :
    ∃ K L : Kernel,
      K.firstMoment = 0 ∧ L.firstMoment = 0 ∧
      K.cumulative 0 = 7 / 12 ∧ L.cumulative 0 = 5 / 12 ∧
      ∀ ε : ℝ, 0 < ε → ∀ jump : ℝ × ℝ,
        (∫ z in -ε..ε, (K.cumulative (z / ε) - step z) • jump) = 0 ∧
        (∫ z in -ε..ε, (L.cumulative (z / ε) - step z) • jump) = 0 := by
  refine ⟨centeredKernel, centeredKernel.reflect, centeredKernel_firstMoment,
    reflectedCenteredKernel_firstMoment, centeredKernel_cumulative_zero,
    reflectedCenteredKernel_cumulative_zero, fun ε positive jump ↦ ⟨?_, ?_⟩⟩
  · rw [Kernel.integral_tangential_correction _ positive, centeredKernel_firstMoment,
      mul_zero, neg_zero, zero_smul]
  · rw [Kernel.integral_tangential_correction _ positive, reflectedCenteredKernel_firstMoment,
      mul_zero, neg_zero, zero_smul]

/-- When the tangential divergence is common to both sides, rescaling the normal coordinate
keeps the linear physical-time rate of its equation. -/
theorem hasDerivAt_rescaled_normal {z : ℝ → ℝ} {t k ε : ℝ}
    (physical : HasDerivAt z (-k * z t) t) :
    HasDerivAt (fun u ↦ z u / ε) (-k * (z t / ε)) t := by
  rw [← mul_div_assoc]
  exact physical.div_const ε

section NormalMatching

variable {θ W : ℝ → ℝ} {ε lower upper : ℝ}

/-- The change in the physical normal velocity across a scaled subinterval, for a common
interpolation weight and respective outer tangential divergences lower and upper. -/
theorem normal_change_eq (positive : 0 < ε) (cont : ContinuousOn θ (Icc (-1 : ℝ) 1))
    (normalDerivative : ∀ z ∈ Icc (-ε) ε,
      HasDerivAt W (-(lower + (upper - lower) * θ (z / ε))) z)
    {a b : ℝ} (left : -1 ≤ a) (ordered : a ≤ b) (right : b ≤ 1) :
    W (ε * b) - W (ε * a) =
      -ε * (lower * (b - a) + (upper - lower) * (∫ s in a..b, θ s)) := by
  have derivative (s : ℝ) (hs : s ∈ uIcc a b) :
      HasDerivAt (fun r ↦ W (ε * r)) (-ε * (lower + (upper - lower) * θ s)) s := by
    rw [uIcc_of_le ordered] at hs
    have inside : ε * s ∈ Icc (-ε) ε := by
      constructor
      · simpa using mul_le_mul_of_nonneg_left (left.trans hs.1) positive.le
      · simpa using mul_le_mul_of_nonneg_left (hs.2.trans right) positive.le
    have composed := (normalDerivative (ε * s) inside).comp s
      ((hasDerivAt_id s).const_mul ε)
    change HasDerivAt (fun r ↦ W (ε * r))
      (-(lower + (upper - lower) * θ (ε * s / ε)) * (ε * 1)) s at composed
    rw [mul_div_cancel_left₀ _ positive.ne', mul_one] at composed
    convert composed using 1
    ring
  have θCont := cont.mono (Icc_subset_Icc left right)
  have diffCont : ContinuousOn (fun s ↦ (upper - lower) * θ s) (Icc a b) :=
    continuousOn_const.mul θCont
  have sumCont : ContinuousOn (fun s ↦ lower + (upper - lower) * θ s) (Icc a b) :=
    continuousOn_const.add diffCont
  have integrandCont : ContinuousOn (fun s ↦ -ε * (lower + (upper - lower) * θ s)) (Icc a b) :=
    continuousOn_const.mul sumCont
  rw [← integral_eq_sub_of_hasDerivAt derivative (integrandCont.intervalIntegrable_of_Icc ordered),
    intervalIntegral.integral_const_mul, integral_add intervalIntegrable_const
      (diffCont.intervalIntegrable_of_Icc ordered), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul, mul_comm (b - a) lower]

/-- The exact lower and upper outer normal values separately constrain the center normal speed. -/
theorem normal_half_balances (positive : 0 < ε) (cont : ContinuousOn θ (Icc (-1 : ℝ) 1))
    (normalDerivative : ∀ z ∈ Icc (-ε) ε,
      HasDerivAt W (-(lower + (upper - lower) * θ (z / ε))) z)
    (matchLower : W (-ε) = lower * ε) (matchUpper : W ε = -upper * ε) :
    W 0 = -(ε * (upper - lower)) * (∫ s in (-1 : ℝ)..0, θ s) ∧
      W 0 = (ε * (upper - lower)) * ((∫ s in (0 : ℝ)..1, θ s) - 1) := by
  have below := normal_change_eq positive cont normalDerivative (a := -1) (b := 0)
    le_rfl (by norm_num) (by norm_num)
  have above := normal_change_eq positive cont normalDerivative (a := 0) (b := 1)
    (by norm_num) (by norm_num) le_rfl
  simp only [mul_zero, mul_neg, mul_one, sub_neg_eq_add, zero_add, sub_zero,
    matchLower, matchUpper] at below above
  constructor <;> nlinarith

/-- Exact stationarity forces the lower average to be zero and the upper average to be one
whenever the outer tangential divergences differ. -/
theorem half_integrals_of_stationary_normal (positive : 0 < ε) (unequal : upper ≠ lower)
    (cont : ContinuousOn θ (Icc (-1 : ℝ) 1))
    (normalDerivative : ∀ z ∈ Icc (-ε) ε,
      HasDerivAt W (-(lower + (upper - lower) * θ (z / ε))) z)
    (matchLower : W (-ε) = lower * ε) (matchUpper : W ε = -upper * ε)
    (stationary : W 0 = 0) :
    (∫ s in (-1 : ℝ)..0, θ s) = 0 ∧ (∫ s in (0 : ℝ)..1, θ s) = 1 := by
  have gap := mul_ne_zero positive.ne' (sub_ne_zero.mpr unequal)
  obtain ⟨below, above⟩ := normal_half_balances positive cont normalDerivative matchLower matchUpper
  exact ⟨(mul_eq_zero.mp (below.symm.trans stationary)).resolve_left (neg_ne_zero.mpr gap),
    sub_eq_zero.mp ((mul_eq_zero.mp (above.symm.trans stationary)).resolve_left gap)⟩

/-- A continuous convex weight cannot preserve both outer half-layer tangential averages. -/
theorem convex_half_integrals_incompatible (cont : ContinuousOn θ (Icc (-1 : ℝ) 1))
    (convex : ∀ s ∈ Icc (-1 : ℝ) 1, θ s ∈ Icc (0 : ℝ) 1)
    (below : (∫ s in (-1 : ℝ)..0, θ s) = 0) (above : (∫ s in (0 : ℝ)..1, θ s) = 1) :
    False := by
  by_cases centerZero : θ 0 = 0
  · have strict := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := 0) (b := 1) zero_lt_one (g := fun _ ↦ (1 : ℝ))
      (cont.mono (Icc_subset_Icc (by norm_num) le_rfl)) continuousOn_const
      (fun s hs ↦ (convex s ⟨by linarith [hs.1], hs.2⟩).2)
      ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [centerZero]; exact zero_lt_one⟩
    simp [above] at strict
  · have centerNonneg := (convex 0 (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)).1
    have strict := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := -1) (b := 0) (by norm_num) (f := fun _ ↦ (0 : ℝ)) continuousOn_const
      (cont.mono (Icc_subset_Icc le_rfl zero_le_one))
      (fun s hs ↦ (convex s ⟨hs.1.le, hs.2.trans zero_le_one⟩).1)
      ⟨0, ⟨by norm_num, le_rfl⟩, centerNonneg.lt_of_ne' centerZero⟩
    simp [below] at strict

/-- The common convex interpolation with unequal tangential divergences is incompatible with
exact outer normal matching and an invariant center plane. -/
theorem unequal_divergence_prevents_stationarity (positive : 0 < ε) (unequal : upper ≠ lower)
    (cont : ContinuousOn θ (Icc (-1 : ℝ) 1))
    (convex : ∀ s ∈ Icc (-1 : ℝ) 1, θ s ∈ Icc (0 : ℝ) 1)
    (normalDerivative : ∀ z ∈ Icc (-ε) ε,
      HasDerivAt W (-(lower + (upper - lower) * θ (z / ε))) z)
    (matchLower : W (-ε) = lower * ε) (matchUpper : W ε = -upper * ε)
    (stationary : W 0 = 0) : False := by
  obtain ⟨below, above⟩ := half_integrals_of_stationary_normal positive unequal cont
    normalDerivative matchLower matchUpper stationary
  exact convex_half_integrals_incompatible cont convex below above

end NormalMatching

/-- A symmetric smooth profile matches both full outer normal laws in the unequal case
with divergences one and two. Its center speed is strictly negative and scales with the width. -/
theorem total_balance_allows_center_drift {ε : ℝ} (positive : 0 < ε) :
    ∃ (K : Kernel) (W : ℝ → ℝ),
      (∀ s, K.density (-s) = K.density s) ∧
      (∫ s in (-1 : ℝ)..1, K.cumulative s) = 1 ∧
      ContDiff ℝ ∞ W ∧
      (∀ z, HasDerivAt W (-(1 + K.cumulative (z / ε))) z) ∧
      (∀ z ≤ -ε, W z = -z) ∧ (∀ z ≥ ε, W z = -2 * z) ∧
      W 0 = -ε * (∫ s in (-1 : ℝ)..0, K.cumulative s) ∧ W 0 < 0 := by
  let K := broadKernel
  let J (s : ℝ) := ∫ r in (-1 : ℝ)..s, K.cumulative r
  let W (z : ℝ) := -z - ε * J (z / ε)
  have even : ∀ s, K.density (-s) = K.density s :=
    (bump 0 1 (by norm_num)).normed_neg (μ := volume)
  have whole : (∫ s in (-1 : ℝ)..1, K.cumulative s) = 1 := by
    rw [K.integral_cumulative, show K.firstMoment = 0 from bumpKernel_firstMoment _ _ _ _ _,
      sub_zero]
  have continuous := K.cumulative_contDiff.continuous
  have jDeriv (s : ℝ) : HasDerivAt J (K.cumulative s) s :=
    integral_hasDerivAt_right (continuous.intervalIntegrable _ _)
      continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt
  have normalDeriv (z : ℝ) : HasDerivAt W (-(1 + K.cumulative (z / ε))) z := by
    have shifted := (jDeriv (z / ε)).comp z ((hasDerivAt_id z).div_const ε)
    have derivative := (hasDerivAt_id z).neg.sub (shifted.const_mul ε)
    change HasDerivAt W (-1 - ε * (K.cumulative (z / ε) * (1 / ε))) z at derivative
    have coefficient : -1 - ε * (K.cumulative (z / ε) * (1 / ε)) =
        -(1 + K.cumulative (z / ε)) := by
      simp only [one_div, mul_left_comm ε, mul_inv_cancel₀ positive.ne', mul_one]
      ring
    rwa [coefficient] at derivative
  have smooth : ContDiff ℝ ∞ W := by
    rw [contDiff_infty_iff_deriv, show deriv W = _ from funext fun z ↦ (normalDeriv z).deriv]
    exact ⟨fun z ↦ (normalDeriv z).differentiableAt,
      (contDiff_const.add (K.cumulative_contDiff.comp (contDiff_id.div_const ε))).neg⟩
  have jLeft (s : ℝ) (hs : s ≤ -1) : J s = 0 := by
    have reverse : (∫ r in s..(-1 : ℝ), K.cumulative r) = 0 := by
      apply integral_zero_ae
      exact Filter.Eventually.of_forall fun r hr ↦ K.cumulative_eq_zero (uIoc_of_le hs ▸ hr).2
    change (∫ r in (-1 : ℝ)..s, K.cumulative r) = 0
    rw [integral_symm s (-1), reverse, neg_zero]
  have jRight (s : ℝ) (hs : 1 ≤ s) : J s = s := by
    have tail : (∫ r in (1 : ℝ)..s, K.cumulative r) = s - 1 := by
      calc
        _ = ∫ _ in (1 : ℝ)..s, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hs]
          exact fun r hr ↦ K.cumulative_eq_one hr.1
        _ = _ := by simp
    have split := integral_add_adjacent_intervals
      (continuous.intervalIntegrable (μ := volume) (-1) 1) (continuous.intervalIntegrable 1 s)
    change (∫ r in (-1 : ℝ)..1, K.cumulative r) +
      (∫ r in (1 : ℝ)..s, K.cumulative r) = J s at split
    rw [whole, tail] at split
    linarith
  have lowerIntegral : 0 < ∫ r in (-1 : ℝ)..0, K.cumulative r := by
    have atCenter : 0 < K.cumulative 0 := by
      rw [K.cumulative_zero_of_even even]
      norm_num
    have strict := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := -1) (b := 0) (f := fun _ ↦ (0 : ℝ)) (by norm_num) continuousOn_const
      continuous.continuousOn (fun r _ ↦ (K.cumulative_mem_Icc r).1)
      ⟨0, ⟨by norm_num, le_rfl⟩, atCenter⟩
    simpa only [intervalIntegral.integral_zero] using strict
  refine ⟨K, W, even, whole, smooth, normalDeriv, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have scaled : z / ε ≤ -1 := (div_le_iff₀ positive).2 (by simpa using hz)
    simp [W, jLeft _ scaled]
  · intro z hz
    have scaled : 1 ≤ z / ε := (le_div_iff₀ positive).2 (by simpa using hz)
    change -z - ε * J (z / ε) = -2 * z
    rw [jRight _ scaled, ← mul_div_assoc, mul_div_cancel_left₀ _ positive.ne']
    ring
  · simp only [W, J, neg_zero, zero_div, zero_sub, neg_mul]
  · simpa only [W, J, neg_zero, zero_div, zero_sub] using
      neg_lt_zero.mpr (mul_pos positive lowerIntegral)

end

end Navier.SwappedFace.SmoothingProfile
