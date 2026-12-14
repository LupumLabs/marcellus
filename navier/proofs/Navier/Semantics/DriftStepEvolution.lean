import Navier.Semantics.DriftStepProfile

/-! Positive-time evolution of the finite-slab laminar image profile. -/

namespace Navier.Semantics.DriftStepProfile

open Set Filter Real Finset MeasureTheory Erfc ErfcShape ErfcIntegrals DriftSlab
open FreeSurfaceModeFamily DriftPort
open scoped Topology

set_option autoImplicit false

noncomputable section

private def speedAtScale (h d s : ℝ) : ℝ :=
  h * ∫ σ in (0 : ℝ)..s, slabShape (h / d) ((h / d) * (1 - σ))

private def lowerImage (h s : ℝ) (n : ℕ) : ℝ := n * h + h * (1 - s) / 2
private def upperImage (h s : ℝ) (n : ℕ) : ℝ := (n + 1) * h - h * (1 - s) / 2

private def speedImage (h s : ℝ) (N : ℕ) (d : ℝ) : ℝ :=
  ∑ n ∈ range N, (-1 : ℝ) ^ n *
    (2 * (d * ierfc (lowerImage h s n / d) - d * ierfc (upperImage h s n / d)))

private theorem lowerImage_scale (h s d : ℝ) (n : ℕ) :
    lowerImage h s n / d = n * (h / d) + (h / d) * (1 - s) / 2 := by
  simp only [lowerImage, add_div, mul_div_assoc]
  ring

private theorem upperImage_scale (h s d : ℝ) (n : ℕ) :
    upperImage h s n / d = (n + 1) * (h / d) - (h / d) * (1 - s) / 2 := by
  simp only [upperImage, sub_div, mul_div_assoc]
  ring

private theorem hasDerivAt_scale_ierfc (a : ℝ) {d : ℝ} (positive : 0 < d) :
    HasDerivAt (fun d => d * ierfc (a / d))
      (rootPi * exp (-(a / d) ^ 2)) d := by
  have inverse := (hasDerivAt_id' d).inv positive.ne'
  have ratio : HasDerivAt (fun d => a / d) (-(a / d ^ 2)) d := by
    have value := inverse.const_mul a
    change HasDerivAt (fun z : ℝ => a * z⁻¹) (a * (-1 * (d ^ 2)⁻¹)) d at value
    rw [show a * (-1 * (d ^ 2)⁻¹) = -(a / d ^ 2) by rw [div_eq_mul_inv]; ring] at value
    simpa only [div_eq_mul_inv] using value
  have calculated := (hasDerivAt_id' d).mul ((hasDerivAt_ierfc (a / d)).comp d ratio)
  refine calculated.congr_deriv ?_
  simp only [Function.comp_apply, one_mul, ierfc]
  field_simp [positive.ne']
  ring

private theorem hasDerivAt_speedImage (h s : ℝ) (N : ℕ) {d : ℝ} (positive : 0 < d) :
    HasDerivAt (speedImage h s N)
      (2 * rootPi * curveImage (h / d) ((h / d) * (1 - s)) N) d := by
  unfold speedImage
  have finite := HasDerivAt.fun_sum (u := range N)
    (A := fun n d => (-1 : ℝ) ^ n *
      (2 * (d * ierfc (lowerImage h s n / d) - d * ierfc (upperImage h s n / d))))
    (fun n _ => (((hasDerivAt_scale_ierfc (lowerImage h s n) positive).sub
      (hasDerivAt_scale_ierfc (upperImage h s n) positive)).const_mul 2).const_mul ((-1 : ℝ) ^ n))
  refine finite.congr_deriv ?_
  simp only [curveImage, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [lowerImage_scale, upperImage_scale]
  ring

private theorem speedImage_eq_integral {h d s : ℝ} (scale : 0 < d) (N : ℕ) :
    speedImage h s N d = h * (∫ σ in (0 : ℝ)..s, slabImage (h / d) ((h / d) * (1 - σ)) N) := by
  let F := fun σ => speedImage h σ N d
  have depthDeriv (σ : ℝ) : HasDerivAt F (h * slabImage (h / d) ((h / d) * (1 - σ)) N) σ := by
    unfold F speedImage
    have scaled : HasDerivAt (fun z : ℝ => h * (1 - z) / 2) (h * (-1) / 2) σ :=
      (((hasDerivAt_id' σ).const_sub 1).const_mul h).div_const 2
    have lower (n : ℕ) : HasDerivAt (fun σ : ℝ => lowerImage h σ n / d) (-(h / (2 * d))) σ := by
      have raw := ((hasDerivAt_const σ ((n : ℝ) * h)).add scaled).div_const d
      exact raw.congr_deriv (by field_simp [scale.ne']; ring)
    have upper (n : ℕ) : HasDerivAt (fun σ : ℝ => upperImage h σ n / d) (h / (2 * d)) σ := by
      have raw := ((hasDerivAt_const σ (((n : ℝ) + 1) * h)).sub scaled).div_const d
      exact raw.congr_deriv (by field_simp [scale.ne']; ring)
    have finite := HasDerivAt.fun_sum (u := range N)
      (A := fun n σ => (-1 : ℝ) ^ n *
        (2 * (d * ierfc (lowerImage h σ n / d) - d * ierfc (upperImage h σ n / d))))
      (fun n _ => (((((hasDerivAt_ierfc (lowerImage h σ n / d)).comp σ (lower n)).const_mul d).sub
        (((hasDerivAt_ierfc (upperImage h σ n / d)).comp σ (upper n)).const_mul d)).const_mul 2).const_mul
        ((-1 : ℝ) ^ n))
    refine finite.congr_deriv ?_
    simp only [slabImage, mul_sum]
    apply sum_congr rfl
    intro n _
    rw [lowerImage_scale, upperImage_scale]
    field_simp [scale.ne']
    ring
  have atBed : F 0 = 0 := by
    unfold F speedImage
    apply sum_eq_zero
    intro n _
    have same : lowerImage h 0 n = upperImage h 0 n := by
      unfold lowerImage upperImage
      ring
    rw [same, sub_self, mul_zero, mul_zero]
  have continuous : Continuous (fun σ : ℝ => slabImage (h / d) ((h / d) * (1 - σ)) N) :=
    (continuous_slabImage (h / d) N).comp (by fun_prop)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun σ _ => depthDeriv σ) ((continuous.const_mul h).intervalIntegrable 0 s)
  rw [atBed, sub_zero, intervalIntegral.integral_const_mul] at ftc
  exact ftc.symm

private theorem slab_tendstoUniformlyOn {R : ℝ} (positive : 0 < R) :
    TendstoUniformlyOn (fun (N : ℕ) x => slabImage R x N) (slabShape R) atTop (Icc 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε tolerance
  have edge : Tendsto (fun N : ℕ => 2 * erfc (N * R)) atTop (𝓝 0) := by
    have limit := (tendsto_erfc.comp (tendsto_natCast_atTop_atTop.atTop_mul_const positive)).const_mul 2
    simpa only [Function.comp_apply, mul_zero] using limit
  filter_upwards [edge.eventually (gt_mem_nhds tolerance)] with N small x inside
  rw [Real.dist_eq]
  have a : (N : ℝ) * R ≤ (N + 1) * R - x / 2 := by nlinarith [inside.2]
  have b : (N : ℝ) * R ≤ N * R + x / 2 := by linarith [inside.1]
  have first := erfc_antitone a
  have last := erfc_antitone b
  have removed := erfc_nonneg ((N + 1) * R + x / 2)
  have tail := slabShape_remainder positive inside.1 N
  unfold imageBracket at tail
  linarith

private theorem speedImage_tendsto {h d s : ℝ} (depth : 0 < h) (scale : 0 < d)
    (inside : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun N => speedImage h s N d) atTop (𝓝 (speedAtScale h d s)) := by
  let R := h / d
  have positive : 0 < R := div_pos depth scale
  have mapped {σ : ℝ} (hσ : σ ∈ Icc 0 s) : R * (1 - σ) ∈ Icc 0 R := by
    have upper : σ ≤ 1 := hσ.2.trans inside.2
    exact ⟨mul_nonneg positive.le (sub_nonneg.mpr upper),
      mul_le_of_le_one_right positive.le (by linarith [hσ.1])⟩
  rw [Metric.tendsto_nhds]
  intro ε tolerance
  have near := (Metric.tendstoUniformlyOn_iff.mp (slab_tendstoUniformlyOn positive))
    (ε / (2 * h)) (div_pos tolerance (by positivity))
  filter_upwards [near] with N approx
  rw [speedImage_eq_integral scale, speedAtScale, Real.dist_eq, ← mul_sub,
    abs_mul, abs_of_pos depth]
  have shapeContinuous : ContinuousOn (fun σ : ℝ => slabShape R (R * (1 - σ))) (Icc 0 s) :=
    (slabShape_continuousOn positive.le).comp (by fun_prop) (fun _ hs => mapped hs)
  have imageContinuous : Continuous (fun σ : ℝ => slabImage R (R * (1 - σ)) N) :=
    (continuous_slabImage R N).comp (by fun_prop)
  have shapeIntegrable := shapeContinuous.intervalIntegrable_of_Icc (μ := volume) inside.1
  have imageIntegrable := imageContinuous.intervalIntegrable (μ := volume) 0 s
  have integralDiff :
      (∫ σ in (0 : ℝ)..s, slabImage R (R * (1 - σ)) N) -
          (∫ σ in (0 : ℝ)..s, slabShape R (R * (1 - σ))) =
        ∫ σ in (0 : ℝ)..s, slabImage R (R * (1 - σ)) N - slabShape R (R * (1 - σ)) :=
    (intervalIntegral.integral_sub imageIntegrable shapeIntegrable).symm
  change h * |(∫ σ in (0 : ℝ)..s, slabImage R (R * (1 - σ)) N) -
    (∫ σ in (0 : ℝ)..s, slabShape R (R * (1 - σ)))| < ε
  rw [integralDiff, ← Real.norm_eq_abs]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun σ : ℝ => slabImage R (R * (1 - σ)) N - slabShape R (R * (1 - σ)))
    (C := ε / (2 * h)) (a := 0) (b := s) (fun σ hσ => by
      rw [uIoc_of_le inside.1] at hσ
      have small := approx (R * (1 - σ)) (mapped ⟨hσ.1.le, hσ.2⟩)
      rw [dist_comm, Real.dist_eq] at small
      simpa only [Real.norm_eq_abs] using small.le)
  rw [sub_zero, abs_of_nonneg inside.1] at bound
  calc
    _ ≤ h * (ε / (2 * h) * s) := mul_le_mul_of_nonneg_left bound depth.le
    _ ≤ h * (ε / (2 * h)) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) inside.2) depth.le
    _ < ε := by
      have same : h * (ε / (2 * h)) = ε / 2 := by field_simp [depth.ne']
      rw [same]
      linarith

private theorem curve_tendsto_on_scales {h lo hi s : ℝ} (depth : 0 < h) (start : 0 < lo)
    (order : lo ≤ hi) (inside : s ∈ Icc (0 : ℝ) 1) :
    TendstoUniformlyOn (fun (N : ℕ) d => curveImage (h / d) ((h / d) * (1 - s)) N)
      (fun d => slabCurve (h / d) ((h / d) * (1 - s))) atTop (Icc lo hi) := by
  let lower := h / hi
  have positive : 0 < lower := div_pos depth (start.trans_le order)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε tolerance
  have edge : Tendsto (fun N : ℕ => 3 * exp (-((N : ℝ) * lower) ^ 2)) atTop (𝓝 0) := by
    have limit := (tendsto_gauss.comp (tendsto_natCast_atTop_atTop.atTop_mul_const positive)).const_mul 3
    simpa only [Function.comp_apply, mul_zero] using limit
  filter_upwards [edge.eventually (gt_mem_nhds tolerance)] with N small d interval
  let R := h / d
  let x := R * (1 - s)
  have scale : 0 < d := start.trans_le interval.1
  have aspect : 0 < R := div_pos depth scale
  have low : lower ≤ R := div_le_div_of_nonneg_left depth.le scale interval.2
  have x₀ : 0 ≤ x := mul_nonneg aspect.le (sub_nonneg.mpr inside.2)
  have x₁ : x ≤ R := mul_le_of_le_one_right aspect.le (by linarith [inside.1])
  have base : (0 : ℝ) ≤ N * lower := by positivity
  have lowerN : (N : ℝ) * lower ≤ N * R := mul_le_mul_of_nonneg_left low (by positivity)
  have first := gauss_anti base (lowerN.trans (show (N : ℝ) * R ≤ (N + 1) * R - x / 2 by
    nlinarith [aspect.le, x₁]))
  have second := gauss_anti base (lowerN.trans (show (N : ℝ) * R ≤ (N + 1) * R + x / 2 by
    nlinarith [aspect.le, x₀]))
  have last := gauss_anti base (lowerN.trans (show (N : ℝ) * R ≤ N * R + x / 2 by linarith))
  have tail := slabCurve_remainder aspect x₀ (by linarith [x₁, aspect.le]) N
  unfold gaussBracket at tail
  rw [Real.dist_eq]
  change |slabCurve R x - curveImage R x N| < ε
  linarith

private theorem hasDerivAt_speedAtScale {h d s : ℝ} (depth : 0 < h) (scale : 0 < d)
    (inside : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun d => speedAtScale h d s)
      (2 * rootPi * slabCurve (h / d) ((h / d) * (1 - s))) d := by
  have begin : 0 < d / 2 := by positivity
  have order : d / 2 ≤ 2 * d := by linarith
  have uniform := (curve_tendsto_on_scales depth begin order inside).mono Ioo_subset_Icc_self
  have scaled := (show UniformContinuous (fun z : ℝ => (2 * rootPi) * z) from
    uniformContinuous_const_smul (2 * rootPi)).comp_tendstoUniformlyOn uniform
  refine hasDerivAt_of_tendstoUniformlyOn
    (f := speedImage h s) (g := fun e => speedAtScale h e s)
    (f' := fun N e => 2 * rootPi * curveImage (h / e) ((h / e) * (1 - s)) N)
    (g' := fun e => 2 * rootPi * slabCurve (h / e) ((h / e) * (1 - s)))
    isOpen_Ioo scaled (Eventually.of_forall fun N e he => hasDerivAt_speedImage h s N (begin.trans he.1))
    (fun e he => speedImage_tendsto depth (begin.trans he.1) inside) ⟨by linarith, by linarith⟩

private theorem stepSpeed_eq_scale (p : Point) (S t s : ℝ) (inside : s ∈ Set.Icc 0 1) :
    stepSpeed p S t s = S * speedAtScale p.1.depth (stepScale p t) s := by
  unfold stepSpeed stepShear speedAtScale
  have integrand :
      (∫ σ in (0 : ℝ)..s, S * slabShape (stepRatio p t) (stepDepth p t σ)) =
        ∫ σ in (0 : ℝ)..s, S * slabShape (stepRatio p t) (stepRatio p t * (1 - σ)) := by
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [uIcc_of_le inside.1] at hσ
    rw [stepDepth, clamp_eq ⟨hσ.1, hσ.2.trans inside.2⟩]
  rw [integrand, intervalIntegral.integral_const_mul]
  unfold stepRatio
  ring

/-- The actual slab step speed satisfies `U_t = ν H` at each positive time. -/
theorem hasDerivAt_stepSpeed_time (p : Point) (S : ℝ) {t s : ℝ} (time : 0 < t)
    (inside : s ∈ Set.Icc 0 1) :
    HasDerivAt (fun t => stepSpeed p S t s) (kinematic p * stepCurve p S t s) t := by
  have positive : 0 < kinematic p := div_pos p.2.viscosity p.2.density
  have clock : HasDerivAt (stepScale p) (kinematic p / (2 * stepScale p t)) t := by
    have linear : HasDerivAt (fun z : ℝ => kinematic p * z) (kinematic p) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (kinematic p)
    have calculated := (Real.hasDerivAt_sqrt (mul_pos positive time).ne').comp t linear
    have same : 1 / (2 * stepScale p t) * kinematic p = kinematic p / (2 * stepScale p t) := by ring
    exact calculated.congr_deriv same
  have speed := (hasDerivAt_speedAtScale p.2.depth (stepScale_pos p time) inside).comp t clock
  have scaled := speed.const_mul S
  simp_rw [stepSpeed_eq_scale p S _ s inside]
  refine scaled.congr_deriv ?_
  unfold stepCurve stepDepth stepRatio rootPi
  rw [clamp_eq inside]
  field_simp [(stepScale_pos p time).ne', (Real.sqrt_pos.2 pi_pos).ne']

/-- The actual slab step solves `U_t = ν U_yy` at interior physical depth `y` from the surface. -/
theorem stepSpeed_physical_heat (p : Point) (S : ℝ) {t y : ℝ} (time : 0 < t)
    (depth : y ∈ Set.Ioo 0 p.1.depth) :
    let U := fun t y => stepSpeed p S t (1 - y / p.1.depth)
    let H := stepCurve p S t (1 - y / p.1.depth)
    HasDerivAt (fun z => U z y) (kinematic p * H) t ∧
      HasDerivAt (deriv (U t)) H y := by
  dsimp
  have native : 1 - y / p.1.depth ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one p.2.depth).2 depth.2), by linarith [div_pos depth.1 p.2.depth]⟩
  refine ⟨hasDerivAt_stepSpeed_time p S time (Ioo_subset_Icc_self native), ?_⟩
  have direction (x : ℝ) : HasDerivAt (fun z : ℝ => 1 - z / p.1.depth) (-(1 / p.1.depth)) x :=
    ((hasDerivAt_id' x).div_const p.1.depth).const_sub 1
  have derivative : deriv (fun x : ℝ => stepSpeed p S t (1 - x / p.1.depth)) =
      fun x => -stepShear p S t (1 - x / p.1.depth) := by
    funext x
    have first := (hasDerivAt_stepSpeed p S t (1 - x / p.1.depth)).comp x (direction x)
    exact (first.congr_deriv (by field_simp [p.2.depth.ne'])).deriv
  rw [derivative]
  have second := ((hasDerivAt_stepShear p S time native).comp y (direction y)).neg
  exact second.congr_deriv (by field_simp [p.2.depth.ne'])

end

end Navier.Semantics.DriftStepProfile

/-- info: 'Navier.Semantics.DriftStepProfile.hasDerivAt_stepSpeed_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.hasDerivAt_stepSpeed_time

/-- info: 'Navier.Semantics.DriftStepProfile.stepSpeed_physical_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftStepProfile.stepSpeed_physical_heat
