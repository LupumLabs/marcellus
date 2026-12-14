import Navier.Semantics.DriftNearUniformWeakFlux
import Navier.Semantics.DriftNearUniformWeakEnergyBound

/-! The original mixed-boundary weak equation passes to the spacetime
weak limit of the physical slopes, with an actual closed-window trace. -/

namespace Navier.Semantics.DriftNearUniformWeakLimit

open Set Filter MeasureTheory ContinuousLinearMap
open DriftNearUniformEnergy (prefixMeasure)
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformSlab (SlabL2 inclusion traceAt)
open DriftNearUniformWeakEnergy (WeakSlabSolution weakRhs)
open DriftNearUniformSections (time_depth_measure exists_L2_sections)
open DriftNearUniformWeakFlux (exists_weak_slope_and_flux)
open FreeSurfaceHilbertTimeRegularization (timeMeasure formPivot HasWeakTimeDerivative)
open FreeSurfaceHilbertWeakEnergy (formPivot_apply weak_energy_representative)
open scoped Topology ENNReal ContDiff

set_option autoImplicit false

noncomputable section

private theorem time_test_memLp {T : ℝ} {θ : ℝ → ℝ} (continuous : Continuous θ) :
    MemLp θ 2 (timeMeasure 0 T) := by
  obtain ⟨C, upper⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous.continuousOn (s := Icc 0 T))
  refine MemLp.of_bound (continuous.continuousOn.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact upper t ht

private theorem separated_test_memLp {h T : ℝ} {θ : ℝ → ℝ}
    (test : MemLp θ 2 (timeMeasure 0 T)) (w : SlabL2 h) :
    MemLp (fun p : ℝ × ℝ => θ p.1 * w p.2) 2 (prefixMeasure h T) := by
  rw [← time_depth_measure]
  apply (memLp_two_iff_integrable_sq (test.1.comp_fst.mul (Lp.memLp w).1.comp_snd)).mpr
  change Integrable (fun p : ℝ × ℝ => (θ p.1 * w p.2) ^ 2) _
  simpa only [mul_pow] using test.integrable_sq.mul_prod (Lp.memLp w).integrable_sq

private theorem separated_pairing {h T : ℝ} {F : ℝ × ℝ → ℝ} {v : ℝ → SlabL2 h}
    (member : MemLp F 2 (prefixMeasure h T))
    (original : ∀ᵐ t ∂timeMeasure 0 T, ⇑(v t) =ᵐ[depthMeasure h] fun y => F (t, y))
    {θ : ℝ → ℝ} (test : MemLp θ 2 (timeMeasure 0 T)) (w : SlabL2 h) :
    (∫ t, θ t * inner ℝ (v t) w ∂timeMeasure 0 T) =
      ∫ p, (θ p.1 * w p.2) * F p ∂prefixMeasure h T := by
  have product : Integrable (fun p : ℝ × ℝ => (θ p.1 * w p.2) * F p)
      (prefixMeasure h T) := (separated_test_memLp test w).integrable_mul member
  rw [← time_depth_measure] at product ⊢
  rw [integral_prod _ product]
  apply integral_congr_ae
  filter_upwards [original] with t actual
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [actual] with y fit
  simp only [RCLike.inner_apply, conj_trivial, fit, mul_assoc]

private theorem rhs_memLp {h T : ℝ} {q : ℝ → ℝ} {flux : ℝ → SlabL2 h}
    (forcing : MemLp q 2 (timeMeasure 0 T)) (fluxTime : MemLp flux 2 (timeMeasure 0 T)) :
    MemLp (weakRhs h q flux) 2 (timeMeasure 0 T) :=
  (((ContinuousLinearMap.id ℝ ℝ).smulRight (traceAt h 0)).comp_memLp' forcing).sub
    ((innerSL ℝ).comp_memLp' fluxTime)

private theorem test_iff {h T : ℝ} (depth : 0 ≤ h)
    {v flux : ℝ → SlabL2 h} {V F : ℝ × ℝ → ℝ} {q θ : ℝ → ℝ}
    (slopeTime : MemLp v 2 (timeMeasure 0 T)) (fluxTime : MemLp flux 2 (timeMeasure 0 T))
    (slopePhysical : MemLp V 2 (prefixMeasure h T)) (fluxPhysical : MemLp F 2 (prefixMeasure h T))
    (slopeContact : ∀ᵐ t ∂timeMeasure 0 T, ⇑(v t) =ᵐ[depthMeasure h] fun y => V (t, y))
    (fluxContact : ∀ᵐ t ∂timeMeasure 0 T, ⇑(flux t) =ᵐ[depthMeasure h] fun y => F (t, y))
    (forcing : MemLp q 2 (timeMeasure 0 T))
    (test : MemLp θ 2 (timeMeasure 0 T)) (testDeriv : MemLp (deriv θ) 2 (timeMeasure 0 T)) :
    ((∫ t, deriv θ t • formPivot (inclusion h depth) (v t) ∂timeMeasure 0 T) =
      -(∫ t, θ t • weakRhs h q flux t ∂timeMeasure 0 T)) ↔
    (∀ w : SlabL2 h,
      (∫ p, (deriv θ p.1 * ((inclusion h depth).adjoint (inclusion h depth w)) p.2) * V p
        ∂prefixMeasure h T) +
        (∫ t, θ t * (q t * traceAt h 0 w) ∂timeMeasure 0 T) -
        (∫ p, (θ p.1 * w p.2) * F p ∂prefixMeasure h T) = 0) := by
  let I := inclusion h depth
  have massInt : Integrable (fun t => deriv θ t • formPivot I (v t)) (timeMeasure 0 T) :=
    memLp_one_iff_integrable.mp (((formPivot I).comp_memLp' slopeTime).smul testDeriv)
  have actionInt : Integrable (fun t => θ t • weakRhs h q flux t) (timeMeasure 0 T) :=
    memLp_one_iff_integrable.mp ((rhs_memLp forcing fluxTime).smul test)
  have mass (w : SlabL2 h) :
      (∫ t, deriv θ t • formPivot I (v t) ∂timeMeasure 0 T) w =
      ∫ p, (deriv θ p.1 * (I.adjoint (I w)) p.2) * V p ∂prefixMeasure h T := by
    rw [integral_apply massInt]
    simp only [smul_apply, smul_eq_mul, formPivot_apply, ← I.adjoint_inner_right]
    exact separated_pairing slopePhysical slopeContact testDeriv _
  have action (w : SlabL2 h) :
      (∫ t, θ t • weakRhs h q flux t ∂timeMeasure 0 T) w =
        (∫ t, θ t * (q t * traceAt h 0 w) ∂timeMeasure 0 T) -
        ∫ p, (θ p.1 * w p.2) * F p ∂prefixMeasure h T := by
    have forcingInt : Integrable (fun t => θ t * (q t * traceAt h 0 w)) (timeMeasure 0 T) :=
      test.integrable_mul (forcing.mul_const _)
    have fluxPair : MemLp (fun t => inner ℝ (flux t) w) 2 (timeMeasure 0 T) := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm w] using (innerSL ℝ w).comp_memLp' fluxTime
    have fluxInt : Integrable (fun t => θ t * inner ℝ (flux t) w) (timeMeasure 0 T) :=
      test.integrable_mul fluxPair
    rw [integral_apply actionInt, ← separated_pairing fluxPhysical fluxContact test w,
      ← integral_sub forcingInt fluxInt]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      simp only [weakRhs, smul_apply, smul_eq_mul, sub_apply, innerSL_apply_apply, mul_sub]
  constructor
  · intro equality w
    have atTest := congrArg (fun g : StrongDual ℝ (SlabL2 h) => g w) equality
    rw [neg_apply, mass w, action w] at atTest
    linarith only [atTest]
  · intro identity
    apply ContinuousLinearMap.ext
    intro w
    rw [neg_apply, mass w, action w]
    linarith only [identity w]

private theorem integral_toLp_test {h T : ℝ} {ψ f : ℝ × ℝ → ℝ}
    (test : MemLp ψ 2 (prefixMeasure h T)) :
    (∫ p, test.toLp ψ p * f p ∂prefixMeasure h T) = ∫ p, ψ p * f p ∂prefixMeasure h T := by
  apply integral_congr_ae
  filter_upwards [test.coeFn_toLp] with p hp
  rw [hp]

private theorem weak_limit_equation {h T : ℝ} (depth : 0 ≤ h)
    {V Vy Kₙ : ℕ → ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (approx : ∀ n, WeakSlabSolution h T depth (V n) (Vy n) (Kₙ n) q)
    (forcing : MemLp q 2 (timeMeasure 0 T))
    {u : Lp ℝ 2 (prefixMeasure h T)} {indices : ℕ → ℕ}
    (limit : ∀ ψ : Lp ℝ 2 (prefixMeasure h T),
      Tendsto (fun n => ∫ p, ψ p * Vy (indices n) p.1 p.2 ∂prefixMeasure h T)
        atTop (𝓝 (∫ p, ψ p * u p ∂prefixMeasure h T)) ∧
      Tendsto (fun n => ∫ p, (Kₙ (indices n) p.1 p.2 * Vy (indices n) p.1 p.2) * ψ p ∂prefixMeasure h T)
        atTop (𝓝 (∫ p, (K p.1 p.2 * u p) * ψ p ∂prefixMeasure h T)))
    {slope flux : ℝ → SlabL2 h}
    (slopeTime : MemLp slope 2 (timeMeasure 0 T)) (fluxTime : MemLp flux 2 (timeMeasure 0 T))
    (fluxPhysical : MemLp (fun p : ℝ × ℝ => K p.1 p.2 * u p) 2 (prefixMeasure h T))
    (slopeContact : ∀ᵐ t ∂timeMeasure 0 T, ⇑(slope t) =ᵐ[depthMeasure h] fun y => u (t, y))
    (fluxContact : ∀ᵐ t ∂timeMeasure 0 T, ⇑(flux t) =ᵐ[depthMeasure h] fun y => K t y * u (t, y)) :
    HasWeakTimeDerivative (inclusion h depth) 0 T slope (weakRhs h q flux) := by
  intro θ smooth compact support
  let I := inclusion h depth
  have test := time_test_memLp (T := T) smooth.continuous
  have testDeriv := time_test_memLp (T := T) (smooth.continuous_deriv (by norm_num))
  apply (test_iff depth slopeTime fluxTime (Lp.memLp u) fluxPhysical
    slopeContact fluxContact forcing test testDeriv).mpr
  intro w
  let ψ (p : ℝ × ℝ) := deriv θ p.1 * (I.adjoint (I w)) p.2
  let ξ (p : ℝ × ℝ) := θ p.1 * w p.2
  have ψLp : MemLp ψ 2 (prefixMeasure h T) := separated_test_memLp testDeriv _
  have ξLp : MemLp ξ 2 (prefixMeasure h T) := separated_test_memLp test _
  let surface := ∫ t, θ t * (q t * traceAt h 0 w) ∂timeMeasure 0 T
  let m (n : ℕ) := ∫ p, ψ p * Vy (indices n) p.1 p.2 ∂prefixMeasure h T
  let f (n : ℕ) := ∫ p, ξ p * (Kₙ (indices n) p.1 p.2 * Vy (indices n) p.1 p.2) ∂prefixMeasure h T
  have mLimit : Tendsto m atTop (𝓝 (∫ p, ψ p * u p ∂prefixMeasure h T)) := by
    simpa only [integral_toLp_test ψLp] using (limit (ψLp.toLp ψ)).1
  have fLimit : Tendsto f atTop (𝓝 (∫ p, ξ p * (K p.1 p.2 * u p) ∂prefixMeasure h T)) := by
    simpa only [mul_comm _ (ξLp.toLp ξ _), integral_toLp_test ξLp] using (limit (ξLp.toLp ξ)).2
  have equal (n : ℕ) : m n + surface - f n = 0 := by
    let candidate := approx (indices n)
    have fluxLp : MemLp (fun p : ℝ × ℝ => Kₙ (indices n) p.1 p.2 * Vy (indices n) p.1 p.2) 2
        (prefixMeasure h T) := candidate.spaceTimeSlope.mul candidate.coefficient
    exact (test_iff depth candidate.timeSlope candidate.timeFlux candidate.spaceTimeSlope fluxLp
      candidate.originalSlope candidate.originalFlux forcing test testDeriv).mp
      (candidate.weak θ smooth compact support) w
  have tendstoZero : Tendsto (fun n => m n + surface - f n) atTop (𝓝 0) := by
    simp only [equal, tendsto_const_nhds]
  exact tendsto_nhds_unique
    ((mLimit.add (tendsto_const_nhds (x := surface))).sub fLimit) tendstoZero

private theorem state_pairing_of_sections {h T : ℝ} (depth : 0 ≤ h)
    {F : ℝ × ℝ → ℝ} {slope trace : ℝ → SlabL2 h}
    (member : MemLp F 2 (prefixMeasure h T))
    (original : ∀ᵐ t ∂timeMeasure 0 T, ⇑(slope t) =ᵐ[depthMeasure h] fun y => F (t, y))
    (anchored : trace =ᵐ[timeMeasure 0 T] fun t => inclusion h depth (slope t))
    {θ : ℝ → ℝ} (test : MemLp θ 2 (timeMeasure 0 T)) (w : SlabL2 h) :
    (∫ t, θ t * inner ℝ (trace t) w ∂timeMeasure 0 T) =
      ∫ p, (θ p.1 * ((inclusion h depth).adjoint w) p.2) * F p ∂prefixMeasure h T := by
  rw [← separated_pairing member original test ((inclusion h depth).adjoint w)]
  apply integral_congr_ae
  filter_upwards [anchored] with t ht
  rw [ht, (inclusion h depth).adjoint_inner_right]

private theorem prefix_indicator_pair {T d : ℝ} (interval : d ∈ Icc 0 T) (f : ℝ → ℝ) :
    (∫ t, (Icc (0 : ℝ) d).indicator (fun _ => (1 : ℝ)) t * f t ∂timeMeasure 0 T) =
      ∫ t in (0 : ℝ)..d, f t := by
  classical
  have equal : (fun t => (Icc (0 : ℝ) d).indicator (fun _ => (1 : ℝ)) t * f t) =
      (Icc (0 : ℝ) d).indicator f := by
    funext t
    by_cases ht : t ∈ Icc 0 d <;> simp [Set.indicator, ht]
  rw [equal, integral_indicator measurableSet_Icc, timeMeasure,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc_right interval.2),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le interval.1]

private theorem rest_of_uniform_trace_bound {h T : ℝ} (horizon : 0 < T)
    {v : ℕ → ℝ → SlabL2 h} {U : ℝ → SlabL2 h}
    (approxContinuous : ∀ n, ContinuousOn (v n) (Icc 0 T))
    (continuous : ContinuousOn U (Icc 0 T))
    (initialBound : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ n t, t ∈ Icc 0 T → t ≤ δ → ‖v n t‖ ≤ ε)
    (weakState : ∀ θ : ℝ → ℝ, MemLp θ 2 (timeMeasure 0 T) → ∀ w : SlabL2 h,
      Tendsto (fun n => ∫ t, θ t * inner ℝ (v n t) w ∂timeMeasure 0 T) atTop
        (𝓝 (∫ t, θ t * inner ℝ (U t) w ∂timeMeasure 0 T))) :
    U 0 = 0 := by
  by_contra different
  let w := U 0
  let a := ‖w‖
  have positive : 0 < a := norm_pos_iff.mpr different
  obtain ⟨δ, δpos, upper⟩ := initialBound (a / 4) (by positivity)
  have atZero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, horizon.le⟩
  have continuousPair : ContinuousOn (fun t => inner ℝ (U t) w) (Icc 0 T) :=
    continuous.inner continuousOn_const
  have center : a ^ 2 / 2 < inner ℝ (U 0) w := by
    change a ^ 2 / 2 < inner ℝ w w
    rw [real_inner_self_eq_norm_sq]
    change a ^ 2 / 2 < a ^ 2
    nlinarith only [pow_pos positive 2]
  obtain ⟨γ, γpos, near⟩ := Metric.mem_nhdsWithin_iff.mp
    (continuousPair 0 atZero (Ioi_mem_nhds center))
  let d := min T (min δ (γ / 2))
  have dpos : 0 < d := lt_min horizon (lt_min δpos (by positivity))
  have dt : d ≤ T := min_le_left _ _
  have dδ : d ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have dγ : d < γ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self γpos)
  have interval : d ∈ Icc 0 T := ⟨dpos.le, dt⟩
  have inside : Icc (0 : ℝ) d ⊆ Icc 0 T := Icc_subset_Icc_right dt
  have lower : ∀ t ∈ Icc 0 d, a ^ 2 / 2 ≤ inner ℝ (U t) w := by
    intro t ht
    have ball : t ∈ Metric.ball (0 : ℝ) γ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt dγ
    exact (show a ^ 2 / 2 < inner ℝ (U t) w from near ⟨ball, inside ht⟩).le
  have targetLower : d * (a ^ 2 / 2) ≤ ∫ t in (0 : ℝ)..d, inner ℝ (U t) w := by
    have integrated := intervalIntegral.integral_mono_on (μ := volume) dpos.le intervalIntegrable_const
      ((continuousPair.mono inside).intervalIntegrable_of_Icc dpos.le) lower
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using integrated
  have approxUpper (n : ℕ) : (∫ t in (0 : ℝ)..d, inner ℝ (v n t) w) ≤ d * (a ^ 2 / 4) := by
    have continuousPair : ContinuousOn (fun t => inner ℝ (v n t) w) (Icc 0 d) :=
      ((approxContinuous n).inner continuousOn_const).mono inside
    have bounded : ∀ t ∈ Icc 0 d, inner ℝ (v n t) w ≤ a ^ 2 / 4 := by
      intro t ht
      calc
        _ ≤ ‖inner ℝ (v n t) w‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
        _ ≤ ‖v n t‖ * a := norm_inner_le_norm _ _
        _ ≤ (a / 4) * a := mul_le_mul_of_nonneg_right (upper n t (inside ht) (ht.2.trans dδ)) positive.le
        _ = _ := by ring
    have integrated := intervalIntegral.integral_mono_on (μ := volume) dpos.le
      (continuousPair.intervalIntegrable_of_Icc dpos.le) intervalIntegrable_const bounded
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using integrated
  have test : MemLp ((Icc (0 : ℝ) d).indicator (fun _ => (1 : ℝ))) 2 (timeMeasure 0 T) :=
    (memLp_const 1).indicator measurableSet_Icc
  have limit := weakState _ test w
  simp only [prefix_indicator_pair interval] at limit
  have targetUpper := le_of_tendsto' limit approxUpper
  have separate := mul_lt_mul_of_pos_left (show a ^ 2 / 4 < a ^ 2 / 2 by nlinarith only [pow_pos positive 2]) dpos
  exact (not_le_of_gt separate) (targetLower.trans targetUpper)

/-- A uniform physical slope energy bound gives an actual weak solution for
the limiting coefficient with the same forcing and bed anchoring. The state
is the continuous representative on the full closed time window. A uniform
small-time trace estimate preserves the from-rest condition. -/
theorem exists_weak_slab_limit {h T B C : ℝ} (depth : 0 ≤ h) (horizon : 0 < T)
    {V Vy Kₙ : ℕ → ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (approx : ∀ n, WeakSlabSolution h T depth (V n) (Vy n) (Kₙ n) q)
    (forcing : MemLp q 2 (timeMeasure 0 T))
    (boundedCoefficient : MemLp (Function.uncurry K) ∞ (prefixMeasure h T))
    (bounds : ∀ n, ∀ᵐ p ∂prefixMeasure h T, ‖Kₙ n p.1 p.2‖ ≤ B)
    (coefficients : ∀ᵐ p ∂prefixMeasure h T, Tendsto (fun n => Kₙ n p.1 p.2) atTop (𝓝 (K p.1 p.2)))
    (slopeBound : ∀ n, ‖(approx n).spaceTimeSlope.toLp (Function.uncurry (Vy n))‖ ≤ C)
    (initialBound : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ n t, t ∈ Icc 0 T → t ≤ δ → ‖(approx n).stateTrace t‖ ≤ ε) :
    ∃ (U Uy : ℝ → ℝ → ℝ) (solution : WeakSlabSolution h T depth U Uy K q),
      solution.stateTrace 0 = 0 := by
  obtain ⟨u, indices, _, _, paired⟩ := exists_weak_slope_and_flux (fun n => (approx n).coefficient.1)
    boundedCoefficient bounds coefficients (fun n => (approx n).spaceTimeSlope) slopeBound
  let F (p : ℝ × ℝ) := K p.1 p.2 * u p
  have fluxPhysical : MemLp F 2 (prefixMeasure h T) := (Lp.memLp u).mul boundedCoefficient
  obtain ⟨slope, slopeTime, slopeContact⟩ := exists_L2_sections (Lp.memLp u)
  obtain ⟨flux, fluxTime, fluxContact⟩ := exists_L2_sections fluxPhysical
  have equation := weak_limit_equation depth approx forcing paired
    slopeTime fluxTime fluxPhysical slopeContact fluxContact
  obtain ⟨trace, continuous, anchored, _, _⟩ := weak_energy_representative (inclusion h depth) horizon
    slopeTime (rhs_memLp forcing fluxTime) equation
  have weakState (θ : ℝ → ℝ) (test : MemLp θ 2 (timeMeasure 0 T)) (w : SlabL2 h) :
      Tendsto (fun n => ∫ t, θ t * inner ℝ ((approx (indices n)).stateTrace t) w ∂timeMeasure 0 T)
        atTop (𝓝 (∫ t, θ t * inner ℝ (trace t) w ∂timeMeasure 0 T)) := by
    let ψ (p : ℝ × ℝ) := θ p.1 * ((inclusion h depth).adjoint w) p.2
    have ψLp : MemLp ψ 2 (prefixMeasure h T) := separated_test_memLp test _
    have pairing (n : ℕ) : (∫ t, θ t * inner ℝ ((approx (indices n)).stateTrace t) w ∂timeMeasure 0 T) =
        ∫ p, ψ p * Vy (indices n) p.1 p.2 ∂prefixMeasure h T :=
      state_pairing_of_sections depth (approx (indices n)).spaceTimeSlope
        (approx (indices n)).originalSlope (approx (indices n)).stateFromSlope test w
    rw [funext pairing, state_pairing_of_sections depth (Lp.memLp u) slopeContact anchored test w]
    simpa only [integral_toLp_test ψLp] using (paired (ψLp.toLp ψ)).1
  have rest := rest_of_uniform_trace_bound horizon (fun n => (approx (indices n)).stateContinuous)
    continuous (fun ε hε => by
      obtain ⟨δ, pos, bound⟩ := initialBound ε hε
      exact ⟨δ, pos, fun n => bound (indices n)⟩)
    weakState
  let result : WeakSlabSolution h T depth (fun t y => trace t y) (fun t y => u (t, y)) K q := {
    stateTrace := trace
    slope := slope
    flux := flux
    stateContinuous := continuous
    stateFromSlope := anchored
    originalProfile := fun _ _ => EventuallyEq.rfl
    originalSlope := slopeContact
    originalFlux := fluxContact
    timeForcing := forcing
    timeSlope := slopeTime
    timeFlux := fluxTime
    spaceTimeSlope := Lp.memLp u
    coefficient := boundedCoefficient
    weak := equation
  }
  exact ⟨_, _, result, rest⟩

/-- The same forcing and from-rest data pass to the limiting coefficient.
The original weak equations supply both uniform estimates. -/
theorem exists_weak_slab_limit_from_rest {h T κ B : ℝ} (depth : 0 < h)
    (horizon : 0 < T) (positive : 0 < κ)
    {V Vy Kₙ : ℕ → ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (approx : ∀ n, WeakSlabSolution h T depth.le (V n) (Vy n) (Kₙ n) q)
    (initial : ∀ n, (approx n).stateTrace 0 = 0)
    (forcing : MemLp q 2 (timeMeasure 0 T))
    (boundedCoefficient : MemLp (Function.uncurry K) ∞ (prefixMeasure h T))
    (elliptic : ∀ n, ∀ᵐ p ∂prefixMeasure h T, κ ≤ Kₙ n p.1 p.2)
    (bounds : ∀ n, ∀ᵐ p ∂prefixMeasure h T, ‖Kₙ n p.1 p.2‖ ≤ B)
    (coefficients : ∀ᵐ p ∂prefixMeasure h T, Tendsto (fun n => Kₙ n p.1 p.2) atTop (𝓝 (K p.1 p.2))) :
    ∃ (U Uy : ℝ → ℝ → ℝ) (solution : WeakSlabSolution h T depth.le U Uy K q),
      solution.stateTrace 0 = 0 := by
  obtain ⟨⟨C, slopeBound⟩, initialBound⟩ := DriftNearUniformWeakEnergyBound.uniform_rest_bounds
    depth horizon positive approx initial forcing elliptic
  exact exists_weak_slab_limit depth.le horizon approx forcing boundedCoefficient bounds coefficients
    slopeBound initialBound


end
end Navier.Semantics.DriftNearUniformWeakLimit

/-- info: 'Navier.Semantics.DriftNearUniformWeakLimit.exists_weak_slab_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakLimit.exists_weak_slab_limit

/-- info: 'Navier.Semantics.DriftNearUniformWeakLimit.exists_weak_slab_limit_from_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakLimit.exists_weak_slab_limit_from_rest
