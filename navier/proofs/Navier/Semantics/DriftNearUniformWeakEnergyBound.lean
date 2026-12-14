import Navier.Semantics.DriftNearUniformSections

/-! The original surface work controls the physical from-rest trace and
slope energy uniformly under one positive ellipticity lower bound. -/

namespace Navier.Semantics.DriftNearUniformWeakEnergyBound

open Set Filter MeasureTheory
open DriftNearUniformEnergy (prefixMeasure)
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformSlab (SlabL2 inclusion traceAt traceAt_eq_integral)
open DriftNearUniformWeakEnergy (WeakSlabSolution weakRhs)
open DriftNearUniformSections (time_depth_measure)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceHilbertWeakEnergy (weak_energy_representative dual_action_integrable)
open scoped Topology ENNReal

set_option autoImplicit false

noncomputable section

private theorem surface_square_le {h : ℝ} (depth : 0 ≤ h) (f : SlabL2 h) :
    traceAt h 0 f ^ 2 ≤ h * ‖f‖ ^ 2 := by
  let oneFit : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (depthMeasure h) := memLp_const 1
  let one := oneFit.toLp (fun _ => 1)
  have oneContact := oneFit.coeFn_toLp
  have oneSquare : ‖one‖ ^ 2 = h := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ y, (1 : ℝ) ∂depthMeasure h := by
        apply integral_congr_ae
        filter_upwards [oneContact] with y hy
        simp only [one, hy, RCLike.inner_apply, conj_trivial, mul_one]
      _ = h := by
        change (∫ y in Icc (0 : ℝ) h, (1 : ℝ)) = h
        rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply MeasurableSet.univ,
          univ_inter, Real.volume_real_Icc_of_le depth, sub_zero]
  have pairing : inner ℝ one f = ∫ y, f y ∂depthMeasure h := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [oneContact] with y hy
    simp only [one, hy, RCLike.inner_apply, conj_trivial, mul_one]
  have trace : traceAt h 0 f = -inner ℝ one f := by
    rw [traceAt_eq_integral ⟨le_rfl, depth⟩, intervalIntegral.integral_symm,
      intervalIntegral.integral_of_le depth, ← integral_Icc_eq_integral_Ioc, pairing]
  have inequality := pow_le_pow_left₀ (norm_nonneg (inner ℝ one f)) (norm_inner_le_norm one f) 2
  rw [mul_pow, oneSquare, Real.norm_eq_abs, sq_abs] at inequality
  simpa only [trace, neg_sq] using inequality

private theorem prefix_time_integrable {T t : ℝ} {f : ℝ → ℝ}
    (time : t ∈ Icc 0 T) (integrable : Integrable f (timeMeasure 0 T)) :
    IntervalIntegrable f volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le time.1).mpr
    (integrable.mono_measure (Measure.restrict_mono_set _
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right time.2))))

/-- The doubled from-rest energy inequality retains half of the elliptic
dissipation after charging the exact physical surface flux. -/
theorem from_rest_energy {h T κ : ℝ} (depth : 0 < h) (horizon : 0 < T) (positive : 0 < κ)
    {U Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : WeakSlabSolution h T depth.le U Uy K q)
    (initial : solution.stateTrace 0 = 0)
    (forcing : MemLp q 2 (timeMeasure 0 T))
    (elliptic : ∀ᵐ p ∂prefixMeasure h T, κ ≤ K p.1 p.2)
    {t : ℝ} (time : t ∈ Icc 0 T) :
    ‖solution.stateTrace t‖ ^ 2 +
        κ * (∫ s in (0 : ℝ)..t, ‖solution.slope s‖ ^ 2) ≤
      (h / κ) * ∫ s in (0 : ℝ)..t, q s ^ 2 := by
  let g := weakRhs h q solution.flux
  have gLp : MemLp g 2 (timeMeasure 0 T) :=
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (traceAt h 0)).comp_memLp' forcing).sub
      ((innerSL ℝ).comp_memLp' solution.timeFlux)
  obtain ⟨trace, _, _, energy, unique⟩ := weak_energy_representative (inclusion h depth.le)
    horizon solution.timeSlope gLp solution.weak
  have actual := unique solution.stateTrace solution.stateContinuous solution.stateFromSlope
  have atZero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, horizon.le⟩
  have balance := energy 0 atZero t time
  rw [← actual time, ← actual atZero, initial, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    at balance
  have restriction : ∀ᵐ s ∂timeMeasure 0 T, ∀ᵐ y ∂depthMeasure h, κ ≤ K s y := by
    rw [← time_depth_measure] at elliptic
    exact Measure.ae_ae_of_ae_prod elliptic
  have dissipates : ∀ᵐ s ∂timeMeasure 0 T,
      κ * ‖solution.slope s‖ ^ 2 ≤ inner ℝ (solution.flux s) (solution.slope s) := by
    filter_upwards [restriction, solution.originalSlope, solution.originalFlux]
      with s bound slope flux
    rw [← real_inner_self_eq_norm_sq]
    simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
    rw [← integral_const_mul]
    apply integral_mono_ae
    · exact ((Lp.memLp (solution.slope s)).integrable_mul (Lp.memLp (solution.slope s))).const_mul _
    · exact (Lp.memLp (solution.slope s)).integrable_mul (Lp.memLp (solution.flux s))
    · filter_upwards [bound, slope, flux] with y hy sy fy
      rw [sy, fy]
      have scaled := mul_le_mul_of_nonneg_right hy (sq_nonneg (Uy s y))
      nlinarith only [scaled]
  have pointwise : ∀ᵐ s ∂timeMeasure 0 T,
      2 * g s (solution.slope s) + κ * ‖solution.slope s‖ ^ 2 ≤ (h / κ) * q s ^ 2 := by
    filter_upwards [dissipates] with s diffusion
    let z := traceAt h 0 (solution.slope s)
    have applyG : g s (solution.slope s) = q s * z - inner ℝ (solution.flux s) (solution.slope s) := rfl
    have young : 2 * q s * z ≤ κ / h * z ^ 2 + h / κ * q s ^ 2 := by
      have square : 0 ≤ (κ * z - h * q s) ^ 2 / (κ * h) := by positivity
      have exactSquare : (κ * z - h * q s) ^ 2 / (κ * h) =
          κ / h * z ^ 2 + h / κ * q s ^ 2 - 2 * q s * z := by
        field_simp
        ring
      rw [exactSquare] at square
      linarith only [square]
    have viaSurface := mul_le_mul_of_nonneg_left (surface_square_le depth.le (solution.slope s))
      (div_nonneg positive.le depth.le)
    change κ / h * z ^ 2 ≤ κ / h * (h * ‖solution.slope s‖ ^ 2) at viaSurface
    have canceled : κ / h * (h * ‖solution.slope s‖ ^ 2) = κ * ‖solution.slope s‖ ^ 2 := by
      field_simp
    rw [canceled] at viaSurface
    rw [applyG]
    linarith only [diffusion, young, viaSurface]
  have actionInt := prefix_time_integrable time
    (dual_action_integrable (timeMeasure 0 T) solution.slope g solution.timeSlope gLp)
  have timeSlopeSq := (memLp_two_iff_integrable_sq_norm solution.timeSlope.1).mp solution.timeSlope
  have slopeInt := prefix_time_integrable time timeSlopeSq
  have forcingInt := prefix_time_integrable time forcing.integrable_sq
  have integrated := intervalIntegral.integral_mono_ae_restrict time.1
    ((actionInt.const_mul 2).add (slopeInt.const_mul κ)) (forcingInt.const_mul (h / κ))
    (ae_mono (Measure.restrict_mono_set _ (Icc_subset_Icc_right time.2)) pointwise)
  rw [intervalIntegral.integral_add (actionInt.const_mul 2) (slopeInt.const_mul κ)] at integrated
  simp only [intervalIntegral.integral_const_mul] at integrated
  linarith only [balance, integrated]

private theorem slope_energy_eq {h T : ℝ} {depth : 0 ≤ h}
    {U Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : WeakSlabSolution h T depth U Uy K q) :
    ‖solution.spaceTimeSlope.toLp (Function.uncurry Uy)‖ ^ 2 =
      ∫ t, ‖solution.slope t‖ ^ 2 ∂timeMeasure 0 T := by
  have normSq : ‖solution.spaceTimeSlope.toLp (Function.uncurry Uy)‖ ^ 2 =
      ∫ p : ℝ × ℝ, Uy p.1 p.2 ^ 2 ∂prefixMeasure h T := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [solution.spaceTimeSlope.coeFn_toLp] with p same
    simp only [same, RCLike.inner_apply, conj_trivial, Function.uncurry, pow_two]
  have integrable : Integrable (fun p : ℝ × ℝ => Uy p.1 p.2 ^ 2) (prefixMeasure h T) :=
    solution.spaceTimeSlope.integrable_sq
  rw [← time_depth_measure] at integrable
  rw [normSq, ← time_depth_measure, integral_prod _ integrable]
  apply integral_congr_ae
  filter_upwards [solution.originalSlope] with t same
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [same] with y hy
  simp only [hy, RCLike.inner_apply, conj_trivial, pow_two]

/-- A common square-integrable forcing and ellipticity floor supply both
the compactness bound and uniform decay of the initial trace. -/
theorem uniform_rest_bounds {h T κ : ℝ} (depth : 0 < h) (horizon : 0 < T) (positive : 0 < κ)
    {V Vy Kₙ : ℕ → ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (approx : ∀ n, WeakSlabSolution h T depth.le (V n) (Vy n) (Kₙ n) q)
    (initial : ∀ n, (approx n).stateTrace 0 = 0)
    (forcing : MemLp q 2 (timeMeasure 0 T))
    (elliptic : ∀ n, ∀ᵐ p ∂prefixMeasure h T, κ ≤ Kₙ n p.1 p.2) :
    (∃ C : ℝ, ∀ n, ‖(approx n).spaceTimeSlope.toLp (Function.uncurry (Vy n))‖ ≤ C) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ n t, t ∈ Icc 0 T → t ≤ δ → ‖(approx n).stateTrace t‖ ≤ ε) := by
  let cap (t : ℝ) := (h / κ) * ∫ s in (0 : ℝ)..t, q s ^ 2
  have last : T ∈ Icc 0 T := ⟨horizon.le, le_rfl⟩
  have atZero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, horizon.le⟩
  have bound (n : ℕ) : ‖(approx n).spaceTimeSlope.toLp (Function.uncurry (Vy n))‖ ^ 2 ≤ cap T / κ := by
    have estimate := from_rest_energy depth horizon positive (approx n) (initial n) forcing (elliptic n) last
    have exactGradient :
        (∫ s in (0 : ℝ)..T, ‖(approx n).slope s‖ ^ 2) =
          ‖(approx n).spaceTimeSlope.toLp (Function.uncurry (Vy n))‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le horizon.le, ← integral_Icc_eq_integral_Ioc]
      exact (slope_energy_eq (approx n)).symm
    rw [exactGradient] at estimate
    apply (le_div_iff₀ positive).mpr
    rw [mul_comm]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans estimate
  have nonnegative : 0 ≤ cap T / κ := (sq_nonneg _).trans (bound 0)
  refine ⟨⟨Real.sqrt (cap T / κ), fun n => (Real.le_sqrt (norm_nonneg _) nonnegative).2 (bound n)⟩, ?_⟩
  have qIntegrable : IntegrableOn (fun t => q t ^ 2) (uIcc (0 : ℝ) T) volume := by
    rw [uIcc_of_le horizon.le]
    exact forcing.integrable_sq
  have capContinuous : ContinuousOn cap (Icc 0 T) := by
    have primitive := intervalIntegral.continuousOn_primitive_interval qIntegrable
    rw [uIcc_of_le horizon.le] at primitive
    exact primitive.const_mul (h / κ)
  intro ε epsPositive
  have capZero : cap 0 = 0 := by simp [cap]
  have openRoom : cap 0 < ε ^ 2 := by rw [capZero]; positivity
  obtain ⟨δ, δpos, near⟩ := Metric.mem_nhdsWithin_iff.mp
    (capContinuous 0 atZero (Iio_mem_nhds openRoom))
  refine ⟨δ / 2, half_pos δpos, ?_⟩
  intro n t ht early
  have ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact early.trans_lt (half_lt_self δpos)
  have close : cap t < ε ^ 2 := near ⟨ball, ht⟩
  have energy := from_rest_energy depth horizon positive (approx n) (initial n) forcing (elliptic n) ht
  have slopeNonnegative : 0 ≤ κ * ∫ s in (0 : ℝ)..t, ‖(approx n).slope s‖ ^ 2 :=
    mul_nonneg positive.le (intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _)
  exact le_of_sq_le_sq ((le_add_of_nonneg_right slopeNonnegative).trans (energy.trans close.le)) epsPositive.le


end
end Navier.Semantics.DriftNearUniformWeakEnergyBound

/-- info: 'Navier.Semantics.DriftNearUniformWeakEnergyBound.from_rest_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakEnergyBound.from_rest_energy

/-- info: 'Navier.Semantics.DriftNearUniformWeakEnergyBound.uniform_rest_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakEnergyBound.uniform_rest_bounds
