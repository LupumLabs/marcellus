import Navier.Semantics.DriftNearUniformRamp
import Navier.Semantics.DriftNearUniformWeakMoment

/-! The original ramp bounds for measurable diffusivity, using implicit weak approximants. -/

namespace Navier.Semantics.DriftNearUniformMeasurableRamp

open Filter Set MeasureTheory
open DriftNearUniformCoefficientApproximation (exists_smooth_approximation)
open DriftNearUniformEnergy (prefixMeasure)
open DriftNearUniformImplicitHistory (Data)
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformRamp (trace_and_slope_eq)
open DriftNearUniformStepComparison (barrier cumulative)
open DriftNearUniformWeakEnergy (WeakSlabSolution strong_of_weak_slabs)
open DriftNearUniformWeakLimit (exists_weak_slab_limit_from_rest)
open DriftNearUniformWeakMoment (weak_profile_bounds_of_cumulative_shape)
open DriftNearUniformWeakShape
  (cumulative_shape_of_tendsto cumulative_tendsto exists_ramp_weak_slab_with_barrier trace_primitive_eq_profile)
open DriftShearBound (profileMoment)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped ENNReal Topology

set_option autoImplicit false

noncomputable section

/-- The original measurable-coefficient ramp obeys the cumulative barrier
at every closed time and depth, on the same unique weak trace as the
cumulative shape, survival and moment bounds. -/
theorem exists_ramp_solution_with_cumulative_barrier {h T κ B qEnd : ℝ} {K : ℝ → ℝ → ℝ}
    (depth : 0 < h) (horizon : 0 < T) (positive : 0 < κ) (ordered : κ ≤ B)
    (terminalFlux : 0 ≤ qEnd)
    (measurable : AEMeasurable (Function.uncurry K) (prefixMeasure h T))
    (band : ∀ᵐ p ∂prefixMeasure h T, K p.1 p.2 ∈ Icc κ B) :
    let q (t : ℝ) := qEnd * t / T
    let cap (t : ℝ) := qEnd * t * h ^ 2 / (2 * κ * T)
    ∃ (U Uy : ℝ → ℝ → ℝ) (solution : WeakSlabSolution h T depth.le U Uy K q),
      solution.stateTrace 0 = 0 ∧
      (∀ t ∈ Icc 0 T,
        MonotoneOn (cumulative (solution.stateTrace t)) (Icc 0 h) ∧
        ConcaveOn ℝ (Icc 0 h) (cumulative (solution.stateTrace t)) ∧
        0 ≤ (∫ y in (0 : ℝ)..h, U t y) ∧
        (∫ y in (0 : ℝ)..h, U t y) ≤ cap t ∧
        profileMoment h (U t) ≤ (cap t) ^ 2 / 2 ∧
        ∀ y ∈ Icc 0 h, cumulative (solution.stateTrace t) y ≤ barrier h κ (q t) y) ∧
      ∀ {V Vy : ℝ → ℝ → ℝ} (other : WeakSlabSolution h T depth.le V Vy K q),
        other.stateTrace 0 = 0 →
          EqOn solution.stateTrace other.stateTrace (Icc 0 T) ∧
          Function.uncurry Uy =ᵐ[prefixMeasure h T] Function.uncurry Vy := by
  let q (t : ℝ) := qEnd * t / T
  let cap (t : ℝ) := qEnd * t * h ^ 2 / (2 * κ * T)
  obtain ⟨Kₙ, _, smooth, exactBand, _, _, converges⟩ :=
    exists_smooth_approximation positive ordered measurable band
  let data (n : ℕ) : Data h κ B :=
    ⟨depth.le, positive, Kₙ n, q, (smooth n).continuous, exactBand n⟩
  let approximants (n : ℕ) :=
    exists_ramp_weak_slab_with_barrier (qEnd := qEnd) (T := T)
      (data n) depth horizon terminalFlux (fun _ _ => rfl)
  choose V Vy approx initial observed using approximants
  have forcing : MemLp q 2 (timeMeasure 0 T) := (approx 0).timeForcing
  have normBound {x : ℝ} (inBand : x ∈ Icc κ B) : ‖x‖ ≤ B := by
    rw [Real.norm_of_nonneg (positive.le.trans inBand.1)]
    exact inBand.2
  have boundedCoefficient : MemLp (Function.uncurry K) ∞ (prefixMeasure h T) :=
    memLp_top_of_bound measurable.aestronglyMeasurable B (band.mono fun _ hi => normBound hi)
  have elliptic (n : ℕ) : ∀ᵐ p ∂prefixMeasure h T, κ ≤ Kₙ n p.1 p.2 :=
    Eventually.of_forall fun p => (exactBand n p.1 p.2).1
  have bounds (n : ℕ) : ∀ᵐ p ∂prefixMeasure h T, ‖Kₙ n p.1 p.2‖ ≤ B :=
    Eventually.of_forall fun p => normBound (exactBand n p.1 p.2)
  obtain ⟨U, Uy, solution, rest⟩ := exists_weak_slab_limit_from_rest depth horizon positive
    approx initial forcing boundedCoefficient elliptic bounds converges
  have atZero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, horizon.le⟩
  have sameInitial (n : ℕ) : V n 0 =ᵐ[depthMeasure h] U 0 := by
    filter_upwards [(approx n).originalProfile 0 atZero, solution.originalProfile 0 atZero]
      with y prior target
    rw [initial n, ← rest] at prior
    exact prior.symm.trans target
  have strong := strong_of_weak_slabs horizon positive forcing approx solution sameInitial
    elliptic bounds converges
  refine ⟨U, Uy, solution, rest, ?_, ?_⟩
  · intro t ht
    have velocityLp (n : ℕ) : MemLp (V n t) 2 (depthMeasure h) :=
      (Lp.memLp ((approx n).stateTrace t)).ae_eq ((approx n).originalProfile t ht)
    have targetLp : MemLp (U t) 2 (depthMeasure h) :=
      (Lp.memLp (solution.stateTrace t)).ae_eq (solution.originalProfile t ht)
    have approxTrace (n : ℕ) :
        (velocityLp n).toLp (V n t) = (approx n).stateTrace t :=
      Lp.ext ((velocityLp n).coeFn_toLp.trans ((approx n).originalProfile t ht).symm)
    have targetTrace : targetLp.toLp (U t) = solution.stateTrace t :=
      Lp.ext (targetLp.coeFn_toLp.trans (solution.originalProfile t ht).symm)
    have strongTrace : Tendsto (fun n => (approx n).stateTrace t) atTop
        (𝓝 (solution.stateTrace t)) := by
      simpa only [approxTrace, targetTrace] using
        (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => V n t) velocityLp (U t) targetLp).mpr
          (strong t ht)
    obtain ⟨monotone, concave⟩ := cumulative_shape_of_tendsto strongTrace
      (fun n => ⟨(observed n t ht).1, (observed n t ht).2.1⟩)
    have cumulativeBound (y : ℝ) (hy : y ∈ Icc 0 h) :
        cumulative (solution.stateTrace t) y ≤ barrier h κ (q t) y :=
      le_of_tendsto' (cumulative_tendsto strongTrace hy) fun n => (observed n t ht).2.2.2.2 y hy
    have bed : h ∈ Icc 0 h := ⟨depth.le, le_rfl⟩
    have nonnegative : 0 ≤ ∫ y in (0 : ℝ)..h, U t y := by
      rw [← trace_primitive_eq_profile solution ht bed]
      simpa only [cumulative, intervalIntegral.integral_same] using
        monotone ⟨le_rfl, depth.le⟩ bed depth.le
    have upper : (∫ y in (0 : ℝ)..h, U t y) ≤ cap t := by
      rw [← trace_primitive_eq_profile solution ht bed]
      exact (cumulativeBound h bed).trans_eq (by
        unfold barrier q cap
        field_simp [positive.ne', horizon.ne']
        ring)
    have actualMoment :=
      (weak_profile_bounds_of_cumulative_shape solution ht monotone concave).2
    exact ⟨monotone, concave, nonnegative, upper, actualMoment.trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ nonnegative upper 2) (by norm_num)), cumulativeBound⟩
  · intro V' Vy' other initially
    exact trace_and_slope_eq horizon positive forcing (band.mono fun _ hi => hi.1)
      solution other (rest.trans initially.symm)

/-- The same from-rest measurable-coefficient ramp has cumulative depth
shape and the physical mass and moment bounds at every closed-window time.
Its weak trace and slope are unique. -/
theorem exists_ramp_solution_shape_and_prefix_bounds {h T κ B qEnd : ℝ} {K : ℝ → ℝ → ℝ}
    (depth : 0 < h) (horizon : 0 < T) (positive : 0 < κ) (ordered : κ ≤ B)
    (terminalFlux : 0 ≤ qEnd)
    (measurable : AEMeasurable (Function.uncurry K) (prefixMeasure h T))
    (band : ∀ᵐ p ∂prefixMeasure h T, K p.1 p.2 ∈ Icc κ B) :
    let q (t : ℝ) := qEnd * t / T
    let cap (t : ℝ) := qEnd * t * h ^ 2 / (2 * κ * T)
    ∃ (U Uy : ℝ → ℝ → ℝ) (solution : WeakSlabSolution h T depth.le U Uy K q),
      solution.stateTrace 0 = 0 ∧
      (∀ t ∈ Icc 0 T,
        MonotoneOn (cumulative (solution.stateTrace t)) (Icc 0 h) ∧
        ConcaveOn ℝ (Icc 0 h) (cumulative (solution.stateTrace t)) ∧
        0 ≤ (∫ y in (0 : ℝ)..h, U t y) ∧
        (∫ y in (0 : ℝ)..h, U t y) ≤ cap t ∧
        profileMoment h (U t) ≤ (cap t) ^ 2 / 2) ∧
      ∀ {V Vy : ℝ → ℝ → ℝ} (other : WeakSlabSolution h T depth.le V Vy K q),
        other.stateTrace 0 = 0 →
          EqOn solution.stateTrace other.stateTrace (Icc 0 T) ∧
          Function.uncurry Uy =ᵐ[prefixMeasure h T] Function.uncurry Vy := by
  obtain ⟨U, Uy, solution, rest, bounds, unique⟩ :=
    exists_ramp_solution_with_cumulative_barrier depth horizon positive ordered terminalFlux measurable band
  refine ⟨U, Uy, solution, rest, fun t ht => ?_, unique⟩
  exact ⟨(bounds t ht).1, (bounds t ht).2.1, (bounds t ht).2.2.1, (bounds t ht).2.2.2.1,
    (bounds t ht).2.2.2.2.1⟩

/-- A merely measurable coefficient in a positive band admits the original
from-rest weak ramp. Its physical mass and moment satisfy the same bounds at
each time of the closed window. The weak trace and slope are unique. -/
theorem exists_ramp_solution_and_prefix_bounds {h T κ B qEnd : ℝ} {K : ℝ → ℝ → ℝ}
    (depth : 0 < h) (horizon : 0 < T) (positive : 0 < κ) (ordered : κ ≤ B)
    (terminalFlux : 0 ≤ qEnd)
    (measurable : AEMeasurable (Function.uncurry K) (prefixMeasure h T))
    (band : ∀ᵐ p ∂prefixMeasure h T, K p.1 p.2 ∈ Icc κ B) :
    let q (t : ℝ) := qEnd * t / T
    let cap (t : ℝ) := qEnd * t * h ^ 2 / (2 * κ * T)
    ∃ (U Uy : ℝ → ℝ → ℝ) (solution : WeakSlabSolution h T depth.le U Uy K q),
      solution.stateTrace 0 = 0 ∧
      (∀ t ∈ Icc 0 T,
        0 ≤ (∫ y in (0 : ℝ)..h, U t y) ∧
        (∫ y in (0 : ℝ)..h, U t y) ≤ cap t ∧
        profileMoment h (U t) ≤ (cap t) ^ 2 / 2) ∧
      ∀ {V Vy : ℝ → ℝ → ℝ} (other : WeakSlabSolution h T depth.le V Vy K q),
        other.stateTrace 0 = 0 →
          EqOn solution.stateTrace other.stateTrace (Icc 0 T) ∧
          Function.uncurry Uy =ᵐ[prefixMeasure h T] Function.uncurry Vy := by
  obtain ⟨U, Uy, solution, rest, bounds, unique⟩ :=
    exists_ramp_solution_shape_and_prefix_bounds depth horizon positive ordered terminalFlux measurable band
  exact ⟨U, Uy, solution, rest, fun t ht => (bounds t ht).2.2, unique⟩

/-- The original unit-depth, unit-flux test passes its strict moment cap on
the full closed window for every measurable coefficient in the one-percent band. -/
theorem exists_one_percent_ramp_decision {K : ℝ → ℝ → ℝ}
    (measurable : AEMeasurable (Function.uncurry K) (prefixMeasure 1 (71 / 32)))
    (band : ∀ᵐ p ∂prefixMeasure 1 (71 / 32), K p.1 p.2 ∈ Icc (99 / 100) (101 / 100)) :
    ∃ (U Uy : ℝ → ℝ → ℝ)
      (solution : WeakSlabSolution 1 (71 / 32) (by norm_num) U Uy K (fun t => t / (71 / 32))),
      solution.stateTrace 0 = 0 ∧ ∀ t ∈ Icc 0 (71 / 32),
        (∫ y in (0 : ℝ)..1, U t y) ≤ 50 / 99 ∧
        profileMoment 1 (U t) ≤ 1250 / 9801 ∧ profileMoment 1 (U t) < 23 / 64 := by
  have unitRamp : (fun t : ℝ => 1 * t / (71 / 32)) = (fun t => t / (71 / 32)) := by
    funext t
    rw [one_mul]
  rw [← unitRamp]
  obtain ⟨U, Uy, solution, rest, bounds, _⟩ := exists_ramp_solution_and_prefix_bounds
    (qEnd := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one measurable band
  refine ⟨U, Uy, solution, rest, fun t ht => ?_⟩
  let cap := 1 * t * 1 ^ 2 / (2 * (99 / 100 : ℝ) * (71 / 32))
  have timeNonnegative : 0 ≤ t := ht.1
  have nonnegative : 0 ≤ cap := by unfold cap; positivity
  have upper : cap ≤ 50 / 99 := by
    apply (div_le_iff₀ (by norm_num)).mpr
    norm_num
    exact ht.2
  have physical := bounds t ht
  have mass : (∫ y in (0 : ℝ)..1, U t y) ≤ cap := physical.2.1
  have localMoment : profileMoment 1 (U t) ≤ cap ^ 2 / 2 := physical.2.2
  have moment : profileMoment 1 (U t) ≤ 1250 / 9801 := calc
    _ ≤ cap ^ 2 / 2 := localMoment
    _ ≤ (50 / 99 : ℝ) ^ 2 / 2 := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ nonnegative upper 2) (by norm_num)
    _ = _ := by norm_num
  exact ⟨mass.trans upper, moment, moment.trans_lt (by norm_num)⟩

end
end Navier.Semantics.DriftNearUniformMeasurableRamp

/-- info: 'Navier.Semantics.DriftNearUniformMeasurableRamp.exists_ramp_solution_shape_and_prefix_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformMeasurableRamp.exists_ramp_solution_shape_and_prefix_bounds

/-- info: 'Navier.Semantics.DriftNearUniformMeasurableRamp.exists_ramp_solution_with_cumulative_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformMeasurableRamp.exists_ramp_solution_with_cumulative_barrier

/-- info: 'Navier.Semantics.DriftNearUniformMeasurableRamp.exists_ramp_solution_and_prefix_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformMeasurableRamp.exists_ramp_solution_and_prefix_bounds

/-- info: 'Navier.Semantics.DriftNearUniformMeasurableRamp.exists_one_percent_ramp_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformMeasurableRamp.exists_one_percent_ramp_decision
