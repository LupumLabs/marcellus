import Navier.Semantics.DriftNearUniformImplicitLimit
import Navier.Semantics.DriftNearUniformStepComparison

/-! Closed-window survival of the actual weak ramp trace. -/

namespace Navier.Semantics.DriftNearUniformWeakSurvival

open Filter Set MeasureTheory
open DriftNearUniformImplicitHistory
open DriftNearUniformImplicitLimit (exists_weak_slab_with_mass)
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformSlab (SlabL2)
open DriftNearUniformStepComparison (cumulative ramp_nodal_survival)
open DriftNearUniformWeakEnergy (WeakSlabSolution)
open FreeSurfaceHilbertTimeReconstruction (cell cellStart cellEnd cellEnd_eq grid grid_zero finish)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped ENNReal Topology

set_option autoImplicit false

noncomputable section

private def oneDepth (h : ℝ) : SlabL2 h := (memLp_const (1 : ℝ)).toLp (fun _ => 1)

/-- Full-depth survival is the fixed constant-depth test of the same L² state. -/
private theorem cumulative_at_bed_eq_inner {h : ℝ} (depth : 0 ≤ h) (f : SlabL2 h) :
    cumulative f h = inner ℝ f (oneDepth h) := by
  rw [cumulative, intervalIntegral.integral_of_le depth, ← integral_Icc_eq_integral_Ioc, L2.inner_def]
  change (∫ y, f y ∂depthMeasure h) = _
  apply integral_congr_ae
  have unit := (memLp_const (μ := depthMeasure h) (p := 2) (1 : ℝ)).coeFn_toLp
  filter_upwards [unit] with y actual
  have atOne : oneDepth h y = 1 := actual
  simp only [RCLike.inner_apply, conj_trivial, atOne, one_mul]

private theorem point_in_cell {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r}) {t : ℝ}
    (inside : t ∈ Ioc 0 (finish steps 0)) : ∃ i, t ∈ cell steps 0 i := by
  let nodes (k : ℕ) := grid steps 0 (min k n) (min_le_right k n)
  have within : t ∈ Ioc (nodes 0) (nodes n) := by
    simpa only [nodes, Nat.zero_min, min_self, grid_zero, finish] using inside
  obtain ⟨k, part⟩ := mem_iUnion.mp (Ioc_subset_biUnion_Ioc n nodes within)
  obtain ⟨k_in, contact⟩ := mem_iUnion.mp part
  let i : Fin n := ⟨k, Finset.mem_range.mp k_in⟩
  refine ⟨i, ?_⟩
  simpa only [nodes, min_eq_left i.isLt.le, min_eq_left (Nat.succ_le_of_lt i.isLt),
    cell, cellStart, cellEnd, i] using contact

/-- The original linear ramp bound interpolates on the exact original cells. -/
theorem ramp_affine_survival {h κ B T qEnd : ℝ} (data : Data h κ B)
    (depth : 0 < h) (horizon : 0 < T) (terminalNonnegative : 0 ≤ qEnd)
    {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r}) (fixed : finish steps 0 = T)
    (ramp : ∀ t ∈ Icc 0 T, data.q t = qEnd * t / T)
    {t : ℝ} (time : t ∈ Icc 0 T) :
    cumulative (affine data steps t) h ≤ qEnd * t * h ^ 2 / (2 * κ * T) := by
  rcases eq_or_lt_of_le time.1 with zero | positive
  · subst t
    rw [affine_zero, cumulative_at_bed_eq_inner depth.le, inner_zero_left, mul_zero, zero_mul, zero_div]
  have inside : t ∈ Ioc 0 (finish steps 0) := ⟨positive, fixed ▸ time.2⟩
  obtain ⟨i, member⟩ := point_in_cell steps inside
  let a := cellStart steps 0 i
  let b := cellEnd steps 0 i
  let α := (t - a) / (steps i).1
  let left := state data steps i i.isLt.le
  let right := state data steps (i + 1) (Nat.succ_le_of_lt i.isLt)
  have αpos : 0 ≤ α := div_nonneg (sub_nonneg.mpr member.1.le) (steps i).2.le
  have αle : α ≤ 1 := by
    apply (div_le_iff₀ (steps i).2).mpr
    have hb : t ≤ a + (steps i).1 := (cellEnd_eq steps 0 i) ▸ member.2
    linarith only [hb]
  have interp : (1 - α) * a + α * b = t := by
    have actual : α * (steps i).1 = t - a := div_mul_cancel₀ _ (steps i).2.ne'
    calc
      _ = a + α * (steps i).1 := by rw [show b = a + (steps i).1 from cellEnd_eq steps 0 i]; ring
      _ = t := by rw [actual]; ring
  have profile : affine data steps t = (1 - α) • left + α • right := by
    have actual := affine_onCell data steps i ⟨member.1.le, member.2⟩
    change affine data steps t = left + α • (right - left) at actual
    rw [actual, smul_sub, sub_smul, one_smul]
    abel
  have leftBound : cumulative left h ≤ qEnd * a * h ^ 2 / (2 * κ * T) :=
    ramp_nodal_survival data depth horizon terminalNonnegative steps fixed ramp i i.isLt.le
  have rightBound : cumulative right h ≤ qEnd * b * h ^ 2 / (2 * κ * T) :=
    ramp_nodal_survival data depth horizon terminalNonnegative steps fixed ramp (i + 1) (Nat.succ_le_of_lt i.isLt)
  calc
    cumulative (affine data steps t) h =
        (1 - α) * cumulative left h + α * cumulative right h := by
      simp only [profile, cumulative_at_bed_eq_inner depth.le, inner_add_left, real_inner_smul_left]
    _ ≤ (1 - α) * (qEnd * a * h ^ 2 / (2 * κ * T)) +
        α * (qEnd * b * h ^ 2 / (2 * κ * T)) :=
      add_le_add (mul_le_mul_of_nonneg_left leftBound (sub_nonneg.mpr αle))
        (mul_le_mul_of_nonneg_left rightBound αpos)
    _ = qEnd * t * h ^ 2 / (2 * κ * T) := by rw [← interp]; ring

/-- Scalar order survives measured weak time tests and continuity on the closed
window. Indicators supply the nonnegative tests without a boundary loss. -/
theorem closed_upper_of_weak_time_tests {T : ℝ} (horizon : 0 < T)
    {v : ℕ → ℝ → ℝ} {U cap : ℝ → ℝ}
    (vContinuous : ∀ j, ContinuousOn (v j) (Icc 0 T))
    (uContinuous : ContinuousOn U (Icc 0 T)) (capContinuous : ContinuousOn cap (Icc 0 T))
    (upper : ∀ j t, t ∈ Icc 0 T → v j t ≤ cap t)
    (limits : ∀ θ : ℝ → ℝ, MemLp θ 2 (timeMeasure 0 T) →
      Tendsto (fun j => ∫ t, θ t * v j t ∂timeMeasure 0 T) atTop
        (𝓝 (∫ t, θ t * U t ∂timeMeasure 0 T))) :
    ∀ t ∈ Icc 0 T, U t ≤ cap t := by
  have uInt : Integrable U (timeMeasure 0 T) := uContinuous.integrableOn_Icc
  have capInt : Integrable cap (timeMeasure 0 T) := capContinuous.integrableOn_Icc
  have dominated : U ≤ᵐ[timeMeasure 0 T] cap := by
    apply ae_le_of_forall_setIntegral_le uInt capInt
    intro s measurable _
    let θ := s.indicator (fun _ : ℝ => (1 : ℝ))
    have θLp : MemLp θ 2 (timeMeasure 0 T) := (memLp_const 1).indicator measurable
    have measured (g : ℝ → ℝ) :
        (∫ t, θ t * g t ∂timeMeasure 0 T) = ∫ t in s, g t ∂timeMeasure 0 T := by
      rw [← integral_indicator measurable]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        by_cases member : t ∈ s <;> simp [θ, member]
    have pairing := limits θ θLp
    simp_rw [measured] at pairing
    apply le_of_tendsto' pairing
    intro j
    have vInt : Integrable (v j) (timeMeasure 0 T) := (vContinuous j).integrableOn_Icc
    have point : v j ≤ᵐ[timeMeasure 0 T] cap :=
      (ae_restrict_mem measurableSet_Icc).mono (upper j)
    exact integral_mono_ae vInt.integrableOn capInt.integrableOn (ae_restrict_of_ae point)
  have positivePart : (fun t => max (U t - cap t) 0) =ᵐ[timeMeasure 0 T] fun _ => (0 : ℝ) :=
    dominated.mono fun _ hb => max_eq_right (sub_nonpos.mpr hb)
  have closed := MeasureTheory.Measure.eqOn_Icc_of_ae_eq volume horizon.ne positivePart
    ((uContinuous.sub capContinuous).sup continuousOn_const) continuousOn_const
  intro t inside
  exact sub_nonpos.mp ((le_max_left (U t - cap t) 0).trans_eq (closed inside))

/-- The actual closed weak ramp trace and its full-depth survival bound.
The solution is the same one witnessed by its actual affine mass limits. -/
theorem exists_ramp_weak_slab_survival {h κ B T qEnd : ℝ} (data : Data h κ B)
    (depth : 0 < h) (horizon : 0 < T) (terminalNonnegative : 0 ≤ qEnd)
    (ramp : ∀ t ∈ Icc 0 T, data.q t = qEnd * t / T) :
    ∃ (U Uy : ℝ → ℝ → ℝ) (solution : WeakSlabSolution h T data.depth U Uy data.K data.q),
      solution.stateTrace 0 = 0 ∧
      ∀ t ∈ Icc 0 T, cumulative (solution.stateTrace t) h ≤ qEnd * t * h ^ 2 / (2 * κ * T) := by
  have forcing : ContinuousOn data.q (Icc 0 T) :=
    ((continuous_id.const_mul qEnd).div_const T).continuousOn.congr ramp
  obtain ⟨widths, U, Uy, solution, indices, fixed, initial, _, _, pairing⟩ :=
    exists_weak_slab_with_mass data horizon forcing
  let v (j : ℕ) (t : ℝ) := cumulative (affine data (widths (indices j)) t) h
  let exactMass (t : ℝ) := cumulative (solution.stateTrace t) h
  let cap (t : ℝ) := qEnd * t * h ^ 2 / (2 * κ * T)
  have massContinuous {f : ℝ → SlabL2 h} (continuous : ContinuousOn f (Icc 0 T)) :
      ContinuousOn (fun t => cumulative (f t) h) (Icc 0 T) := by
    simp only [cumulative_at_bed_eq_inner depth.le]
    exact continuous.inner continuousOn_const
  refine ⟨U, Uy, solution, initial, ?_⟩
  change ∀ t ∈ Icc 0 T, exactMass t ≤ cap t
  apply closed_upper_of_weak_time_tests horizon (v := v)
    (fun j => massContinuous (affine_continuous data (widths (indices j))).continuousOn)
    (massContinuous solution.stateContinuous) (by dsimp only [cap]; fun_prop)
  · intro j t ht
    exact ramp_affine_survival data depth horizon terminalNonnegative (widths (indices j))
      (fixed (indices j)) ramp ht
  · intro θ test
    simpa only [v, exactMass, cumulative_at_bed_eq_inner depth.le] using pairing θ test (oneDepth h)


/-- The final survival functional integrates the original velocity profile,
using the witness's a.e. depth contact at that same closed-window time. -/
theorem trace_survival_eq_profile {h T : ℝ} {depth : 0 ≤ h} {U Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : WeakSlabSolution h T depth U Uy K q) {t : ℝ} (time : t ∈ Icc 0 T) :
    cumulative (solution.stateTrace t) h = ∫ y in (0 : ℝ)..h, U t y := by
  unfold cumulative
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le depth]
  exact ae_mono (Measure.restrict_mono_set _ Ioc_subset_Icc_self) (solution.originalProfile t time)

end
end Navier.Semantics.DriftNearUniformWeakSurvival

/-- info: 'Navier.Semantics.DriftNearUniformWeakSurvival.ramp_affine_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakSurvival.ramp_affine_survival

/-- info: 'Navier.Semantics.DriftNearUniformWeakSurvival.closed_upper_of_weak_time_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakSurvival.closed_upper_of_weak_time_tests

/-- info: 'Navier.Semantics.DriftNearUniformWeakSurvival.exists_ramp_weak_slab_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakSurvival.exists_ramp_weak_slab_survival

/-- info: 'Navier.Semantics.DriftNearUniformWeakSurvival.trace_survival_eq_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakSurvival.trace_survival_eq_profile
