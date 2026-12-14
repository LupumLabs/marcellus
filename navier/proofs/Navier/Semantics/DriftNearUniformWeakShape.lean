import Navier.Semantics.DriftNearUniformWeakSurvival
import Navier.Semantics.DriftNearUniformMoment
import Mathlib.Analysis.Convex.Deriv

/-! Cumulative depth shape and depth moment of the same closed weak ramp trace. -/

namespace Navier.Semantics.DriftNearUniformWeakShape

open Filter Set MeasureTheory
open DriftNearUniformImplicitHistory
open DriftNearUniformImplicitLimit (exists_weak_slab_with_mass)
open DriftNearUniformLimit (depthMeasure exists_profileMoment_support)
open DriftNearUniformMoment (profileMoment_le_half_survival_sq)
open DriftNearUniformSlab (SlabL2)
open DriftNearUniformStepComparison (barrier cumulative nodal_cumulative_le nodal_velocity_shape)
open DriftNearUniformWeakEnergy (WeakSlabSolution)
open DriftNearUniformWeakSurvival (closed_upper_of_weak_time_tests ramp_affine_survival)
open DriftShearBound (profileMoment)
open FreeSurfaceHilbertTimeReconstruction (cell cellStart cellEnd cellEnd_eq grid grid_zero grid_mono finish)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped ENNReal Topology

set_option autoImplicit false

noncomputable section

private def depthTest (h y : ℝ) : SlabL2 h :=
  indicatorConstLp 2 measurableSet_Icc (measure_ne_top (depthMeasure h) (Icc 0 y)) (1 : ℝ)

private theorem cumulative_eq_inner {h y : ℝ} (f : SlabL2 h) (inside : y ∈ Icc 0 h) :
    cumulative f y = inner ℝ f (depthTest h y) := by
  rw [cumulative, intervalIntegral.integral_of_le inside.1, ← integral_Icc_eq_integral_Ioc,
    real_inner_comm (depthTest h y) f, depthTest, L2.inner_indicatorConstLp_one]
  change _ = ∫ z in Icc 0 y, f z ∂volume.restrict (Icc 0 h)
  rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc_right inside.2)]

/-- Cumulative evaluation at a fixed admitted depth is a continuous L² test. -/
theorem cumulative_tendsto {h y : ℝ} {f : ℕ → SlabL2 h} {F : SlabL2 h}
    (strong : Tendsto f atTop (𝓝 F)) (inside : y ∈ Icc 0 h) :
    Tendsto (fun n => cumulative (f n) y) atTop (𝓝 (cumulative F y)) := by
  have continuous : Continuous (fun u : SlabL2 h => cumulative u y) := by
    simp only [cumulative_eq_inner _ inside]
    exact continuous_id.inner continuous_const
  exact (continuous.tendsto F).comp strong

/-- The fixed differences and convex combinations specifying cumulative
shape pass through the strong L² limit. -/
theorem cumulative_shape_of_tendsto {h : ℝ} {f : ℕ → SlabL2 h} {F : SlabL2 h}
    (strong : Tendsto f atTop (𝓝 F))
    (shape : ∀ n, MonotoneOn (cumulative (f n)) (Icc 0 h) ∧
      ConcaveOn ℝ (Icc 0 h) (cumulative (f n))) :
    MonotoneOn (cumulative F) (Icc 0 h) ∧ ConcaveOn ℝ (Icc 0 h) (cumulative F) := by
  refine ⟨?_, ⟨convex_Icc 0 h, ?_⟩⟩
  · intro x hx y hy hxy
    exact le_of_tendsto_of_tendsto' (cumulative_tendsto strong hx) (cumulative_tendsto strong hy)
      fun n => (shape n).1 hx hy hxy
  · intro x hx y hy a b ha hb hab
    have inside : a • x + b • y ∈ Icc 0 h := convex_Icc 0 h hx hy ha hb hab
    have combination : Tendsto (fun n => a • cumulative (f n) x + b • cumulative (f n) y) atTop
        (𝓝 (a • cumulative F x + b • cumulative F y)) := by
      simpa only [smul_eq_mul] using
        ((cumulative_tendsto strong hx).const_mul a).add ((cumulative_tendsto strong hy).const_mul b)
    exact le_of_tendsto_of_tendsto' combination (cumulative_tendsto strong inside) fun n =>
      (shape n).2.2 hx hy ha hb hab

private theorem cumulative_eq_profile {h : ℝ} (f : SlabL2 h) {U : ℝ → ℝ}
    (contact : ⇑f =ᵐ[depthMeasure h] U) {y : ℝ} (inside : y ∈ Icc 0 h) :
    cumulative f y = ∫ z in (0 : ℝ)..y, U z := by
  unfold cumulative
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le inside.1]
  exact ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans
    (Icc_subset_Icc_right inside.2))) contact

private theorem cumulative_shape_of_profile {h : ℝ} (depth : 0 < h) (f : SlabL2 h)
    {U : ℝ → ℝ} (contact : ⇑f =ᵐ[depthMeasure h] U)
    (continuous : ContinuousOn U (Icc 0 h)) (antitone : AntitoneOn U (Icc 0 h))
    (nonnegative : ∀ y ∈ Icc 0 h, 0 ≤ U y) :
    MonotoneOn (cumulative f) (Icc 0 h) ∧ ConcaveOn ℝ (Icc 0 h) (cumulative f) := by
  let W (y : ℝ) := ∫ z in (0 : ℝ)..y, U z
  have integrable {y : ℝ} (hy : y ∈ Icc 0 h) : IntervalIntegrable U volume 0 y :=
    (continuous.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1
  have cW : ContinuousOn W (Icc 0 h) := by
    rw [← uIcc_of_le depth.le]
    exact intervalIntegral.continuousOn_primitive_interval'
      (integrable ⟨depth.le, le_rfl⟩) left_mem_uIcc
  have cF := cW.congr (fun y hy => cumulative_eq_profile f contact hy)
  have derivative {y : ℝ} (hy : y ∈ interior (Icc 0 h)) :
      HasDerivAt (cumulative f) (U y) y := by
    rw [interior_Icc] at hy
    have dW : HasDerivAt W (U y) y := intervalIntegral.integral_hasDerivAt_right
      (integrable (Ioo_subset_Icc_self hy))
      ((continuous.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
      (continuous.continuousAt (Icc_mem_nhds hy.1 hy.2))
    apply dW.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz
    exact cumulative_eq_profile f contact hz
  have differentiable : DifferentiableOn ℝ (cumulative f) (interior (Icc 0 h)) :=
    fun _ hy => (derivative hy).differentiableAt.differentiableWithinAt
  constructor
  · apply monotoneOn_of_deriv_nonneg (convex_Icc 0 h) cF differentiable
    intro y hy
    rw [(derivative hy).deriv]
    exact nonnegative y (interior_subset hy)
  · apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 h) cF differentiable
    intro x hx y hy hxy
    rw [(derivative hx).deriv, (derivative hy).deriv]
    exact antitone (interior_subset hx) (interior_subset hy) hxy

private theorem nodal_profile {h κ B : ℝ} (data : Data h κ B) (depth : 0 < h)
    {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r})
    (nonnegative : ∀ t ∈ Icc 0 (finish steps 0), 0 ≤ data.q t) (k : ℕ) (bound : k ≤ n) :
    ∃ U : ℝ → ℝ, (⇑(state data steps k bound) =ᵐ[depthMeasure h] U) ∧
      ContinuousOn U (Icc 0 h) ∧ AntitoneOn U (Icc 0 h) ∧
      (∀ y ∈ Icc 0 h, 0 ≤ U y) := by
  cases k with
  | zero =>
    rw [state_zero]
    exact ⟨0, Lp.coeFn_zero ℝ 2 (depthMeasure h), continuousOn_const,
      fun _ _ _ _ _ => le_rfl, fun _ _ => le_rfl⟩
  | succ k =>
    let i : Fin n := ⟨k, Nat.lt_of_succ_le bound⟩
    obtain ⟨contact, continuous, antitone, positive, _⟩ := nodal_velocity_shape data depth steps nonnegative i
    exact ⟨_, contact, continuous, antitone, positive⟩

private theorem nodal_cumulative_shape {h κ B : ℝ} (data : Data h κ B) (depth : 0 < h)
    {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r})
    (nonnegative : ∀ t ∈ Icc 0 (finish steps 0), 0 ≤ data.q t) (k : ℕ) (bound : k ≤ n) :
    MonotoneOn (cumulative (state data steps k bound)) (Icc 0 h) ∧
      ConcaveOn ℝ (Icc 0 h) (cumulative (state data steps k bound)) := by
  obtain ⟨U, contact, continuous, antitone, positive⟩ := nodal_profile data depth steps nonnegative k bound
  exact cumulative_shape_of_profile depth _ contact continuous antitone positive

private theorem affine_convex_pair {h κ B : ℝ} (data : Data h κ B)
    {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r}) {t : ℝ} (inside : t ∈ Ioc 0 (finish steps 0)) :
    ∃ (i : Fin n) (a : ℝ), 0 ≤ a ∧ a ≤ 1 ∧
      (1 - a) * cellStart steps 0 i + a * cellEnd steps 0 i = t ∧
      affine data steps t = (1 - a) • state data steps i i.isLt.le +
        a • state data steps (i + 1) (Nat.succ_le_of_lt i.isLt) := by
  let nodes (k : ℕ) := grid steps 0 (min k n) (min_le_right k n)
  have within : t ∈ Ioc (nodes 0) (nodes n) := by
    simpa only [nodes, Nat.zero_min, min_self, grid_zero, finish] using inside
  obtain ⟨k, part⟩ := mem_iUnion.mp (Ioc_subset_biUnion_Ioc n nodes within)
  obtain ⟨k_in, contact⟩ := mem_iUnion.mp part
  let i : Fin n := ⟨k, Finset.mem_range.mp k_in⟩
  have member : t ∈ cell steps 0 i := by
    simpa only [nodes, min_eq_left i.isLt.le, min_eq_left (Nat.succ_le_of_lt i.isLt),
      cell, cellStart, cellEnd, i] using contact
  let α := (t - cellStart steps 0 i) / (steps i).1
  let left := state data steps i i.isLt.le
  let right := state data steps (i + 1) (Nat.succ_le_of_lt i.isLt)
  have αpos : 0 ≤ α := div_nonneg (sub_nonneg.mpr member.1.le) (steps i).2.le
  have αle : α ≤ 1 := by
    apply (div_le_iff₀ (steps i).2).mpr
    have hb := (cellEnd_eq steps 0 i) ▸ member.2
    linarith only [hb]
  refine ⟨i, α, αpos, αle, ?_, ?_⟩
  · have scaled : α * (steps i).1 = t - cellStart steps 0 i :=
      div_mul_cancel₀ _ (steps i).2.ne'
    calc
      _ = cellStart steps 0 i + α * (steps i).1 := by rw [cellEnd_eq]; ring
      _ = t := by rw [scaled]; ring
  · have actual := affine_onCell data steps i ⟨member.1.le, member.2⟩
    change affine data steps t = left + α • (right - left) at actual
    rw [actual, smul_sub, sub_smul, one_smul]
    abel

/-- The original ramp's nodal barrier carries through the actual affine
history at every physical time and depth of the slab. -/
theorem ramp_affine_cumulative_le {h κ B T qEnd : ℝ} (data : Data h κ B)
    (depth : 0 < h) (horizon : 0 < T) (terminalNonnegative : 0 ≤ qEnd)
    {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r}) (fixed : finish steps 0 = T)
    (ramp : ∀ t ∈ Icc 0 T, data.q t = qEnd * t / T)
    {t y : ℝ} (time : t ∈ Icc 0 T) (inside : y ∈ Icc 0 h) :
    cumulative (affine data steps t) y ≤ barrier h κ (qEnd * t / T) y := by
  rcases eq_or_lt_of_le time.1 with zero | positive
  · subst t
    simp only [affine_zero, cumulative_eq_inner _ inside, inner_zero_left, barrier, mul_zero, zero_div,
      zero_mul, le_refl]
  have nonnegative : ∀ s ∈ Icc 0 (finish steps 0), 0 ≤ data.q s := by
    rw [fixed]
    intro s hs
    rw [ramp s hs]
    exact div_nonneg (mul_nonneg terminalNonnegative hs.1) horizon.le
  have rising : MonotoneOn data.q (Icc 0 (finish steps 0)) := by
    rw [fixed]
    intro s hs u hu order
    rw [ramp s hs, ramp u hu]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left order terminalNonnegative) horizon.le
  have nodal (k : ℕ) (bound : k ≤ n) :
      cumulative (state data steps k bound) y ≤ barrier h κ (qEnd * grid steps 0 k bound / T) y := by
    have onGrid : grid steps 0 k bound ∈ Icc 0 T := by
      refine ⟨?_, fixed ▸ grid_mono steps 0 k n bound le_rfl bound⟩
      simpa only [grid_zero] using grid_mono steps 0 0 k (Nat.zero_le n) bound (Nat.zero_le k)
    have upper := nodal_cumulative_le data depth steps nonnegative rising k bound y inside
    rwa [ramp _ onGrid] at upper
  obtain ⟨i, α, αpos, αle, timeBlend, profile⟩ := affine_convex_pair data steps
    ⟨positive, fixed ▸ time.2⟩
  let cap (s : ℝ) := barrier h κ (qEnd * s / T) y
  have left := nodal i i.isLt.le
  have right := nodal (i + 1) (Nat.succ_le_of_lt i.isLt)
  calc
    cumulative (affine data steps t) y =
        (1 - α) * cumulative (state data steps i i.isLt.le) y +
          α * cumulative (state data steps (i + 1) (Nat.succ_le_of_lt i.isLt)) y := by
      simp only [profile, cumulative_eq_inner _ inside, inner_add_left, real_inner_smul_left]
    _ ≤ (1 - α) * cap (cellStart steps 0 i) + α * cap (cellEnd steps 0 i) :=
      add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr αle))
        (mul_le_mul_of_nonneg_left right αpos)
    _ = _ := by rw [← timeBlend]; unfold cap barrier; ring

private theorem affine_linear_nonpos {h κ B : ℝ} (data : Data h κ B)
    {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r}) (w : SlabL2 h)
    (nodesNonpos : ∀ k (bound : k ≤ n), inner ℝ (state data steps k bound) w ≤ 0)
    {t : ℝ} (inside : t ∈ Icc 0 (finish steps 0)) : inner ℝ (affine data steps t) w ≤ 0 := by
  rcases eq_or_lt_of_le inside.1 with zero | positive
  · subst t
    rw [affine_zero, inner_zero_left]
  obtain ⟨i, α, αpos, αle, _, profile⟩ := affine_convex_pair data steps ⟨positive, inside.2⟩
  rw [profile, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr αle) (nodesNonpos i i.isLt.le))
    (mul_nonpos_of_nonneg_of_nonpos αpos (nodesNonpos (i + 1) (Nat.succ_le_of_lt i.isLt)))

private theorem affine_profile {h κ B : ℝ} (data : Data h κ B) (depth : 0 < h)
    {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r})
    (nonnegative : ∀ t ∈ Icc 0 (finish steps 0), 0 ≤ data.q t)
    {t : ℝ} (inside : t ∈ Icc 0 (finish steps 0)) :
    ∃ U : ℝ → ℝ, (⇑(affine data steps t) =ᵐ[depthMeasure h] U) ∧
      ContinuousOn U (Icc 0 h) ∧ AntitoneOn U (Icc 0 h) ∧
      (∀ y ∈ Icc 0 h, 0 ≤ U y) := by
  rcases eq_or_lt_of_le inside.1 with zero | positive
  · subst t
    rw [affine_zero]
    exact ⟨0, Lp.coeFn_zero ℝ 2 (depthMeasure h), continuousOn_const,
      fun _ _ _ _ _ => le_rfl, fun _ _ => le_rfl⟩
  obtain ⟨i, α, αpos, αle, _, profile⟩ := affine_convex_pair data steps ⟨positive, inside.2⟩
  obtain ⟨V, vContact, vContinuous, vAntitone, vNonneg⟩ :=
    nodal_profile data depth steps nonnegative i i.isLt.le
  obtain ⟨W, wContact, wContinuous, wAntitone, wNonneg⟩ :=
    nodal_profile data depth steps nonnegative (i + 1) (Nat.succ_le_of_lt i.isLt)
  have leftWeight : 0 ≤ 1 - α := sub_nonneg.mpr αle
  refine ⟨fun y => (1 - α) * V y + α * W y, ?_,
    (vContinuous.const_mul _).add (wContinuous.const_mul _), ?_, ?_⟩
  · rw [profile]
    let v := state data steps i i.isLt.le
    let w := state data steps (i + 1) (Nat.succ_le_of_lt i.isLt)
    filter_upwards [Lp.coeFn_add ((1 - α) • v) (α • w), Lp.coeFn_smul (1 - α) v,
      Lp.coeFn_smul α w, vContact, wContact] with y blend left right exactV exactW
    change ((1 - α) • v + α • w : SlabL2 h) y = _
    rw [blend]
    change ((1 - α) • v : SlabL2 h) y + (α • w : SlabL2 h) y = _
    rw [left, right]
    change (1 - α) * v y + α * w y = _
    rw [show v y = V y from exactV, show w y = W y from exactW]
  · intro x hx y hy hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (vAntitone hx hy hxy) leftWeight)
      (mul_le_mul_of_nonneg_left (wAntitone hx hy hxy) αpos)
  · intro y hy
    exact add_nonneg (mul_nonneg leftWeight (vNonneg y hy)) (mul_nonneg αpos (wNonneg y hy))

private theorem moment_eq_profile {h : ℝ} (depth : 0 ≤ h) (f : SlabL2 h) {U : ℝ → ℝ}
    (contact : ⇑f =ᵐ[depthMeasure h] U) : profileMoment h f = profileMoment h U := by
  unfold profileMoment
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le depth]
  filter_upwards [ae_mono (Measure.restrict_mono_set _ Ioc_subset_Icc_self) contact] with y same
  rw [same]

private theorem affine_ramp_moment_le {h κ B T qEnd : ℝ} (data : Data h κ B)
    (depth : 0 < h) (horizon : 0 < T) (terminalNonnegative : 0 ≤ qEnd)
    {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r}) (fixed : finish steps 0 = T)
    (ramp : ∀ t ∈ Icc 0 T, data.q t = qEnd * t / T)
    (nonnegative : ∀ t ∈ Icc 0 (finish steps 0), 0 ≤ data.q t)
    {t : ℝ} (inside : t ∈ Icc 0 T) :
    profileMoment h (⇑(affine data steps t)) ≤ (qEnd * t * h ^ 2 / (2 * κ * T)) ^ 2 / 2 := by
  obtain ⟨U, contact, continuous, antitone, positive⟩ :=
    affine_profile data depth steps nonnegative (fixed ▸ inside)
  have bed : h ∈ Icc 0 h := ⟨depth.le, le_rfl⟩
  have sameMass := cumulative_eq_profile (affine data steps t) contact bed
  have massNonnegative : 0 ≤ cumulative (affine data steps t) h := by
    rw [sameMass]
    exact intervalIntegral.integral_nonneg depth.le positive
  have moment := profileMoment_le_half_survival_sq depth.le continuous positive antitone
  rw [← sameMass] at moment
  rw [moment_eq_profile depth.le _ contact]
  exact moment.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ massNonnegative (ramp_affine_survival data depth horizon terminalNonnegative
      steps fixed ramp inside) 2) (by norm_num))

/-- The cumulative depth profile is the integral of the original weak velocity
at each time of its continuous closed-window trace. -/
theorem trace_primitive_eq_profile {h T : ℝ} {depth : 0 ≤ h} {U Uy K : ℝ → ℝ → ℝ}
    {q : ℝ → ℝ} (solution : WeakSlabSolution h T depth U Uy K q)
    {t y : ℝ} (time : t ∈ Icc 0 T) (inside : y ∈ Icc 0 h) :
    cumulative (solution.stateTrace t) y = ∫ z in (0 : ℝ)..y, U t z :=
  cumulative_eq_profile _ (solution.originalProfile t time) inside

/-- A single weak ramp trace supplies the shape, mass and moment bounds and
the cumulative barrier at every closed-window time and depth. -/
theorem exists_ramp_weak_slab_with_barrier {h κ B T qEnd : ℝ} (data : Data h κ B)
    (depth : 0 < h) (horizon : 0 < T) (terminalNonnegative : 0 ≤ qEnd)
    (ramp : ∀ t ∈ Icc 0 T, data.q t = qEnd * t / T) :
    ∃ (U Uy : ℝ → ℝ → ℝ) (solution : WeakSlabSolution h T data.depth U Uy data.K data.q),
      solution.stateTrace 0 = 0 ∧ ∀ t ∈ Icc 0 T,
        MonotoneOn (cumulative (solution.stateTrace t)) (Icc 0 h) ∧
        ConcaveOn ℝ (Icc 0 h) (cumulative (solution.stateTrace t)) ∧
        cumulative (solution.stateTrace t) h ≤ qEnd * t * h ^ 2 / (2 * κ * T) ∧
        profileMoment h (U t) ≤ (qEnd * t * h ^ 2 / (2 * κ * T)) ^ 2 / 2 ∧
        ∀ y ∈ Icc 0 h, cumulative (solution.stateTrace t) y ≤ barrier h κ (qEnd * t / T) y := by
  have forcing : ContinuousOn data.q (Icc 0 T) :=
    ((continuous_id.const_mul qEnd).div_const T).continuousOn.congr ramp
  obtain ⟨widths, U, Uy, solution, indices, fixed, initial, _, _, pairing⟩ :=
    exists_weak_slab_with_mass data horizon forcing
  let steps (j : ℕ) := widths (indices j)
  have nonnegative (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (finish (steps j) 0)) : 0 ≤ data.q t := by
    rw [fixed (indices j)] at ht
    rw [ramp t ht]
    exact div_nonneg (mul_nonneg terminalNonnegative ht.1) horizon.le
  have closedTest (w : SlabL2 h) {cap : ℝ → ℝ} (continuous : ContinuousOn cap (Icc 0 T))
      (upper : ∀ j t, t ∈ Icc 0 T → inner ℝ (affine data (steps j) t) w ≤ cap t) :
      ∀ t ∈ Icc 0 T, inner ℝ (solution.stateTrace t) w ≤ cap t :=
    closed_upper_of_weak_time_tests horizon
      (fun j => (affine_continuous data (steps j)).continuousOn.inner continuousOn_const)
      (solution.stateContinuous.inner continuousOn_const) continuous upper (fun θ test => pairing θ test w)
  have closedNonpos (w : SlabL2 h)
      (nodal : ∀ j k (bound : k ≤ indices j + 1), inner ℝ (state data (steps j) k bound) w ≤ 0) :
      ∀ t ∈ Icc 0 T, inner ℝ (solution.stateTrace t) w ≤ 0 := by
    apply closedTest w (cap := fun _ => 0) continuousOn_const
    intro j t ht
    exact affine_linear_nonpos data (steps j) w (nodal j) (fixed (indices j) ▸ ht)
  have fullBarrier (t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ) (hy : y ∈ Icc 0 h) :
      cumulative (solution.stateTrace t) y ≤ barrier h κ (qEnd * t / T) y := by
    rw [cumulative_eq_inner _ hy]
    refine closedTest (depthTest h y) (cap := fun s => barrier h κ (qEnd * s / T) y)
      (by unfold barrier; fun_prop) ?_ t ht
    intro j s hs
    rw [← cumulative_eq_inner _ hy]
    exact ramp_affine_cumulative_le data depth horizon terminalNonnegative (steps j) (fixed (indices j)) ramp hs hy
  refine ⟨U, Uy, solution, initial, fun t ht =>
    ⟨?_, ⟨convex_Icc 0 h, ?_⟩, ?_, ?_, fullBarrier t ht⟩⟩
  · intro x hx y hy hxy
    let w := depthTest h x - depthTest h y
    have compare := closedNonpos w (fun j k bound => by
      simpa only [w, inner_sub_right, ← cumulative_eq_inner _ hx, ← cumulative_eq_inner _ hy,
        sub_nonpos] using
        (nodal_cumulative_shape data depth (steps j) (nonnegative j) k bound).1 hx hy hxy) t ht
    simpa only [w, inner_sub_right, ← cumulative_eq_inner _ hx, ← cumulative_eq_inner _ hy,
      sub_nonpos] using compare
  · intro x hx y hy a b ha hb hab
    let c := a • x + b • y
    have hc : c ∈ Icc 0 h := convex_Icc 0 h hx hy ha hb hab
    let w := a • depthTest h x + b • depthTest h y - depthTest h c
    have criterion (f : SlabL2 h) : inner ℝ f w ≤ 0 ↔
        a • cumulative f x + b • cumulative f y ≤ cumulative f c := by
      simp only [w, inner_sub_right, inner_add_right, real_inner_smul_right,
        ← cumulative_eq_inner _ hx, ← cumulative_eq_inner _ hy, ← cumulative_eq_inner _ hc,
        sub_nonpos, smul_eq_mul]
    apply (criterion (solution.stateTrace t)).mp
    refine closedNonpos w (fun j k bound => (criterion _).mpr ?_) t ht
    exact (nodal_cumulative_shape data depth (steps j) (nonnegative j) k bound).2.2 hx hy ha hb hab
  · have bed : h ∈ Icc 0 h := ⟨depth.le, le_rfl⟩
    exact (fullBarrier t ht h bed).trans_eq
      (by unfold barrier; field_simp [data.positive.ne', horizon.ne']; ring)
  · let F := solution.stateTrace t
    obtain ⟨w, moment, support⟩ := exists_profileMoment_support depth.le F
    let cap (s : ℝ) := (qEnd * s * h ^ 2 / (2 * κ * T)) ^ 2 / 2
    have tested := closedTest w (cap := fun s => (cap s + profileMoment h F) / 2)
      (by dsimp only [cap]; fun_prop) (fun j s hs => (support _).trans
        (div_le_div_of_nonneg_right (add_le_add_left
          (affine_ramp_moment_le data depth horizon terminalNonnegative (steps j) (fixed (indices j))
            ramp (nonnegative j) hs) _) (by norm_num))) t ht
    change inner ℝ F w ≤ (cap t + profileMoment h F) / 2 at tested
    rw [← moment] at tested
    rw [← moment_eq_profile depth.le F (solution.originalProfile t ht)]
    change profileMoment h F ≤ cap t
    linarith

/-- One from-rest weak ramp solution has nondecreasing, concave cumulative depth,
the prefix survival cap and the quadratic depth-moment cap. -/
theorem exists_ramp_weak_slab_shape_moment {h κ B T qEnd : ℝ} (data : Data h κ B)
    (depth : 0 < h) (horizon : 0 < T) (terminalNonnegative : 0 ≤ qEnd)
    (ramp : ∀ t ∈ Icc 0 T, data.q t = qEnd * t / T) :
    ∃ (U Uy : ℝ → ℝ → ℝ) (solution : WeakSlabSolution h T data.depth U Uy data.K data.q),
      solution.stateTrace 0 = 0 ∧ ∀ t ∈ Icc 0 T,
        MonotoneOn (cumulative (solution.stateTrace t)) (Icc 0 h) ∧
        ConcaveOn ℝ (Icc 0 h) (cumulative (solution.stateTrace t)) ∧
        cumulative (solution.stateTrace t) h ≤ qEnd * t * h ^ 2 / (2 * κ * T) ∧
        profileMoment h (U t) ≤ (qEnd * t * h ^ 2 / (2 * κ * T)) ^ 2 / 2 := by
  obtain ⟨U, Uy, solution, rest, bounds⟩ :=
    exists_ramp_weak_slab_with_barrier data depth horizon terminalNonnegative ramp
  refine ⟨U, Uy, solution, rest, fun t ht => ?_⟩
  exact ⟨(bounds t ht).1, (bounds t ht).2.1, (bounds t ht).2.2.1, (bounds t ht).2.2.2.1⟩

/-- One from-rest weak ramp solution has nondecreasing, concave cumulative
depth and the original prefix survival cap on the entire closed time window. -/
theorem exists_ramp_weak_slab_shape {h κ B T qEnd : ℝ} (data : Data h κ B)
    (depth : 0 < h) (horizon : 0 < T) (terminalNonnegative : 0 ≤ qEnd)
    (ramp : ∀ t ∈ Icc 0 T, data.q t = qEnd * t / T) :
    ∃ (U Uy : ℝ → ℝ → ℝ) (solution : WeakSlabSolution h T data.depth U Uy data.K data.q),
      solution.stateTrace 0 = 0 ∧ ∀ t ∈ Icc 0 T,
        MonotoneOn (cumulative (solution.stateTrace t)) (Icc 0 h) ∧
        ConcaveOn ℝ (Icc 0 h) (cumulative (solution.stateTrace t)) ∧
        cumulative (solution.stateTrace t) h ≤ qEnd * t * h ^ 2 / (2 * κ * T) := by
  obtain ⟨U, Uy, solution, initial, bounds⟩ :=
    exists_ramp_weak_slab_shape_moment data depth horizon terminalNonnegative ramp
  exact ⟨U, Uy, solution, initial, fun t ht =>
    ⟨(bounds t ht).1, (bounds t ht).2.1, (bounds t ht).2.2.1⟩⟩

/-- The original unit-flux ramp at one percent diffusivity loss has a weak
solution whose actual physical moment meets the strict proposal at every time. -/
theorem exists_one_percent_weak_ramp_moment (data : Data 1 (99 / 100) (101 / 100))
    (ramp : ∀ t ∈ Icc 0 (71 / 32), data.q t = t / (71 / 32)) :
    ∃ (U Uy : ℝ → ℝ → ℝ) (solution : WeakSlabSolution 1 (71 / 32) data.depth U Uy data.K data.q),
      solution.stateTrace 0 = 0 ∧ ∀ t ∈ Icc 0 (71 / 32),
        (∫ y in (0 : ℝ)..1, U t y) ≤ 50 / 99 ∧
        profileMoment 1 (U t) ≤ 1250 / 9801 ∧ profileMoment 1 (U t) < 23 / 64 := by
  obtain ⟨U, Uy, solution, initial, bounds⟩ :=
    exists_ramp_weak_slab_shape_moment (qEnd := 1) (T := 71 / 32) data
      (by norm_num) (by norm_num) zero_le_one
      (fun t ht => by simpa only [one_mul] using ramp t ht)
  refine ⟨U, Uy, solution, initial, fun t ht => ?_⟩
  let length : ℝ := 71 / 32
  let cap := 1 * t * 1 ^ 2 / (2 * (99 / 100 : ℝ) * length)
  have timeNonnegative : 0 ≤ t := ht.1
  have positive : 0 ≤ cap := by dsimp [cap, length]; positivity
  have global : cap ≤ 50 / 99 := by
    apply (div_le_iff₀ (by norm_num [length])).mpr
    norm_num [length]
    exact ht.2
  have mass : cumulative (solution.stateTrace t) 1 ≤ cap := (bounds t ht).2.2.1
  have moment : profileMoment 1 (U t) ≤ cap ^ 2 / 2 := (bounds t ht).2.2.2
  have upper : profileMoment 1 (U t) ≤ 1250 / 9801 := calc
    _ ≤ cap ^ 2 / 2 := moment
    _ ≤ (50 / 99 : ℝ) ^ 2 / 2 := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ positive global 2) (by norm_num)
    _ = _ := by norm_num
  rw [trace_primitive_eq_profile solution ht (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]
    at mass
  exact ⟨mass.trans global, upper, upper.trans_lt (by norm_num)⟩

end
end Navier.Semantics.DriftNearUniformWeakShape

/-- info: 'Navier.Semantics.DriftNearUniformWeakShape.trace_primitive_eq_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakShape.trace_primitive_eq_profile

/-- info: 'Navier.Semantics.DriftNearUniformWeakShape.cumulative_shape_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakShape.cumulative_shape_of_tendsto

/-- info: 'Navier.Semantics.DriftNearUniformWeakShape.cumulative_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakShape.cumulative_tendsto

/-- info: 'Navier.Semantics.DriftNearUniformWeakShape.ramp_affine_cumulative_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakShape.ramp_affine_cumulative_le

/-- info: 'Navier.Semantics.DriftNearUniformWeakShape.exists_ramp_weak_slab_with_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakShape.exists_ramp_weak_slab_with_barrier

/-- info: 'Navier.Semantics.DriftNearUniformWeakShape.exists_ramp_weak_slab_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakShape.exists_ramp_weak_slab_shape

/-- info: 'Navier.Semantics.DriftNearUniformWeakShape.exists_ramp_weak_slab_shape_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakShape.exists_ramp_weak_slab_shape_moment

/-- info: 'Navier.Semantics.DriftNearUniformWeakShape.exists_one_percent_weak_ramp_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformWeakShape.exists_one_percent_weak_ramp_moment
