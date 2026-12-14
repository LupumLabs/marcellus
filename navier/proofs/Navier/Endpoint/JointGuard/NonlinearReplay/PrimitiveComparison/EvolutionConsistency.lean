import Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison.Step
import Navier.Endpoint.JointGuard.NonlinearReplay.SymmetricPhysical
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Local consistency of the registered finite-volume primitive against a classical solution. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison

open Set MeasureTheory Filter DirectionalBenchmark.Replay
open scoped Topology

set_option autoImplicit false

noncomputable section

/-- The benchmark's physical flux, evaluated at a density. -/
def physicalFlux (lambda x u : ℝ) : ℝ :=
  SymmetricPhysical.source x * (1 + lambda * (u - 1) ^ 2)

/-- The spatial derivative of the physical flux along a density field. -/
def physicalFluxGradient (lambda x u ux : ℝ) : ℝ :=
  (1 - 2 * x) / 2 * (1 + lambda * (u - 1) ^ 2) +
    SymmetricPhysical.source x * (2 * lambda * (u - 1) * ux)

/-- Classical density data on the closed time-space slab. -/
structure SmoothPrimitive (lambda : ℝ) where
  density : ℝ → ℝ → ℝ
  slope : ℝ → ℝ → ℝ
  density_continuous : ContinuousOn (Function.uncurry density) (Icc 0 1 ×ˢ Icc 0 1)
  slope_continuous : ContinuousOn (Function.uncurry slope) (Icc 0 1 ×ˢ Icc 0 1)
  density_space : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc 0 1,
    HasDerivWithinAt (density t) (slope t x) (Icc 0 1) x
  conservation : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc 0 1,
    HasDerivWithinAt (fun r => density r x)
      (-physicalFluxGradient lambda x (density t x) (slope t x)) (Icc 0 1) t
  mass_one : ∀ t ∈ Icc 0 1, (∫ x in (0 : ℝ)..1, density t x) = 1
  amplitude : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc 0 1, |density t x - 1| ≤ 57 / 100
  slope_bound : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc 0 1, |slope t x| ≤ 13 / 10

private theorem spaceSlice {f : ℝ → ℝ → ℝ}
    (h : ContinuousOn (Function.uncurry f) (Icc 0 1 ×ˢ Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) : ContinuousOn (f t) (Icc 0 1) :=
  h.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩

/-- Differentiate the spatial integral using uniform continuity of the time derivative. -/
private theorem closed_time_integral {f dt : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 1 ×ˢ Icc 0 1))
    (hd : ContinuousOn (Function.uncurry dt) (Icc 0 1 ×ˢ Icc 0 1))
    (hdt : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc 0 1,
      HasDerivWithinAt (fun r => f r x) (dt t x) (Icc 0 1) t)
    {t b : ℝ} (ht : t ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    HasDerivWithinAt (fun r => ∫ x in (0 : ℝ)..b, f r x)
      (∫ x in (0 : ℝ)..b, dt t x) (Icc 0 1) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, osc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hd) ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)]
    with s hs hl
  have sub : uIcc t s ⊆ Icc 0 1 := uIcc_subset_Icc ht hs
  have bound (x : ℝ) (hx : x ∈ Icc 0 1) :
      ‖f s x - f t x - (s - t) * dt t x‖ ≤ ε * ‖s - t‖ := by
    let g (r : ℝ) := f r x - (r - t) * dt t x
    have deriv (r : ℝ) (hr : r ∈ uIcc t s) :
        HasDerivWithinAt g (dt r x - dt t x) (uIcc t s) r := by
      simpa only [g, one_mul, Pi.sub_def, id_eq] using ((hdt r (sub hr) x hx).mono sub).sub
        (((hasDerivWithinAt_id r (uIcc t s)).sub_const t).mul_const (dt t x))
    have small (r : ℝ) (hr : r ∈ uIcc t s) : ‖dt r x - dt t x‖ ≤ ε := by
      have close : dist r t < δ := by
        rw [dist_comm r t]
        exact (Real.dist_left_le_of_mem_uIcc hr).trans_lt (by
          rw [dist_comm t s]
          exact Metric.mem_ball.mp hl)
      have := osc (r, x) ⟨sub hr, hx⟩ (t, x) ⟨ht, hx⟩
        (by simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using close)
      simpa only [Real.dist_eq, Real.norm_eq_abs, Function.uncurry] using this.le
    have estimate := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le deriv small
      left_mem_uIcc right_mem_uIcc
    simpa only [g, sub_self, zero_mul, sub_zero, sub_right_comm] using estimate
  have fInt (r : ℝ) (hr : r ∈ Icc 0 1) :=
    ((spaceSlice hf hr).mono (Icc_subset_Icc le_rfl hb.2)).intervalIntegrable_of_Icc (μ := volume) hb.1
  have dtInt :=
    ((spaceSlice hd ht).mono (Icc_subset_Icc le_rfl hb.2)).intervalIntegrable_of_Icc (μ := volume) hb.1
  have eqn : (∫ x in (0 : ℝ)..b, f s x) - (∫ x in (0 : ℝ)..b, f t x) -
      (s - t) * (∫ x in (0 : ℝ)..b, dt t x) = ∫ x in (0 : ℝ)..b, f s x - f t x - (s - t) * dt t x := by
    rw [intervalIntegral.integral_sub ((fInt s hs).sub (fInt t ht)) (dtInt.const_mul _),
      intervalIntegral.integral_sub (fInt s hs) (fInt t ht), intervalIntegral.integral_const_mul]
  change ‖(∫ x in (0 : ℝ)..b, f s x) - (∫ x in (0 : ℝ)..b, f t x) -
    (s - t) * (∫ x in (0 : ℝ)..b, dt t x)‖ ≤ _
  rw [eqn]
  have estimate := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := b)
    (f := fun x => f s x - f t x - (s - t) * dt t x) (C := ε * ‖s - t‖) (fun x hx =>
      bound x (by rw [uIoc_of_le hb.1] at hx; exact ⟨hx.1.le, hx.2.trans hb.2⟩))
  have length_le : |b - 0| ≤ 1 := by simpa only [sub_zero, abs_of_nonneg hb.1] using hb.2
  exact estimate.trans (mul_le_of_le_one_right (by positivity) length_le)

private theorem physicalSource_mem {x : ℝ} (hx : x ∈ Icc 0 1) :
    SymmetricPhysical.source x ∈ Icc 0 (1 / 8) := by
  change 0 ≤ x * (1 - x) / 2 ∧ x * (1 - x) / 2 ≤ 1 / 8
  exact ⟨div_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by norm_num),
    by nlinarith only [sq_nonneg (x - 1 / 2)]⟩

private theorem sourceDerivative (x : ℝ) :
    HasDerivAt SymmetricPhysical.source ((1 - 2 * x) / 2) x := by
  have h : HasDerivAt SymmetricPhysical.source ((1 * (1 - x) + x * (0 - 1)) / 2) x :=
    ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).div_const 2
  rwa [show ((1 : ℝ) * (1 - x) + x * (0 - 1)) / 2 = (1 - 2 * x) / 2 by ring] at h

private theorem sourceContinuous : Continuous SymmetricPhysical.source := by
  unfold SymmetricPhysical.source
  fun_prop

namespace SmoothPrimitive

variable {lambda : ℝ} (ref : SmoothPrimitive lambda)

def cumulative (t x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, ref.density t y

@[simp] theorem cumulative_zero (t : ℝ) : ref.cumulative t 0 = 0 := by
  simp [cumulative]

theorem cumulative_one {t : ℝ} (ht : t ∈ Icc 0 1) : ref.cumulative t 1 = 1 :=
  ref.mass_one t ht

theorem density_continuous_space {t : ℝ} (ht : t ∈ Icc 0 1) :
    ContinuousOn (ref.density t) (Icc 0 1) :=
  spaceSlice ref.density_continuous ht

theorem cumulative_hasDerivWithinAt_space {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (ref.cumulative t) (ref.density t x) (Icc 0 1) x := by
  letI : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
  have hc := ref.density_continuous_space ht
  have integrable := (hc.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1
  exact intervalIntegral.integral_hasDerivWithinAt_right (t := Icc 0 1) integrable
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hc x hx)

theorem cumulative_continuous_space {t : ℝ} (ht : t ∈ Icc 0 1) :
    ContinuousOn (ref.cumulative t) (Icc 0 1) :=
  fun _ hx => (ref.cumulative_hasDerivWithinAt_space ht hx).continuousWithinAt

theorem cumulative_hasDerivAt {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (ref.cumulative t) (ref.density t x) x :=
  (ref.cumulative_hasDerivWithinAt_space ht (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

theorem cumulative_sub {t a b : ℝ} (ht : t ∈ Icc 0 1) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (ordered : a ≤ b) : ref.cumulative t b - ref.cumulative t a = ∫ x in a..b, ref.density t x := by
  have hc := ref.density_continuous_space ht
  have first := (hc.mono (Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc (μ := volume) ha.1
  have last := (hc.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc (μ := volume) ordered
  unfold cumulative
  linarith only [intervalIntegral.integral_add_adjacent_intervals first last]

/-- Time derivative supplied by the pointwise conservation law. -/
def timeRate (t x : ℝ) : ℝ :=
  -physicalFluxGradient lambda x (ref.density t x) (ref.slope t x)

theorem timeRate_continuous : ContinuousOn (Function.uncurry ref.timeRate) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hd := ref.density_continuous
  have hs := ref.slope_continuous
  have hq := sourceContinuous
  unfold timeRate physicalFluxGradient Function.uncurry at *
  fun_prop

theorem flux_hasDerivWithinAt_space {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (fun y => physicalFlux lambda y (ref.density t y))
      (physicalFluxGradient lambda x (ref.density t x) (ref.slope t x)) (Icc 0 1) x := by
  have h := (sourceDerivative x).hasDerivWithinAt.mul
    (((((ref.density_space t ht x hx).sub_const 1).pow 2).const_mul lambda).const_add 1)
  refine h.congr_deriv ?_
  unfold physicalFluxGradient
  dsimp
  ring

/-- The primitive's time derivative is the negative flux at its right face. -/
theorem cumulative_hasDerivWithinAt_time {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (fun r => ref.cumulative r x) (-physicalFlux lambda x (ref.density t x)) (Icc 0 1) t := by
  have htime := closed_time_integral ref.density_continuous ref.timeRate_continuous ref.conservation ht hx
  let f (y : ℝ) := -physicalFlux lambda y (ref.density t y)
  have derivative (y : ℝ) (hy : y ∈ Icc 0 1) :
      HasDerivWithinAt f (ref.timeRate t y) (Icc 0 1) y :=
    (ref.flux_hasDerivWithinAt_space ht hy).neg
  have subinterval : Icc 0 x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
  have hc : ContinuousOn f (Icc 0 1) := fun y hy => (derivative y hy).continuousWithinAt
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hc.mono subinterval)
    (fun y hy => (derivative y (subinterval (Ioo_subset_Icc_self hy))).hasDerivAt
      (Icc_mem_nhds hy.1 (hy.2.trans_le hx.2)))
    (((spaceSlice ref.timeRate_continuous ht).mono subinterval).intervalIntegrable_of_Icc hx.1)
  have zero : f 0 = 0 := by simp [f, physicalFlux, SymmetricPhysical.source]
  simpa only [cumulative, integral, zero, sub_zero, f] using htime

theorem timeRate_bound (hlambda : lambda ∈ Icc 0 (1 / 20))
    {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) :
    |ref.timeRate t x| ≤ 103477 / 200000 := by
  let r := ref.density t x - 1
  have hr : |r| ≤ 57 / 100 := ref.amplitude t ht x hx
  have hu := ref.slope_bound t ht x hx
  have hq := physicalSource_mem hx
  have hl0 := hlambda.1
  have hl1 := hlambda.2
  have hq' : |(1 - 2 * x) / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  have hsq : r ^ 2 ≤ (57 / 100 : ℝ) ^ 2 := by
    calc
      _ = |r| ^ 2 := (sq_abs r).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hr _
  unfold timeRate physicalFluxGradient
  change |-((1 - 2 * x) / 2 * (1 + lambda * r ^ 2) +
    SymmetricPhysical.source x * (2 * lambda * r * ref.slope t x))| ≤ _
  calc
    _ ≤ |(1 - 2 * x) / 2 * (1 + lambda * r ^ 2)| +
        |SymmetricPhysical.source x * (2 * lambda * r * ref.slope t x)| := by
      rw [abs_neg]
      exact abs_add_le _ _
    _ = |(1 - 2 * x) / 2| * (1 + lambda * r ^ 2) +
        SymmetricPhysical.source x * (2 * lambda * |r| * |ref.slope t x|) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + lambda * r ^ 2 by positivity),
        abs_mul, abs_of_nonneg hq.1, abs_mul, abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (1 / 2) * (1 + (1 / 20) * (57 / 100 : ℝ) ^ 2) +
        (1 / 8) * (2 * (1 / 20) * (57 / 100) * (13 / 10 : ℝ)) := by
      have hq0 := hq.1
      have hq1 := hq.2
      gcongr
    _ = _ := by norm_num

/-- The chain-rule time derivative of the face flux. -/
def fluxTimeRate (t x : ℝ) : ℝ :=
  2 * lambda * SymmetricPhysical.source x * (ref.density t x - 1) * ref.timeRate t x

theorem flux_hasDerivWithinAt_time {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (fun r => physicalFlux lambda x (ref.density r x))
      (ref.fluxTimeRate t x) (Icc 0 1) t := by
  have h : HasDerivWithinAt (fun r => ref.density r x) (ref.timeRate t x) (Icc 0 1) t :=
    ref.conservation t ht x hx
  have hd := ((((h.sub_const 1).pow 2).const_mul lambda).const_add 1).const_mul
    (SymmetricPhysical.source x)
  refine hd.congr_deriv ?_
  unfold fluxTimeRate
  dsimp
  ring

theorem fluxTimeRate_bound (hlambda : lambda ∈ Icc 0 (1 / 20))
    {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) :
    |ref.fluxTimeRate t x| ≤ (57 / 8000) * (103477 / 200000) := by
  have hl0 := hlambda.1
  have hl1 := hlambda.2
  have hq := physicalSource_mem hx
  have hq0 := hq.1
  have hq1 := hq.2
  have hr := ref.amplitude t ht x hx
  have ht' := ref.timeRate_bound hlambda ht hx
  unfold fluxTimeRate
  simp only [abs_mul, abs_of_nonneg hl0, abs_of_nonneg hq0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (1 / 20) * (1 / 8) * (57 / 100) * (103477 / 200000 : ℝ) := by gcongr
    _ = _ := by norm_num

private theorem integral_distance_from_left (a b k : ℝ) :
    (∫ x in a..b, k * (x - a)) = k * (b - a) ^ 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem integral_distance_from_right (a b k : ℝ) :
    (∫ x in a..b, k * (b - x)) = k * (b - a) ^ 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem abs_integral_sub_le {f g : ℝ → ℝ} {a b c : ℝ}
    (ordered : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (bound : ∀ x ∈ Icc a b, |f x - c| ≤ g x) :
    |∫ x in a..b, f x - c| ≤ ∫ x in a..b, g x :=
  (intervalIntegral.abs_integral_le_integral_abs ordered).trans
    (intervalIntegral.integral_mono_on ordered ((hf.sub continuousOn_const).abs.intervalIntegrable_of_Icc ordered)
      (hg.intervalIntegrable_of_Icc ordered) bound)

/-- The reference primitive loses the integral of the physical face flux over the elapsed window. -/
theorem cumulative_time_balance {t r x : ℝ} (ht : t ∈ Icc 0 1) (hr : r ∈ Icc 0 1)
    (htr : t ≤ r) (hx : x ∈ Icc 0 1) :
    ref.cumulative r x - ref.cumulative t x = -(∫ τ in t..r, physicalFlux lambda x (ref.density τ x)) := by
  let fluxAt (τ : ℝ) := physicalFlux lambda x (ref.density τ x)
  have fluxContinuous : ContinuousOn fluxAt (Icc 0 1) := fun τ hτ =>
    (ref.flux_hasDerivWithinAt_time hτ hx).continuousWithinAt
  have cumulativeContinuous : ContinuousOn (fun τ => ref.cumulative τ x) (Icc 0 1) :=
    fun τ hτ => (ref.cumulative_hasDerivWithinAt_time hτ hx).continuousWithinAt
  have sub := Icc_subset_Icc ht.1 hr.2
  rw [← intervalIntegral.integral_neg]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htr (cumulativeContinuous.mono sub)
    (fun τ hτ => (ref.cumulative_hasDerivWithinAt_time (sub (Ioo_subset_Icc_self hτ)) hx).hasDerivAt
      (Icc_mem_nhds (ht.1.trans_lt hτ.1) (hτ.2.trans_le hr.2)))
    ((fluxContinuous.mono sub).neg.intervalIntegrable_of_Icc htr)).symm

/-- Exact time-freezing constant for every elapsed time in the physical slab. -/
theorem time_freezing_defect_exact (hlambda : lambda ∈ Icc 0 (1 / 20))
    {t x s : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) (hs : 0 ≤ s) (hend : t + s ≤ 1) :
    |ref.cumulative (t + s) x - ref.cumulative t x + s * physicalFlux lambda x (ref.density t x)| ≤
      (5898189 / 3200000000) * s ^ 2 := by
  let K : ℝ := (57 / 8000) * (103477 / 200000)
  let fluxAt (τ : ℝ) := physicalFlux lambda x (ref.density τ x)
  have ordered : t ≤ t + s := le_add_of_nonneg_right hs
  have sub : Icc t (t + s) ⊆ Icc 0 1 := Icc_subset_Icc ht.1 hend
  have fluxContinuous : ContinuousOn fluxAt (Icc t (t + s)) :=
    fun τ hτ => ((ref.flux_hasDerivWithinAt_time (sub hτ) hx).mono sub).continuousWithinAt
  have osc (τ : ℝ) (hτ : τ ∈ Icc t (t + s)) : |fluxAt τ - fluxAt t| ≤ K * (τ - t) := by
    have est := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fluxAt) (f' := fun r => ref.fluxTimeRate r x)
      (fun r hr => ref.flux_hasDerivWithinAt_time hr hx)
      (fun r hr => by simpa only [Real.norm_eq_abs] using ref.fluxTimeRate_bound hlambda hr hx)
      ht (sub hτ)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.1), K] using est
  have balance := ref.cumulative_time_balance ht ⟨ht.1.trans ordered, hend⟩ ordered hx
  have integrals : ref.cumulative (t + s) x - ref.cumulative t x + s * fluxAt t =
      -(∫ τ in t..t+s, fluxAt τ - fluxAt t) := by
    rw [balance, intervalIntegral.integral_sub (fluxContinuous.intervalIntegrable_of_Icc ordered)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    change -(∫ τ in t..t+s, fluxAt τ) + s * fluxAt t =
      -((∫ τ in t..t+s, fluxAt τ) - (t+s-t)*fluxAt t)
    ring
  change |ref.cumulative (t + s) x - ref.cumulative t x + s * fluxAt t| ≤ _
  rw [integrals, abs_neg]
  calc
    _ ≤ ∫ τ in t..t+s, K * (τ - t) :=
      abs_integral_sub_le ordered fluxContinuous (by fun_prop) osc
    _ = _ := by rw [integral_distance_from_left]; unfold K; ring

theorem time_freezing_defect (hlambda : lambda ∈ Icc 0 (1 / 20))
    {t x s : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) (hs : 0 ≤ s) (hend : t + s ≤ 1) :
    |ref.cumulative (t + s) x - ref.cumulative t x + s * physicalFlux lambda x (ref.density t x)| ≤ s ^ 2 / 500 := by
  apply (ref.time_freezing_defect_exact hlambda ht hx hs hend).trans
  calc
    _ ≤ (1 / 500 : ℝ) * s ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg s)
    _ = _ := by ring

theorem density_lipschitz {t x y : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |ref.density t y - ref.density t x| ≤ (13 / 10) * |y - x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (ref.density_space t ht) (fun z hz => by simpa only [Real.norm_eq_abs] using ref.slope_bound t ht z hz) hx hy

private theorem abs_cellAverage_sub_le {f g : ℝ → ℝ} {a b c : ℝ}
    (ordered : a < b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (bound : ∀ x ∈ Icc a b, |f x - c| ≤ g x) :
    |cellAverage f a b - c| ≤ (∫ x in a..b, g x) / (b - a) := by
  have width : 0 < b - a := sub_pos.mpr ordered
  have shift : cellAverage f a b - c = (∫ x in a..b, f x - c) / (b - a) := by
    rw [cellAverage, intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc ordered.le)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [width.ne']
  rw [shift, abs_div, abs_of_pos width]
  exact div_le_div_of_nonneg_right (abs_integral_sub_le ordered.le hf hg bound) width.le

theorem cellAverage_amplitude {t a b : ℝ} (ht : t ∈ Icc 0 1) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (ordered : a < b) : |cellAverage (ref.density t) a b - 1| ≤ 57 / 100 := by
  have sub := Icc_subset_Icc ha.1 hb.2
  have estimate := abs_cellAverage_sub_le (c := 1) (g := fun _ => (57 / 100 : ℝ))
    ordered ((ref.density_continuous_space ht).mono sub) continuousOn_const
    (fun x hx => ref.amplitude t ht x (sub hx))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel_left₀ _ (sub_pos.mpr ordered).ne']
    using estimate

/-- The spatial slope bound controls the error of a cell average at either endpoint. -/
theorem cellAverage_endpoint_errors {t a b : ℝ} (ht : t ∈ Icc 0 1) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (ordered : a < b) :
    |cellAverage (ref.density t) a b - ref.density t a| ≤ (13 / 20) * (b - a) ∧
      |cellAverage (ref.density t) a b - ref.density t b| ≤ (13 / 20) * (b - a) := by
  have sub := Icc_subset_Icc ha.1 hb.2
  have hc := (ref.density_continuous_space ht).mono sub
  have leftDistance (x : ℝ) (hx : x ∈ Icc a b) : |ref.density t x - ref.density t a| ≤ (13 / 10) * (x - a) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hx.1)] using ref.density_lipschitz ht ha (sub hx)
  have rightDistance (x : ℝ) (hx : x ∈ Icc a b) :
      |ref.density t x - ref.density t b| ≤ (13 / 10) * (b - x) := by
    simpa only [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)] using ref.density_lipschitz ht (sub hx) hb
  have coeff : (13 / 10) * (b - a) ^ 2 / 2 / (b - a) = (13 / 20) * (b - a) := by
    field_simp [(sub_pos.mpr ordered).ne']
    ring
  constructor
  · simpa only [integral_distance_from_left, coeff] using
      abs_cellAverage_sub_le ordered hc (by fun_prop) leftDistance
  · simpa only [integral_distance_from_right, coeff] using
      abs_cellAverage_sub_le ordered hc (by fun_prop) rightDistance

end SmoothPrimitive

theorem scheduledWidth_le (blocks : ℕ+) (shifted : Bool)
    (i : (scheduledVolumeMesh blocks shifted).Cell) :
    (scheduledVolumeMesh blocks shifted).volume i ≤ 4 / (3 * (cellCount blocks : ℝ)) := by
  let N := cellCount blocks
  have units : registeredFace N shifted (i.val + 1) ≤ registeredFace N shifted i.val + 4 := by
    have next := (registeredFace_bounds N shifted (i.val + 1)).2
    have prev := (registeredFace_bounds N shifted i.val).1
    omega
  have realUnits : (registeredFace N shifted (i.val + 1) : ℝ) ≤ (registeredFace N shifted i.val : ℝ) + 4 := by
    exact_mod_cast units
  rw [← scheduledCellWidth_eq_volume]
  unfold scheduledFacePosition
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_mul, Nat.cast_ofNat]
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by change (registeredFace N shifted (i.val + 1) : ℝ) -
    (registeredFace N shifted i.val : ℝ) ≤ 4; linarith only [realUnits]) (by positivity)

@[simp] theorem scheduledPosition_zero (blocks : ℕ+) (shifted : Bool) :
    scheduledFacePosition blocks shifted 0 = 0 := by
  simp [scheduledFacePosition, registeredFace_eq]

@[simp] theorem scheduledPosition_last (blocks : ℕ+) (shifted : Bool) :
    scheduledFacePosition blocks shifted (Fin.last ((scheduledVolumeMesh blocks shifted).interiorFaces + 1)) = 1 := by
  unfold scheduledFacePosition
  rw [Fin.val_last, scheduledVolumeMesh_count, registeredFace_last]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.mul_pos (by decide) (cellCount_pos blocks)).ne')

namespace SmoothPrimitive

variable {lambda : ℝ} (ref : SmoothPrimitive lambda)

def registeredCellAverage (blocks : ℕ+) (shifted : Bool) (t : ℝ)
    (i : (scheduledVolumeMesh blocks shifted).Cell) : ℝ :=
  cellAverage (ref.density t) (scheduledFacePosition blocks shifted i.castSucc)
    (scheduledFacePosition blocks shifted i.succ)

theorem cumulative_cellAverage (blocks : ℕ+) (shifted : Bool) {t : ℝ} (ht : t ∈ Icc 0 1)
    (i : (scheduledVolumeMesh blocks shifted).Cell) :
    (ref.cumulative t (scheduledFacePosition blocks shifted i.succ) -
      ref.cumulative t (scheduledFacePosition blocks shifted i.castSucc)) /
        (scheduledVolumeMesh blocks shifted).volume i = ref.registeredCellAverage blocks shifted t i := by
  have volumePos := (scheduledVolumeMesh blocks shifted).volume_pos i
  have width := scheduledCellWidth_eq_volume blocks shifted i
  have ordered : scheduledFacePosition blocks shifted i.castSucc <
      scheduledFacePosition blocks shifted i.succ := sub_pos.mp (width ▸ volumePos)
  rw [ref.cumulative_sub ht (scheduledFacePosition_mem ..) (scheduledFacePosition_mem ..) ordered.le,
    registeredCellAverage, cellAverage, width]

/-- Exact cell averages recover the reference primitive at every registered face. -/
theorem primitive_registeredCellAverage (blocks : ℕ+) (shifted : Bool) {t : ℝ} (ht : t ∈ Icc 0 1)
    (j : (scheduledVolumeMesh blocks shifted).Face) :
    primitive (scheduledVolumeMesh blocks shifted) (ref.registeredCellAverage blocks shifted t) j =
      ref.cumulative t (scheduledFacePosition blocks shifted j) := by
  induction j using Fin.induction with
  | zero => simp [primitive]
  | succ i ih =>
    rw [primitive_succ, ih]
    have balance := (div_eq_iff ((scheduledVolumeMesh blocks shifted).volume_pos i).ne').mp
      (ref.cumulative_cellAverage blocks shifted ht i)
    linarith only [balance, mul_comm ((scheduledVolumeMesh blocks shifted).volume i)
      (ref.registeredCellAverage blocks shifted t i)]

def referenceNodes (blocks : ℕ+) (shifted : Bool) (t : ℝ)
    (i : Fin (scheduledVolumeMesh blocks shifted).interiorFaces) : Nodes :=
  ⟨ref.cumulative t (scheduledFacePosition blocks shifted i.castSucc.castSucc),
    ref.cumulative t (scheduledFacePosition blocks shifted i.castSucc.succ),
    ref.cumulative t (scheduledFacePosition blocks shifted i.succ.succ)⟩

end SmoothPrimitive

namespace SmoothPrimitive

variable {lambda : ReplayParameter} (ref : SmoothPrimitive lambda.val)

theorem reference_deviations (blocks : ℕ+) (shifted : Bool) (hmin : 1 / 40 ≤ lambda.val)
    {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin (scheduledVolumeMesh blocks shifted).interiorFaces) :
    let f := replayFace blocks shifted lambda hmin i
    let z := ref.referenceNodes blocks shifted t i
    leftDeviation f z = ref.registeredCellAverage blocks shifted t i.castSucc - 1 ∧
      rightDeviation f z = ref.registeredCellAverage blocks shifted t i.succ - 1 := by
  exact ⟨congrArg (· - 1) (ref.cumulative_cellAverage blocks shifted ht i.castSucc),
    congrArg (· - 1) (ref.cumulative_cellAverage blocks shifted ht i.succ)⟩

theorem reference_tube (blocks : ℕ+) (shifted : Bool) (hmin : 1 / 40 ≤ lambda.val)
    {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin (scheduledVolumeMesh blocks shifted).interiorFaces) :
    Tube (replayFace blocks shifted lambda hmin i) (ref.referenceNodes blocks shifted t i) := by
  obtain ⟨hleft, hright⟩ := ref.reference_deviations blocks shifted hmin ht i
  have cell (j : (scheduledVolumeMesh blocks shifted).Cell) :
      |ref.registeredCellAverage blocks shifted t j - 1| ≤ 57 / 100 := by
    apply ref.cellAverage_amplitude ht (scheduledFacePosition_mem ..) (scheduledFacePosition_mem ..)
    exact sub_pos.mp (scheduledCellWidth_eq_volume blocks shifted j ▸
      (scheduledVolumeMesh blocks shifted).volume_pos j)
  exact ⟨hleft.symm ▸ cell i.castSucc, hright.symm ▸ cell i.succ⟩

theorem registered_spatial_flux_defect (blocks : ℕ+) (shifted : Bool)
    (hmin : 1 / 40 ≤ lambda.val) {t : ℝ} (ht : t ∈ Icc 0 1)
    (i : Fin (scheduledVolumeMesh blocks shifted).interiorFaces) :
    let f := replayFace blocks shifted lambda hmin i
    let x := scheduledFacePosition blocks shifted i.castSucc.succ
    |flux f (ref.referenceNodes blocks shifted t i) - physicalFlux lambda.val x (ref.density t x)| ≤
      3341 / (120000 * (cellCount blocks : ℝ)) := by
  let mesh := scheduledVolumeMesh blocks shifted
  let f := replayFace blocks shifted lambda hmin i
  let x := scheduledFacePosition blocks shifted i.castSucc.succ
  let z := ref.referenceNodes blocks shifted t i
  let d := ref.density t x
  let w : Nodes := ⟨0, f.leftWidth * d, (f.leftWidth + f.rightWidth) * d⟩
  have dl : leftDeviation f w = d - 1 := by
    simp only [leftDeviation, w, sub_zero, mul_div_cancel_left₀ _ f.left_pos.ne']
  have dr : rightDeviation f w = d - 1 := by
    unfold rightDeviation
    dsimp only [w]
    field_simp [f.right_pos.ne']
    ring
  have identical : flux f w = physicalFlux lambda.val x d := by
    unfold flux
    rw [dl, dr]
    change SymmetricPhysical.source x + laxFriedrichsAdditional lambda.val (SymmetricPhysical.source x)
      (1 + (d - 1)) (1 + (d - 1)) = _
    unfold laxFriedrichsAdditional physicalFlux
    ring
  have hx : x ∈ Icc 0 1 := scheduledFacePosition_mem ..
  have hd : |d - 1| ≤ 57 / 100 := ref.amplitude t ht x hx
  have hw : Tube f w := ⟨dl.symm ▸ hd, dr.symm ▸ hd⟩
  obtain ⟨hl, hr⟩ := secant_speeds (ref.reference_tube blocks shifted hmin ht i) hw
  obtain ⟨hlDev, hrDev⟩ := ref.reference_deviations blocks shifted hmin ht i
  have cell (j : mesh.Cell) :
      let a := scheduledFacePosition blocks shifted j.castSucc
      let b := scheduledFacePosition blocks shifted j.succ
      |ref.registeredCellAverage blocks shifted t j - ref.density t a| ≤ (13 / 20) * mesh.volume j ∧
        |ref.registeredCellAverage blocks shifted t j - ref.density t b| ≤ (13 / 20) * mesh.volume j := by
    dsimp only
    rw [← scheduledCellWidth_eq_volume]
    exact ref.cellAverage_endpoint_errors ht (scheduledFacePosition_mem ..) (scheduledFacePosition_mem ..)
      (sub_pos.mp (scheduledCellWidth_eq_volume blocks shifted j ▸ mesh.volume_pos j))
  have hlDiff : |leftDeviation f z - leftDeviation f w| ≤ (13 / 20) * f.leftWidth := by
    rw [hlDev, dl, sub_sub_sub_cancel_right]
    exact (cell i.castSucc).2
  have hrDiff : |rightDeviation f z - rightDeviation f w| ≤ (13 / 20) * f.rightWidth := by
    rw [hrDev, dr, sub_sub_sub_cancel_right]
    exact (cell i.succ).1
  have hl0 : 0 ≤ leftSpeed f z w := (by norm_num : (0 : ℝ) ≤ 143 / 32000).trans hl.1
  have hr0 : 0 ≤ rightSpeed f z w := (by norm_num : (0 : ℝ) ≤ 143 / 32000).trans hr.1
  change |flux f z - physicalFlux lambda.val x d| ≤ _
  rw [← identical, secant_flux]
  calc
    _ ≤ |leftSpeed f z w * (leftDeviation f z - leftDeviation f w)| +
        |rightSpeed f z w * (rightDeviation f z - rightDeviation f w)| := abs_sub _ _
    _ ≤ (257 / 16000) * ((13 / 20) * f.leftWidth) +
        (257 / 16000) * ((13 / 20) * f.rightWidth) := by
      rw [abs_mul, abs_of_nonneg hl0, abs_mul, abs_of_nonneg hr0]
      exact add_le_add (mul_le_mul hl.2 hlDiff (abs_nonneg _) (by norm_num))
        (mul_le_mul hr.2 hrDiff (abs_nonneg _) (by norm_num))
    _ ≤ (257 / 16000) * ((13 / 20) * (4 / (3 * (cellCount blocks : ℝ)))) +
        (257 / 16000) * ((13 / 20) * (4 / (3 * (cellCount blocks : ℝ)))) := by
      have lb : f.leftWidth ≤ 4 / (3 * (cellCount blocks : ℝ)) := scheduledWidth_le blocks shifted i.castSucc
      have rb : f.rightWidth ≤ 4 / (3 * (cellCount blocks : ℝ)) := scheduledWidth_le blocks shifted i.succ
      gcongr
    _ = _ := by ring

/-- A forward-Euler primitive at a registered face differs from the evolved reference by the spatial and temporal defects. -/
theorem registered_evolution_defect (blocks : ℕ+) (shifted : Bool) (hmin : 1 / 40 ≤ lambda.val)
    (i : Fin (scheduledVolumeMesh blocks shifted).interiorFaces)
    {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : 0 ≤ s) (hend : t + s ≤ 1) :
    let f := replayFace blocks shifted lambda hmin i
    let x := scheduledFacePosition blocks shifted i.castSucc.succ
    |node f s (ref.referenceNodes blocks shifted t i) - ref.cumulative (t + s) x| ≤
      s * (3341 / (120000 * (cellCount blocks : ℝ))) + s ^ 2 / 500 := by
  let f := replayFace blocks shifted lambda hmin i
  let x := scheduledFacePosition blocks shifted i.castSucc.succ
  let z := ref.referenceNodes blocks shifted t i
  let physical := physicalFlux lambda.val x (ref.density t x)
  have decompose : node f s z - ref.cumulative (t + s) x =
      s * (physical - flux f z) - (ref.cumulative (t + s) x - ref.cumulative t x + s * physical) := by
    change ref.cumulative t x - s * flux f z - ref.cumulative (t + s) x = _
    ring
  change |node f s z - ref.cumulative (t + s) x| ≤ _
  rw [decompose]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (ref.registered_spatial_flux_defect blocks shifted hmin ht i) hs
  · exact ref.time_freezing_defect lambda.property ht (scheduledFacePosition_mem ..) hs hend

/-- A checked partially elapsed replay step spends rounding and both physical consistency charges. -/
theorem accepted_evolution_defect {blocks : ℕ+} {shifted : Bool} {tick : ℕ}
    {incoming : ReplayStates blocks shifted} (step : AcceptedStep blocks lambda tick shifted incoming)
    {rounding : ℝ} (precise : StepRoundsWithin step rounding)
    (hmin : 1 / 40 ≤ lambda.val) (i : Fin (scheduledVolumeMesh blocks shifted).interiorFaces)
    (s : Icc (0 : ℝ) (replayWindow blocks)) :
    let mesh := scheduledVolumeMesh blocks shifted
    let t := tickTime blocks tick
    let x := scheduledFacePosition blocks shifted i.castSucc.succ
    |primitive mesh (step.partialStates s).nonlinear i.castSucc.succ - ref.cumulative (t + s) x| ≤
      nodalError (primitiveNodes mesh incoming.nonlinear i) (ref.referenceNodes blocks shifted t i) +
        (s : ℝ) * (3341 / (120000 * (cellCount blocks : ℝ)) + rounding) + (s : ℝ) ^ 2 / 500 := by
  let mesh := scheduledVolumeMesh blocks shifted
  let t := tickTime blocks tick
  let x := scheduledFacePosition blocks shifted i.castSucc.succ
  let f := replayFace blocks shifted lambda hmin i
  let z := ref.referenceNodes blocks shifted t i
  have hN : 0 < (cellCount blocks : ℝ) := Nat.cast_pos.mpr (cellCount_pos blocks)
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hN.le
  have hend : t + s ≤ 1 := by
    have hstep : (tick : ℝ) + 1 ≤ cellCount blocks := by exact_mod_cast step.beforeHorizon
    have clock : t + replayWindow blocks ≤ 1 := by
      change (tick : ℝ) / (cellCount blocks : ℝ) + 1 / (cellCount blocks : ℝ) ≤ 1
      rw [← add_div]
      exact (div_le_one hN).mpr hstep
    linarith only [s.property.2, clock]
  have ht : t ∈ Icc 0 1 := ⟨ht0, (le_add_of_nonneg_right s.property.1).trans hend⟩
  have tube := ref.reference_tube blocks shifted hmin ht i
  have haccepted := accepted_partial_prefix step precise hmin i s z tube
  have href := ref.registered_evolution_defect blocks shifted hmin i ht s.property.1 hend
  change |primitive mesh (step.partialStates s).nonlinear i.castSucc.succ - ref.cumulative (t + s) x| ≤ _
  calc
    _ ≤ |primitive mesh (step.partialStates s).nonlinear i.castSucc.succ - node f s z| +
        |node f s z - ref.cumulative (t + s) x| := abs_sub_le _ _ _
    _ ≤ _ := by linarith only [haccepted, href]

end SmoothPrimitive

end
end Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison
