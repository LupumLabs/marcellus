import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold.Cone
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening

/-! # First variation along transfers of rate mass (T4, L4 and L7)

* `hasDerivAt_integral_add_smul`: for `L` of class `C¹` on an open set containing a compact `K`
  in a finite-dimensional space, data `γ` in `K` and `η` bounded on the interval, both
  a.e.-strongly measurable there, `ε ↦ ∫ L (γ + ε η)` has derivative `∫ DL(γ) η` at `0`.
* `deriv_nonneg_of_right_min`: a right minimum at `0` has nonnegative derivative.
* `integral_force_eq`: with `Φ' = f` on `[α, β]`, `f, M, z, v` continuous there, `∫ z = ∫ v`
  and `η = ∫ₐᵗ (z - v)`, `∫ (f η + M (z - v)) = ∫ (M - Φ) (z - v)`.
* `transfer_of_blend_minimality`: for `z` with `∫ z = ∫ c` on `[α, β]`, if changing the rate to
  `v + ε (z - c) e` and the position to `r + ε (∫ₐᵗ (z - c)) e` together does not lower the
  action on `[α, β]` for small `ε > 0`, the cone premise of I1 holds for that `z`.
  `slope_transfer_of_blend_minimality` is the same in progress coordinates, for `z` with
  `∫ z = ∫ w`, slope `w + ε (z - w)` and ordinate `y + ε ∫ₐˢ (z - w)`, and gives the box premise
  of `clamped_momentum` for that `z`. The equal mass makes the position change vanish at `β`.
* `blend_admissible` (with `blend_nonneg`, `primitive_bound`, `perturbation_mem`): the blend
  `c + ε (z - c)` stays in the cone and `r + ε (∫ₐᵗ (z - c)) e` stays in an open state set
  containing the route on `[α, β]`, for all small `ε ≥ 0`.

The step from global minimality in a path class to `transfer_of_blend_minimality`'s premise is
not mechanized here: the blended path equals the route off `[α, β]`, has the blended rate on
`(α, β)`, and its action differs only there.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold

/-- L4: differentiation under the integral for an integrand `L` of class `C¹` on an open `U`
containing a compact `K`, along data `γ ∈ K` and `‖η‖ ≤ C` on `Ι α β`, both a.e.-strongly
measurable there. -/
theorem hasDerivAt_integral_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {L : E → ℝ} {U : Set E} (hU : IsOpen U) (hL : ContDiffOn ℝ 1 L U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {γ η : ℝ → E} {α β C : ℝ}
    (hγ : AEStronglyMeasurable γ (volume.restrict (Ι α β)))
    (hη : AEStronglyMeasurable η (volume.restrict (Ι α β)))
    (hγK : ∀ t ∈ Ι α β, γ t ∈ K) (hηC : ∀ t ∈ Ι α β, ‖η t‖ ≤ C) :
    HasDerivAt (fun ε : ℝ => ∫ t in α..β, L (γ t + ε • η t))
      (∫ t in α..β, fderiv ℝ L (γ t) (η t)) 0 := by
  classical
  obtain ⟨δ, δpos, hδ⟩ := hK.exists_cthickening_subset_open hU hKU
  have hK' : IsCompact (Metric.cthickening δ K) := hK.cthickening
  obtain ⟨D, hD⟩ := hK'.exists_bound_of_continuousOn
    ((hL.continuousOn_fderiv_of_isOpen hU le_rfl).mono hδ)
  obtain ⟨A, hA⟩ := hK'.exists_bound_of_continuousOn (hL.continuousOn.mono hδ)
  set ε₀ := δ / (|C| + 1)
  have ε₀pos : 0 < ε₀ := by positivity
  have inK' : ∀ t ∈ Ι α β, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
      γ t + ε • η t ∈ Metric.cthickening δ K := by
    intro t ht ε hε
    refine Metric.mem_cthickening_of_dist_le _ (γ t) δ K (hγK t ht) ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hε' : |ε| < ε₀ := by simpa [Real.dist_eq] using hε
    have hC : ‖η t‖ ≤ |C| := (hηC t ht).trans (le_abs_self C)
    calc |ε| * ‖η t‖ ≤ ε₀ * |C| := mul_le_mul hε'.le hC (norm_nonneg _) ε₀pos.le
      _ ≤ δ := by
        simp only [ε₀]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg C]
  set L₀ : E → ℝ := U.piecewise L fun _ => 0
  have hL₀ : Measurable L₀ :=
    hL.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  have Fmeas : ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
      AEStronglyMeasurable (fun t => L (γ t + ε • η t)) (volume.restrict (Ι α β)) := by
    intro ε hε
    refine (hL₀.comp_aemeasurable (hγ.aemeasurable.add
      (hη.aemeasurable.const_smul ε))).aestronglyMeasurable.congr ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t ht => ?_)
    simp only [Function.comp, L₀, Pi.smul_apply]
    exact piecewise_eq_of_mem _ _ _ (hδ (inK' t ht ε hε))
  have hD0 : ∀ t ∈ Ι α β, 0 ≤ D := fun t ht =>
    (norm_nonneg _).trans (hD _ (Metric.self_subset_cthickening K (hγK t ht)))
  have bound : ∀ t ∈ Ι α β, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
      ‖fderiv ℝ L (γ t + ε • η t) (η t)‖ ≤ D * |C| := fun t ht ε hε =>
    ((fderiv ℝ L _).le_opNorm _).trans
      (mul_le_mul (hD _ (inK' t ht ε hε)) ((hηC t ht).trans (le_abs_self C))
        (norm_nonneg _) (hD0 t ht))
  have diff : ∀ t ∈ Ι α β, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
      HasDerivAt (fun ε => L (γ t + ε • η t)) (fderiv ℝ L (γ t + ε • η t) (η t)) ε := by
    intro t ht ε hε
    have hx := hδ (inK' t ht ε hε)
    have hd : HasFDerivAt L (fderiv ℝ L (γ t + ε • η t)) (γ t + ε • η t) :=
      (((hL.differentiableOn one_ne_zero) _ hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hp : HasDerivAt (fun ε : ℝ => γ t + ε • η t) (η t) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (η t)).const_add (γ t)
    exact hd.comp_hasDerivAt ε hp
  have Fint : IntervalIntegrable (fun t => L (γ t + (0 : ℝ) • η t)) volume α β := by
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (g := fun _ => A) ?_ (Fmeas 0 (Metric.mem_ball_self ε₀pos)) ?_
    · exact integrableOn_const (by rw [uIoc]; exact measure_Ioc_lt_top.ne)
    · exact (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t ht =>
        hA _ (inK' t ht 0 (Metric.mem_ball_self ε₀pos)))
  have F'meas : AEStronglyMeasurable (fun t => fderiv ℝ L (γ t + (0 : ℝ) • η t) (η t))
      (volume.restrict (Ι α β)) := by
    simp only [zero_smul, add_zero]
    exact Continuous.comp_aestronglyMeasurable₂ (g := fun (φ : E →L[ℝ] ℝ) (v : E) => φ v)
      (continuous_fst.clm_apply continuous_snd)
      ((measurable_fderiv ℝ L).comp_aemeasurable hγ.aemeasurable).aestronglyMeasurable hη
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => D * |C|) (Metric.ball_mem_nhds 0 ε₀pos)
    (eventually_of_mem (Metric.ball_mem_nhds 0 ε₀pos) Fmeas) Fint F'meas
    (ae_of_all _ bound) intervalIntegrable_const (ae_of_all _ diff)
  simpa using h.2

/-- A right minimum at `0` has nonnegative derivative there. -/
theorem deriv_nonneg_of_right_min {J : ℝ → ℝ} {J' : ℝ} (hJ : HasDerivAt J J' 0)
    (hmin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), J 0 ≤ J ε) : 0 ≤ J' := by
  refine ge_of_tendsto hJ.tendsto_slope_zero_right ?_
  filter_upwards [hmin, self_mem_nhdsWithin] with ε hε hpos
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) (sub_nonneg.mpr hε)

/-- L7, one integration by parts: for `Φ' = f` on `[α, β]`, `f`, `M`, `z`, `v` continuous there
and `∫ z = ∫ v`, the force term of the first variation becomes `-Φ`. -/
theorem integral_force_eq {f M Φ z v : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hΦ : ∀ t ∈ Icc α β, HasDerivAt Φ (f t) t) (hf : ContinuousOn f (Icc α β))
    (hM : ContinuousOn M (Icc α β)) (hz : ContinuousOn z (Icc α β))
    (hv : ContinuousOn v (Icc α β)) (hmass : ∫ t in α..β, z t = ∫ t in α..β, v t) :
    ∫ t in α..β, (f t * (∫ s in α..t, (z s - v s)) + M t * (z t - v t)) =
      ∫ t in α..β, (M t - Φ t) * (z t - v t) := by
  have hI : uIcc α β = Icc α β := uIcc_of_le hαβ
  have hd : ContinuousOn (fun t => z t - v t) (Icc α β) := hz.sub hv
  have idd : IntervalIntegrable (fun t => z t - v t) volume α β :=
    ContinuousOn.intervalIntegrable (by rw [hI]; exact hd)
  set η : ℝ → ℝ := fun t => ∫ s in α..t, (z s - v s)
  have ηα : η α = 0 := intervalIntegral.integral_same
  have ηβ : η β = 0 := by
    simp only [η]
    rw [intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by rw [hI]; exact hz))
      (ContinuousOn.intervalIntegrable (by rw [hI]; exact hv)), hmass, sub_self]
  have ηc : ContinuousOn η (Icc α β) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := α) (b := β)
      (by rw [hI]; exact hd.integrableOn_Icc)
    rwa [hI] at this
  have ηd : ∀ t ∈ Ioo (min α β) (max α β), HasDerivAt η (z t - v t) t := by
    intro t ht
    rw [min_eq_left hαβ, max_eq_right hαβ] at ht
    have hsub : Icc α t ⊆ Icc α β := Icc_subset_Icc le_rfl ht.2.le
    refine intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1.le]; exact hd.mono hsub))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hd.mono Ioo_subset_Icc_self) t ht)
      (hd.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have Φc : ContinuousOn Φ (Icc α β) := fun t ht =>
    (hΦ t ht).continuousAt.continuousWithinAt
  have Φd : ∀ t ∈ Ioo (min α β) (max α β), HasDerivAt Φ (f t) t := by
    intro t ht
    rw [min_eq_left hαβ, max_eq_right hαβ] at ht
    exact hΦ t (Ioo_subset_Icc_self ht)
  have ibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt (u := Φ) (v := η)
    (u' := f) (v' := fun t => z t - v t) (by rw [hI]; exact Φc) (by rw [hI]; exact ηc) Φd ηd
    (ContinuousOn.intervalIntegrable (by rw [hI]; exact hf)) idd
  rw [ηα, ηβ, mul_zero, mul_zero, sub_zero] at ibp
  have i1 : IntervalIntegrable (fun t => f t * η t) volume α β :=
    ContinuousOn.intervalIntegrable (by rw [hI]; exact hf.mul ηc)
  have i2 : IntervalIntegrable (fun t => Φ t * (z t - v t)) volume α β :=
    ContinuousOn.intervalIntegrable (by rw [hI]; exact Φc.mul hd)
  have i3 : IntervalIntegrable (fun t => M t * (z t - v t)) volume α β :=
    ContinuousOn.intervalIntegrable (by rw [hI]; exact hM.mul hd)
  rw [intervalIntegral.integral_add i1 i2] at ibp
  have e : (fun t => (M t - Φ t) * (z t - v t)) =
      fun t => M t * (z t - v t) - Φ t * (z t - v t) := by funext t; ring
  rw [intervalIntegral.integral_add i1 i3, e, intervalIntegral.integral_sub i3 i2]
  linarith

/-- The blended rate stays in the cone for `0 ≤ ε ≤ 1`. -/
theorem blend_nonneg {v z ε : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ v + ε * (z - v) := by nlinarith

/-- The perturbation `∫ₐᵗ (z - v)`, `t ∈ [α, β]`, is at most `Z (β - α)` in absolute value when
`|z - v| ≤ Z` on `[α, β]`. -/
theorem primitive_bound {z v : ℝ → ℝ} {α β Z t : ℝ} (ht : t ∈ Icc α β)
    (hZ : ∀ s ∈ Icc α β, |z s - v s| ≤ Z) : |∫ s in α..t, (z s - v s)| ≤ Z * (β - α) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := t)
    (f := fun s => z s - v s) (C := Z) fun s hs => by
      rw [Real.norm_eq_abs]
      refine hZ s ⟨?_, ?_⟩
      · rw [uIoc_of_le ht.1] at hs; exact hs.1.le
      · rw [uIoc_of_le ht.1] at hs; exact hs.2.trans ht.2
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ α ⟨le_rfl, ht.1.trans ht.2⟩)
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hZ0)

/-- A route continuous on `[α, β]` with values in an open state set stays there under small
bounded perturbations. -/
theorem perturbation_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {W : Set E} (hW : IsOpen W) {r : ℝ → E} {α β : ℝ} (hr : ContinuousOn r (Icc α β))
    (hrW : ∀ t ∈ Icc α β, r t ∈ W) : ∃ δ > 0, ∀ t ∈ Icc α β, ∀ p : E, ‖p‖ ≤ δ → r t + p ∈ W := by
  obtain ⟨δ, δpos, hδ⟩ := (isCompact_Icc.image_of_continuousOn hr).exists_cthickening_subset_open
    hW (by rintro _ ⟨t, ht, rfl⟩; exact hrW t ht)
  refine ⟨δ, δpos, fun t ht p hp => hδ (Metric.mem_cthickening_of_dist_le _ (r t) δ _
    ⟨t, ht, rfl⟩ ?_)⟩
  rw [dist_eq_norm, add_sub_cancel_left]
  exact hp

/-- Admissibility of the blend: for a route interior to an open state set `W` on `[α, β]` and
continuous `c, z ≥ 0`, for all small `ε ≥ 0` the blended rate `c + ε (z - c)` is nonnegative
and the blended position `r + ε (∫ₐᵗ (z - c)) e` stays in `W`. -/
theorem blend_admissible {W : Set (ℝ × ℝ)} (hW : IsOpen W) {r : ℝ → ℝ × ℝ} {c z : ℝ → ℝ}
    {α β : ℝ} (hαβ : α < β) (hr : ContinuousOn r (Icc α β)) (hrW : ∀ t ∈ Icc α β, r t ∈ W)
    (hc : ContinuousOn c (Icc α β)) (hz : ContinuousOn z (Icc α β))
    (hc0 : ∀ t ∈ Icc α β, 0 ≤ c t) (hz0 : ∀ t ∈ Icc α β, 0 ≤ z t) (e : ℝ × ℝ) :
    ∃ ε₁ > 0, ∀ ε ∈ Icc 0 ε₁, ∀ t ∈ Icc α β,
      r t + (ε * ∫ s in α..t, (z s - c s)) • e ∈ W ∧ 0 ≤ c t + ε * (z t - c t) := by
  obtain ⟨δ, δpos, hδ⟩ := perturbation_mem hW hr hrW
  obtain ⟨Z, hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hz.sub hc)
  set K := (|Z| + 1) * (β - α) * (‖e‖ + 1)
  have Kpos : 0 < K := by
    have : 0 < β - α := by linarith
    positivity
  refine ⟨min 1 (δ / K), lt_min one_pos (div_pos δpos Kpos), fun ε hε t ht => ⟨?_, ?_⟩⟩
  · refine hδ t ht _ ?_
    have hb := primitive_bound (Z := |Z|) ht fun s hs => by
      have := hZ s hs; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self Z)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε.1]
    have hε' : ε ≤ δ / K := hε.2.trans (min_le_right _ _)
    have h1 : ε * |∫ s in α..t, (z s - c s)| ≤ δ / K * (|Z| * (β - α)) :=
      mul_le_mul hε' hb (abs_nonneg _) (div_pos δpos Kpos).le
    have h2 : δ / K * (|Z| * (β - α)) * ‖e‖ ≤ δ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ Kpos]
      have hab : 0 ≤ β - α := by linarith
      have : |Z| * (β - α) * ‖e‖ ≤ K := by
        simp only [K]
        have e1 : |Z| ≤ |Z| + 1 := by linarith
        have e2 : ‖e‖ ≤ ‖e‖ + 1 := by linarith
        have := mul_le_mul (mul_le_mul_of_nonneg_right e1 hab) e2 (norm_nonneg e)
          (by positivity)
        linarith
      nlinarith
    calc ε * |∫ s in α..t, (z s - c s)| * ‖e‖ ≤ δ / K * (|Z| * (β - α)) * ‖e‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg e)
      _ ≤ δ := h2
  · exact blend_nonneg (hc0 t ht) (hz0 t ht) hε.1 (hε.2.trans (min_le_left _ _))

/-- First variation of one rate coordinate. Let `L` be `C¹` on an open `U` containing
`(r t, v t)` for `t ∈ [α, β]`, with `r`, `v`, `c`, `z` continuous there and `∫ z = ∫ c` on
`[α, β]`. If no blend `v + ε (z - c) e`, with position `r + ε (∫ₐᵗ (z - c)) e`, lowers the
action on `[α, β]` for small `ε > 0`, then
`∫ (M_e - Φ) (z - c) ≥ 0`, where `M_e = DL(r, v)(0, e)` and `Φ` is a primitive of the force
`DL(r, v)(e, 0)`. With `e` a coordinate vector and `c` the matching rate this is the premise
of I1 for that `z`. -/
theorem transfer_of_blend_minimality {L : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    {U : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hU : IsOpen U) (hL : ContDiffOn ℝ 1 L U)
    {r v : ℝ → ℝ × ℝ} {α β : ℝ} (hαβ : α < β) (hr : ContinuousOn r (Icc α β))
    (hv : ContinuousOn v (Icc α β)) (hrv : ∀ t ∈ Icc α β, (r t, v t) ∈ U) (e : ℝ × ℝ)
    {c z Φ : ℝ → ℝ} (hc : ContinuousOn c (Icc α β)) (hz : ContinuousOn z (Icc α β))
    (hΦ : ∀ t ∈ Icc α β, HasDerivAt Φ (fderiv ℝ L (r t, v t) (e, 0)) t)
    (hmass : ∫ t in α..β, z t = ∫ t in α..β, c t)
    (hmin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ t in α..β, L (r t, v t) ≤
      ∫ t in α..β, L ((r t, v t) + ε • ((∫ s in α..t, (z s - c s)) • e, (z t - c t) • e))) :
    0 ≤ ∫ t in α..β, (fderiv ℝ L (r t, v t) (0, e) - Φ t) * (z t - c t) := by
  have hI : uIcc α β = Icc α β := uIcc_of_le hαβ.le
  have sub : Ι α β ⊆ Icc α β := by rw [← hI]; exact uIoc_subset_uIcc
  set γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun t => (r t, v t)
  have hγ : ContinuousOn γ (Icc α β) := hr.prodMk hv
  set η : ℝ → ℝ := fun t => ∫ s in α..t, (z s - c s)
  have hd : ContinuousOn (fun t => z t - c t) (Icc α β) := hz.sub hc
  have ηc : ContinuousOn η (Icc α β) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := α) (b := β)
      (by rw [hI]; exact hd.integrableOn_Icc)
    rwa [hI] at this
  set ξ : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun t => (η t • e, (z t - c t) • e)
  have hξ : ContinuousOn ξ (Icc α β) :=
    (ηc.smul continuousOn_const).prodMk (hd.smul continuousOn_const)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hξ
  have meas : ∀ {g : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}, ContinuousOn g (Icc α β) →
      AEStronglyMeasurable g (volume.restrict (Ι α β)) := fun hg =>
    (hg.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono sub le_rfl)
  have deriv := hasDerivAt_integral_add_smul hU hL
    (isCompact_Icc.image_of_continuousOn hγ) (by rintro _ ⟨t, ht, rfl⟩; exact hrv t ht)
    (meas hγ) (meas hξ) (fun t ht => ⟨t, sub ht, rfl⟩) (fun t ht => hC t (sub ht))
  have nonneg := deriv_nonneg_of_right_min deriv (by
    filter_upwards [hmin] with ε hε
    simpa [γ, ξ, η] using hε)
  set f : ℝ → ℝ := fun t => fderiv ℝ L (r t, v t) (e, 0)
  set M : ℝ → ℝ := fun t => fderiv ℝ L (r t, v t) (0, e)
  have lin : ∀ t, fderiv ℝ L (γ t) (ξ t) = f t * η t + M t * (z t - c t) := fun t => by
    have : ξ t = η t • ((e, 0) : (ℝ × ℝ) × (ℝ × ℝ)) +
        (z t - c t) • ((0, e) : (ℝ × ℝ) × (ℝ × ℝ)) := by
      simp [ξ]
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [f, M, γ]
    ring
  have fderivc : ContinuousOn (fun t => fderiv ℝ L (γ t)) (Icc α β) :=
    (hL.continuousOn_fderiv_of_isOpen hU le_rfl).comp hγ fun t ht => hrv t ht
  have fc : ContinuousOn f (Icc α β) := fderivc.clm_apply continuousOn_const
  have Mc : ContinuousOn M (Icc α β) := fderivc.clm_apply continuousOn_const
  simp_rw [lin] at nonneg
  rw [integral_force_eq hαβ.le hΦ fc Mc hz hc hmass] at nonneg
  exact nonneg

/-- Scalar first variation in progress coordinates. Let `F` be `C¹` on an open `U` containing
`(s, y s, w s)` for `s ∈ [α, β]`, with `y`, `w`, `z` continuous there and `∫ z = ∫ w` on
`[α, β]`. If no slope blend `w + ε (z - w)`, with ordinate `y + ε ∫ₐˢ (z - w)`, lowers
`∫ F(s, y, w)` on `[α, β]` for small `ε > 0`, then
`∫ (F_w - Φ) (z - w) ≥ 0` with `Φ` a primitive of `F_y` along the route. For `0 ≤ z ≤ 1` this is
the box premise of `clamped_momentum` for that `z`. -/
theorem slope_transfer_of_blend_minimality {F : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) {y w : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hy : ContinuousOn y (Icc α β)) (hw : ContinuousOn w (Icc α β))
    (hyw : ∀ s ∈ Icc α β, (s, y s, w s) ∈ U) {z Φ : ℝ → ℝ} (hz : ContinuousOn z (Icc α β))
    (hΦ : ∀ s ∈ Icc α β, HasDerivAt Φ (fderiv ℝ F (s, y s, w s) (0, 1, 0)) s)
    (hmass : ∫ s in α..β, z s = ∫ s in α..β, w s)
    (hmin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ s in α..β, F (s, y s, w s) ≤
      ∫ s in α..β, F ((s, y s, w s) + ε • ((0 : ℝ), ∫ u in α..s, (z u - w u), z s - w s))) :
    0 ≤ ∫ s in α..β, (fderiv ℝ F (s, y s, w s) (0, 0, 1) - Φ s) * (z s - w s) := by
  have hI : uIcc α β = Icc α β := uIcc_of_le hαβ.le
  have sub : Ι α β ⊆ Icc α β := by rw [← hI]; exact uIoc_subset_uIcc
  set γ : ℝ → ℝ × ℝ × ℝ := fun s => (s, y s, w s)
  have hγ : ContinuousOn γ (Icc α β) := continuousOn_id.prodMk (hy.prodMk hw)
  set η : ℝ → ℝ := fun s => ∫ u in α..s, (z u - w u)
  have hd : ContinuousOn (fun s => z s - w s) (Icc α β) := hz.sub hw
  have ηc : ContinuousOn η (Icc α β) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := α) (b := β)
      (by rw [hI]; exact hd.integrableOn_Icc)
    rwa [hI] at this
  set ξ : ℝ → ℝ × ℝ × ℝ := fun s => ((0 : ℝ), η s, z s - w s)
  have hξ : ContinuousOn ξ (Icc α β) := continuousOn_const.prodMk (ηc.prodMk hd)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hξ
  have meas : ∀ {g : ℝ → ℝ × ℝ × ℝ}, ContinuousOn g (Icc α β) →
      AEStronglyMeasurable g (volume.restrict (Ι α β)) := fun hg =>
    (hg.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono sub le_rfl)
  have deriv := hasDerivAt_integral_add_smul hU hF
    (isCompact_Icc.image_of_continuousOn hγ) (by rintro _ ⟨s, hs, rfl⟩; exact hyw s hs)
    (meas hγ) (meas hξ) (fun s hs => ⟨s, sub hs, rfl⟩) (fun s hs => hC s (sub hs))
  have nonneg := deriv_nonneg_of_right_min deriv (by
    filter_upwards [hmin] with ε hε
    simpa [γ, ξ, η] using hε)
  set fy : ℝ → ℝ := fun s => fderiv ℝ F (s, y s, w s) (0, 1, 0)
  set fw : ℝ → ℝ := fun s => fderiv ℝ F (s, y s, w s) (0, 0, 1)
  have lin : ∀ s, fderiv ℝ F (γ s) (ξ s) = fy s * η s + fw s * (z s - w s) := fun s => by
    have : ξ s = η s • ((0, 1, 0) : ℝ × ℝ × ℝ) + (z s - w s) • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
      simp [ξ]
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [fy, fw, γ]
    ring
  have fderivc : ContinuousOn (fun s => fderiv ℝ F (γ s)) (Icc α β) :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp hγ fun s hs => hyw s hs
  have fyc : ContinuousOn fy (Icc α β) := fderivc.clm_apply continuousOn_const
  have fwc : ContinuousOn fw (Icc α β) := fderivc.clm_apply continuousOn_const
  simp_rw [lin] at nonneg
  rw [integral_force_eq hαβ.le hΦ fyc fwc hz hw hmass] at nonneg
  exact nonneg

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold
