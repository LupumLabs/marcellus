import Navier.Semantics.DriftNearUniformFluxSign
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-! Transfer of the same-history ramp bounds to profiles that are strong
L² limits at the specified physical times. -/

namespace Navier.Semantics.DriftNearUniformLimit

open Set Filter MeasureTheory
open DriftNearUniformPDE (SmoothConservative SmoothFluxEvolution to_physical nonnegative_and_antitone)
open DriftNearUniformPhysical (physical_ramp_survival_le)
open DriftNearUniformMoment (profileMoment_le_half_survival_sq)
open DriftShearBound (profileMoment)
open scoped Topology ENNReal

set_option autoImplicit false

noncomputable section

/-- Lebesgue measure on the original physical slab. -/
abbrev depthMeasure (h : ℝ) : Measure ℝ := volume.restrict (Icc 0 h)

private abbrev DepthLp (h : ℝ) := Lp ℝ 2 (depthMeasure h)

private theorem depth_weight_memLp (h : ℝ) :
    MemLp (fun y : ℝ => y) ∞ (depthMeasure h) := by
  refine memLp_top_of_bound continuous_id.aestronglyMeasurable h ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := h))]
    with y inside
  exact (Real.norm_of_nonneg inside.1).le.trans inside.2

private def mulDepth (h : ℝ) : DepthLp h →L[ℝ] DepthLp h :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (depthMeasure h) ∞ 2 2
    ((depth_weight_memLp h).toLp fun y => y)

private theorem mulDepth_coe {h : ℝ} (F : DepthLp h) :
    mulDepth h F =ᵐ[depthMeasure h] fun y => y * F y := by
  have contact := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    ((depth_weight_memLp h).toLp fun y => y) F
  filter_upwards [contact, (depth_weight_memLp h).coeFn_toLp] with y weight word
  rw [show (mulDepth h F) y = ((depth_weight_memLp h).toLp fun z => z) y * F y from weight, word]

private theorem one_memLp (h : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (depthMeasure h) := memLp_const 1

private theorem mass_eq_inner {h : ℝ} (depth : 0 ≤ h) {f : ℝ → ℝ}
    (member : MemLp f 2 (depthMeasure h)) :
    (∫ y in (0 : ℝ)..h, f y) = inner ℝ ((one_memLp h).toLp fun _ => 1) (member.toLp f) := by
  rw [intervalIntegral.integral_of_le depth, ← integral_Icc_eq_integral_Ioc, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(one_memLp h).coeFn_toLp, member.coeFn_toLp] with y one value
  simp only [one, value, RCLike.inner_apply, conj_trivial, mul_one]

private theorem moment_eq_inner {h : ℝ} (depth : 0 ≤ h) {f : ℝ → ℝ}
    (member : MemLp f 2 (depthMeasure h)) :
    profileMoment h f = inner ℝ (member.toLp f) (mulDepth h (member.toLp f)) := by
  rw [profileMoment, intervalIntegral.integral_of_le depth, ← integral_Icc_eq_integral_Ioc, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulDepth_coe (member.toLp f), member.coeFn_toLp] with y weighted value
  rw [weighted, value]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The physical depth multiplier supplies a fixed linear test supporting the
quadratic moment at the chosen L² profile. -/
theorem exists_profileMoment_support {h : ℝ} (depth : 0 ≤ h) (F : Lp ℝ 2 (depthMeasure h)) :
    ∃ w : Lp ℝ 2 (depthMeasure h), profileMoment h F = inner ℝ F w ∧
      ∀ V : Lp ℝ 2 (depthMeasure h),
        inner ℝ V w ≤ (profileMoment h V + profileMoment h F) / 2 := by
  have moment (v : DepthLp h) : profileMoment h v = inner ℝ v (mulDepth h v) := by
    simpa only [Lp.toLp_coeFn] using moment_eq_inner depth (Lp.memLp v)
  have symmetric (v u : DepthLp h) :
      inner ℝ v (mulDepth h u) = inner ℝ u (mulDepth h v) := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [mulDepth_coe u, mulDepth_coe v] with y hu hv
    rw [hu, hv]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨mulDepth h F, moment F, fun V => ?_⟩
  have positive : 0 ≤ profileMoment h (⇑(V - F)) := by
    unfold profileMoment
    apply intervalIntegral.integral_nonneg_of_ae_restrict depth
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact mul_nonneg hy.1 (sq_nonneg _)
  rw [moment, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, symmetric F V,
    ← moment V, ← moment F] at positive
  linarith

/-- The original mass and quadratic depth moment are continuous under
strong L² convergence on the same physical slab. -/
theorem mass_moment_tendsto {h : ℝ} (depth : 0 ≤ h) {v : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (approximants : ∀ n, MemLp (v n) 2 (depthMeasure h)) (limit : MemLp u 2 (depthMeasure h))
    (strong : Tendsto (fun n => eLpNorm (v n - u) 2 (depthMeasure h)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y in (0 : ℝ)..h, v n y) atTop (𝓝 (∫ y in (0 : ℝ)..h, u y)) ∧
      Tendsto (fun n => profileMoment h (v n)) atTop (𝓝 (profileMoment h u)) := by
  have l2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v approximants u limit).mpr strong
  have massContinuous : Continuous (fun F : DepthLp h => inner ℝ ((one_memLp h).toLp fun _ => 1) F) :=
    continuous_const.inner continuous_id
  have momentContinuous : Continuous (fun F : DepthLp h => inner ℝ F (mulDepth h F)) :=
    continuous_id.inner (mulDepth h).continuous
  exact ⟨by simpa only [Function.comp_def, ← mass_eq_inner depth] using
      (massContinuous.tendsto _).comp l2,
    by simpa only [Function.comp_def, ← moment_eq_inner depth] using
      (momentContinuous.tendsto _).comp l2⟩

private theorem negative_part_coe {h : ℝ} {f : ℝ → ℝ} (member : MemLp f 2 (depthMeasure h)) :
    ⇑(Lp.negPart (member.toLp f)) =ᵐ[depthMeasure h] fun y => max (-f y) 0 := by
  filter_upwards [Lp.coeFn_negPart_eq_max (member.toLp f), member.coeFn_toLp] with y value same
  rwa [same] at value

/-- Strong L² limits retain nonnegativity almost everywhere, since the
negative part is continuous in L². -/
theorem ae_nonnegative_of_strong {h : ℝ} {v : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (approximants : ∀ n, MemLp (v n) 2 (depthMeasure h)) (limit : MemLp u 2 (depthMeasure h))
    (strong : Tendsto (fun n => eLpNorm (v n - u) 2 (depthMeasure h)) atTop (𝓝 0))
    (nonnegative : ∀ n, ∀ᵐ y ∂depthMeasure h, 0 ≤ v n y) :
    ∀ᵐ y ∂depthMeasure h, 0 ≤ u y := by
  have l2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v approximants u limit).mpr strong
  have each (n : ℕ) : Lp.negPart ((approximants n).toLp (v n)) = (0 : DepthLp h) := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [negative_part_coe (approximants n), nonnegative n] with y word sign
    simpa only [max_eq_right (neg_nonpos.mpr sign), Pi.zero_apply] using word
  have negativeLimit : Tendsto (fun n => Lp.negPart ((approximants n).toLp (v n))) atTop
      (𝓝 (Lp.negPart (limit.toLp u))) :=
    (Lp.continuous_negPart.tendsto _).comp l2
  have zero : Lp.negPart (limit.toLp u) = (0 : DepthLp h) := by
    rw [show (fun n => Lp.negPart ((approximants n).toLp (v n))) = fun _ => (0 : DepthLp h) from funext each]
      at negativeLimit
    exact tendsto_nhds_unique negativeLimit tendsto_const_nhds
  filter_upwards [negative_part_coe limit, Lp.eq_zero_iff_ae_eq_zero.mp zero] with y word vanishes
  exact neg_nonpos.mp ((le_max_left (-u y) 0).trans (word.symm.trans vanishes).le)

/-- Both the uniform cap and the relation to the actual surviving mass pass
to the limit. The latter can be sharper when survival is small. -/
theorem profile_bounds_of_strong {h cap : ℝ} (depth : 0 ≤ h) {v : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (approximants : ∀ n, MemLp (v n) 2 (depthMeasure h)) (limit : MemLp u 2 (depthMeasure h))
    (strong : Tendsto (fun n => eLpNorm (v n - u) 2 (depthMeasure h)) atTop (𝓝 0))
    (nonnegative : ∀ n, ∀ᵐ y ∂depthMeasure h, 0 ≤ v n y)
    (mass : ∀ n, (∫ y in (0 : ℝ)..h, v n y) ≤ cap)
    (moment : ∀ n, profileMoment h (v n) ≤ (∫ y in (0 : ℝ)..h, v n y) ^ 2 / 2) :
    (∀ᵐ y ∂depthMeasure h, 0 ≤ u y) ∧
      (∫ y in (0 : ℝ)..h, u y) ≤ cap ∧
      profileMoment h u ≤ (∫ y in (0 : ℝ)..h, u y) ^ 2 / 2 ∧
      profileMoment h u ≤ cap ^ 2 / 2 := by
  obtain ⟨massLimit, momentLimit⟩ := mass_moment_tendsto depth approximants limit strong
  have sign := ae_nonnegative_of_strong approximants limit strong nonnegative
  have actualMass := le_of_tendsto' massLimit mass
  have halfSquare := le_of_tendsto_of_tendsto' momentLimit ((massLimit.pow 2).div_const 2) moment
  have positiveMass := intervalIntegral.integral_nonneg_of_ae_restrict depth sign
  exact ⟨sign, actualMass, halfSquare,
    halfSquare.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ positiveMass actualMass 2) (by norm_num))⟩

private theorem continuous_memLp {h : ℝ} {f : ℝ → ℝ} (continuous : ContinuousOn f (Icc 0 h)) :
    MemLp f 2 (depthMeasure h) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  refine MemLp.of_bound (continuous.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := h))]
    with y hy
  exact bound y hy

section Ramp

variable {h T k₀ ε qEnd : ℝ} {V Vt Vy K Kt Vty : ℕ → ℝ → ℝ → ℝ}
variable (depth : 0 < h) (horizon : 0 < T) (diffusivity : 0 < k₀)
  (epsUpper : ε < 1) (terminalFlux : 0 ≤ qEnd)
  (solutions : ∀ n, SmoothConservative h T (V n) (Vt n) (Vy n) (K n) (fun t => qEnd * t / T))
  (derivatives : ∀ n, SmoothFluxEvolution h T (Vt n) (Vy n) (K n) (Kt n) (Vty n))
  (elliptic : ∀ n t, t ∈ Ioc 0 T → ∀ y ∈ Ioo 0 h, (1 - ε) * k₀ ≤ K n t y)
  (growth : ∀ n, ∃ rate : ℝ, ∀ t ∈ Ioc 0 T, ∀ y ∈ Ioo 0 h, Kt n t y / K n t y ≤ rate)

include depth horizon diffusivity epsUpper terminalFlux solutions derivatives elliptic growth

/-- At the specified observation time, each smooth profile solves the same
original ramp on the same slab. The coefficient may vary with the
approximation and each growth bound is used only for its own profile. -/
theorem ramp_limit_at {t : ℝ} (time : t ∈ Icc 0 T) {u : ℝ → ℝ}
    (limit : MemLp u 2 (depthMeasure h))
    (strong : Tendsto (fun n => eLpNorm (V n t - u) 2 (depthMeasure h)) atTop (𝓝 0)) :
    let cap := qEnd * h ^ 2 / (2 * (1 - ε) * k₀)
    (∀ᵐ y ∂depthMeasure h, 0 ≤ u y) ∧
      (∫ y in (0 : ℝ)..h, u y) ≤ cap ∧
      profileMoment h u ≤ (∫ y in (0 : ℝ)..h, u y) ^ 2 / 2 ∧
      profileMoment h u ≤ cap ^ 2 / 2 := by
  have profile (n : ℕ) := to_physical (solutions n) depth.le horizon.le
  have signs (n : ℕ) : (∀ y ∈ Icc 0 h, 0 ≤ V n t y) ∧ AntitoneOn (V n t) (Icc 0 h) := by
    obtain ⟨rate, bounded⟩ := growth n
    exact nonnegative_and_antitone (solutions n) (derivatives n) depth horizon.le
      (fun s hs => div_nonneg (mul_nonneg terminalFlux hs.1.le) horizon.le)
      (fun s hs y hy => (mul_pos (sub_pos.mpr epsUpper) diffusivity).trans_le (elliptic n s hs y hy))
      bounded t time
  refine profile_bounds_of_strong depth.le
    (fun n => continuous_memLp ((profile n).velocity t time)) limit strong ?_ ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := h))]
      with y hy
    exact (signs n).1 y hy
  · intro n
    exact physical_ramp_survival_le (profile n) depth horizon diffusivity epsUpper
      terminalFlux (fun _ _ => rfl) (elliptic n) t time
  · intro n
    exact profileMoment_le_half_survival_sq depth.le ((profile n).velocity t time) (signs n).1 (signs n).2

/-- Timewise strong convergence passes the ramp bounds on the full original
closed window, including both endpoints. -/
theorem ramp_limit_all_prefixes {U : ℝ → ℝ → ℝ}
    (limit : ∀ t ∈ Icc 0 T, MemLp (U t) 2 (depthMeasure h))
    (strong : ∀ t ∈ Icc 0 T, Tendsto (fun n => eLpNorm (V n t - U t) 2 (depthMeasure h)) atTop (𝓝 0)) :
    let cap := qEnd * h ^ 2 / (2 * (1 - ε) * k₀)
    ∀ t ∈ Icc 0 T, (∀ᵐ y ∂depthMeasure h, 0 ≤ U t y) ∧
      (∫ y in (0 : ℝ)..h, U t y) ≤ cap ∧
      profileMoment h (U t) ≤ (∫ y in (0 : ℝ)..h, U t y) ^ 2 / 2 ∧
      profileMoment h (U t) ≤ cap ^ 2 / 2 := by
  dsimp only
  intro t ht
  exact ramp_limit_at depth horizon diffusivity epsUpper terminalFlux solutions derivatives
    elliptic growth ht (limit t ht) (strong t ht)

end Ramp

end
end Navier.Semantics.DriftNearUniformLimit

/-- info: 'Navier.Semantics.DriftNearUniformLimit.mass_moment_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformLimit.mass_moment_tendsto

/-- info: 'Navier.Semantics.DriftNearUniformLimit.exists_profileMoment_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformLimit.exists_profileMoment_support

/-- info: 'Navier.Semantics.DriftNearUniformLimit.ae_nonnegative_of_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformLimit.ae_nonnegative_of_strong

/-- info: 'Navier.Semantics.DriftNearUniformLimit.profile_bounds_of_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformLimit.profile_bounds_of_strong

/-- info: 'Navier.Semantics.DriftNearUniformLimit.ramp_limit_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformLimit.ramp_limit_at

/-- info: 'Navier.Semantics.DriftNearUniformLimit.ramp_limit_all_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformLimit.ramp_limit_all_prefixes
