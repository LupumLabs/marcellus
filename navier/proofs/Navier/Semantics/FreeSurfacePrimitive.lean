import Navier.Semantics.FreeSurfacePhysical
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Canonical primitives of interval L2 classes and the clamped profile carrier. -/

namespace Navier.Semantics.FreeSurfacePrimitive

open MeasureTheory Set FreeSurfaceVertical

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def zeroExtend (f : L2) : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator f

theorem indicator_congr {f g : ℝ → ℝ} (same : f =ᵐ[unitMeasure] g) :
    (Icc (0 : ℝ) 1).indicator f =ᵐ[volume] (Icc (0 : ℝ) 1).indicator g := by
  have h : ∀ᵐ y ∂volume, y ∈ Icc (0 : ℝ) 1 → f y = g y :=
    (ae_restrict_iff' measurableSet_Icc).mp same
  filter_upwards [h] with y hy
  by_cases inside : y ∈ Icc (0 : ℝ) 1
  · simp only [indicator_of_mem inside, hy inside]
  · simp only [indicator_of_notMem inside]

theorem zeroExtend_integrable (f : L2) : Integrable (zeroExtend f) volume := by
  rw [zeroExtend, integrable_indicator_iff measurableSet_Icc]
  exact MemLp.integrable (by norm_num) (Lp.memLp f)

theorem zeroExtend_ae (f : L2) : zeroExtend f =ᵐ[unitMeasure] f := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact indicator_of_mem hy _

def primitive (f : L2) (y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, zeroExtend f s

theorem primitive_congr {f g : ℝ → ℝ} (hf : MemLp f 2 unitMeasure)
    (hg : MemLp g 2 unitMeasure) (same : f =ᵐ[unitMeasure] g) (y : ℝ) :
    primitive (hf.toLp f) y = primitive (hg.toLp g) y := by
  rw [hf.toLp_congr hg same]

theorem primitive_continuous (f : L2) : Continuous (primitive f) :=
  (zeroExtend_integrable f).continuous_primitive 0

theorem primitive_ac (f : L2) : AbsolutelyContinuousOnInterval (primitive f) 0 1 :=
  (zeroExtend_integrable f).intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral (by simp)

theorem primitive_derivative (f : L2) :
    ∀ᵐ y ∂unitMeasure, HasDerivAt (primitive f) (zeroExtend f y) y := by
  have h := _root_.LocallyIntegrable.ae_hasDerivAt_integral
    (zeroExtend_integrable f).locallyIntegrable
  exact ae_restrict_of_ae (h.mono (fun _ hy => hy 0))

theorem primitive_zero (f : L2) : primitive f 0 = 0 := by simp [primitive]

theorem primitive_eq_interval (f : L2) {y : ℝ} (inside : y ∈ Icc (0 : ℝ) 1) :
    primitive f y = ∫ s in (0 : ℝ)..y, f s := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le inside.1] at hs
  exact indicator_of_mem (Icc_subset_Icc le_rfl inside.2 hs) _

theorem primitive_add (f g : L2) (y : ℝ) : primitive (f + g) y = primitive f y + primitive g y := by
  have same : zeroExtend (f + g) =ᵐ[volume] fun y => zeroExtend f y + zeroExtend g y := by
    filter_upwards [indicator_congr (Lp.coeFn_add f g)] with s hs
    by_cases inside : s ∈ Icc (0 : ℝ) 1
    · simpa only [zeroExtend, indicator_of_mem inside, Pi.add_apply] using hs
    · simp only [zeroExtend, indicator_of_notMem inside, add_zero]
  unfold primitive
  rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae same),
    intervalIntegral.integral_add (zeroExtend_integrable f).intervalIntegrable
      (zeroExtend_integrable g).intervalIntegrable]

theorem primitive_smul (c : ℝ) (f : L2) (y : ℝ) : primitive (c • f) y = c * primitive f y := by
  have same : zeroExtend (c • f) =ᵐ[volume] fun y => c • zeroExtend f y := by
    filter_upwards [indicator_congr (Lp.coeFn_smul c f)] with s hs
    by_cases inside : s ∈ Icc (0 : ℝ) 1
    · simpa only [zeroExtend, indicator_of_mem inside, Pi.smul_apply] using hs
    · simp only [zeroExtend, indicator_of_notMem inside, smul_zero]
  unfold primitive
  rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae same),
    intervalIntegral.integral_smul, smul_eq_mul]

theorem primitive_eq_prefix (f : L2) {y : ℝ} (inside : y ∈ Icc (0 : ℝ) 1) :
    primitive f y = ∫ s in Icc (0 : ℝ) y, f s ∂unitMeasure := by
  change primitive f y = ∫ s in Icc (0 : ℝ) y, f s ∂volume.restrict (Icc (0 : ℝ) 1)
  rw [Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc le_rfl inside.2), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le inside.1, primitive_eq_interval f inside]

theorem primitive_pointwise_sq (f : L2) {y : ℝ} (inside : y ∈ Icc (0 : ℝ) 1) :
    primitive f y ^ 2 ≤ y * ‖f‖ ^ 2 := by
  let e : L2 := indicatorConstLp 2 (s := Icc (0 : ℝ) y) measurableSet_Icc (by finiteness) (1 : ℝ)
  have value : inner ℝ e f = primitive f y := by
    rw [primitive_eq_prefix f inside]
    exact L2.inner_indicatorConstLp_one (𝕜 := ℝ) (s := Icc (0 : ℝ) y) measurableSet_Icc (by finiteness) f
  have size : ‖e‖ ^ 2 = y := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (indicatorConstLp 2 (s := Icc (0 : ℝ) y) measurableSet_Icc (by finiteness) (1 : ℝ))
      (indicatorConstLp 2 (s := Icc (0 : ℝ) y) measurableSet_Icc (by finiteness) (1 : ℝ)) = y
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
    simp only [inter_self, unitMeasure, measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc le_rfl inside.2),
      Real.volume_real_Icc_of_le inside.1, sub_zero]
  have bound : |primitive f y| ≤ ‖e‖ * ‖f‖ := by
    rw [← value]
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) e f
  have square := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 bound
  simpa only [sq_abs, mul_pow, size] using square

def primitiveL2 (f : L2) : L2 := (continuous_memLp (primitive_continuous f)).toLp (primitive f)

theorem primitiveL2_coe (f : L2) : primitiveL2 f =ᵐ[unitMeasure] primitive f :=
  MemLp.coeFn_toLp _

theorem primitiveL2_norm_sq (f : L2) : ‖primitiveL2 f‖ ^ 2 ≤ ‖f‖ ^ 2 / 2 := by
  have square : ‖primitiveL2 f‖ ^ 2 = ∫ y, primitive f y ^ 2 ∂unitMeasure := by
    rw [← real_inner_self_eq_norm_sq]
    rw [primitiveL2, inner_toLp]
    simp only [pow_two]
  rw [square]
  have left := (continuous_memLp (primitive_continuous f)).integrable_sq
  have right : Integrable (fun y : ℝ => y * ‖f‖ ^ 2) unitMeasure :=
    (continuous_id.mul continuous_const).integrableOn_Icc
  calc
    _ ≤ ∫ y, y * ‖f‖ ^ 2 ∂unitMeasure := integral_mono_ae left right (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact primitive_pointwise_sq f hy)
    _ = ‖f‖ ^ 2 / 2 := by
      rw [integral_mul_const, unitIntegral_eq_interval, integral_id]
      norm_num
      ring

def K : L2 →L[ℝ] L2 :=
  LinearMap.mkContinuous
    { toFun := primitiveL2
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [primitiveL2_coe (f + g), primitiveL2_coe f, primitiveL2_coe g,
          Lp.coeFn_add (primitiveL2 f) (primitiveL2 g)] with y hsum hf hg ha
        rw [hsum, ha]
        simp only [Pi.add_apply, hf, hg, primitive_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [primitiveL2_coe (c • f), primitiveL2_coe f,
          Lp.coeFn_smul c (primitiveL2 f)] with y hcf hf ha
        simp only [RingHom.id_apply, hcf, ha, Pi.smul_apply, hf, primitive_smul, smul_eq_mul] }
    1 (fun f => by
      change ‖primitiveL2 f‖ ≤ 1 * ‖f‖
      rw [one_mul]
      have bound := primitiveL2_norm_sq f
      have positive := sq_nonneg ‖f‖
      exact (sq_le_sq₀ (norm_nonneg (primitiveL2 f)) (norm_nonneg f)).mp (by linarith))

theorem K_coe (f : L2) : K f =ᵐ[unitMeasure] primitive f := primitiveL2_coe f

theorem K_norm_sq (f : L2) : ‖K f‖ ^ 2 ≤ ‖f‖ ^ 2 / 2 := primitiveL2_norm_sq f

def ofSecond (f : L2) : Profile where
  value := primitive (K f)
  slope := primitive f
  second := zeroExtend f
  value_ac := primitive_ac (K f)
  slope_ac := primitive_ac f
  value_derivative := by
    filter_upwards [primitive_derivative (K f), zeroExtend_ae (K f), K_coe f] with y hD hE hK
    simpa only [hE, hK] using hD
  slope_derivative := primitive_derivative f
  value_memLp := continuous_memLp (primitive_continuous (K f))
  slope_memLp := continuous_memLp (primitive_continuous f)
  second_memLp := (Lp.memLp f).ae_eq (zeroExtend_ae f).symm
  bottom_value := primitive_zero (K f)
  bottom_slope := primitive_zero f

theorem ofSecond_second (f : L2) : (ofSecond f).secondL2 = f := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp (ofSecond f).second_memLp).trans (zeroExtend_ae f)

theorem ofSecond_slope (f : L2) : (ofSecond f).slopeL2 = K f := rfl

theorem ofSecond_value (f : L2) : (ofSecond f).valueL2 = K (K f) := rfl

theorem profile_slope_integral (p : Profile) {y : ℝ} (inside : y ∈ Icc (0 : ℝ) 1) :
    p.slope y = ∫ s in (0 : ℝ)..y, p.second s := by
  have ac := p.slope_ac.mono (by
    rw [uIcc_of_le inside.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl inside.2)
  have balance := ac.integral_deriv_eq_sub
  rw [p.bottom_slope, sub_zero] at balance
  rw [← balance]
  apply intervalIntegral.integral_congr_ae_restrict
  have subset : uIoc (0 : ℝ) y ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le inside.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl inside.2)
  filter_upwards [ae_mono (Measure.restrict_mono subset le_rfl) p.slope_derivative] with s hs
  exact hs.deriv

theorem primitive_second_eq_slope (p : Profile) {y : ℝ} (inside : y ∈ Icc (0 : ℝ) 1) :
    primitive p.secondL2 y = p.slope y := by
  rw [primitive_eq_interval _ inside, profile_slope_integral p inside]
  apply intervalIntegral.integral_congr_ae_restrict
  have subset : uIoc (0 : ℝ) y ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le inside.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl inside.2)
  exact ae_mono (Measure.restrict_mono subset le_rfl) (MemLp.coeFn_toLp p.second_memLp)

theorem K_second (p : Profile) : K p.secondL2 = p.slopeL2 := by
  apply Lp.ext
  filter_upwards [K_coe p.secondL2, MemLp.coeFn_toLp p.slope_memLp,
    ae_restrict_mem measurableSet_Icc] with y hK hS hy
  change p.slopeL2 y = p.slope y at hS
  rw [hK, hS, primitive_second_eq_slope p hy]

theorem primitive_slope_eq_value (p : Profile) {y : ℝ} (inside : y ∈ Icc (0 : ℝ) 1) :
    primitive p.slopeL2 y = p.value y := by
  rw [primitive_eq_interval _ inside, FreeSurfacePhysical.value_eq_integral p inside]
  apply intervalIntegral.integral_congr_ae_restrict
  have subset : uIoc (0 : ℝ) y ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le inside.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl inside.2)
  exact ae_mono (Measure.restrict_mono subset le_rfl) (MemLp.coeFn_toLp p.slope_memLp)

theorem normalize_slope (p : Profile) : EqOn (ofSecond p.secondL2).slope p.slope (Icc (0 : ℝ) 1) := by
  intro y hy
  exact primitive_second_eq_slope p hy

theorem normalize_value (p : Profile) : EqOn (ofSecond p.secondL2).value p.value (Icc (0 : ℝ) 1) := by
  intro y hy
  change primitive (K p.secondL2) y = p.value y
  rw [K_second]
  exact primitive_slope_eq_value p hy

theorem K_slope (p : Profile) : K p.slopeL2 = p.valueL2 := by
  apply Lp.ext
  filter_upwards [K_coe p.slopeL2, MemLp.coeFn_toLp p.value_memLp,
    ae_restrict_mem measurableSet_Icc] with y hK hV hy
  change p.valueL2 y = p.value y at hV
  rw [hK, hV, primitive_slope_eq_value p hy]

def ProfileEquivalent (p q : Profile) : Prop := p.secondL2 = q.secondL2

def profileSetoid : Setoid Profile where
  r := ProfileEquivalent
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

theorem equivalent_value {p q : Profile} (same : ProfileEquivalent p q) :
    EqOn p.value q.value (Icc (0 : ℝ) 1) := by
  intro y hy
  rw [← normalize_value p hy, same, normalize_value q hy]

theorem equivalent_slope {p q : Profile} (same : ProfileEquivalent p q) :
    EqOn p.slope q.slope (Icc (0 : ℝ) 1) := by
  intro y hy
  rw [← normalize_slope p hy, same, normalize_slope q hy]

theorem equivalent_top {p q : Profile} (same : ProfileEquivalent p q) : p.top = q.top :=
  equivalent_value same (by norm_num)

theorem equivalent_L2 {p q : Profile} (same : ProfileEquivalent p q) :
    p.valueL2 = q.valueL2 ∧ p.slopeL2 = q.slopeL2 ∧ p.secondL2 = q.secondL2 := by
  have slopes : p.slopeL2 = q.slopeL2 := by rw [← K_second p, ← K_second q, same]
  exact ⟨by rw [← K_slope p, ← K_slope q, slopes], slopes, same⟩

theorem equivalent_pairings (parameters : FreeSurfacePhysical.Parameters) {p q : Profile}
    (same : ProfileEquivalent p q) (test : Profile) :
    FreeSurfacePhysical.mass parameters p test = FreeSurfacePhysical.mass parameters q test ∧
      FreeSurfacePhysical.form parameters p test = FreeSurfacePhysical.form parameters q test := by
  obtain ⟨values, slopes, seconds⟩ := equivalent_L2 same
  simp only [FreeSurfacePhysical.mass, FreeSurfacePhysical.form, FreeSurfacePhysical.depthCurvature,
    values, slopes, seconds, and_self]

theorem K_eq_zero_iff (f : L2) : K f = 0 ↔ f = 0 := by
  refine ⟨?_, fun h => by simp [h]⟩
  intro zero
  have ae : primitive f =ᵐ[unitMeasure] (fun _ => 0) := by
    have h := K_coe f
    rw [zero] at h
    exact h.symm.trans (Lp.coeFn_zero ℝ 2 unitMeasure)
  have pointwise : EqOn (primitive f) (fun _ => 0) (Icc (0 : ℝ) 1) :=
    Measure.eqOn_Icc_of_ae_eq volume (by norm_num) ae
      (primitive_continuous f).continuousOn continuous_const.continuousOn
  have endpoints : ∀ᵐ y ∂volume, y ≠ (0 : ℝ) ∧ y ≠ (1 : ℝ) := by
    have first : ∀ᵐ y ∂volume, y ≠ (0 : ℝ) := by simp [ae_iff]
    have last : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by simp [ae_iff]
    exact first.and last
  apply Lp.ext
  filter_upwards [primitive_derivative f, zeroExtend_ae f,
    ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae endpoints,
    Lp.coeFn_zero ℝ 2 unitMeasure] with y hD hE hy ends hZ
  have interior : y ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hy.1 (Ne.symm ends.1), lt_of_le_of_ne hy.2 ends.2⟩
  have nearby : primitive f =ᶠ[nhds y] (fun _ => 0) :=
    Filter.eventually_of_mem (Ioo_mem_nhds interior.1 interior.2)
      (fun s hs => pointwise ⟨hs.1.le, hs.2.le⟩)
  have derivative : HasDerivAt (primitive f) 0 y := (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq nearby
  have same := hD.unique derivative
  rw [hE] at same
  exact same.trans hZ.symm

theorem K_injective : Function.Injective K := by
  intro f g same
  apply sub_eq_zero.mp
  apply (K_eq_zero_iff (f - g)).mp
  rw [map_sub, same, sub_self]

def one : L2 := indicatorConstLp 2 (s := univ) MeasurableSet.univ (by finiteness) (1 : ℝ)

theorem one_coe : one =ᵐ[unitMeasure] (fun _ => 1) := by
  simpa only [one, indicator_univ] using
    (indicatorConstLp_coeFn (p := 2) (μ := unitMeasure) (s := univ)
      (hs := MeasurableSet.univ) (hμs := by finiteness) (c := (1 : ℝ)))

def trace : L2 →L[ℝ] ℝ := innerSL ℝ one

theorem trace_integral (f : L2) : trace f = ∫ y, f y ∂unitMeasure := by
  change inner ℝ one f = _
  simpa only [one, setIntegral_univ] using
    L2.inner_indicatorConstLp_one (𝕜 := ℝ) (s := univ) MeasurableSet.univ (by finiteness) f

theorem trace_primitive (f : L2) : trace f = primitive f 1 := by
  rw [trace_integral, unitIntegral_eq_interval, primitive_eq_interval f (by norm_num)]

theorem one_norm_sq : ‖one‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (indicatorConstLp 2 (s := univ) MeasurableSet.univ (by finiteness) (1 : ℝ))
    (indicatorConstLp 2 (s := univ) MeasurableSet.univ (by finiteness) (1 : ℝ)) = 1
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
  simp only [inter_self, unitMeasure, measureReal_restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_real_Icc, sub_zero]
  norm_num

theorem trace_bound (f : L2) : |trace f| ≤ ‖f‖ := by
  have size : ‖one‖ = 1 := by nlinarith [one_norm_sq, norm_nonneg one]
  simpa only [trace, innerSL_apply_apply, size, one_mul, Real.norm_eq_abs] using
    norm_inner_le_norm (𝕜 := ℝ) one f

theorem ofSecond_top (f : L2) : (ofSecond f).top = trace (K f) := (trace_primitive (K f)).symm

theorem primitive_one {y : ℝ} (inside : y ∈ Icc (0 : ℝ) 1) : primitive one y = y := by
  rw [primitive_eq_prefix one inside]
  calc
    _ = ∫ _ in Icc (0 : ℝ) y, (1 : ℝ) ∂unitMeasure :=
      integral_congr_ae (ae_restrict_of_ae one_coe)
    _ = y := by
      rw [integral_const, smul_eq_mul, mul_one]
      rw [measureReal_restrict_apply_univ]
      change (volume.restrict (Icc (0 : ℝ) 1)).real (Icc (0 : ℝ) y) = y
      rw [measureReal_restrict_apply measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc le_rfl inside.2), Real.volume_real_Icc_of_le inside.1]
      simp

theorem trace_one : trace one = 1 := by rw [trace_primitive, primitive_one (by norm_num)]

theorem one_not_range_K : one ∉ K.range := by
  rintro ⟨f, same⟩
  change K f = one at same
  have coef := K_coe f
  rw [same] at coef
  have ae : primitive f =ᵐ[unitMeasure] fun _ => 1 := coef.symm.trans one_coe
  have pointwise := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 1) ae
    (primitive_continuous f).continuousOn continuous_const.continuousOn
  have atZero := pointwise (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  rw [primitive_zero] at atZero
  norm_num at atZero

private theorem inner_K (f g : L2) :
    inner ℝ (K f) g = ∫ y, primitive f y * zeroExtend g y ∂unitMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [K_coe f, zeroExtend_ae g] with y hK hG
  change g y * K f y = primitive f y * zeroExtend g y
  rw [hK, hG]
  ring

theorem primitive_inner_balance (f g : L2) :
    inner ℝ (K f) g + inner ℝ f (K g) = trace f * trace g := by
  have parts := integrate_by_parts (primitive_ac f) (primitive_ac g)
    (primitive_derivative f) (primitive_derivative g)
  rw [primitive_zero, primitive_zero, mul_zero, sub_zero] at parts
  rw [inner_K, real_inner_comm (K g) f, inner_K]
  have commute : (∫ y, primitive g y * zeroExtend f y ∂unitMeasure) =
      ∫ y, zeroExtend f y * primitive g y ∂unitMeasure := by
    congr 1
    funext y
    ring
  rw [commute, parts, trace_primitive, trace_primitive]
  ring

def Kstar : L2 →L[ℝ] L2 := trace.smulRight one - K

theorem Kstar_adjoint (f g : L2) : inner ℝ (K f) g = inner ℝ f (Kstar g) := by
  have balance := primitive_inner_balance f g
  change inner ℝ (K f) g = inner ℝ f (trace g • one - K g)
  rw [inner_sub_right, inner_smul_right, real_inner_comm one f]
  change inner ℝ (K f) g = trace g * trace f - inner ℝ f (K g)
  linarith

theorem Kstar_eq_zero_iff (g : L2) : Kstar g = 0 ↔ g = 0 := by
  refine ⟨?_, fun h => by simp [h]⟩
  intro zero
  have constant : K g = trace g • one := by
    exact (sub_eq_zero.mp zero).symm
  have ae : primitive g =ᵐ[unitMeasure] fun _ => trace g := by
    have coef := K_coe g
    rw [constant] at coef
    filter_upwards [coef, Lp.coeFn_smul (trace g) one, one_coe] with y hK hS hO
    rw [← hK, hS]
    simp only [Pi.smul_apply, hO, smul_eq_mul, mul_one]
  have pointwise := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 1) ae
    (primitive_continuous g).continuousOn continuous_const.continuousOn
  have traceZero : trace g = 0 := by
    have atZero := pointwise (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    rw [primitive_zero] at atZero
    exact atZero.symm
  apply (K_eq_zero_iff g).mp
  rw [constant, traceZero, zero_smul]

theorem K_denseRange : DenseRange K := by
  have orthogonal : K.rangeᗮ = ⊥ := by
    apply le_antisymm
    · intro g hg
      change g = 0
      have annihilates : ∀ f : L2, inner ℝ f (Kstar g) = 0 := by
        intro f
        rw [← Kstar_adjoint]
        exact K.range.inner_right_of_mem_orthogonal (K.mem_range_self f) hg
      apply (Kstar_eq_zero_iff g).mp
      exact inner_self_eq_zero.mp (annihilates (Kstar g))
    · exact bot_le
  have closed : K.range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, orthogonal,
      Submodule.bot_orthogonal_eq_top]
  change Dense (K.range : Set L2)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr closed

theorem ofSecond_mass (p : FreeSurfacePhysical.Parameters) (a b : L2) :
    FreeSurfacePhysical.mass p (ofSecond a) (ofSecond b) = p.density *
      (p.depth * inner ℝ (K (K a)) (K (K b)) + p.depth⁻¹ * inner ℝ (K a) (K b)) := by
  rw [FreeSurfacePhysical.mass, ofSecond_value, ofSecond_value, ofSecond_slope, ofSecond_slope]

theorem ofSecond_form (p : FreeSurfacePhysical.Parameters) (a b : L2) :
    FreeSurfacePhysical.form p (ofSecond a) (ofSecond b) =
      (4 * p.viscosity / p.depth) * inner ℝ (K a) (K b) +
        (p.viscosity / p.depth ^ 3) * inner ℝ (a + p.depth ^ 2 • K (K a))
          (b + p.depth ^ 2 • K (K b)) := by
  simp only [FreeSurfacePhysical.form, FreeSurfacePhysical.depthCurvature,
    ofSecond_second, ofSecond_slope, ofSecond_value, real_inner_smul_left, inner_smul_right]
  ring

end
end Navier.Semantics.FreeSurfacePrimitive
