import Navier.Semantics.DriftNearUniformWeakEnergy
import Navier.Semantics.DriftPort

/-! The native speed and signed shear of a bed-anchored weak slab. -/

namespace Navier.Semantics.DriftNearUniformNativeSpeed

open Filter MeasureTheory Set
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformSlab (SlabL2 inclusion_coe traceAt traceAt_eq_integral)
open DriftNearUniformWeakEnergy (WeakSlabSolution)
open DriftPort (SpeedOf)
open DriftShearBound (profileMoment)
open DriftShearNative (nativeMoment nativeMoment_eq)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeFamily (Point)
open FreeSurfaceVertical (L2 unitMeasure)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

private def depthAt (h s : ℝ) : ℝ := h * (1 - s)

private theorem depthAt_preimage {h : ℝ} (depth : 0 < h) :
    depthAt h ⁻¹' Icc 0 h = Icc 0 1 := by
  ext s
  change (0 ≤ h * (1 - s) ∧ h * (1 - s) ≤ h) ↔ (0 ≤ s ∧ s ≤ 1)
  constructor
  · intro hs
    have lower : h * 0 ≤ h * (1 - s) := by simpa only [mul_zero] using hs.1
    have upper : h * (1 - s) ≤ h * 1 := by simpa only [mul_one] using hs.2
    have notBelow := le_of_mul_le_mul_left lower depth
    have notAbove := le_of_mul_le_mul_left upper depth
    exact ⟨by linarith only [notAbove], sub_nonneg.mp notBelow⟩
  · intro hs
    exact ⟨mul_nonneg depth.le (sub_nonneg.mpr hs.2), by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_self 1 hs.1) depth.le⟩

private theorem depthAt_measurePreserving {h : ℝ} (depth : 0 < h) :
    MeasurePreserving (depthAt h) unitMeasure (ENNReal.ofReal (h⁻¹) • depthMeasure h) := by
  have whole : Measure.map (depthAt h) (volume : Measure ℝ) =
      ENNReal.ofReal (h⁻¹) • volume := by
    change Measure.map ((fun y : ℝ => h * y) ∘ (fun s : ℝ => 1 - s)) volume = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      (volume.measurePreserving_sub_left (1 : ℝ)).map_eq, Real.map_volume_mul_left depth.ne']
    rw [abs_of_pos (inv_pos.mpr depth)]
  have measurable : Measurable (depthAt h) := by unfold depthAt; fun_prop
  refine ⟨measurable, ?_⟩
  rw [unitMeasure, ← depthAt_preimage depth, ← Measure.restrict_map measurable measurableSet_Icc,
    whole, Measure.restrict_smul]

private theorem depthAt_quasi {h : ℝ} (depth : 0 < h) :
    Measure.QuasiMeasurePreserving (depthAt h) unitMeasure (depthMeasure h) := by
  have changed := depthAt_measurePreserving depth
  refine ⟨changed.measurable, ?_⟩
  rw [changed.map_eq]
  exact Measure.smul_absolutelyContinuous

private theorem reflected_slope_memLp {h : ℝ} (depth : 0 < h) (z : SlabL2 h) :
    MemLp (fun s => -z (depthAt h s)) 2 unitMeasure :=
  (((Lp.memLp z).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
    (depthAt_measurePreserving depth)).neg

/-- Upward shear expressed in the native coordinate, from the same physical slope. -/
def reflectedShear {h : ℝ} (depth : 0 < h) (z : SlabL2 h) : L2 :=
  (reflected_slope_memLp depth z).toLp (fun s => -z (depthAt h s))

theorem reflectedShear_coe {h : ℝ} (depth : 0 < h) (z : SlabL2 h) :
    ⇑(reflectedShear depth z) =ᵐ[unitMeasure] fun s => -z (h * (1 - s)) :=
  (reflected_slope_memLp depth z).coeFn_toLp

/-- The native speed obtained by integrating the actual slope upward from the bed. -/
def anchoredSpeed (h : ℝ) (z : SlabL2 h) (s : ℝ) : ℝ :=
  h * ∫ r in (0 : ℝ)..s, -z (depthAt h r)

/-- The native speed is exactly the bed-anchored trace at every admitted depth. -/
theorem anchoredSpeed_eq_traceAt {h s : ℝ} (depth : 0 < h) (z : SlabL2 h)
    (inside : s ∈ Icc 0 1) :
    anchoredSpeed h z s = traceAt h (h * (1 - s)) z := by
  have physical : depthAt h s ∈ Icc 0 h := by
    change s ∈ depthAt h ⁻¹' Icc 0 h
    rwa [depthAt_preimage depth]
  have reflect := intervalIntegral.integral_comp_sub_left
    (fun r => z (h * r)) (1 : ℝ) (a := 0) (b := s)
  have scale := intervalIntegral.smul_integral_comp_mul_left
    (fun r => z r) h (a := 1 - s) (b := 1)
  simp only [smul_eq_mul, mul_one] at scale
  rw [sub_zero] at reflect
  unfold anchoredSpeed depthAt at *
  rw [intervalIntegral.integral_neg, reflect, mul_neg, scale,
    traceAt_eq_integral physical, intervalIntegral.integral_symm (h * (1 - s)) h]

/-- The native bed trace is the exact anchored zero. -/
theorem anchoredSpeed_bed {h : ℝ} (z : SlabL2 h) : anchoredSpeed h z 0 = 0 := by
  simp only [anchoredSpeed, intervalIntegral.integral_same, mul_zero]

/-- The native surface trace is the signed integral of the same physical slope. -/
theorem anchoredSpeed_surface {h : ℝ} (depth : 0 < h) (z : SlabL2 h) :
    anchoredSpeed h z 1 = -(∫ y in (0 : ℝ)..h, z y) := by
  rw [anchoredSpeed_eq_traceAt depth z (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩),
    sub_self, mul_zero, traceAt_eq_integral ⟨le_rfl, depth.le⟩ z,
    intervalIntegral.integral_symm 0 h]

/-- The actual normalized speed is absolutely continuous and its derivative
is the native upward shear times the physical depth. -/
theorem speedOf_anchoredSpeed (p : Point) (z : SlabL2 p.1.depth) :
    SpeedOf p (reflectedShear p.2.depth z) (anchoredSpeed p.1.depth z) := by
  let g (s : ℝ) := -z (depthAt p.1.depth s)
  have integrable : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((reflected_slope_memLp p.2.depth z).integrable (by norm_num))
  refine ⟨AbsolutelyContinuousOnInterval.const_mul p.1.depth
    (integrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc), ?_⟩
  have inside : ∀ᵐ s ∂unitMeasure, s ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  filter_upwards [ae_restrict_of_ae integrable.ae_hasDerivAt_integral, inside,
    reflectedShear_coe p.2.depth z] with s derivative hs shear
  have primitive := derivative (by simpa only [uIcc_of_le zero_le_one] using hs) 0 left_mem_uIcc
  exact (primitive.const_mul p.1.depth).congr_deriv (by rw [shear]; rfl)

/-- At almost every original time the exact anchored native speed and signed
shear agree in depth with the reflected physical velocity and its slope. -/
theorem native_speed_contact (p : Point) {T : ℝ}
    {U Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : WeakSlabSolution p.1.depth T p.2.depth.le U Uy K q) :
    ∀ᵐ t ∂timeMeasure 0 T,
      SpeedOf p (reflectedShear p.2.depth (solution.slope t))
        (anchoredSpeed p.1.depth (solution.slope t)) ∧
      (anchoredSpeed p.1.depth (solution.slope t) =ᵐ[unitMeasure]
        fun s => U t (p.1.depth * (1 - s))) ∧
      (⇑(reflectedShear p.2.depth (solution.slope t)) =ᵐ[unitMeasure]
        fun s => -Uy t (p.1.depth * (1 - s))) := by
  have inside : ∀ᵐ t ∂timeMeasure 0 T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  filter_upwards [inside, solution.stateFromSlope, solution.originalSlope] with t ht anchor slopeContact
  have changeDepth := depthAt_quasi p.2.depth
  refine ⟨speedOf_anchoredSpeed p (solution.slope t), ?_, ?_⟩
  · have physical := solution.originalProfile t ht
    rw [anchor] at physical
    have exactProfile := (inclusion_coe p.2.depth.le (solution.slope t)).symm.trans physical
    have onUnit : ∀ᵐ s ∂unitMeasure, s ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [changeDepth.ae exactProfile, onUnit] with s same hs
    exact (anchoredSpeed_eq_traceAt p.2.depth _ hs).trans same
  · exact (reflectedShear_coe p.2.depth (solution.slope t)).trans
      ((changeDepth.ae slopeContact).mono fun _ equality => congrArg Neg.neg equality)

/-- The moment of the native anchored speed is the exact original moment
at the same almost-everywhere time. -/
theorem nativeMoment_anchored_eq (p : Point) {T : ℝ}
    {U Uy K : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (solution : WeakSlabSolution p.1.depth T p.2.depth.le U Uy K q) :
    ∀ᵐ t ∂timeMeasure 0 T,
      nativeMoment p.1.depth (anchoredSpeed p.1.depth (solution.slope t)) =
        profileMoment p.1.depth (U t) := by
  let h := p.1.depth
  have inverse (y : ℝ) : h * (1 - (1 - y / h)) = y := by
    field_simp [show h ≠ 0 from p.2.depth.ne']
    ring
  filter_upwards [native_speed_contact p solution] with t contact
  calc
    nativeMoment h (anchoredSpeed h (solution.slope t)) =
        nativeMoment h (fun s => U t (h * (1 - s))) := by
      unfold nativeMoment
      apply congrArg (fun value : ℝ => h ^ 2 * value)
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le zero_le_one]
      filter_upwards [ae_mono (Measure.restrict_mono_set _ Ioc_subset_Icc_self) contact.2.1]
        with s equality
      rw [equality]
    _ = _ := by
      simp only [nativeMoment_eq, inverse]
      rfl

end
end Navier.Semantics.DriftNearUniformNativeSpeed

/-- info: 'Navier.Semantics.DriftNearUniformNativeSpeed.reflectedShear_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformNativeSpeed.reflectedShear_coe

/-- info: 'Navier.Semantics.DriftNearUniformNativeSpeed.anchoredSpeed_eq_traceAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformNativeSpeed.anchoredSpeed_eq_traceAt

/-- info: 'Navier.Semantics.DriftNearUniformNativeSpeed.anchoredSpeed_bed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformNativeSpeed.anchoredSpeed_bed

/-- info: 'Navier.Semantics.DriftNearUniformNativeSpeed.anchoredSpeed_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformNativeSpeed.anchoredSpeed_surface

/-- info: 'Navier.Semantics.DriftNearUniformNativeSpeed.speedOf_anchoredSpeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformNativeSpeed.speedOf_anchoredSpeed

/-- info: 'Navier.Semantics.DriftNearUniformNativeSpeed.native_speed_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformNativeSpeed.native_speed_contact

/-- info: 'Navier.Semantics.DriftNearUniformNativeSpeed.nativeMoment_anchored_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformNativeSpeed.nativeMoment_anchored_eq
