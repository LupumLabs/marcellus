import Navier.Semantics.FreeSurfacePrimitive

/-! Representative independence, primitive geometry and source normalization. -/

namespace Navier.Semantics.FreeSurfacePrimitiveRegressions

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePrimitive

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

theorem arbitrary_curvature_roundtrip (f : L2) :
    (ofSecond f).secondL2 = f ∧ (ofSecond f).slopeL2 = K f ∧
      (ofSecond f).valueL2 = K (K f) :=
  ⟨ofSecond_second f, ofSecond_slope f, ofSecond_value f⟩

theorem raw_profile_top_and_pairings (parameters : FreeSurfacePhysical.Parameters)
    (p test : Profile) :
    (ofSecond p.secondL2).top = p.top ∧
      FreeSurfacePhysical.mass parameters (ofSecond p.secondL2) test =
        FreeSurfacePhysical.mass parameters p test ∧
      FreeSurfacePhysical.form parameters (ofSecond p.secondL2) test =
        FreeSurfacePhysical.form parameters p test := by
  have same : ProfileEquivalent (ofSecond p.secondL2) p := ofSecond_second _
  exact ⟨equivalent_top same, equivalent_pairings parameters same test⟩

def pointSpike (a y : ℝ) : ℝ := if y = a then 1 else 0

private theorem spike_memLp (a : ℝ) : MemLp (pointSpike a) 2 unitMeasure := by
  have absent : ∀ᵐ y ∂volume, y ≠ a := by simp [ae_iff]
  apply (MemLp.zero' : MemLp (fun _ : ℝ => (0 : ℝ)) 2 unitMeasure).ae_eq
  filter_upwards [ae_restrict_of_ae absent] with y hy
  simp only [pointSpike, if_neg hy]

theorem single_point_representative_ignored (a : ℝ) :
    (spike_memLp a).toLp (pointSpike a) = (0 : L2) ∧
      ∀ y : ℝ, primitive ((spike_memLp a).toLp (pointSpike a)) y = 0 := by
  have absent : ∀ᵐ y ∂volume, y ≠ a := by simp [ae_iff]
  have zero : (spike_memLp a).toLp (pointSpike a) = (0 : L2) := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (spike_memLp a), Lp.coeFn_zero ℝ 2 unitMeasure,
      ae_restrict_of_ae absent] with y hS hZ hy
    rw [hS, hZ]
    simp only [pointSpike, if_neg hy, Pi.zero_apply]
  refine ⟨zero, ?_⟩
  intro y
  rw [zero]
  simpa only [zero_smul, zero_mul] using primitive_smul 0 (0 : L2) y

def outsideData (y : ℝ) : ℝ := if y ∈ Icc (0 : ℝ) 1 then 0 else 1

private theorem outside_memLp : MemLp outsideData 2 unitMeasure := by
  apply (MemLp.zero' : MemLp (fun _ : ℝ => (0 : ℝ)) 2 unitMeasure).ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  simp only [outsideData, if_pos hy]

theorem off_interval_data_ignored : outsideData 2 = 1 ∧
    ∀ y : ℝ, primitive (outside_memLp.toLp outsideData) y = 0 := by
  refine ⟨by norm_num [outsideData], ?_⟩
  intro y
  have same : outsideData =ᵐ[unitMeasure] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [outsideData, if_pos hs]
  rw [primitive_congr outside_memLp MemLp.zero' same y]
  change primitive ((MemLp.zero : MemLp (0 : ℝ → ℝ) 2 unitMeasure).toLp 0) y = 0
  rw [MemLp.toLp_zero]
  simpa only [zero_smul, zero_mul] using primitive_smul 0 (0 : L2) y

def halfIndicator : L2 :=
  indicatorConstLp 2 (s := Icc (0 : ℝ) (1 / 2)) measurableSet_Icc (by finiteness) (1 : ℝ)

private theorem half_primitive {y : ℝ} (inside : y ∈ Icc (0 : ℝ) 1) :
    primitive halfIndicator y = (unitMeasure.real (Icc (0 : ℝ) y ∩ Icc (0 : ℝ) (1 / 2))) := by
  rw [primitive_eq_prefix _ inside]
  rw [← L2.inner_indicatorConstLp_one (𝕜 := ℝ) (s := Icc (0 : ℝ) y)
    measurableSet_Icc (by finiteness) halfIndicator]
  exact L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Icc measurableSet_Icc

theorem indicator_curvature_has_piecewise_slope :
    (ofSecond halfIndicator).slope (1 / 4) = 1 / 4 ∧
      (ofSecond halfIndicator).slope 1 = 1 / 2 ∧
      ‖(ofSecond halfIndicator).secondL2‖ ^ 2 = 1 / 2 := by
  have first := half_primitive (y := (1 / 4 : ℝ)) (by norm_num)
  have last := half_primitive (y := (1 : ℝ)) (by norm_num)
  have small : Icc (0 : ℝ) (1 / 4) ∩ Icc (0 : ℝ) (1 / 2) = Icc (0 : ℝ) (1 / 4) :=
    inter_eq_left.mpr (Icc_subset_Icc le_rfl (by norm_num))
  have large : Icc (0 : ℝ) 1 ∩ Icc (0 : ℝ) (1 / 2) = Icc (0 : ℝ) (1 / 2) :=
    inter_eq_right.mpr (Icc_subset_Icc le_rfl (by norm_num))
  have measureQuarter : unitMeasure.real (Icc (0 : ℝ) (1 / 4)) = 1 / 4 := by
    rw [unitMeasure, measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc le_rfl (by norm_num)), Real.volume_real_Icc]
    norm_num
  have measureHalf : unitMeasure.real (Icc (0 : ℝ) (1 / 2)) = 1 / 2 := by
    rw [unitMeasure, measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc le_rfl (by norm_num)), Real.volume_real_Icc]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact first.trans (by rw [small, measureQuarter])
  · exact last.trans (by rw [large, measureHalf])
  · rw [ofSecond_second, ← real_inner_self_eq_norm_sq]
    change inner ℝ (indicatorConstLp 2 (s := Icc (0 : ℝ) (1 / 2)) measurableSet_Icc (by finiteness) (1 : ℝ))
      (indicatorConstLp 2 (s := Icc (0 : ℝ) (1 / 2)) measurableSet_Icc (by finiteness) (1 : ℝ)) = 1 / 2
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_self, measureHalf]

theorem dense_range_is_proper : DenseRange K ∧ one ∉ K.range := ⟨K_denseRange, one_not_range_K⟩

theorem adjoint_identity_on_signed_data (f g : L2) :
    inner ℝ (K (-f)) g = -inner ℝ f (Kstar g) := by
  rw [map_neg, inner_neg_left, Kstar_adjoint]

theorem primitive_norm_and_trace (f : L2) :
    ‖K f‖ ^ 2 ≤ ‖f‖ ^ 2 / 2 ∧ |(ofSecond f).top| ≤ ‖K f‖ := by
  exact ⟨K_norm_sq f, by rw [ofSecond_top]; exact trace_bound _⟩

-- Public theorem axiom guards.

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.indicator_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.indicator_congr

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.zeroExtend_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.zeroExtend_integrable

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.zeroExtend_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.zeroExtend_ae

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_congr

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_continuous

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_ac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_ac

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_derivative

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_zero

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_eq_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_eq_interval

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_add

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_smul

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_eq_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_eq_prefix

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_pointwise_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_pointwise_sq

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitiveL2_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitiveL2_coe

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitiveL2_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitiveL2_norm_sq

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.K_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.K_coe

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.K_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.K_norm_sq

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.ofSecond_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.ofSecond_second

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.ofSecond_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.ofSecond_slope

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.ofSecond_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.ofSecond_value

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.profile_slope_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.profile_slope_integral

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_second_eq_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_second_eq_slope

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.K_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.K_second

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_slope_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_slope_eq_value

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.normalize_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.normalize_slope

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.normalize_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.normalize_value

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.K_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.K_slope

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.equivalent_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.equivalent_value

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.equivalent_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.equivalent_slope

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.equivalent_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.equivalent_top

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.equivalent_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.equivalent_L2

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.equivalent_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.equivalent_pairings

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.K_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.K_eq_zero_iff

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.K_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.K_injective

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.one_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.one_coe

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.trace_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.trace_integral

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.trace_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.trace_primitive

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.one_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.one_norm_sq

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.trace_bound

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.ofSecond_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.ofSecond_top

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_one

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.trace_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.trace_one

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.one_not_range_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.one_not_range_K

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.primitive_inner_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.primitive_inner_balance

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.Kstar_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.Kstar_adjoint

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.Kstar_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.Kstar_eq_zero_iff

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.K_denseRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.K_denseRange

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.ofSecond_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.ofSecond_mass

/-- info: 'Navier.Semantics.FreeSurfacePrimitive.ofSecond_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitive.ofSecond_form

/-- info: 'Navier.Semantics.FreeSurfacePrimitiveRegressions.arbitrary_curvature_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitiveRegressions.arbitrary_curvature_roundtrip

/-- info: 'Navier.Semantics.FreeSurfacePrimitiveRegressions.raw_profile_top_and_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitiveRegressions.raw_profile_top_and_pairings

/-- info: 'Navier.Semantics.FreeSurfacePrimitiveRegressions.single_point_representative_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitiveRegressions.single_point_representative_ignored

/-- info: 'Navier.Semantics.FreeSurfacePrimitiveRegressions.off_interval_data_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitiveRegressions.off_interval_data_ignored

/-- info: 'Navier.Semantics.FreeSurfacePrimitiveRegressions.indicator_curvature_has_piecewise_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitiveRegressions.indicator_curvature_has_piecewise_slope

/-- info: 'Navier.Semantics.FreeSurfacePrimitiveRegressions.dense_range_is_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitiveRegressions.dense_range_is_proper

/-- info: 'Navier.Semantics.FreeSurfacePrimitiveRegressions.adjoint_identity_on_signed_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitiveRegressions.adjoint_identity_on_signed_data

/-- info: 'Navier.Semantics.FreeSurfacePrimitiveRegressions.primitive_norm_and_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfacePrimitiveRegressions.primitive_norm_and_trace

end
end Navier.Semantics.FreeSurfacePrimitiveRegressions
