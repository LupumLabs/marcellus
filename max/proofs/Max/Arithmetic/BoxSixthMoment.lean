import Max.Frontiers.ComplementSixthMomentMask
import Max.Remeshing.RetainedBoxActions
import Max.Frontiers.SixthMomentNative

/-! A sixth-moment certificate for the signed omitted cell of the two-cell
box, using the complementary field passed to both native actions. -/

namespace Max.BoxSixthMoment

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferConstructor Max.MixedPairingAction
open Max.MixedPairingFixtureBox Max.WindingBoxWork
open Max.MaskedPairing Max.MixedPairing Max.ProjectedResidual
open Max.RetainedBoxPhysical Max.RetainedBoxActions MeasureTheory Set Matrix
open scoped ENNReal InnerProductSpace

set_option autoImplicit false

noncomputable section

private theorem omitted_subset_domain : omitted ⊆ domain := by
  rw [cell_partition.1]
  exact subset_union_right

private theorem omitted_measurable : MeasurableSet omitted :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)

private theorem restricted_omitted : (volume.restrict domain).restrict omitted =
    (volume : Measure Point).restrict omitted :=
  Measure.restrict_restrict_of_subset omitted_subset_domain

/-- The omitted cell covers the defect and has unit volume in the common domain. -/
theorem omitted_volume : (volume.restrict domain).real omitted = 1 := by
  rw [measureReal_restrict_apply omitted_measurable, inter_eq_left.mpr omitted_subset_domain,
    omitted, cell_volume (by norm_num)]
  norm_num

private theorem domain_subset_compact : domain ⊆ Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 2) :=
  Set.prod_mono Ioc_subset_Icc_self (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem omitted_measure_lt_top : (volume.restrict domain) omitted < ∞ := by
  have compact : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.restrict_apply omitted_measurable, inter_eq_left.mpr omitted_subset_domain]
  exact (measure_mono (omitted_subset_domain.trans domain_subset_compact)).trans_lt compact.measure_lt_top

/-- The constant port current places half of its volume energy in the omitted cell. -/
theorem omitted_current_energy (i : Fin 1 → ℝ) :
    volumeEnergy ((volume.restrict domain).restrict omitted) (currentReconstruction i) =
      (1 / 2) * energy currentMetric i := by
  have squared : ‖!₂[i 0, 0, 0]‖ ^ 2 = (i 0) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rfl
  rw [restricted_omitted, volumeEnergy, current_metric_eq]
  simp only [currentReconstruction, squared, zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [setIntegral_const, smul_eq_mul, omitted, cell_volume (by norm_num)]
  ring

/-- The graph energy includes the physical curl of the projected field. -/
theorem complement_graph_energy (e : Fin 2 → ℝ) :
    graphEnergy (volume.restrict domain) 1
      (fieldReconstruction ((1 - projector) *ᵥ e)) (curlReconstruction ((1 - projector) *ᵥ e)) =
      (8 / 3) * (e 1) ^ 2 := by
  rw [← field_metric_physical, field_metric_eq, (projector_coordinates e).2]
  norm_num

private theorem complement_norm_pow_six (e : Fin 2 → ℝ) (p : Point) :
    ‖fieldReconstruction ((1 - projector) *ᵥ e) p‖ ^ 6 = (e 1) ^ 6 * p.2.1 ^ 6 := by
  have squared : ‖fieldReconstruction ((1 - projector) *ᵥ e) p‖ ^ 2 = (e 1 * p.2.1) ^ 2 := by
    rw [(projector_coordinates e).2, fieldReconstruction, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    simp
  calc
    _ = (‖fieldReconstruction ((1 - projector) *ᵥ e) p‖ ^ 2) ^ 3 := by rw [← pow_mul]
    _ = _ := by rw [squared, mul_pow]; ring

private theorem complement_sixth_integrable (e : Fin 2 → ℝ) :
    Integrable (fun p => ‖fieldReconstruction ((1 - projector) *ᵥ e) p‖ ^ 6) (volume.restrict domain) := by
  simp_rw [complement_norm_pow_six]
  have continuous : Continuous (fun p : Point => (e 1) ^ 6 * p.2.1 ^ 6) := by fun_prop
  exact (continuous.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set domain_subset_compact

private theorem integral_y_pow_six : (∫ p in domain, p.2.1 ^ 6) = 2 / 7 := by
  have tensor : (∫ p in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 2),
      (fun _ : ℝ => (1 : ℝ)) p.1 * (p.2.1 ^ 6 * (fun _ : ℝ => (1 : ℝ)) p.2.2)
      ∂(volume.prod (volume : Measure (ℝ × ℝ)))) = 2 / 7 := by
    rw [setIntegral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun p : ℝ × ℝ => p.1 ^ 6 * 1),
      Measure.volume_eq_prod, setIntegral_prod_mul (fun y : ℝ => y ^ 6) (fun _ : ℝ => (1 : ℝ))]
    simp only [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), integral_pow,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  simpa only [one_mul, mul_one, domain, cell, Measure.volume_eq_prod] using tensor

/-- The sixth moment of the actual complementary reconstruction on the common domain. -/
theorem complement_sixth_moment (e : Fin 2 → ℝ) :
    (∫ p in domain, ‖fieldReconstruction ((1 - projector) *ᵥ e) p‖ ^ 6) =
      (2 / 7) * (e 1) ^ 6 := by
  simp_rw [complement_norm_pow_six]
  rw [integral_const_mul, integral_y_pow_six, mul_comm]

/-- The signed action uses the same complement as the moment and graph energy. -/
theorem complement_mask_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed mask i ((1 - projector) *ᵥ e) =
      masked (volume.restrict domain) omitted multiplicity (currentReconstruction i)
        (fieldReconstruction ((1 - projector) *ᵥ e)) := by
  simpa only [masked, restricted_omitted] using mask_action i ((1 - projector) *ᵥ e)

/-- The rational cube check certifies a complementary field fraction of 1/4.
The current fraction is 1/2 and the signed multiplicity has magnitude one. -/
theorem complement_mask_bound :
    ComponentBound mask currentMetric fieldMetric (1 - projector) (1 / 8) := by
  rw [show (1 / 8 : ℝ) = 1 ^ 2 * min 1 (1 / 2) * min 1 (1 / 4) by norm_num [min_def]]
  refine Max.ComplementSixthMoment.component_bound_of_sixthMoment
    (length := 1) (momentUpper := 27 / 1792) (volumeUpper := 1)
    currentReconstruction fieldReconstruction curlReconstruction mask currentMetric fieldMetric
    (1 - projector) omitted_measure_lt_top omitted_volume.le
    (fun i => (reconstructions_memLp i 0).1)
    (fun e => (reconstructions_memLp 0 ((1 - projector) *ᵥ e)).2.1)
    complement_sixth_integrable ?_ (by norm_num) ?_ complement_mask_action
    (fun i => (current_metric_physical i).ge) (fun i => (omitted_current_energy i).le)
    (fun e => ⟨(reconstructions_memLp 0 ((1 - projector) *ᵥ e)).2.2,
      field_metric_physical ((1 - projector) *ᵥ e)⟩) ?_ (by norm_num) (by norm_num)
    Max.SixthMomentNative.retained_cube_check
  · rw [restricted_omitted]
    exact (measurable_const.indicator omitted_measurable).aestronglyMeasurable
  · rw [restricted_omitted]
    filter_upwards [ae_restrict_mem omitted_measurable (μ := volume)] with p hp
    change |omitted.indicator (fun _ => (-1 : ℝ)) p| ≤ 1
    simp [hp]
  · intro e
    rw [complement_sixth_moment, field_metric_physical, complement_graph_energy]
    ring_nf
    exact le_rfl

/-- Both decoded native actions obey the sixth-moment debit against the
full reference work, in the physical graph norm of the applied complement. -/
theorem omitted_cell_native_sixth_moment (c b : I32) (a : ℝ) :
    ∃ (self : BoxTransfer) (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12)
      (voltage load : alloc.vec.Vec I128)
      (voltageShape : voltage.length = self.faces.length) (loadShape : load.length = self.edges.length),
      BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
        (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self) ∧
      self.denominator.val = 8 ∧
      admittedStored self (nativeCurrentMap faceCount) (nativeFieldMap edgeCount) = ideal ∧
      BoxTransfer.voltage true self (fieldInput b) = ok (.Ok voltage) ∧
      BoxTransfer.weak_load true self (currentInput c) = ok (.Ok load) ∧
      let i : Fin 1 → ℝ := ![(c.val : ℝ)]
      let e : Fin 2 → ℝ := ![a, (b.val : ℝ)]
      let voltageWork := (nativeCurrentMap faceCount *ᵥ i) ⬝ᵥ (fun k => (decode self voltage voltageShape k : ℝ))
      let loadWork := (fun k => (decode self load loadShape k : ℝ)) ⬝ᵥ (nativeFieldMap edgeCount *ᵥ e)
      let target := ∫ p in domain, ⟪currentReconstruction i p, fieldReconstruction e p⟫_ℝ
      let currentEnergy := volumeEnergy (volume.restrict domain) (currentReconstruction i)
      let fieldGraph := graphEnergy (volume.restrict domain) 1
        (fieldReconstruction ((1 - projector) *ᵥ e)) (curlReconstruction ((1 - projector) *ᵥ e))
      voltageWork = loadWork ∧
      voltageWork - target = masked (volume.restrict domain) omitted multiplicity (currentReconstruction i)
        (fieldReconstruction ((1 - projector) *ᵥ e)) ∧
      (voltageWork - target) ^ 2 ≤ (1 / 8) * currentEnergy * fieldGraph ∧
      (loadWork - target) ^ 2 ≤ (1 / 8) * currentEnergy * fieldGraph := by
  obtain ⟨self, faceCount, edgeCount, voltage, load, voltageShape, loadShape, built, denominator,
    _, stored, voltageRun, loadRun, _, _, sameWork, exactWork, _, _, _⟩ :=
    omitted_cell_native_actions c b a
  refine ⟨self, faceCount, edgeCount, voltage, load, voltageShape, loadShape, built, denominator,
    stored, voltageRun, loadRun, ?_⟩
  intro i e voltageWork loadWork target currentEnergy fieldGraph
  have workEq : voltageWork = loadWork := sameWork
  have voltageAction : voltageWork = mixed ideal i e := by
    change voltageWork = (c.val : ℝ) * (b.val : ℝ) / 2 at exactWork
    rw [exactWork, ideal_eq]
    simp [mixed, mulVec, dotProduct, Fin.sum_univ_two, i, e]
    ring
  have signedVoltage : voltageWork - target = mixed mask i ((1 - projector) *ᵥ e) := by
    change voltageWork - (∫ p in domain, ⟪currentReconstruction i p, fieldReconstruction e p⟫_ℝ) = _
    rw [voltageAction, ← reference_action, ← mixed_sub, ideal, raw,
      (projected_raw_identities reference mask projector projector_idempotent reference_compatible).1]
    simp only [mixed, mulVec_mulVec]
  have physicalBound := (component_bound_iff _ _ _ _ _).mp complement_mask_bound i e
  rw [current_metric_physical, field_metric_physical] at physicalBound
  have voltageBound : (voltageWork - target) ^ 2 ≤ (1 / 8) * currentEnergy * fieldGraph := by
    rw [signedVoltage]
    exact physicalBound
  exact ⟨workEq, signedVoltage.trans (complement_mask_action i e), voltageBound,
    by rwa [← workEq]⟩

end

end Max.BoxSixthMoment

/-- info: 'Max.BoxSixthMoment.complement_sixth_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoxSixthMoment.complement_sixth_moment

/-- info: 'Max.BoxSixthMoment.complement_mask_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoxSixthMoment.complement_mask_bound

/-- info: 'Max.BoxSixthMoment.omitted_cell_native_sixth_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoxSixthMoment.omitted_cell_native_sixth_moment
