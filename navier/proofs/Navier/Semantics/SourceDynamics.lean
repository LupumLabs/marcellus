import Navier.Semantics.SourceResponse

/-! Variation of constants for a continuous emission on a closed time window. -/

namespace Navier.Semantics.CoupledAmount

open Set MeasureTheory HybridModel FieldSampling

noncomputable section

variable {cells : ℕ} {Grain : Type*} [Fintype Grain]

private theorem evolve_add (c : Coefficients) (s t : ℝ) (q : Field cells) :
    evolve c (s + t) q = evolve c s (evolve c t q) := by
  unfold evolve
  rw [add_smul, exponential_add _ _ (((Commute.refl _).smul_left s).smul_right t),
    mul_apply_eq_comp]

private theorem evolve_continuous (c : Coefficients) (q : Field cells) :
    Continuous (fun t => evolve c t q) :=
  continuous_iff_continuousAt.mpr fun t => (AffineField.evolve_derivative c q t).continuousAt

private theorem inverse_source_continuous (m : Model cells Grain) (i : Grain)
    {T : ℝ} {rate : ℝ → ℝ} (continuous : ContinuousOn rate (Icc 0 T)) :
    ContinuousOn (fun u => rate u • evolve m.transport (-u) (fun j => m.weight j i)) (Icc 0 T) :=
  continuous.smul (((evolve_continuous m.transport _).comp continuous_neg).continuousOn)

private theorem source_factored (m : Model cells Grain) (i : Grain)
    {T : ℝ} {rate : ℝ → ℝ} (continuous : ContinuousOn rate (Icc 0 T))
    {t : ℝ} (time : t ∈ Icc 0 T) :
    m.sourceField i rate t = evolve m.transport t
      (∫ u in 0..t, rate u • evolve m.transport (-u) (fun j => m.weight j i)) := by
  have integrable := ((inverse_source_continuous m i continuous).mono
    (uIcc_subset_Icc ⟨le_rfl, time.1.trans time.2⟩ time)).intervalIntegrable (μ := volume)
  rw [evolve, ← (NormedSpace.exp (t • generator cells m.transport)).intervalIntegral_comp_comm integrable]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [map_smul]
  change rate u • evolve m.transport (t - u) _ = rate u • evolve m.transport t (evolve m.transport (-u) _)
  rw [← evolve_add, sub_eq_add_neg]

theorem Model.sourceField_derivative (m : Model cells Grain) (i : Grain)
    {T : ℝ} {rate : ℝ → ℝ} (continuous : ContinuousOn rate (Icc 0 T))
    {t : ℝ} (time : t ∈ Icc 0 T) :
    HasDerivWithinAt (m.sourceField i rate)
      (generator cells m.transport (m.sourceField i rate t) + rate t • (fun j => m.weight j i))
      (Icc 0 T) t := by
  let transformed := fun u => rate u • evolve m.transport (-u) (fun j => m.weight j i)
  have cont : ContinuousOn transformed (Icc 0 T) := inverse_source_continuous m i continuous
  have : Fact (t ∈ Icc 0 T) := ⟨time⟩
  have primitive : HasDerivWithinAt (fun v => ∫ u in 0..v, transformed u) (transformed t) (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((cont.mono (uIcc_subset_Icc ⟨le_rfl, time.1.trans time.2⟩ time)).intervalIntegrable)
      (cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (cont t time)
  have derivative := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (generator cells m.transport) t).hasDerivWithinAt.clm_apply primitive
  have final : (generator cells m.transport * NormedSpace.exp (t • generator cells m.transport))
      (∫ u in 0..t, transformed u) + NormedSpace.exp (t • generator cells m.transport) (transformed t) =
      generator cells m.transport (m.sourceField i rate t) + rate t • (fun j => m.weight j i) := by
    rw [mul_apply_eq_comp, source_factored m i continuous time]
    congr 1
    dsimp [transformed]
    rw [map_smul]
    change rate t • evolve m.transport t (evolve m.transport (-t) _) = _
    rw [← evolve_add, add_neg_cancel, evolve_zero]
  exact (derivative.congr_deriv final).congr_of_mem
    (fun u hu => source_factored m i continuous hu) time


/-- A forced field trajectory has exactly the source response, including both window endpoints. -/
theorem Model.field_eq_response (m : Model cells Grain) (i : Grain)
    {T : ℝ} {rate : ℝ → ℝ} (continuous : ContinuousOn rate (Icc 0 T))
    (q : ℝ → Field cells)
    (equation : ∀ u ∈ Icc 0 T, HasDerivWithinAt q
      (generator cells m.transport (q u) + rate u • (fun j => m.weight j i)) (Icc 0 T) u)
    {t : ℝ} (time : t ∈ Icc 0 T) :
    q t = evolve m.transport t (q 0) + m.sourceField i rate t := by
  let y := fun u => evolve m.transport (-u) (q u)
  let transformed := fun u => rate u • evolve m.transport (-u) (fun j => m.weight j i)
  have derivative : ∀ u ∈ Icc 0 T, HasDerivWithinAt y (transformed u) (Icc 0 T) u := by
    intro u hu
    have negation : HasDerivAt (fun v : ℝ => -v) (-1) u := by
      convert! (hasDerivAt_id u).neg using 1
    have operator := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (generator cells m.transport) (-u)).scomp u negation
    have result := operator.hasDerivWithinAt.clm_apply (equation u hu)
    apply result.congr_deriv
    simp only [mul_apply_eq_comp, smul_apply, map_add, map_smul]
    change (-1 : ℝ) • evolve m.transport (-u) (generator cells m.transport (q u)) +
      (evolve m.transport (-u) (generator cells m.transport (q u)) + transformed u) = transformed u
    module
  have cont := inverse_source_continuous m i continuous
  have local_cont := cont.mono (uIcc_subset_Icc ⟨le_rfl, time.1.trans time.2⟩ time)
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le time.1
    ((HasDerivWithinAt.continuousOn derivative).mono (Icc_subset_Icc le_rfl time.2))
    (fun u hu => (derivative u ⟨hu.1.le, hu.2.le.trans time.2⟩).hasDerivAt
      (Icc_mem_nhds hu.1 (hu.2.trans_le time.2))) local_cont.intervalIntegrable
  have representation : evolve m.transport (-t) (q t) = (∫ u in 0..t, transformed u) + q 0 := by
    rw [integral]
    simp [y, evolve_zero]
  calc
    q t = evolve m.transport t (evolve m.transport (-t) (q t)) := by
      rw [← evolve_add, add_neg_cancel, evolve_zero]
    _ = evolve m.transport t ((∫ u in 0..t, transformed u) + q 0) := by rw [representation]
    _ = evolve m.transport t (q 0) + m.sourceField i rate t := by
      rw [evolve, map_add]
      change evolve m.transport t (∫ u in 0..t, transformed u) + evolve m.transport t (q 0) = _
      rw [← source_factored m i continuous time, add_comm]

end
end Navier.Semantics.CoupledAmount

/-- info: 'Navier.Semantics.CoupledAmount.Model.sourceField_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.sourceField_derivative

/-- info: 'Navier.Semantics.CoupledAmount.Model.field_eq_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.field_eq_response
