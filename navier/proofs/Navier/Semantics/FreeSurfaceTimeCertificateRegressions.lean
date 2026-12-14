import Navier.Semantics.FreeSurfaceTimeCertificate

namespace Navier.Semantics.FreeSurfaceTimeCertificate

open MeasureTheory Set FreeSurfacePolynomial FreeSurfacePhysical FreeSurfaceCellCertificate

noncomputable section

/-- Twice the nominal omission size, on one quarter of the cell. -/
def spikeEnvelope : ℝ → ℝ :=
  (Icc (0 : ℝ) (step / 4)).indicator (fun _ => 2 * omissionCap)

theorem spikeEnvelope_nonneg (t : ℝ) : 0 ≤ spikeEnvelope t := by
  unfold spikeEnvelope
  by_cases ht : t ∈ Icc (0 : ℝ) (step / 4)
  · simp only [indicator_of_mem ht]
    norm_num [omissionCap]
  · simp only [indicator_of_notMem ht]
    exact le_rfl

theorem spikeEnvelope_memLp : MemLp spikeEnvelope 2 (cellMeasure 0) :=
  (memLp_const (2 * omissionCap)).indicator measurableSet_Icc

private theorem quarter_subset : Icc (0 : ℝ) (step / 4) ⊆ Icc 0 (0 + step) := by
  apply Icc_subset_Icc le_rfl
  norm_num [step]

theorem spikeEnvelope_budget :
    (∫ t, spikeEnvelope t ^ 2 ∂cellMeasure 0) = step * omissionCap ^ 2 := by
  have square : (fun t => spikeEnvelope t ^ 2) =
      (Icc (0 : ℝ) (step / 4)).indicator (fun _ => (2 * omissionCap) ^ 2) := by
    funext t
    by_cases ht : t ∈ Icc (0 : ℝ) (step / 4) <;> simp [spikeEnvelope, ht]
  rw [square, integral_indicator_const _ measurableSet_Icc, cellMeasure,
    measureReal_restrict_apply measurableSet_Icc, inter_eq_left.mpr quarter_subset,
    Real.volume_real_Icc_of_le (by norm_num [step])]
  norm_num [step, omissionCap]

/-- The envelope violates a uniform Xi cap on a set of positive cell measure. -/
theorem spikeEnvelope_not_uniform :
    ¬ (∀ᵐ t ∂cellMeasure 0, spikeEnvelope t ≤ omissionCap) := by
  have violation : {t | ¬ spikeEnvelope t ≤ omissionCap} = Icc (0 : ℝ) (step / 4) := by
    ext t
    by_cases ht : t ∈ Icc (0 : ℝ) (step / 4) <;>
      simp [spikeEnvelope, ht, omissionCap]
  rw [ae_iff, violation, cellMeasure, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr quarter_subset]
  norm_num [step]

def extendedEnergy (p : Parameters) (v : PhaseTest × ℝ) : ℝ :=
  phaseEnergyNorm p v.1 + |v.2|

def spikeOmission (t : ℝ) (v : PhaseTest × ℝ) : ℝ := spikeEnvelope t * v.2

theorem spikeOmission_bound (p : Parameters) (t : ℝ) (v : PhaseTest × ℝ) :
    |spikeOmission t v| ≤ spikeEnvelope t * extendedEnergy p v := by
  rw [spikeOmission, abs_mul, abs_of_nonneg (spikeEnvelope_nonneg t)]
  apply mul_le_mul_of_nonneg_left _ (spikeEnvelope_nonneg t)
  unfold extendedEnergy
  have positive : 0 ≤ phaseEnergyNorm p v.1 := norm_nonneg _
  linarith

/-- The omitted load need not factor through the represented projection. -/
theorem spikeOmission_not_projected :
    ∃ v w : PhaseTest × ℝ, v.1 = w.1 ∧
      spikeOmission (step / 8) v ≠ spikeOmission (step / 8) w := by
  let phi : PhaseTest := fun _ => profile cubicWords
  refine ⟨(phi, 0), (phi, 1), rfl, ?_⟩
  have time : step / 8 ∈ Icc (0 : ℝ) (step / 4) := by norm_num [step]
  simp [spikeOmission, spikeEnvelope, time, omissionCap]

theorem cubic_spike_full_test_certificate {p : Parameters} (box : InBox p) :
    SquaredActionBound 0 (extendedEnergy p)
      (fullResidual p cubicWords Prod.fst (fun _ => 0) (fun _ => 0) spikeOmission)
      (199424442726489 / 2 ^ 80) := by
  apply cubic_time_action_bound box 0 Prod.fst (extendedEnergy p)
    (fun v => le_add_of_nonneg_right (abs_nonneg v.2))
    (fun _ => 0) (fun _ => 0) spikeOmission spikeEnvelope
  · exact Filter.Eventually.of_forall (fun _ => by
      norm_num [amplitudeCap, velocityCap, sourceSlewCap, kappaCap, cubic_beta,
        roundingRadiusCap, step, upper])
  · exact spikeEnvelope_memLp
  · exact spikeEnvelope_budget.le
  · exact Filter.Eventually.of_forall (fun t v => spikeOmission_bound p t v)

theorem quintic_spike_full_test_certificate {p : Parameters} (box : InBox p) :
    SquaredActionBound 0 (extendedEnergy p)
      (fullResidual p quinticWords Prod.fst (fun _ => 0) (fun _ => 0) spikeOmission)
      (138013731186640 / 2 ^ 80) := by
  apply quintic_time_action_bound box 0 Prod.fst (extendedEnergy p)
    (fun v => le_add_of_nonneg_right (abs_nonneg v.2))
    (fun _ => 0) (fun _ => 0) spikeOmission spikeEnvelope
  · exact Filter.Eventually.of_forall (fun _ => by
      norm_num [amplitudeCap, velocityCap, sourceSlewCap, kappaCap, quintic_beta,
        roundingRadiusCap, step, upper])
  · exact spikeEnvelope_memLp
  · exact spikeEnvelope_budget.le
  · exact Filter.Eventually.of_forall (fun t v => spikeOmission_bound p t v)

example {p : Parameters} (box : InBox p) (start : ℝ) (q qDot : ℝ → PhaseVector)
    (coefficients : ∀ᵐ t ∂cellMeasure start,
      ‖q t‖ ≤ amplitudeCap ∧ ‖qDot t‖ ≤ velocityCap cubicWords)
    (test : ℝ → PhaseTest)
    (energy : MemLp (fun t => phaseEnergyNorm p (test t)) 2 (cellMeasure start))
    (measurable : AEStronglyMeasurable
      (fun t => coreResidual p cubicWords (q t) (qDot t) (test t)) (cellMeasure start)) :
    |∫ t, coreResidual p cubicWords (q t) (qDot t) (test t) ∂cellMeasure start| ^ 2 ≤
      (199424442726489 / 2 ^ 80) * ∫ t, phaseForm p (test t) ∂cellMeasure start := by
  have certificate := cubic_exact_piece_time_action_bound box start id (phaseEnergyNorm p)
    (fun _ => le_rfl) q qDot coefficients test energy measurable
  simpa only [id_eq, phaseEnergyNorm_sq box] using certificate.2

example {p : Parameters} (box : InBox p) (start : ℝ) (q qDot : ℝ → PhaseVector)
    (coefficients : ∀ᵐ t ∂cellMeasure start,
      ‖q t‖ ≤ amplitudeCap ∧ ‖qDot t‖ ≤ velocityCap quinticWords)
    (test : ℝ → PhaseTest)
    (energy : MemLp (fun t => phaseEnergyNorm p (test t)) 2 (cellMeasure start))
    (measurable : AEStronglyMeasurable
      (fun t => coreResidual p quinticWords (q t) (qDot t) (test t)) (cellMeasure start)) :
    |∫ t, coreResidual p quinticWords (q t) (qDot t) (test t) ∂cellMeasure start| ^ 2 ≤
      (138013731186640 / 2 ^ 80) * ∫ t, phaseForm p (test t) ∂cellMeasure start := by
  have certificate := quintic_exact_piece_time_action_bound box start id (phaseEnergyNorm p)
    (fun _ => le_rfl) q qDot coefficients test energy measurable
  simpa only [id_eq, phaseEnergyNorm_sq box] using certificate.2

/-- info: 'Navier.Semantics.FreeSurfaceTimeCertificate.cellMeasure_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cellMeasure_real

/-- info: 'Navier.Semantics.FreeSurfaceTimeCertificate.cubic_core_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_core_bound

/-- info: 'Navier.Semantics.FreeSurfaceTimeCertificate.quintic_core_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quintic_core_bound

/-- info: 'Navier.Semantics.FreeSurfaceTimeCertificate.cubic_time_action_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_time_action_bound

/-- info: 'Navier.Semantics.FreeSurfaceTimeCertificate.quintic_time_action_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quintic_time_action_bound

/-- info: 'Navier.Semantics.FreeSurfaceTimeCertificate.cubic_exact_piece_time_action_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_exact_piece_time_action_bound

/-- info: 'Navier.Semantics.FreeSurfaceTimeCertificate.quintic_exact_piece_time_action_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quintic_exact_piece_time_action_bound

/-- info: 'Navier.Semantics.FreeSurfaceTimeCertificate.spikeEnvelope_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spikeEnvelope_memLp

/-- info: 'Navier.Semantics.FreeSurfaceTimeCertificate.spikeEnvelope_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spikeEnvelope_budget

/-- info: 'Navier.Semantics.FreeSurfaceTimeCertificate.spikeEnvelope_not_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spikeEnvelope_not_uniform

/-- info: 'Navier.Semantics.FreeSurfaceTimeCertificate.spikeOmission_not_projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spikeOmission_not_projected

/-- info: 'Navier.Semantics.FreeSurfaceTimeCertificate.cubic_spike_full_test_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cubic_spike_full_test_certificate

/-- info: 'Navier.Semantics.FreeSurfaceTimeCertificate.quintic_spike_full_test_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quintic_spike_full_test_certificate

end
end Navier.Semantics.FreeSurfaceTimeCertificate
