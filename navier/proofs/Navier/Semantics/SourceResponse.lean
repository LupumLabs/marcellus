import Navier.Semantics.AffineField
import Navier.Semantics.VolterraComparison

/-! Source-to-sample response of the exact conservative finite-ring model. -/

namespace Navier.Semantics.CoupledAmount

open Finset Set MeasureTheory HybridModel FieldSampling
open scoped NNReal

noncomputable section

variable {cells : ℕ} {Grain : Type*} [Fintype Grain]

def Model.responseKernel (m : Model cells Grain) (sink source : Grain) (t : ℝ) : ℝ :=
  m.inverseVolume * FieldSampling.sample (fun j => m.weight j sink)
    (evolve m.transport t (fun j => m.weight j source))

theorem Model.responseKernel_zero (m : Model cells Grain) (sink source : Grain) :
    m.responseKernel sink source 0 =
      m.inverseVolume * ∑ j, m.weight j sink * m.weight j source := by
  simp [responseKernel, evolve_zero, FieldSampling.sample]

theorem Model.responseKernel_nonnegative (m : Model cells Grain) (sink source : Grain)
    {t : ℝ} (time : 0 ≤ t) : 0 ≤ m.responseKernel sink source t := by
  apply mul_nonneg m.inverseVolume.property.le
  exact sum_nonneg (fun j _ => mul_nonneg (m.weight_nonneg j sink)
    (evolve_nonnegative m.transport time _ (fun j => m.weight_nonneg j source) j))

theorem Model.responseKernel_continuous (m : Model cells Grain) (sink source : Grain) :
    Continuous (m.responseKernel sink source) :=
  (sample_continuous m.transport _ _).const_mul _

private theorem weight_norm (m : Model cells Grain) (i : Grain) :
    ‖fun j => m.weight j i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (m.weight_nonneg j i)]
  exact (single_le_sum (fun k _ => m.weight_nonneg k i) (mem_univ j)).trans_eq (m.weight_sum i)

theorem Model.responseKernel_bound (m : Model cells Grain) (sink source : Grain)
    {t : ℝ} (time : 0 ≤ t) : |m.responseKernel sink source t| ≤ m.inverseVolume := by
  unfold responseKernel
  rw [abs_mul, abs_of_nonneg m.inverseVolume.property.le]
  have bound := (sample_norm (fun j => m.weight_nonneg j sink) (m.weight_sum sink) _).trans
    ((evolve_norm m.transport time _).trans (weight_norm m source))
  simpa using mul_le_mul_of_nonneg_left bound m.inverseVolume.property.le

/-- This finite-grid cap depends on cell volume; it is not a mesh-uniform smoothing bound. -/
theorem Model.responseKernel_integral_bound (m : Model cells Grain) (sink source : Grain)
    {t : ℝ} (time : 0 ≤ t) :
    (∫ u in 0..t, |m.responseKernel sink source (t - u)|) ≤ t * m.inverseVolume := by
  have cont : Continuous (fun u => m.responseKernel sink source (t - u)) :=
    (m.responseKernel_continuous sink source).comp (continuous_const.sub continuous_id)
  have bound := intervalIntegral.integral_mono_on time (cont.abs.intervalIntegrable (μ := volume) 0 t)
    (continuous_const.intervalIntegrable 0 t)
    (fun u hu => m.responseKernel_bound sink source (by linarith [hu.2]))
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using bound

private theorem evolve_continuous (c : Coefficients) (r : Field cells) :
    Continuous (fun t => evolve c t r) :=
  continuous_iff_continuousAt.mpr fun t => (AffineField.evolve_derivative c r t).continuousAt

def Model.sourceField (m : Model cells Grain) (source : Grain) (rate : ℝ → ℝ) (t : ℝ) :
    Field cells := ∫ u in 0..t, rate u • evolve m.transport (t - u) (fun j => m.weight j source)

theorem Model.sourceField_integrable (m : Model cells Grain) (source : Grain)
    {rate : ℝ → ℝ} {t : ℝ} (continuous : ContinuousOn rate (uIcc 0 t)) :
    IntervalIntegrable
      (fun u => rate u • evolve m.transport (t - u) (fun j => m.weight j source)) volume 0 t :=
  (continuous.smul (((evolve_continuous m.transport _).comp
    (continuous_const.sub continuous_id)).continuousOn)).intervalIntegrable

theorem Model.sourceField_sample (m : Model cells Grain) (sink source : Grain)
    {rate : ℝ → ℝ} {t : ℝ} (continuous : ContinuousOn rate (uIcc 0 t)) :
    m.inverseVolume * FieldSampling.sample (fun j => m.weight j sink) (m.sourceField source rate t) =
      ∫ u in 0..t, m.responseKernel sink source (t - u) * rate u := by
  let readout : Field cells →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun q := m.inverseVolume * FieldSampling.sample (fun j => m.weight j sink) q
    map_add' a b := by simp [FieldSampling.sample, mul_add, sum_add_distrib]
    map_smul' a b := by simp [FieldSampling.sample, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] }
  have integral := readout.intervalIntegral_comp_comm (m.sourceField_integrable source continuous)
  change readout (m.sourceField source rate t) = _
  rw [sourceField, ← integral]
  apply intervalIntegral.integral_congr
  intro u _
  simp [readout, responseKernel, FieldSampling.sample, Finset.mul_sum, mul_left_comm, mul_comm]

theorem Model.sourceField_mass (m : Model cells Grain) (source : Grain)
    {rate : ℝ → ℝ} {t : ℝ} (time : 0 ≤ t) (continuous : ContinuousOn rate (uIcc 0 t)) :
    (∑ j, m.sourceField source rate t j) = ∫ u in 0..t, rate u := by
  change mass cells (m.sourceField source rate t) = _
  rw [sourceField, ← (mass cells).intervalIntegral_comp_comm (m.sourceField_integrable source continuous)]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le time] at hu
  have lag : 0 ≤ t - u := sub_nonneg.mpr hu.2
  have conserved := flow_mass cells m.transport ⟨t - u, lag⟩ (fun j => m.weight j source)
  rw [m.weight_sum source] at conserved
  simp only [map_smul, smul_eq_mul, mass_apply]
  change rate u * (∑ j, flow cells m.transport ⟨t - u, lag⟩ (fun k => m.weight k source) j) = rate u
  rw [conserved, mul_one]

def Model.responseHistory (m : Model cells Grain) (grain : Grain) (initial : Field cells)
    (stock T : ℝ) (rate : ℝ → ℝ) (continuous : ContinuousOn rate (Icc 0 T)) :
    VolterraComparison.History T where
  initialStock := stock
  background t := m.inverseVolume * FieldSampling.sample (fun j => m.weight j grain) (evolve m.transport t initial)
  kernel := m.responseKernel grain grain
  rate := rate
  rate_continuous := continuous
  kernel_integrable t _ := ((m.responseKernel_continuous grain grain).comp
    (continuous_const.sub continuous_id)).intervalIntegrable 0 t

theorem Model.responseHistory_sample (m : Model cells Grain) (grain : Grain)
    (initial : Field cells) (stock T : ℝ) (rate : ℝ → ℝ)
    (continuous : ContinuousOn rate (Icc 0 T)) {t : ℝ} (time : t ∈ Icc 0 T) :
    (m.responseHistory grain initial stock T rate continuous).sample t =
      m.inverseVolume * FieldSampling.sample (fun j => m.weight j grain)
        (evolve m.transport t initial + m.sourceField grain rate t) := by
  have local_continuous : ContinuousOn rate (uIcc 0 t) := by
    rw [uIcc_of_le time.1]
    exact continuous.mono (Icc_subset_Icc le_rfl time.2)
  rw [show FieldSampling.sample (fun j => m.weight j grain)
      (evolve m.transport t initial + m.sourceField grain rate t) =
      FieldSampling.sample (fun j => m.weight j grain) (evolve m.transport t initial) +
      FieldSampling.sample (fun j => m.weight j grain) (m.sourceField grain rate t) by
        simp [FieldSampling.sample, mul_add, sum_add_distrib], mul_add, m.sourceField_sample grain grain local_continuous]
  rfl

theorem Model.responseHistory_nonnegative (m : Model cells Grain) (grain : Grain)
    (initial : Field cells) (stock T : ℝ) (rate : ℝ → ℝ)
    (continuous : ContinuousOn rate (Icc 0 T))
    (field_nonnegative : ∀ j, 0 ≤ initial j)
    (rate_nonnegative : ∀ u ∈ Icc 0 T, 0 ≤ rate u) {t : ℝ} (time : t ∈ Icc 0 T) :
    0 ≤ (m.responseHistory grain initial stock T rate continuous).sample t := by
  apply add_nonneg
  · exact mul_nonneg m.inverseVolume.property.le (sum_nonneg (fun j _ =>
      mul_nonneg (m.weight_nonneg j grain)
        (evolve_nonnegative m.transport time.1 initial field_nonnegative j)))
  · apply intervalIntegral.integral_nonneg time.1
    intro u hu
    exact mul_nonneg (m.responseKernel_nonnegative grain grain (sub_nonneg.mpr hu.2))
      (rate_nonnegative u ⟨hu.1, hu.2.trans time.2⟩)

theorem Model.responseHistory_inventory (m : Model cells Grain) (grain : Grain)
    (initial : Field cells) (stock T : ℝ) (rate : ℝ → ℝ)
    (continuous : ContinuousOn rate (Icc 0 T)) {t : ℝ} (time : t ∈ Icc 0 T) :
    (∑ j, (evolve m.transport t initial + m.sourceField grain rate t) j) +
      (m.responseHistory grain initial stock T rate continuous).stock t = (∑ j, initial j) + stock := by
  have local_continuous : ContinuousOn rate (uIcc 0 t) := by
    rw [uIcc_of_le time.1]
    exact continuous.mono (Icc_subset_Icc le_rfl time.2)
  have conserved := flow_mass cells m.transport ⟨t, time.1⟩ initial
  simp only [Pi.add_apply, sum_add_distrib]
  rw [m.sourceField_mass grain time.1 local_continuous]
  simp only [VolterraComparison.History.stock, responseHistory]
  change (∑ j, flow cells m.transport ⟨t, time.1⟩ initial j) + _ + _ = _
  rw [conserved]
  ring

end
end Navier.Semantics.CoupledAmount

/-- info: 'Navier.Semantics.CoupledAmount.Model.responseKernel_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.responseKernel_zero

/-- info: 'Navier.Semantics.CoupledAmount.Model.responseKernel_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.responseKernel_nonnegative

/-- info: 'Navier.Semantics.CoupledAmount.Model.responseKernel_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.responseKernel_continuous

/-- info: 'Navier.Semantics.CoupledAmount.Model.responseKernel_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.responseKernel_bound

/-- info: 'Navier.Semantics.CoupledAmount.Model.responseKernel_integral_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.responseKernel_integral_bound

/-- info: 'Navier.Semantics.CoupledAmount.Model.sourceField_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.sourceField_sample

/-- info: 'Navier.Semantics.CoupledAmount.Model.sourceField_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.sourceField_mass

/-- info: 'Navier.Semantics.CoupledAmount.Model.responseHistory_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.responseHistory_sample

/-- info: 'Navier.Semantics.CoupledAmount.Model.responseHistory_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.responseHistory_nonnegative

/-- info: 'Navier.Semantics.CoupledAmount.Model.responseHistory_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.responseHistory_inventory

/-- info: 'Navier.Semantics.CoupledAmount.Model.sourceField_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.sourceField_integrable
