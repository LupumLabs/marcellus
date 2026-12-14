import Navier.Semantics.CoupledAmount

/-! A cell-centered grain population has an exact uniform-bath subspace. -/

namespace Navier.Semantics.UniformBath

open CoupledAmount

noncomputable section

/-- Per-cell parameters; the volume cannot vanish. -/
structure Parameters where
  volume : {v : ℝ // 0 < v}
  saturation : ℝ
  total : ℝ
  conductance : ℝ → ℝ

def Parameters.concentration (p : Parameters) (stock : ℝ) : ℝ :=
  (p.total - stock) / p.volume

def Parameters.excess (p : Parameters) : ℝ := p.total - p.volume * p.saturation

def Parameters.rate (p : Parameters) (stock : ℝ) : ℝ :=
  p.conductance stock * max (p.saturation - p.concentration stock) 0

def state (cells : ℕ) (amount stock : ℝ) : State cells (Fin cells)
  | .inl _ => amount
  | .inr _ => stock

def Parameters.model (p : Parameters) (cells : ℕ) (transport : HybridModel.Coefficients) :
    Model cells (Fin cells) where
  transport := transport
  weight j i := if j = i then 1 else 0
  weight_nonneg _ _ := by split_ifs <;> norm_num
  weight_sum _ := by simp
  inverseVolume := ⟨1 / p.volume, one_div_pos.mpr p.volume.property⟩
  saturation := p.saturation
  conductance _ := p.conductance

theorem Parameters.inventory (p : Parameters) (stock : ℝ) :
    p.volume * p.concentration stock + stock = p.total := by
  unfold concentration
  field_simp [p.volume.property.ne']
  ring

theorem Parameters.concentration_nonneg (p : Parameters) {stock : ℝ} (bounded : stock ≤ p.total) :
    0 ≤ p.concentration stock := div_nonneg (sub_nonneg.mpr bounded) p.volume.property.le

theorem Parameters.gap (p : Parameters) (stock : ℝ) :
    p.saturation - p.concentration stock = (stock - p.excess) / p.volume := by
  unfold concentration excess
  field_simp [p.volume.property.ne']
  ring

theorem Parameters.saturated_iff (p : Parameters) (stock : ℝ) :
    p.saturation ≤ p.concentration stock ↔ stock ≤ p.excess := by
  rw [← sub_nonpos, p.gap]
  rw [div_le_iff₀ p.volume.property, zero_mul]
  exact sub_nonpos

theorem Parameters.rate_normalized (p : Parameters) (stock : ℝ) :
    p.rate stock = p.conductance stock / p.volume * max (stock - p.excess) 0 := by
  rw [rate, p.gap]
  by_cases positive : 0 ≤ stock - p.excess
  · rw [max_eq_left positive, max_eq_left (div_nonneg positive p.volume.property.le)]
    ring
  · rw [max_eq_right (le_of_not_ge positive),
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge positive) p.volume.property.le)]
    simp

theorem Parameters.rate_nonneg (p : Parameters) {stock : ℝ}
    (conductance : 0 ≤ p.conductance stock) : 0 ≤ p.rate stock :=
  mul_nonneg conductance (le_max_right _ _)

theorem Parameters.rate_zero (p : Parameters) {stock : ℝ} (saturated : stock ≤ p.excess) :
    p.rate stock = 0 := by
  rw [rate_normalized, max_eq_right (sub_nonpos.mpr saturated), mul_zero]

theorem Parameters.rate_positive_iff (p : Parameters) {stock : ℝ}
    (conductance : 0 < p.conductance stock) : 0 < p.rate stock ↔ p.excess < stock := by
  rw [rate_normalized, mul_pos_iff_of_pos_left (div_pos conductance p.volume.property)]
  simp

theorem Parameters.uniform_sample (p : Parameters) (cells : ℕ) (c : HybridModel.Coefficients)
    (stock : ℝ) (i : Fin cells) :
    (p.model cells c).sample (state cells (p.total - stock) stock) i = p.concentration stock := by
  simp [Model.sample, model, state, concentration, div_eq_mul_inv, mul_comm]

/-- No diffusion limit is needed: every cell receives the same rate. -/
theorem Parameters.uniform_rhs (p : Parameters) (cells : ℕ) (c : HybridModel.Coefficients)
    (stock : ℝ) :
    (p.model cells c).rhs (state cells (p.total - stock) stock) =
      state cells (p.rate stock) (-p.rate stock) := by
  funext index
  cases index with
  | inl j =>
    simp only [Model.rhs, Model.rate, p.uniform_sample]
    simp [model, state, rate, HybridModel.generator_apply]
    ring
  | inr i =>
    simp only [Model.rhs, Model.rate, p.uniform_sample]
    simp [model, state, rate]

theorem Parameters.uniform_trajectory (p : Parameters) (cells : ℕ)
    (c : HybridModel.Coefficients) {stock : ℝ → ℝ} {t : ℝ}
    (derivative : HasDerivAt stock (-p.rate (stock t)) t) :
    ∀ index, HasDerivAt (fun u => state cells (p.total - stock u) (stock u) index)
      ((p.model cells c).rhs (state cells (p.total - stock t) (stock t)) index) t := by
  rw [p.uniform_rhs]
  intro index
  cases index with
  | inl j => simpa [state] using derivative.const_sub p.total
  | inr i => exact derivative

/-- A ledger alone cannot distinguish different nonnegative transfer laws. -/
theorem conservative_rates_can_disagree :
    ∃ p : Parameters, p.volume * p.concentration (1 / 2) + 1 / 2 = p.total ∧
      p.saturation < p.concentration (1 / 2) ∧ p.rate (1 / 2) = 0 ∧
      0 < p.conductance (1 / 2) * p.saturation := by
  refine ⟨⟨⟨1, by norm_num⟩, 1, 2, fun _ => 1⟩, ?_⟩
  norm_num [Parameters.concentration, Parameters.rate]

end
end Navier.Semantics.UniformBath

/-- info: 'Navier.Semantics.UniformBath.Parameters.inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.UniformBath.Parameters.inventory

/-- info: 'Navier.Semantics.UniformBath.Parameters.concentration_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.UniformBath.Parameters.concentration_nonneg

/-- info: 'Navier.Semantics.UniformBath.Parameters.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.UniformBath.Parameters.gap

/-- info: 'Navier.Semantics.UniformBath.Parameters.saturated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.UniformBath.Parameters.saturated_iff

/-- info: 'Navier.Semantics.UniformBath.Parameters.rate_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.UniformBath.Parameters.rate_normalized

/-- info: 'Navier.Semantics.UniformBath.Parameters.rate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.UniformBath.Parameters.rate_nonneg

/-- info: 'Navier.Semantics.UniformBath.Parameters.rate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.UniformBath.Parameters.rate_zero

/-- info: 'Navier.Semantics.UniformBath.Parameters.rate_positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.UniformBath.Parameters.rate_positive_iff

/-- info: 'Navier.Semantics.UniformBath.Parameters.uniform_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.UniformBath.Parameters.uniform_sample

/-- info: 'Navier.Semantics.UniformBath.Parameters.uniform_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.UniformBath.Parameters.uniform_rhs

/-- info: 'Navier.Semantics.UniformBath.Parameters.uniform_trajectory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.UniformBath.Parameters.uniform_trajectory

/-- info: 'Navier.Semantics.UniformBath.conservative_rates_can_disagree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.UniformBath.conservative_rates_can_disagree
