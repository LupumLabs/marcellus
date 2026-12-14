import Navier.Semantics.CyclicResponse
import Navier.Semantics.CyclicSmoothing

/-! Mesh-uniform consistency of collocated interpolation at positive lag. -/

namespace Navier.Semantics.CyclicSpectrum

open Finset HybridModel

noncomputable section

variable {cells : ℕ} [NeZero cells]

private theorem weighted_half_decay (c : Coefficients) {d t : ℝ}
    (diffusion : 0 < d) (time : 0 < t)
    (scaling : d * (cells : ℝ) ^ 2 ≤ (c.right : ℝ) + c.left) (k : Fin cells) :
    Real.exp (t / 2 * (symbol c (frequency k)).re) * (distance k : ℝ) ^ 2 ≤
      1 / (4 * d * t) := by
  have decay := frequency_decay c diffusion.le (show 0 ≤ t / 2 by positivity) scaling k
  rw [frequency_symbol_re]
  have algebra : -8 * d * (t / 2) * (distance k : ℝ) ^ 2 =
      -(4 * d * t * (distance k : ℝ) ^ 2) := by ring
  rw [algebra] at decay
  have weighted := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (4 * d * t * (distance k : ℝ) ^ 2))
    (Real.exp_pos (-(4 * d * t * (distance k : ℝ) ^ 2))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at weighted
  have gaussian : Real.exp (-(4 * d * t * (distance k : ℝ) ^ 2)) *
      (distance k : ℝ) ^ 2 ≤ 1 / (4 * d * t) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * d * t)).mpr
    nlinarith [Real.exp_pos (-(4 * d * t * (distance k : ℝ) ^ 2))]
  simpa only [mul_assoc] using
    (mul_le_mul_of_nonneg_right decay (sq_nonneg (distance k : ℝ))).trans gaussian

theorem weighted_spectralSum_bound (c : Coefficients) {d t : ℝ}
    (diffusion : 0 < d) (time : 0 < t)
    (scaling : d * (cells : ℝ) ^ 2 ≤ (c.right : ℝ) + c.left) :
    (∑ k : Fin cells, Real.exp (t * (symbol c (frequency k)).re) *
      ((2 * Real.pi * (distance k : ℝ) / cells) ^ 2 / 4)) ≤
      (Real.pi ^ 2 / (4 * d * t * (cells : ℝ) ^ 2)) *
        spectralSum (cells := cells) c (t / 2) := by
  rw [spectralSum, ← Equiv.sum_comp frequency, mul_sum]
  apply sum_le_sum
  intro k _
  have bound := weighted_half_decay c diffusion time scaling k
  have factor : 0 ≤ Real.pi ^ 2 / (cells : ℝ) ^ 2 *
      Real.exp (t / 2 * (symbol c (frequency k)).re) := by positivity
  have multiplied := mul_le_mul_of_nonneg_left bound factor
  have split : Real.exp (t * (symbol c (frequency k)).re) =
      Real.exp (t / 2 * (symbol c (frequency k)).re) *
        Real.exp (t / 2 * (symbol c (frequency k)).re) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [split]
  convert multiplied using 1 <;> ring

end
end Navier.Semantics.CyclicSpectrum

namespace Navier.Semantics.CoupledAmount

open HybridModel CyclicSpectrum
open scoped NNReal

noncomputable section

variable {cells : ℕ} [NeZero cells] {Grain : Type*} [Fintype Grain]

/-- At each fixed positive lag, the interpolation error is bounded by a mesh-independent factor over N². -/
theorem Model.selfResponse_deposit_smoothing (m : Model cells Grain) (grain : Grain)
    {L : ℝ} [Fact (0 < L)] (position : AddCircle L)
    (weights : (fun j => m.weight j grain) = deposit (0 : Field cells) ⟨position, 1⟩)
    {d : ℝ} {C : ℝ≥0} (scaling : m.DiffusiveScaling d C) {t : ℝ} (time : 0 < t) :
    |m.responseKernel grain grain t -
      m.inverseVolume * FieldSampling.evolve m.transport t (Pi.single (0 : Fin cells) 1) 0| ≤
      (Real.pi ^ 2 / (4 * d * t * (cells : ℝ) ^ 2)) * smoothingEnvelope d C (t / 2) := by
  apply (m.selfResponse_deposit_error grain position weights t).trans
  have diffusion := scaling.diffusion_positive
  have normalization : 0 ≤ (m.inverseVolume : ℝ) * (cells : ℝ)⁻¹ :=
    mul_nonneg m.inverseVolume.property.le (inv_nonneg.mpr (Nat.cast_nonneg _))
  have bound := mul_le_mul_of_nonneg_left
    (weighted_spectralSum_bound m.transport scaling.diffusion_positive time scaling.transport_lower)
    normalization
  calc
    _ ≤ (Real.pi ^ 2 / (4 * d * t * (cells : ℝ) ^ 2)) * m.spectralEnvelope (t / 2) := by
      simpa only [Model.spectralEnvelope, mul_comm, mul_left_comm, mul_assoc] using bound
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (m.spectralEnvelope_smoothing scaling (by positivity)) (by positivity)

theorem Model.selfResponse_deposit_smoothing_on (m : Model cells Grain) (grain : Grain)
    {L : ℝ} [Fact (0 < L)] (position : AddCircle L)
    (weights : (fun j => m.weight j grain) = deposit (0 : Field cells) ⟨position, 1⟩)
    {d : ℝ} {C : ℝ≥0} (scaling : m.DiffusiveScaling d C)
    {δ t : ℝ} (positive : 0 < δ) (lag : δ ≤ t) :
    |m.responseKernel grain grain t -
      m.inverseVolume * FieldSampling.evolve m.transport t (Pi.single (0 : Fin cells) 1) 0| ≤
      (Real.pi ^ 2 / (4 * d * δ * (cells : ℝ) ^ 2)) * smoothingEnvelope d C (δ / 2) := by
  have diffusion := scaling.diffusion_positive
  have time : 0 < t := positive.trans_le lag
  have cells_positive : 0 < (cells : ℝ) := Nat.cast_pos.mpr (NeZero.pos cells)
  have half_time : 0 < t / 2 := by positivity
  have half_positive : 0 < δ / 2 := by positivity
  have envelope : smoothingEnvelope d C (t / 2) ≤ smoothingEnvelope d C (δ / 2) := by
    rw [← smoothingEnvelope_formula C diffusion half_time,
      ← smoothingEnvelope_formula C diffusion half_positive]
    apply mul_le_mul_of_nonneg_left _ C.property
    apply add_le_add_right
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith)
  apply (m.selfResponse_deposit_smoothing grain position weights scaling time).trans
  refine mul_le_mul ?_ envelope ?_ ?_
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lag (by positivity)) (sq_nonneg _))
  · rw [← smoothingEnvelope_formula C diffusion half_time]
    positivity
  · positivity

end
end Navier.Semantics.CoupledAmount

/-- info: 'Navier.Semantics.CyclicSpectrum.weighted_spectralSum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.weighted_spectralSum_bound

/-- info: 'Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_smoothing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_smoothing

/-- info: 'Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_smoothing_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_smoothing_on
