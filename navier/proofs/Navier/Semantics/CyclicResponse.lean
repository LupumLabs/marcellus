import Navier.Semantics.CyclicStencil
import Navier.Semantics.SourceResponse

/-! Source and sampling transfer factors in the actual cyclic response kernel. -/

namespace Navier.Semantics.CyclicSpectrum

open Finset HybridModel FieldSampling

noncomputable section

variable {cells : ℕ} [NeZero cells]

theorem nodal_evolve_formula (c : Coefficients) (t : ℝ) :
    (evolve c t (Pi.single (0 : Fin cells) 1) 0 : ℂ) =
      (cells : ℂ)⁻¹ * ∑ k : Fin cells, Complex.exp ((t : ℂ) * symbol c (frequency k)) := by
  rw [evolve_formula, ← Equiv.sum_comp frequency]
  simp_rw [coefficient_single]
  simp

theorem sample_evolve_formula (c : Coefficients) (t : ℝ) (source sink : Field cells) :
    (sample sink (evolve c t source) : ℂ) = (cells : ℂ)⁻¹ *
      ∑ ψ : AddChar (Fin cells) ℂ, Complex.exp ((t : ℂ) * symbol c ψ) *
        coefficient ψ source * star (coefficient ψ sink) := by
  have conjugate (ψ : AddChar (Fin cells) ℂ) :
      star (coefficient ψ sink) = ∑ j, (sink j : ℂ) * ψ (-j) := by
    simp [coefficient_apply, ψ.map_neg_eq_conj]
  simp only [sample, Complex.ofReal_sum, Complex.ofReal_mul, evolve_formula,
    conjugate, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro ψ _
  apply sum_congr rfl
  intro j _
  ring

theorem self_sample_evolve_formula (c : Coefficients) (t : ℝ) (weights : Field cells) :
    (sample weights (evolve c t weights) : ℂ) = (cells : ℂ)⁻¹ *
      ∑ ψ : AddChar (Fin cells) ℂ, Complex.exp ((t : ℂ) * symbol c ψ) *
        (Complex.normSq (coefficient ψ weights) : ℂ) := by
  rw [sample_evolve_formula]
  congr 1
  apply sum_congr rfl
  intro ψ _
  rw [Complex.normSq_eq_conj_mul_self]
  change _ = _ * (star _ * _)
  ring

/-- Compare the interpolated self-response with the nodal response under the same transport. -/
theorem deposit_sample_error (c : Coefficients) (t : ℝ)
    {L : ℝ} [Fact (0 < L)] (position : AddCircle L) :
    |sample (deposit (0 : Field cells) ⟨position, 1⟩)
        (evolve c t (deposit (0 : Field cells) ⟨position, 1⟩)) -
      evolve c t (Pi.single (0 : Fin cells) 1) 0| ≤
      (cells : ℝ)⁻¹ * ∑ k : Fin cells,
        Real.exp (t * (symbol c (frequency k)).re) *
          ((2 * Real.pi * (distance k : ℝ) / cells) ^ 2 / 4) := by
  have observed := self_sample_evolve_formula c t (deposit (0 : Field cells) ⟨position, 1⟩)
  rw [← Equiv.sum_comp frequency] at observed
  calc
    _ = ‖(sample (deposit (0 : Field cells) ⟨position, 1⟩)
        (evolve c t (deposit (0 : Field cells) ⟨position, 1⟩)) : ℂ) -
      (evolve c t (Pi.single (0 : Fin cells) 1) 0 : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ = (cells : ℝ)⁻¹ * ‖∑ k : Fin cells,
        Complex.exp ((t : ℂ) * symbol c (frequency k)) *
          ((Complex.normSq (coefficient (frequency k)
            (deposit (0 : Field cells) ⟨position, 1⟩)) : ℂ) - 1)‖ := by
      rw [observed, nodal_evolve_formula, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv,
        Complex.norm_natCast]
      congr 2
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro k _
      have bound := deposit_frequency_error k position
      rw [norm_mul, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have cast : ((Complex.normSq (coefficient (frequency k)
          (deposit (0 : Field cells) ⟨position, 1⟩)) : ℂ) - 1) =
          ((Complex.normSq (coefficient (frequency k)
            (deposit (0 : Field cells) ⟨position, 1⟩)) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [cast, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg bound.1]
      exact bound.2

end
end Navier.Semantics.CyclicSpectrum

namespace Navier.Semantics.CoupledAmount

open Finset HybridModel CyclicSpectrum
open scoped NNReal

noncomputable section

variable {cells : ℕ} [NeZero cells] {Grain : Type*} [Fintype Grain]

theorem Model.responseKernel_formula (m : Model cells Grain) (sink source : Grain) (t : ℝ) :
    (m.responseKernel sink source t : ℂ) = (m.inverseVolume : ℝ) * (cells : ℂ)⁻¹ *
      ∑ ψ : AddChar (Fin cells) ℂ, Complex.exp ((t : ℂ) * symbol m.transport ψ) *
        coefficient ψ (fun j => m.weight j source) *
        star (coefficient ψ (fun j => m.weight j sink)) := by
  rw [responseKernel, Complex.ofReal_mul, sample_evolve_formula, mul_assoc]

theorem Model.selfResponse_formula (m : Model cells Grain) (grain : Grain) (t : ℝ) :
    (m.responseKernel grain grain t : ℂ) = (m.inverseVolume : ℝ) * (cells : ℂ)⁻¹ *
      ∑ ψ : AddChar (Fin cells) ℂ, Complex.exp ((t : ℂ) * symbol m.transport ψ) *
        (Complex.normSq (coefficient ψ (fun j => m.weight j grain)) : ℂ) := by
  rw [responseKernel, Complex.ofReal_mul, self_sample_evolve_formula, mul_assoc]

/-- The shared deposit/sample stencil filters the response twice. -/
theorem Model.selfResponse_deposit_formula (m : Model cells Grain) (grain : Grain)
    {L : ℝ} [Fact (0 < L)] (position : AddCircle L)
    (weights : (fun j => m.weight j grain) = deposit (0 : Field cells) ⟨position, 1⟩)
    (t : ℝ) :
    (m.responseKernel grain grain t : ℂ) = (m.inverseVolume : ℝ) * (cells : ℂ)⁻¹ *
      ∑ k : Fin cells, Complex.exp ((t : ℂ) * symbol m.transport (frequency k)) *
        ((1 - 2 * Int.fract (coordinate cells position) *
          (1 - Int.fract (coordinate cells position)) *
          (1 - Real.cos (2 * Real.pi * k.val / cells)) : ℝ) : ℂ) := by
  rw [m.selfResponse_formula, weights, ← Equiv.sum_comp frequency]
  simp_rw [deposit_normSq, frequency_one, Complex.exp_ofReal_mul_I_re]

theorem Model.selfResponse_deposit_error (m : Model cells Grain) (grain : Grain)
    {L : ℝ} [Fact (0 < L)] (position : AddCircle L)
    (weights : (fun j => m.weight j grain) = deposit (0 : Field cells) ⟨position, 1⟩)
    (t : ℝ) :
    |m.responseKernel grain grain t -
      m.inverseVolume * FieldSampling.evolve m.transport t (Pi.single (0 : Fin cells) 1) 0| ≤
      m.inverseVolume * (cells : ℝ)⁻¹ * ∑ k : Fin cells,
        Real.exp (t * (symbol m.transport (frequency k)).re) *
          ((2 * Real.pi * (distance k : ℝ) / cells) ^ 2 / 4) := by
  rw [responseKernel, weights, ← mul_sub, abs_mul,
    abs_of_nonneg m.inverseVolume.property.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (deposit_sample_error m.transport t position)
    m.inverseVolume.property.le

end
end Navier.Semantics.CoupledAmount

/-- info: 'Navier.Semantics.CyclicSpectrum.sample_evolve_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.sample_evolve_formula

/-- info: 'Navier.Semantics.CyclicSpectrum.self_sample_evolve_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.self_sample_evolve_formula

/-- info: 'Navier.Semantics.CyclicSpectrum.deposit_sample_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.deposit_sample_error

/-- info: 'Navier.Semantics.CoupledAmount.Model.responseKernel_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.responseKernel_formula

/-- info: 'Navier.Semantics.CoupledAmount.Model.selfResponse_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.selfResponse_formula

/-- info: 'Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_formula

/-- info: 'Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_error


/-- info: 'Navier.Semantics.CyclicSpectrum.nodal_evolve_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.nodal_evolve_formula
