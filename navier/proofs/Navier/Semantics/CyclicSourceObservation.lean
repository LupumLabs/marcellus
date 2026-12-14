import Navier.Semantics.CyclicReadout
import Navier.Semantics.SourceResponse

/-! Positive-character observations of deposited emission histories. -/

namespace Navier.Semantics.CoupledAmount

open Set MeasureTheory HybridModel CyclicSpectrum
open scoped NNReal

noncomputable section

variable {cells : ℕ} [NeZero cells] {Grain : Type*} [Fintype Grain]

theorem Model.sourceField_coefficient (m : Model cells Grain) (source : Grain)
    (ψ : AddChar (Fin cells) ℂ) {rate : ℝ → ℝ} {t : ℝ}
    (continuous : ContinuousOn rate (uIcc 0 t)) :
    coefficient ψ (m.sourceField source rate t) = ∫ u in 0..t,
      (rate u : ℂ) * (Complex.exp (((t - u : ℝ) : ℂ) * symbol m.transport ψ) *
        coefficient ψ (fun j => m.weight j source)) := by
  rw [Model.sourceField, ← (coefficient ψ).intervalIntegral_comp_comm
    (m.sourceField_integrable source continuous)]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [map_smul, coefficient_evolve]
  simp only [Complex.real_smul]

end
end Navier.Semantics.CoupledAmount

namespace Navier.Semantics.CyclicTransport

open Filter Set MeasureTheory HybridModel CyclicSpectrum CoupledAmount
open scoped NNReal Fin.IntCast Topology

noncomputable section

def sourceMultiplier (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k)) * star (phase length k position)

/-- Dividing this amount coefficient by the domain length gives the concentration coefficient. -/
def sourceCoefficient (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) (rate : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ u in 0..t, (rate u : ℂ) * sourceMultiplier D v length position k (t - u)

theorem sourceMultiplier_continuous (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) : Continuous (sourceMultiplier D v length position k) := by
  unfold sourceMultiplier
  fun_prop

theorem sourceMultiplier_norm (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) {t : ℝ} (time : 0 ≤ t) :
    ‖sourceMultiplier D v length position k t‖ ≤ 1 := by
  rw [sourceMultiplier, norm_mul, norm_star, phase_norm, mul_one, Complex.norm_exp,
    Real.exp_le_one_iff]
  simpa using mul_nonpos_of_nonneg_of_nonpos time (continuumSymbol_re_nonpositive D v _)

theorem sourceCoefficient_integrable (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) {rate : ℝ → ℝ} {t : ℝ}
    (continuous : ContinuousOn rate (uIcc 0 t)) :
    IntervalIntegrable (fun u => (rate u : ℂ) * sourceMultiplier D v length position k (t - u)) volume 0 t :=
  ((Complex.continuous_ofReal.comp_continuousOn continuous).mul
    ((sourceMultiplier_continuous D v length position k).comp
      (continuous_const.sub continuous_id)).continuousOn).intervalIntegrable

private theorem discrete_multiplier_norm {cells : ℕ} [NeZero cells] (m : Model cells Unit)
    (k : ℤ) {t : ℝ} (time : 0 ≤ t) :
    ‖Complex.exp ((t : ℂ) * symbol m.transport (frequency (k : Fin cells))) *
      coefficient (frequency (k : Fin cells)) (fun j => m.weight j ())‖ ≤ 1 := by
  rw [norm_mul]
  apply mul_le_one₀ _ (norm_nonneg _) (normalized_coefficient_norm _
    (fun j => m.weight_nonneg j ()) (m.weight_sum ()) _)
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonpos_of_nonneg_of_nonpos time (symbol_re_nonpositive _ _)

variable {L : ℝ} [Fact (0 < L)]

theorem source_multiplier_uniform (D : ℝ≥0) (v : ℝ) (T : ℝ≥0)
    (position : AddCircle L) (k : ℤ) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
      ‖Complex.exp ((t : ℂ) * symbol (coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
          (frequency (k : Fin (n + 1)))) *
          coefficient (frequency (k : Fin (n + 1))) (deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩) -
        sourceMultiplier D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ) k t‖ < ε := by
  let length : {L : ℝ // 0 < L} := ⟨L, Fact.out⟩
  have phase_limit : Tendsto (fun n : ℕ => |waveNumber length k| * (meshSpacing (n + 1) length : ℝ)) atTop (𝓝 0) := by
    simpa using (mesh_spacing_tendsto_zero length).const_mul |waveNumber length k|
  filter_upwards [mesh_multiplier_uniform D v length k T (half_pos positive),
    (tendsto_order.mp phase_limit).2 (ε / 2) (half_pos positive)] with n modal stencil
  intro t ht
  let a := Complex.exp ((t : ℂ) * symbol (coefficients D v (meshSpacing (n + 1) length))
    (frequency (k : Fin (n + 1))))
  let b := Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))
  let w := coefficient (frequency (k : Fin (n + 1))) (deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
  let z := star (phase length k (AddCircle.equivIco L 0 position : ℝ))
  have wn : ‖w‖ ≤ 1 := by
    apply normalized_coefficient_norm
    · exact deposit_nonnegative _ _ (fun _ => le_rfl) (by norm_num)
    · simpa using deposit_mass (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩
  have bn : ‖b‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa using mul_nonpos_of_nonneg_of_nonpos ht.1 (continuumSymbol_re_nonpositive D v _)
  have phase_error : ‖w - z‖ ≤ |waveNumber length k| * (meshSpacing (n + 1) length : ℝ) := by
    rw [← norm_star, star_sub, star_star]
    exact deposit_phase_error k position
  change ‖a * w - b * z‖ < ε
  rw [show a * w - b * z = (a - b) * w + b * (w - z) by ring]
  have bound : ‖(a - b) * w + b * (w - z)‖ ≤ ‖a - b‖ + ‖w - z‖ := by
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) wn
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) bn
  exact bound.trans_lt (by linarith [modal t ht, phase_error])

theorem source_coefficient_difference {cells : ℕ} [NeZero cells] (m : Model cells Unit)
    (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ) (k : ℤ)
    (T : ℝ≥0) (rate reference : ℝ → ℝ) (rateError kernelError Q : ℝ≥0)
    (continuous : ContinuousOn rate (Icc 0 (T : ℝ)))
    (reference_continuous : ContinuousOn reference (Icc 0 (T : ℝ)))
    (rate_error : ∀ u ∈ Icc 0 (T : ℝ), |rate u - reference u| ≤ rateError)
    (reference_bound : ∀ u ∈ Icc 0 (T : ℝ), |reference u| ≤ Q)
    (kernel_error : ∀ u ∈ Icc 0 (T : ℝ),
      ‖Complex.exp ((u : ℂ) * symbol m.transport (frequency (k : Fin cells))) *
        coefficient (frequency (k : Fin cells)) (fun j => m.weight j ()) -
        sourceMultiplier D v length position k u‖ ≤ kernelError)
    {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    ‖coefficient (frequency (k : Fin cells)) (m.sourceField () rate t) -
      sourceCoefficient D v length position k reference t‖ ≤
      (T : ℝ) * (rateError + Q * kernelError) := by
  have subset := uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ time
  let K (u : ℝ) := Complex.exp ((u : ℂ) * symbol m.transport (frequency (k : Fin cells))) *
    coefficient (frequency (k : Fin cells)) (fun j => m.weight j ())
  have integral : IntervalIntegrable (fun u => (rate u : ℂ) * K (t - u)) volume 0 t :=
    ((Complex.continuous_ofReal.comp_continuousOn (continuous.mono subset)).mul
      (by dsimp [K]; fun_prop)).intervalIntegrable
  rw [m.sourceField_coefficient () _ (continuous.mono subset), sourceCoefficient,
    ← intervalIntegral.integral_sub integral
      (sourceCoefficient_integrable D v length position k (reference_continuous.mono subset))]
  have bound : ∀ u ∈ Set.uIoc 0 t,
      ‖(rate u : ℂ) * K (t - u) - (reference u : ℂ) *
        sourceMultiplier D v length position k (t - u)‖ ≤ rateError + Q * kernelError := by
    intro u hu
    have within := subset (uIoc_subset_uIcc hu)
    have lag : t - u ∈ Icc 0 (T : ℝ) := by
      rw [uIoc_of_le time.1] at hu
      constructor <;> linarith [hu.1, hu.2, time.2]
    rw [show (rate u : ℂ) * K (t - u) - (reference u : ℂ) *
        sourceMultiplier D v length position k (t - u) =
      ((rate u - reference u : ℝ) : ℂ) * K (t - u) + (reference u : ℂ) *
        (K (t - u) - sourceMultiplier D v length position k (t - u)) by push_cast; ring]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (discrete_multiplier_norm m k lag.1)).trans
        (rate_error u within)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (reference_bound u within) (kernel_error _ lag) (norm_nonneg _) Q.coe_nonneg
  have estimate := intervalIntegral.norm_integral_le_of_norm_le_const bound
  rw [sub_zero, abs_of_nonneg time.1] at estimate
  calc
    _ ≤ (rateError + (Q : ℝ) * kernelError) * t := estimate
    _ ≤ (rateError + (Q : ℝ) * kernelError) * T := mul_le_mul_of_nonneg_left time.2 (by positivity)
    _ = _ := mul_comm _ _

end
end Navier.Semantics.CyclicTransport

/-- info: 'Navier.Semantics.CoupledAmount.Model.sourceField_coefficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.sourceField_coefficient

/-- info: 'Navier.Semantics.CyclicTransport.sourceMultiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.sourceMultiplier

/-- info: 'Navier.Semantics.CyclicTransport.sourceCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.sourceCoefficient

/-- info: 'Navier.Semantics.CyclicTransport.sourceMultiplier_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.sourceMultiplier_continuous

/-- info: 'Navier.Semantics.CyclicTransport.sourceMultiplier_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.sourceMultiplier_norm

/-- info: 'Navier.Semantics.CyclicTransport.sourceCoefficient_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.sourceCoefficient_integrable

/-- info: 'Navier.Semantics.CyclicTransport.source_multiplier_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.source_multiplier_uniform

/-- info: 'Navier.Semantics.CyclicTransport.source_coefficient_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.source_coefficient_difference
