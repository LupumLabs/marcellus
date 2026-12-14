import Navier.Semantics.ContinuumDynamics
import Navier.Semantics.ContinuumField
import Navier.Semantics.VolterraProbeObservation

/-! Joint continuity up to startup for the same reconstructed concentration. -/

namespace Navier.Semantics.CyclicTransport

open Set
open scoped NNReal

noncomputable section

theorem fieldCoefficient_summable_uniform_bound (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ)
    (initial : ℤ → ℂ) (summable : Summable (fun k => ‖initial k‖))
    {rate : ℝ → ℝ} (T Q : ℝ≥0)
    (continuous : ContinuousOn rate (Icc 0 (T : ℝ)))
    (bounded : ∀ u ∈ Icc 0 (T : ℝ), |rate u| ≤ Q) :
    ∃ bound : ℤ → ℝ, Summable bound ∧ ∀ t ∈ Icc 0 (T : ℝ), ∀ k,
      ‖fieldCoefficient D v length position k (initial k) rate t‖ ≤ bound k := by
  let zero (k : ℤ) : ℝ := if k = 0 then (T : ℝ) * Q else 0
  let tail (k : ℤ) : ℝ := (Q : ℝ) / ((D : ℝ) * (2 * Real.pi / (length : ℝ)) ^ 2) * (1 / (k : ℝ) ^ 2)
  have zero_sum : Summable zero := summable_of_ne_finset_zero (s := {0}) (by
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [zero, hk])
  have tail_sum : Summable tail :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left _
  refine ⟨fun k => ‖initial k‖ + zero k + tail k, (summable.add zero_sum).add tail_sum, ?_⟩
  intro t time k
  by_cases mode : k = 0
  · simpa [mode, zero, tail] using
      VolterraDiffusion.fieldCoefficient_bound D v length position k (initial k) rate T Q bounded time
  · have source := sourceCoefficient_diffusion_bound D diffusion v length position mode time.1 Q
      (continuous.mono (Icc_subset_Icc le_rfl time.2))
      (fun u hu => bounded u ⟨hu.1, hu.2.trans time.2⟩)
    have scale : (Q : ℝ) / ((D : ℝ) * waveNumber length k ^ 2) = tail k := by
      unfold tail waveNumber
      field_simp
    rw [scale] at source
    simp only [zero, if_neg mode, add_zero]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    apply add_le_add _ source
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa using mul_nonpos_of_nonneg_of_nonpos time.1 (continuumSymbol_re_nonpositive D v _)

end
end Navier.Semantics.CyclicTransport

namespace Navier.Semantics.FourierBackground.Profile

open Set CyclicTransport
open scoped NNReal

noncomputable section

theorem fieldProfile_continuous (p : Profile) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ) {rate : ℝ → ℝ} (T Q : ℝ≥0)
    (continuous : ContinuousOn rate (Icc 0 (T : ℝ)))
    (bounded : ∀ u ∈ Icc 0 (T : ℝ), |rate u| ≤ Q) :
    Continuous (fun z : Icc (0 : ℝ) (T : ℝ) × ℝ =>
      (p.fieldProfile D diffusion v length position z.1.property.1 Q
        (continuous.mono (Icc_subset_Icc le_rfl z.1.property.2))
        (fun u hu => bounded u ⟨hu.1, hu.2.trans z.1.property.2⟩)).density length z.2) := by
  have initial := p.observedAmplitude_summable_norm.mul_left ‖(length : ℂ)‖
  simp only [← norm_mul] at initial
  obtain ⟨bound, summable, bound_le⟩ := fieldCoefficient_summable_uniform_bound D diffusion v length position
    (fun k => (length : ℂ) * p.observedAmplitude k) initial T Q continuous bounded
  change Continuous (fun z : Icc (0 : ℝ) (T : ℝ) × ℝ => ∑' k,
    (fieldCoefficient D v length position k ((length : ℂ) * p.observedAmplitude k) rate z.1 /
      (length : ℂ) * phase length k z.2).re)
  refine continuous_tsum (fun k => ?_) (summable.div_const ‖(length : ℂ)‖) (fun k z => ?_)
  · have coefficient : Continuous (fun z : Icc (0 : ℝ) (T : ℝ) × ℝ =>
        fieldCoefficient D v length position k ((length : ℂ) * p.observedAmplitude k) rate z.1) :=
      (fieldCoefficient_continuous D v length position k
      ((length : ℂ) * p.observedAmplitude k) continuous).restrict.comp continuous_fst
    have wave : Continuous (fun z : Icc (0 : ℝ) (T : ℝ) × ℝ => phase length k z.2) := by
      unfold phase
      fun_prop
    exact Complex.continuous_re.comp ((coefficient.div_const (length : ℂ)).mul wave)
  · apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, phase_norm, mul_one, norm_div]
    exact div_le_div_of_nonneg_right (bound_le z.1 z.1.property k) (norm_nonneg _)

theorem density_curve_continuous (length : {L : ℝ // 0 < L}) (T : ℝ≥0)
    (field : Icc (0 : ℝ) (T : ℝ) → Profile)
    (continuous : Continuous (fun z : Icc (0 : ℝ) (T : ℝ) × ℝ => (field z.1).density length z.2)) :
    Continuous (fun t => (⟨fun x : Icc (0 : ℝ) (length : ℝ) => (field t).density length x,
      (field t).density_continuous length |>.comp continuous_subtype_val⟩ :
        C(Icc (0 : ℝ) (length : ℝ), ℝ))) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem density_along_continuous_path (length : {L : ℝ // 0 < L}) (T : ℝ≥0)
    (field : Icc (0 : ℝ) (T : ℝ) → Profile)
    (continuous : Continuous (fun z : Icc (0 : ℝ) (T : ℝ) × ℝ => (field z.1).density length z.2))
    (path : Icc (0 : ℝ) (T : ℝ) → ℝ) (path_continuous : Continuous path) :
    Continuous (fun t => (field t).density length (path t)) := by
  simpa only [Function.comp_def, id_eq] using continuous.comp (continuous_id.prodMk path_continuous)

/-- Time control is uniform over a full spatial period, including both seam representatives. -/
theorem density_uniform_time_continuous (length : {L : ℝ // 0 < L}) (T : ℝ≥0)
    (field : Icc (0 : ℝ) (T : ℝ) → Profile)
    (continuous : Continuous (fun z : Icc (0 : ℝ) (T : ℝ) × ℝ => (field z.1).density length z.2)) :
    ∀ ε > 0, ∃ δ > 0, ∀ s t : Icc (0 : ℝ) (T : ℝ), |(s : ℝ) - t| < δ →
      ∀ x : Icc (0 : ℝ) (length : ℝ), |(field s).density length x - (field t).density length x| < ε := by
  intro ε positive
  obtain ⟨δ, delta, close⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous
      (density_curve_continuous length T field continuous)) ε positive
  refine ⟨δ, delta, ?_⟩
  intro s t nearby x
  have distance := close (show dist s t < δ by simpa [Subtype.dist_eq, Real.dist_eq] using nearby)
  simpa only [Real.dist_eq, ContinuousMap.coe_mk] using
    (ContinuousMap.dist_apply_le_dist x).trans_lt distance

theorem density_initial_uniform (length : {L : ℝ // 0 < L}) (T : ℝ≥0)
    (field : Icc (0 : ℝ) (T : ℝ) → Profile) (initial : Profile)
    (continuous : Continuous (fun z : Icc (0 : ℝ) (T : ℝ) × ℝ => (field z.1).density length z.2))
    (initial_eq : ∀ x, (field ⟨0, ⟨le_rfl, T.coe_nonneg⟩⟩).density length x = initial.density length x) :
    ∀ ε > 0, ∃ δ > 0, ∀ t : Icc (0 : ℝ) (T : ℝ), (t : ℝ) < δ →
      ∀ x : Icc (0 : ℝ) (length : ℝ), |(field t).density length x - initial.density length x| < ε := by
  intro ε positive
  obtain ⟨δ, delta, close⟩ := density_uniform_time_continuous length T field continuous ε positive
  refine ⟨δ, delta, ?_⟩
  intro t nearby x
  have time : |(t : ℝ) - (0 : ℝ)| < δ := by simpa [abs_of_nonneg t.property.1] using nearby
  simpa only [initial_eq] using close t ⟨0, ⟨le_rfl, T.coe_nonneg⟩⟩ time x

end
end Navier.Semantics.FourierBackground.Profile

/-- info: 'Navier.Semantics.CyclicTransport.fieldCoefficient_summable_uniform_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.fieldCoefficient_summable_uniform_bound

/-- info: 'Navier.Semantics.FourierBackground.Profile.fieldProfile_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.fieldProfile_continuous

/-- info: 'Navier.Semantics.FourierBackground.Profile.density_curve_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density_curve_continuous

/-- info: 'Navier.Semantics.FourierBackground.Profile.density_along_continuous_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density_along_continuous_path

/-- info: 'Navier.Semantics.FourierBackground.Profile.density_uniform_time_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density_uniform_time_continuous

/-- info: 'Navier.Semantics.FourierBackground.Profile.density_initial_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density_initial_uniform
