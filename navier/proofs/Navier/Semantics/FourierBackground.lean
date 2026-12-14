import Navier.Semantics.CyclicReadout
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Nodal initial amounts and uniform background refinement for absolutely summable profiles. -/

namespace Navier.Semantics.FourierBackground

open Filter Set HybridModel FieldSampling CyclicSpectrum CyclicTransport
open scoped NNReal Fin.IntCast Topology

noncomputable section

structure Profile where
  amplitude : ℤ → ℂ
  summable_norm : Summable (fun k => ‖amplitude k‖)

namespace Profile

variable (p : Profile)

def density (length : {L : ℝ // 0 < L}) (x : ℝ) : ℝ :=
  ∑' k, (p.amplitude k * phase length k x).re

variable {cells : ℕ} [NeZero cells]

def nodes : HybridModel.Field cells := ∑' k : ℤ, mode (frequency (k : Fin cells)) (p.amplitude k)

theorem modes_summable :
    Summable (fun k : ℤ => mode (frequency (k : Fin cells)) (p.amplitude k)) :=
  p.summable_norm.of_norm_bounded (fun _ => mode_norm _ _)

/-- Nodal quadrature of concentration; this is not an exact cell-average projection. -/
def initialAmount (inverseVolume : {γ : ℝ // 0 < γ}) : HybridModel.Field cells :=
  (1 / (inverseVolume : ℝ)) • p.nodes

theorem nodes_apply (length : {L : ℝ // 0 < L}) (j : Fin cells) :
    p.nodes j = p.density length ((meshSpacing cells length : ℝ) * j.val) := by
  rw [nodes, tsum_apply p.modes_summable, density]
  apply tsum_congr
  intro k
  rw [mode_apply]
  have node := frequency_mesh_phase (cells := cells) length k (j.val : ℤ)
  simpa only [Fin.intCast_def, Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast,
    Fin.ofNat_eq_cast, Fin.cast_val_eq_self, Int.cast_natCast] using congrArg (fun z => (p.amplitude k * z).re) node

theorem initialAmount_nonnegative (length : {L : ℝ // 0 < L})
    (inverseVolume : {γ : ℝ // 0 < γ}) (nonnegative : ∀ x, 0 ≤ p.density length x) :
    ∀ j : Fin cells, 0 ≤ p.initialAmount inverseVolume j := by
  intro j
  change 0 ≤ (1 / (inverseVolume : ℝ)) * p.nodes j
  rw [p.nodes_apply length]
  exact mul_nonneg (div_nonneg zero_le_one inverseVolume.property.le) (nonnegative _)

private theorem continuum_mode_bound (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (x t : ℝ) (k : ℤ) :
    ‖(p.amplitude k * Complex.exp (((max t 0 : ℝ) : ℂ) * continuumSymbol D v (waveNumber length k)) *
      phase length k x).re‖ ≤ ‖p.amplitude k‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_mul, phase_norm, mul_one]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonpos_of_nonneg_of_nonpos (le_max_right t 0)
    (continuumSymbol_re_nonpositive D v (waveNumber length k))

/-- Negative time is clamped only to provide a global continuous representative. -/
def background (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (x : ℝ) : C(ℝ, ℝ) where
  toFun t := ∑' k, (p.amplitude k * Complex.exp (((max t 0 : ℝ) : ℂ) *
    continuumSymbol D v (waveNumber length k)) * phase length k x).re
  continuous_toFun := continuous_tsum
    (fun k => by fun_prop) p.summable_norm (fun k t => p.continuum_mode_bound D v length x t k)

theorem background_zero (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (x : ℝ) :
    p.background D v length x 0 = p.density length x := by
  simp [background, density]

private theorem error_summable (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (T : ℝ≥0) : Summable (fun k => ‖p.amplitude k‖ * readoutError cells D v length T k) := by
  apply (p.summable_norm.mul_right 2).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
    (readoutError_nonnegative _ _ _ _ _ _))]
  exact mul_le_mul_of_nonneg_left (readoutError_le_two _ _ _ _ _ _) (norm_nonneg _)

def error (cells : ℕ) [NeZero cells] (D : ℝ≥0) (v : ℝ)
    (length : {L : ℝ // 0 < L}) (T : ℝ≥0) : ℝ≥0 :=
  ⟨∑' k, ‖p.amplitude k‖ * readoutError cells D v length T k,
    tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (readoutError_nonnegative _ _ _ _ _ _))⟩

theorem error_tendsto_zero (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (T : ℝ≥0) :
    Tendsto (fun n : ℕ => (p.error (n + 1) D v length T : ℝ)) atTop (𝓝 0) := by
  have limit := tendsto_tsum_of_dominated_convergence (p.summable_norm.mul_right 2)
    (fun k => by simpa only [mul_zero] using
      (readoutError_tendsto_zero D v length T k).const_mul ‖p.amplitude k‖)
    (Eventually.of_forall (fun n k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (readoutError_nonnegative (n + 1) D v length T k))]
      exact mul_le_mul_of_nonneg_left (readoutError_le_two _ _ _ _ _ _) (norm_nonneg _)))
  change Tendsto (fun n : ℕ => ∑' k, ‖p.amplitude k‖ * readoutError (n + 1) D v length T k) atTop (𝓝 0)
  simpa only [tsum_zero] using limit

variable {L : ℝ} [Fact (0 < L)]

/-- Concentration normalization cancels the amount projection before estimating the readout. -/
theorem normalized_evolve (c : Coefficients) (w : HybridModel.Field cells)
    (inverseVolume : {γ : ℝ // 0 < γ}) (t : ℝ) :
    (inverseVolume : ℝ) * sample w (evolve c t (p.initialAmount inverseVolume)) =
      sample w (evolve c t p.nodes) := by
  simp only [initialAmount, evolve, map_smul, ← sampleLinear_apply w, map_smul,
    smul_eq_mul]
  field_simp [inverseVolume.property.ne']

theorem background_error (D : ℝ≥0) (v : ℝ) (T : ℝ≥0) (position : AddCircle L)
    (inverseVolume : {γ : ℝ // 0 < γ}) {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    |(inverseVolume : ℝ) * sample (deposit (0 : HybridModel.Field cells) ⟨position, 1⟩)
      (evolve (coefficients D v (meshSpacing cells ⟨L, Fact.out⟩)) t (p.initialAmount inverseVolume)) -
        p.background D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ) t| ≤
      p.error cells D v ⟨L, Fact.out⟩ T := by
  let length : {L : ℝ // 0 < L} := ⟨L, Fact.out⟩
  let c := coefficients D v (meshSpacing cells length)
  let w := deposit (0 : HybridModel.Field cells) ⟨position, 1⟩
  let readout := (sampleLinear w).comp (NormedSpace.exp (t • generator cells c))
  let discrete (k : ℤ) := readout (mode (frequency (k : Fin cells)) (p.amplitude k))
  let continuum (k : ℤ) := (p.amplitude k * Complex.exp ((t : ℂ) *
    continuumSymbol D v (waveNumber length k)) * phase length k (AddCircle.equivIco L 0 position : ℝ)).re
  have hs : Summable discrete := readout.summable p.modes_summable
  have hc : Summable continuum := p.summable_norm.of_norm_bounded (fun k => by
    simpa only [max_eq_left time.1] using
      p.continuum_mode_bound D v length (AddCircle.equivIco L 0 position : ℝ) t k)
  have bound (k : ℤ) : ‖discrete k - continuum k‖ ≤
      ‖p.amplitude k‖ * readoutError cells D v length T k := by
    change ‖sample w (evolve c t (mode (frequency (k : Fin cells)) (p.amplitude k))) - continuum k‖ ≤ _
    rw [evolve_mode, sample_mode]
    simp only [continuum, ← Complex.sub_re]
    have identity : Complex.exp ((t : ℂ) * symbol c (frequency (k : Fin cells))) * p.amplitude k *
        star (coefficient (frequency (k : Fin cells)) w) - p.amplitude k *
        Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k)) *
        phase length k (AddCircle.equivIco L 0 position : ℝ) = p.amplitude k *
        (Complex.exp ((t : ℂ) * symbol c (frequency (k : Fin cells))) *
          star (coefficient (frequency (k : Fin cells)) w) -
          Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k)) *
          phase length k (AddCircle.equivIco L 0 position : ℝ)) := by ring
    rw [identity]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (deposited_multiplier_error D v T position k time) (norm_nonneg _)
  rw [p.normalized_evolve]
  change |readout p.nodes - ∑' k, (p.amplitude k * Complex.exp (((max t 0 : ℝ) : ℂ) *
    continuumSymbol D v (waveNumber length k)) * phase length k (AddCircle.equivIco L 0 position : ℝ)).re| ≤ _
  rw [nodes, readout.map_tsum p.modes_summable, max_eq_left time.1]
  change |(∑' k, discrete k) - ∑' k, continuum k| ≤ _
  rw [← hs.tsum_sub hc, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm ((p.error_summable D v length T).of_nonneg_of_le
    (fun _ => norm_nonneg _) bound)).trans
    (((p.error_summable D v length T).of_nonneg_of_le (fun _ => norm_nonneg _) bound).tsum_le_tsum
      bound (p.error_summable D v length T))

end Profile
end
end Navier.Semantics.FourierBackground

/-- info: 'Navier.Semantics.FourierBackground.Profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile

/-- info: 'Navier.Semantics.FourierBackground.Profile.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.density

/-- info: 'Navier.Semantics.FourierBackground.Profile.nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.nodes

/-- info: 'Navier.Semantics.FourierBackground.Profile.initialAmount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.initialAmount

/-- info: 'Navier.Semantics.FourierBackground.Profile.nodes_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.nodes_apply

/-- info: 'Navier.Semantics.FourierBackground.Profile.initialAmount_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.initialAmount_nonnegative

/-- info: 'Navier.Semantics.FourierBackground.Profile.background' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.background

/-- info: 'Navier.Semantics.FourierBackground.Profile.background_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.background_zero

/-- info: 'Navier.Semantics.FourierBackground.Profile.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.error

/-- info: 'Navier.Semantics.FourierBackground.Profile.error_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.error_tendsto_zero

/-- info: 'Navier.Semantics.FourierBackground.Profile.normalized_evolve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.normalized_evolve

/-- info: 'Navier.Semantics.FourierBackground.Profile.background_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.background_error

/-- info: 'Navier.Semantics.FourierBackground.Profile.modes_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.modes_summable
