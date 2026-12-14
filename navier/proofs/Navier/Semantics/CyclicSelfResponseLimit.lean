import Navier.Semantics.CyclicKernelLimit
import Navier.Semantics.CyclicStencilSmoothing

/-! Positive-lag convergence of the actual collocated deposit/sample response. -/

namespace Navier.Semantics.CoupledAmount

open Filter HybridModel CyclicSpectrum CyclicTransport
open scoped NNReal Topology

noncomputable section

variable {Grain : Type*} [Fintype Grain]

theorem Model.diffusiveScaling_physical {cells : ℕ} [NeZero cells] (m : Model cells Grain)
    (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ) (length : {L : ℝ // 0 < L})
    (transport : m.transport = coefficients D v (meshSpacing cells length))
    (volume : (m.inverseVolume : ℝ) = cells / length) :
    m.DiffusiveScaling (2 * D / (length : ℝ) ^ 2)
      ⟨1 / length, div_nonneg zero_le_one length.property.le⟩ := by
  have positive := length.property
  constructor
  · positivity
  · rw [transport]
    exact mesh_rate_lower D v length
  · rw [volume]
    change (cells : ℝ) / length ≤ (1 / (length : ℝ)) * cells
    exact le_of_eq (by ring)

theorem Model.selfResponse_deposit_uniform (m : ∀ n : ℕ, Model (n + 1) Grain)
    (D : ℝ≥0) (diffusion : 0 < (D : ℝ)) (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (grain : Grain) (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j grain) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    {δ : ℝ} (lag : 0 < δ) (T : ℝ≥0) {ε : ℝ} (tolerance : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc δ T,
      ‖((m n).responseKernel grain grain t : ℂ) - continuumSelfResponse D v ⟨L, Fact.out⟩ t‖ < ε := by
  have length_positive : 0 < L := Fact.out
  let d : ℝ := 2 * D / L ^ 2
  let C : ℝ≥0 := ⟨1 / L, by positivity⟩
  have scaling (n : ℕ) : (m n).DiffusiveScaling d C :=
    (m n).diffusiveScaling_physical D diffusion v ⟨L, length_positive⟩ (transport n) (volume n)
  have inverse_limit := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have error_limit : Tendsto (fun n : ℕ =>
      (Real.pi ^ 2 / (4 * d * δ * ((n + 1 : ℕ) : ℝ) ^ 2)) * smoothingEnvelope d C (δ / 2))
      atTop (𝓝 0) := by
    have limit := inverse_limit.const_mul
      (Real.pi ^ 2 / (4 * d * δ) * smoothingEnvelope d C (δ / 2))
    convert limit using 1
    · ext n
      push_cast
      field_simp
    · simp
  have half : 0 < ε / 2 := by positivity
  have small := (tendsto_order.mp error_limit).2 (ε / 2) half
  filter_upwards [small, nodalSelfResponse_uniform D diffusion v ⟨L, length_positive⟩ lag T half]
    with n interpolation nodal
  intro t ht
  have bound := (m n).selfResponse_deposit_smoothing_on grain position (weights n) (scaling n) lag ht.1
  rw [volume, transport] at bound
  change |(m n).responseKernel grain grain t - nodalSelfResponse (n + 1) D v ⟨L, length_positive⟩ t| ≤ _
    at bound
  have complex_bound : ‖((m n).responseKernel grain grain t : ℂ) -
      (nodalSelfResponse (n + 1) D v ⟨L, length_positive⟩ t : ℂ)‖ < ε / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact bound.trans_lt interpolation
  have triangle := dist_triangle ((m n).responseKernel grain grain t : ℂ)
    (nodalSelfResponse (n + 1) D v ⟨L, length_positive⟩ t : ℂ)
    (continuumSelfResponse D v ⟨L, length_positive⟩ t)
  simp only [dist_eq_norm] at triangle
  linarith [nodal t ht]

end
end Navier.Semantics.CoupledAmount


/-- info: 'Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.selfResponse_deposit_uniform

/-- info: 'Navier.Semantics.CoupledAmount.Model.diffusiveScaling_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CoupledAmount.Model.diffusiveScaling_physical
