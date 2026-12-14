import Navier.Semantics.ContinuumFeedback
import Navier.Semantics.ContinuumContinuity
import Navier.Semantics.ContinuumWeak
import Navier.Semantics.FieldPositivity
import Navier.Semantics.VolterraProbeObservation

/-! Spatial integral observations of the same constructed ODE and continuum history. -/

namespace Navier.Semantics.VolterraDiffusion

open Filter Set MeasureTheory HybridModel CoupledAmount CyclicSpectrum CyclicTransport
open DissolutionKinetics VolterraComparison
open scoped NNReal Fin.IntCast Topology

noncomputable section

/-- The spatial profile is constructed before choosing a probe, on the admitted horizon. -/
theorem exists_integral_observed_horizon_solutions_of_fourier_background
    (m : ∀ n : ℕ, Model (n + 1) Unit) (D : ℝ≥0) (diffusion : 0 < (D : ℝ))
    (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (volume : ∀ n, ((m n).inverseVolume : ℝ) = (n + 1 : ℕ) / L)
    (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j ()) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    (T : ℝ≥0) (p : Law) (r : StockRange) (stock : ℝ) (profile : FourierBackground.Profile)
    (nonnegative : ∀ x, 0 ≤ profile.density ⟨L, Fact.out⟩ x)
    (saturation : ∀ n, (m n).saturation = p.saturation)
    (conductance : ∀ n s, (m n).conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (initial : stock ≤ r.upper) (budget : (T : ℝ) * p.rateCap r < stock - r.floor) :
    ∃ (reference : History T) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit)
      (field : Icc (0 : ℝ) (T : ℝ) → FourierBackground.Profile),
      reference.initialStock = stock ∧
      reference.background = profile.background D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel D v ⟨L, Fact.out⟩ ∧ Admissible p r reference ∧
      (∀ n, x n 0 = Sum.elim (profile.initialAmount (m n).inverseVolume) (fun _ => stock)) ∧
      (∀ n t, t ∈ Icc 0 (T : ℝ) → HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (T : ℝ)) t) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
        |(m n).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε) ∧
      (∀ t : Icc (0 : ℝ) (T : ℝ), ∀ k : ℤ,
        (∫ z in 0..L, ((field t).density ⟨L, Fact.out⟩ z : ℂ) * star (phase ⟨L, Fact.out⟩ k z)) =
          fieldCoefficient D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ) k
            ((L : ℂ) * profile.observedAmplitude k) reference.rate t) ∧
      (∀ z, (field ⟨0, ⟨le_rfl, T.coe_nonneg⟩⟩).density ⟨L, Fact.out⟩ z = profile.density ⟨L, Fact.out⟩ z) ∧
      (∀ t : Icc (0 : ℝ) (T : ℝ),
        (∫ z in 0..L, (field t).density ⟨L, Fact.out⟩ z) + reference.stock t =
          (∫ z in 0..L, profile.density ⟨L, Fact.out⟩ z) + stock) ∧
      (∀ t : Icc (0 : ℝ) (T : ℝ),
        (field t).density ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ) = reference.sample t ∧
        reference.rate t = p.rate (reference.stock t)
          ((field t).density ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ))) ∧
      FourierBackground.WeakBalance D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ)
        T reference.rate field ∧
      Continuous (fun z : Icc (0 : ℝ) (T : ℝ) × ℝ => (field z.1).density ⟨L, Fact.out⟩ z.2) ∧
      (∀ t : Icc (0 : ℝ) (T : ℝ), ∀ z, 0 ≤ (field t).density ⟨L, Fact.out⟩ z) ∧
      (∀ probe : FourierBackground.Profile, (∀ z, 0 ≤ probe.density ⟨L, Fact.out⟩ z) →
        ∀ t : Icc (0 : ℝ) (T : ℝ),
          0 ≤ ∫ z in 0..L, probe.density ⟨L, Fact.out⟩ z * (field t).density ⟨L, Fact.out⟩ z) ∧
      ∀ probe : FourierBackground.Profile, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        ∀ t : Icc (0 : ℝ) (T : ℝ),
        |FieldSampling.sample probe.nodes (fun j => x n t (.inl j)) -
          ∫ z in 0..L, probe.density ⟨L, Fact.out⟩ z * (field t).density ⟨L, Fact.out⟩ z| < ε := by
  obtain ⟨reference, x, stock_eq, background, kernel, admitted, initial_eq, equation,
    convergence, observation⟩ := exists_probe_observed_horizon_solutions_of_fourier_background
      m D diffusion v transport volume position weights T p r stock profile nonnegative
      saturation conductance initial budget
  have bounded : ∀ u ∈ Icc 0 (T : ℝ), |reference.rate u| ≤ p.rateCap r := by
    intro u hu
    rw [admitted.equation u hu]
    exact p.rate_bound r (admitted.stock u hu) (admitted.concentration u hu)
  let field : Icc (0 : ℝ) (T : ℝ) → FourierBackground.Profile := fun t =>
    profile.fieldProfile D diffusion v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ)
      t.property.1 (p.rateCap r)
      (reference.rate_continuous.mono (Icc_subset_Icc le_rfl t.property.2))
      (fun u hu => bounded u (Icc_subset_Icc le_rfl t.property.2 hu))
  have integral_observation (probe : FourierBackground.Profile) (ε : ℝ) (positive : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, ∀ t : Icc (0 : ℝ) (T : ℝ),
        |FieldSampling.sample probe.nodes (fun j => x n t (.inl j)) -
          ∫ z in 0..L, probe.density ⟨L, Fact.out⟩ z * (field t).density ⟨L, Fact.out⟩ z| < ε := by
    filter_upwards [observation probe ε positive] with n hn
    intro t
    change |FieldSampling.sample probe.nodes (fun j => x n t (.inl j)) -
      ∫ z in 0..L, probe.density ⟨L, Fact.out⟩ z *
        (profile.fieldProfile D diffusion v ⟨L, Fact.out⟩ _ _ _ _ _).density ⟨L, Fact.out⟩ z| < ε
    rw [profile.fieldProfile_probe_integral]
    exact hn t t.property
  have finite_nonnegative := eventually_trajectory_field_nonnegative m T p r reference admitted x
    saturation conductance equation (fun n j => by
      rw [initial_eq n]
      exact profile.initialAmount_nonnegative ⟨L, Fact.out⟩ (m n).inverseVolume nonnegative j)
    (fun ε positive => (convergence ε positive).mono (fun n hn t ht => (hn t ht).2))
  have positive_integrals (probe : FourierBackground.Profile)
      (positive : ∀ z, 0 ≤ probe.density ⟨L, Fact.out⟩ z) (t : Icc (0 : ℝ) (T : ℝ)) :
      0 ≤ ∫ z in 0..L, probe.density ⟨L, Fact.out⟩ z * (field t).density ⟨L, Fact.out⟩ z :=
    probe.integral_nonnegative_of_sample_limit (field t) ⟨L, Fact.out⟩ positive
      (fun n j => x n t (.inl j)) (finite_nonnegative.mono (fun n hn => hn t t.property))
      (fun ε hε => (integral_observation probe ε hε).mono (fun n hn => hn t))
  refine ⟨reference, x, field, stock_eq, background, kernel, admitted, initial_eq, equation,
    convergence, ?_, ?_, ?_, ?_, ?_, ?_, ?_, positive_integrals, integral_observation⟩
  · intro t k
    exact profile.fieldProfile_coefficient D diffusion v ⟨L, Fact.out⟩ _ _ _ _ _ k
  · intro z
    exact profile.fieldProfile_zero D diffusion v ⟨L, Fact.out⟩ _ _ _ _ z
  · intro t
    change (∫ z in 0..L, (profile.fieldProfile D diffusion v ⟨L, Fact.out⟩ _ _ _ _ _).density ⟨L, Fact.out⟩ z) + _ = _
    rw [profile.fieldProfile_inventory, History.stock, stock_eq]
    ring
  · intro t
    have feedback : (field t).density ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ) =
        reference.sample t := by
      change (profile.fieldProfile D diffusion v ⟨L, Fact.out⟩ _ _ _ _ _).density ⟨L, Fact.out⟩ _ = _
      rw [profile.fieldProfile_at_source, History.sample, background, kernel]
    exact ⟨feedback, by rw [feedback]; exact admitted.equation t t.property⟩
  · refine FourierBackground.weakBalance_of_coefficients D v ⟨L, Fact.out⟩
      (AddCircle.equivIco L 0 position : ℝ) (fun k => (L : ℂ) * profile.observedAmplitude k)
      T (p.rateCap r)
      ⟨L * ∑' k, ‖profile.amplitude k‖,
        mul_nonneg (Fact.out : 0 < L).le (tsum_nonneg (fun _ => norm_nonneg _))⟩
      ?_ reference.rate_continuous bounded field ?_
    · intro k
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Fact.out : 0 < L)]
      exact mul_le_mul_of_nonneg_left (profile.observedAmplitude_bound k) (Fact.out : 0 < L).le
    · intro t k
      exact profile.fieldProfile_coefficient D diffusion v ⟨L, Fact.out⟩ _ _ _ _ _ k
  · exact profile.fieldProfile_continuous D diffusion v ⟨L, Fact.out⟩ _ T (p.rateCap r)
      reference.rate_continuous bounded
  · intro t
    exact ((field t).density_nonnegative_iff_probe_integrals ⟨L, Fact.out⟩).mpr
      (fun probe positive => positive_integrals probe positive t)

end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.exists_integral_observed_horizon_solutions_of_fourier_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.exists_integral_observed_horizon_solutions_of_fourier_background
