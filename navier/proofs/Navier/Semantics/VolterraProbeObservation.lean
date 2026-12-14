import Navier.Semantics.FourierProbe
import Navier.Semantics.VolterraFieldObservation

/-! Spatial probes of the same constructed ODE and continuum emission history. -/

namespace Navier.Semantics.FourierBackground.Profile

open Finset HybridModel CyclicSpectrum
open scoped Fin.IntCast

noncomputable section

theorem initialAmount_coefficient_bound (p : Profile) {cells : ℕ} [NeZero cells]
    (length : {L : ℝ // 0 < L}) (inverseVolume : {γ : ℝ // 0 < γ})
    (volume : (inverseVolume : ℝ) = cells / (length : ℝ)) (k : ℤ) :
    ‖coefficient (frequency (k : Fin cells)) (p.initialAmount inverseVolume)‖ ≤
      (length : ℝ) * ∑' j, ‖p.amplitude j‖ := by
  rw [p.initialAmount_coefficient length inverseVolume volume k, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos length.property]
  apply mul_le_mul_of_nonneg_left _ length.property.le
  rw [nodes, (coefficient _).map_tsum p.modes_summable, ← tsum_mul_left]
  have bound (j : ℤ) := coefficient_mode_norm
    (frequency (k : Fin cells)) (frequency (j : Fin cells)) (p.amplitude j)
  have summable := p.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _) bound
  exact (norm_tsum_le_tsum_norm summable).trans (summable.tsum_le_tsum bound p.summable_norm)

theorem observedAmplitude_bound (p : Profile) (k : ℤ) :
    ‖p.observedAmplitude k‖ ≤ ∑' j, ‖p.amplitude j‖ := by
  have first := p.summable_norm.le_tsum k (fun _ _ => norm_nonneg _)
  have second := p.summable_norm.le_tsum (-k) (fun _ _ => norm_nonneg _)
  rw [observedAmplitude, norm_div]
  norm_num only [Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have triangle := norm_add_le (p.amplitude k) (star (p.amplitude (-k)))
  rw [norm_star] at triangle
  linarith

end
end Navier.Semantics.FourierBackground.Profile

namespace Navier.Semantics.VolterraDiffusion

open Filter Set HybridModel CoupledAmount CyclicSpectrum CyclicTransport DissolutionKinetics VolterraComparison
open scoped NNReal Fin.IntCast Topology

noncomputable section

private theorem exp_bound {z : ℂ} (negative : z.re ≤ 0) {t : ℝ} (time : 0 ≤ t) :
    ‖Complex.exp ((t : ℂ) * z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonpos_of_nonneg_of_nonpos time negative

theorem fieldCoefficient_bound (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) (initial : ℂ) (rate : ℝ → ℝ) (T Q : ℝ≥0)
    (bounded : ∀ u ∈ Icc 0 (T : ℝ), |rate u| ≤ Q) {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    ‖fieldCoefficient D v length position k initial rate t‖ ≤ ‖initial‖ + (T : ℝ) * Q := by
  have source : ‖sourceCoefficient D v length position k rate t‖ ≤ (T : ℝ) * Q := by
    have estimate := intervalIntegral.norm_integral_le_of_norm_le_const (C := (Q : ℝ))
      (a := 0) (b := t) (f := fun u => (rate u : ℂ) * sourceMultiplier D v length position k (t-u)) (by
        intro u hu
        rw [uIoc_of_le time.1] at hu
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (sourceMultiplier_norm D v length position k (sub_nonneg.mpr hu.2))).trans
          (bounded u ⟨hu.1.le, hu.2.trans time.2⟩))
    rw [sub_zero, abs_of_nonneg time.1] at estimate
    exact estimate.trans (by nlinarith [Q.coe_nonneg, time.2])
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _)
    (exp_bound (continuumSymbol_re_nonpositive _ _ _) time.1)) source

theorem trajectory_coefficient_bound {cells : ℕ} [NeZero cells] (m : Model cells Unit)
    (T Q : ℝ≥0) (x : ℝ → State cells Unit) (k : ℤ)
    (continuous : ContinuousOn (fun t => m.rate (x t) ()) (Icc 0 (T : ℝ)))
    (equation : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt x (m.rhs (x t)) (Icc 0 (T : ℝ)) t)
    (bounded : ∀ u ∈ Icc 0 (T : ℝ), |m.rate (x u) ()| ≤ Q)
    {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    ‖coefficient (frequency (k : Fin cells)) (fun j => x t (.inl j))‖ ≤
      ‖coefficient (frequency (k : Fin cells)) (fun j => x 0 (.inl j))‖ + (T : ℝ) * Q := by
  rw [trajectory_coefficient m x _ continuous equation time]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_bound (symbol_re_nonpositive _ _) time.1)
  · rw [m.sourceField_coefficient () _
      (continuous.mono (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ time))]
    have estimate := intervalIntegral.norm_integral_le_of_norm_le_const (C := (Q : ℝ))
      (a := 0) (b := t) (f := fun u => (m.rate (x u) () : ℂ) *
        (Complex.exp (((t-u : ℝ) : ℂ) * symbol m.transport (frequency (k : Fin cells))) *
          coefficient (frequency (k : Fin cells)) (fun j => m.weight j ()))) (by
        intro u hu
        rw [uIoc_of_le time.1] at hu
        have multiplier : ‖Complex.exp (((t-u : ℝ) : ℂ) * symbol m.transport (frequency (k : Fin cells))) *
            coefficient (frequency (k : Fin cells)) (fun j => m.weight j ())‖ ≤ 1 := by
          rw [norm_mul]
          exact mul_le_one₀ (exp_bound (symbol_re_nonpositive _ _) (sub_nonneg.mpr hu.2))
            (norm_nonneg _) (normalized_coefficient_norm _ (fun j => m.weight_nonneg j ()) (m.weight_sum ()) _)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) multiplier).trans
          (bounded u ⟨hu.1.le, hu.2.trans time.2⟩))
    rw [sub_zero, abs_of_nonneg time.1] at estimate
    exact estimate.trans (by nlinarith [Q.coe_nonneg, time.2])

/-- All fixed summable probes observe one family with the original initial data and history. -/
theorem exists_probe_observed_horizon_solutions_of_fourier_background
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
    ∃ (reference : History T) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = stock ∧
      reference.background = profile.background D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel D v ⟨L, Fact.out⟩ ∧ Admissible p r reference ∧
      (∀ n, x n 0 = Sum.elim (profile.initialAmount (m n).inverseVolume) (fun _ => stock)) ∧
      (∀ n t, t ∈ Icc 0 (T : ℝ) → HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (T : ℝ)) t) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
        |(m n).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε) ∧
      ∀ probe : FourierBackground.Profile, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        ∀ t ∈ Icc 0 (T : ℝ),
        |FieldSampling.sample probe.nodes (fun j => x n t (.inl j)) -
          probe.observe (fun k => fieldCoefficient D v ⟨L, Fact.out⟩
            (AddCircle.equivIco L 0 position : ℝ) k
            ((L : ℂ) * profile.observedAmplitude k) reference.rate t)| < ε := by
  obtain ⟨reference, x, stock_eq, background, kernel, admitted, initial_eq, equation,
    convergence, modal⟩ := exists_observed_horizon_solutions_of_fourier_background
      m D diffusion v transport volume position weights T p r stock profile nonnegative
      saturation conductance initial budget
  refine ⟨reference, x, stock_eq, background, kernel, admitted, initial_eq, equation, convergence, ?_⟩
  intro probe
  let Q := p.rateCap r
  let initialCap := L * ∑' k, ‖profile.amplitude k‖
  have initial_nonnegative : 0 ≤ initialCap :=
    mul_nonneg (Fact.out : 0 < L).le (tsum_nonneg (fun _ => norm_nonneg _))
  let bound : ℝ≥0 := ⟨initialCap + (T : ℝ) * (Q + 1), by positivity⟩
  let observed := fun t k => fieldCoefficient D v ⟨L, Fact.out⟩
    (AddCircle.equivIco L 0 position : ℝ) k
    ((L : ℂ) * profile.observedAmplitude k) reference.rate t
  have reference_bound : ∀ t ∈ Icc 0 (T : ℝ), |reference.rate t| ≤ Q := by
    intro t ht
    rw [admitted.equation t ht]
    exact p.rate_bound r (admitted.stock t ht) (admitted.concentration t ht)
  have initial_coefficient : ∀ n (k : ℤ),
      ‖coefficient (frequency (k : Fin (n + 1))) (fun j => x n 0 (.inl j))‖ ≤ initialCap := by
    intro n k
    rw [initial_eq n]
    exact profile.initialAmount_coefficient_bound ⟨L, Fact.out⟩ _ (volume n) k
  have continuum_initial : ∀ k, ‖(L : ℂ) * profile.observedAmplitude k‖ ≤ initialCap := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Fact.out : 0 < L)]
    exact mul_le_mul_of_nonneg_left (profile.observedAmplitude_bound k) (Fact.out : 0 < L).le
  have reference_cap : ∀ t ∈ Icc 0 (T : ℝ), ∀ k, ‖observed t k‖ ≤ bound := by
    intro t ht k
    have estimate := fieldCoefficient_bound D v ⟨L, Fact.out⟩
      (AddCircle.equivIco L 0 position : ℝ) k ((L : ℂ) * profile.observedAmplitude k)
      reference.rate T Q reference_bound ht
    exact estimate.trans (by
      change _ ≤ initialCap + (T : ℝ) * (Q + 1)
      nlinarith [continuum_initial k, T.coe_nonneg])
  have field_cap : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ), ∀ k : ℤ,
      ‖coefficient (frequency (k : Fin (n + 1))) (fun j => x n t (.inl j))‖ ≤ bound := by
    filter_upwards [convergence 1 (by norm_num)] with n hn
    have rate_bound : ∀ t ∈ Icc 0 (T : ℝ), |(m n).rate (x n t) ()| ≤ (Q + 1 : ℝ≥0) := by
      intro t ht
      have difference := (hn t ht).1
      have triangle : |(m n).rate (x n t) ()| ≤
          |(m n).rate (x n t) () - reference.rate t| + |reference.rate t| := by
        simpa using abs_add_le ((m n).rate (x n t) () - reference.rate t) (reference.rate t)
      have reference_rate := reference_bound t ht
      change _ ≤ (Q : ℝ) + 1
      linarith
    intro t ht k
    have estimate := trajectory_coefficient_bound (m n) T (Q + 1) (x n) k
      (rate_continuous (m n) p (saturation n) (conductance n)
        (HasDerivWithinAt.continuousOn (equation n))) (equation n) rate_bound ht
    exact estimate.trans (add_le_add (initial_coefficient n k) le_rfl)
  have observed_limit := probe.observe_uniform
    (fun n t k => coefficient (frequency (k : Fin (n + 1))) (fun j => x n t (.inl j)))
    observed bound field_cap reference_cap modal
  intro ε positive
  filter_upwards [observed_limit ε positive] with n hn
  intro t ht
  rw [← probe.observe_coefficient]
  exact hn t ht

end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.FourierBackground.Profile.initialAmount_coefficient_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.initialAmount_coefficient_bound

/-- info: 'Navier.Semantics.FourierBackground.Profile.observedAmplitude_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FourierBackground.Profile.observedAmplitude_bound

/-- info: 'Navier.Semantics.VolterraDiffusion.fieldCoefficient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.fieldCoefficient_bound

/-- info: 'Navier.Semantics.VolterraDiffusion.trajectory_coefficient_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.trajectory_coefficient_bound

/-- info: 'Navier.Semantics.VolterraDiffusion.exists_probe_observed_horizon_solutions_of_fourier_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.exists_probe_observed_horizon_solutions_of_fourier_background
