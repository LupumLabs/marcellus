import Navier.Semantics.CyclicSourceObservation
import Navier.Semantics.FourierObservation
import Navier.Semantics.VolterraFourierSolutions

/-! Fixed Fourier observations of constructed single-grain ODE trajectories. -/

namespace Navier.Semantics.CyclicTransport

open scoped NNReal

noncomputable section

/-- Amount coefficient in the positive-character convention; divide by length for concentration. -/
def fieldCoefficient (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) (initial : ℂ) (rate : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k)) * initial +
    sourceCoefficient D v length position k rate t

theorem fieldCoefficient_zero (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (k : ℤ) (initial : ℂ) (rate : ℝ → ℝ) :
    fieldCoefficient D v length position k initial rate 0 = initial := by
  simp [fieldCoefficient, sourceCoefficient]

theorem fieldCoefficient_zero_mode (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position : ℝ) (initial : ℂ) (rate : ℝ → ℝ) (t : ℝ) :
    fieldCoefficient D v length position 0 initial rate t = initial + (∫ u in 0..t, rate u : ℝ) := by
  have zero : continuumSymbol D v 0 = 0 := by
    apply Complex.ext <;> simp [continuumSymbol]
  simp [fieldCoefficient, sourceCoefficient, sourceMultiplier, zero, phase, waveNumber,
    intervalIntegral.integral_ofReal]

end
end Navier.Semantics.CyclicTransport

namespace Navier.Semantics.VolterraDiffusion

open Filter Set HybridModel CoupledAmount CyclicSpectrum CyclicTransport DissolutionKinetics VolterraComparison
open scoped NNReal Fin.IntCast Topology

noncomputable section

theorem history_zero_mode_inventory {T : ℝ} (reference : History T)
    (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ) (initial : ℂ) (t : ℝ) :
    fieldCoefficient D v length position 0 initial reference.rate t + reference.stock t =
      initial + (reference.initialStock : ℂ) := by
  rw [fieldCoefficient_zero_mode, History.stock]
  push_cast
  ring

theorem trajectory_coefficient {cells : ℕ} [NeZero cells] (m : Model cells Unit)
    {T : ℝ} (x : ℝ → State cells Unit) (ψ : AddChar (Fin cells) ℂ)
    (continuous : ContinuousOn (fun t => m.rate (x t) ()) (Icc 0 T))
    (equation : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (m.rhs (x t)) (Icc 0 T) t)
    {t : ℝ} (time : t ∈ Icc 0 T) :
    coefficient ψ (fun j => x t (.inl j)) =
      Complex.exp ((t : ℂ) * symbol m.transport ψ) * coefficient ψ (fun j => x 0 (.inl j)) +
        coefficient ψ (m.sourceField () (fun u => m.rate (x u) ()) t) := by
  simpa only [state, map_add, coefficient_evolve] using
    congrArg (fun y : State cells Unit => coefficient ψ (fun j => y (.inl j)))
      (trajectory_eq_state m x continuous equation time)

theorem trajectory_zero_mode_inventory {cells : ℕ} [NeZero cells] (m : Model cells Unit)
    {T : ℝ} (x : ℝ → State cells Unit)
    (continuous : ContinuousOn (fun t => m.rate (x t) ()) (Icc 0 T))
    (equation : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (m.rhs (x t)) (Icc 0 T) t)
    {t : ℝ} (time : t ∈ Icc 0 T) :
    coefficient (frequency (0 : Fin cells)) (fun j => x t (.inl j)) + x t (.inr ()) =
      coefficient (frequency (0 : Fin cells)) (fun j => x 0 (.inl j)) + x 0 (.inr ()) := by
  have conserved := m.responseHistory_inventory () (fun j => x 0 (.inl j))
    (x 0 (.inr ())) T (fun u => m.rate (x u) ()) continuous time
  calc
    _ = coefficient (frequency (0 : Fin cells))
        (fun j => state m (fun j => x 0 (.inl j)) (x 0 (.inr ())) (fun u => m.rate (x u) ()) t (.inl j)) +
          state m (fun j => x 0 (.inl j)) (x 0 (.inr ())) (fun u => m.rate (x u) ()) t (.inr ()) :=
      congrArg (fun y : State cells Unit =>
        coefficient (frequency (0 : Fin cells)) (fun j => y (.inl j)) + (y (.inr ()) : ℂ))
        (trajectory_eq_state m x continuous equation time)
    _ = _ := by
      simpa [state, frequency_zero, coefficient_apply, Model.responseHistory, History.stock] using
        congrArg Complex.ofReal conserved

theorem trajectory_coefficient_error {cells : ℕ} [NeZero cells] (m : Model cells Unit)
    (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ) (k : ℤ)
    (T : ℝ≥0) (x : ℝ → State cells Unit) (initial : ℂ) (reference : ℝ → ℝ)
    (continuous : ContinuousOn (fun t => m.rate (x t) ()) (Icc 0 (T : ℝ)))
    (equation : ∀ t ∈ Icc 0 (T : ℝ), HasDerivWithinAt x (m.rhs (x t)) (Icc 0 (T : ℝ)) t)
    (reference_continuous : ContinuousOn reference (Icc 0 (T : ℝ)))
    (initialError multiplierError rateError kernelError Q : ℝ≥0)
    (initial_error : ‖coefficient (frequency (k : Fin cells)) (fun j => x 0 (.inl j)) - initial‖ ≤ initialError)
    (multiplier_error : ∀ t ∈ Icc 0 (T : ℝ),
      ‖Complex.exp ((t : ℂ) * symbol m.transport (frequency (k : Fin cells))) -
        Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))‖ ≤ multiplierError)
    (rate_error : ∀ t ∈ Icc 0 (T : ℝ), |m.rate (x t) () - reference t| ≤ rateError)
    (reference_bound : ∀ t ∈ Icc 0 (T : ℝ), |reference t| ≤ Q)
    (kernel_error : ∀ t ∈ Icc 0 (T : ℝ),
      ‖Complex.exp ((t : ℂ) * symbol m.transport (frequency (k : Fin cells))) *
        coefficient (frequency (k : Fin cells)) (fun j => m.weight j ()) -
        sourceMultiplier D v length position k t‖ ≤ kernelError)
    {t : ℝ} (time : t ∈ Icc 0 (T : ℝ)) :
    ‖coefficient (frequency (k : Fin cells)) (fun j => x t (.inl j)) -
      fieldCoefficient D v length position k initial reference t‖ ≤
        initialError + multiplierError * ‖initial‖ + (T : ℝ) * (rateError + Q * kernelError) := by
  let a := Complex.exp ((t : ℂ) * symbol m.transport (frequency (k : Fin cells)))
  let b := Complex.exp ((t : ℂ) * continuumSymbol D v (waveNumber length k))
  let c := coefficient (frequency (k : Fin cells)) (fun j => x 0 (.inl j))
  have an : ‖a‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa using mul_nonpos_of_nonneg_of_nonpos time.1 (symbol_re_nonpositive _ _)
  have initial_bound : ‖a * c - b * initial‖ ≤ initialError + multiplierError * ‖initial‖ := by
    rw [show a * c - b * initial = a * (c - initial) + (a - b) * initial by ring]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) an).trans initial_error
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (multiplier_error t time) (norm_nonneg _)
  rw [trajectory_coefficient m x _ continuous equation time, fieldCoefficient,
    add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add initial_bound
    (source_coefficient_difference m D v length position k T _ reference rateError kernelError Q
      continuous reference_continuous rate_error reference_bound kernel_error time))

theorem trajectory_coefficient_uniform
    (m : ∀ n : ℕ, Model (n + 1) Unit) (D : ℝ≥0) (v : ℝ) {L : ℝ} [Fact (0 < L)]
    (transport : ∀ n, (m n).transport = coefficients D v (meshSpacing (n + 1) ⟨L, Fact.out⟩))
    (position : AddCircle L)
    (weights : ∀ n, (fun j => (m n).weight j ()) = deposit (0 : HybridModel.Field (n + 1)) ⟨position, 1⟩)
    (T : ℝ≥0) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit) (k : ℤ) (initial : ℂ)
    (reference : ℝ → ℝ) (Q : ℝ≥0)
    (continuous : ∀ n, ContinuousOn (fun t => (m n).rate (x n t) ()) (Icc 0 (T : ℝ)))
    (equation : ∀ n t, t ∈ Icc 0 (T : ℝ) → HasDerivWithinAt (x n) ((m n).rhs (x n t)) (Icc 0 (T : ℝ)) t)
    (initial_limit : Tendsto (fun n : ℕ => coefficient (frequency (k : Fin (n + 1)))
      (fun j => x n 0 (.inl j))) atTop (𝓝 initial))
    (reference_continuous : ContinuousOn reference (Icc 0 (T : ℝ)))
    (reference_bound : ∀ t ∈ Icc 0 (T : ℝ), |reference t| ≤ Q)
    (rates : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
      |(m n).rate (x n t) () - reference t| < ε) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
      ‖coefficient (frequency (k : Fin (n + 1))) (fun j => x n t (.inl j)) -
        fieldCoefficient D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ) k initial reference t‖ < ε := by
  intro ε positive
  let scale := 1 + ‖initial‖ + (T : ℝ) * (1 + Q)
  have scale_positive : 0 < scale := by dsimp [scale]; positivity
  let δ : ℝ≥0 := ⟨ε / (2 * scale), (div_pos positive (by positivity)).le⟩
  have delta_positive : 0 < (δ : ℝ) := div_pos positive (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp initial_limit (δ : ℝ) delta_positive,
    mesh_multiplier_uniform D v ⟨L, Fact.out⟩ k T delta_positive,
    source_multiplier_uniform D v T position k delta_positive,
    rates (δ : ℝ) delta_positive] with n initial_error modal source rate
  intro t ht
  have bound := trajectory_coefficient_error (m n) D v ⟨L, Fact.out⟩
    (AddCircle.equivIco L 0 position : ℝ) k T (x n) initial reference
    (continuous n) (equation n) reference_continuous δ δ δ δ Q
    (by simpa only [dist_eq_norm] using initial_error.le)
    (by intro u hu; rw [transport n]; exact (modal u hu).le)
    (fun u hu => (rate u hu).le) reference_bound
    (by intro u hu; rw [transport n, weights n]; exact (source u hu).le) ht
  apply bound.trans_lt
  have identity : (δ : ℝ) + δ * ‖initial‖ + T * (δ + Q * δ) = ε / 2 := by
    change ε / (2 * scale) + ε / (2 * scale) * ‖initial‖ +
      T * (ε / (2 * scale) + Q * (ε / (2 * scale))) = ε / 2
    field_simp
    dsimp [scale]
  rw [identity]
  linarith

/-- One constructed family supplies rate, stock and every fixed Fourier observation limit. -/
theorem exists_observed_horizon_solutions_of_fourier_background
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
      ∀ k : ℤ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
        ‖coefficient (frequency (k : Fin (n + 1))) (fun j => x n t (.inl j)) -
          fieldCoefficient D v ⟨L, Fact.out⟩ (AddCircle.equivIco L 0 position : ℝ) k
            ((L : ℂ) * profile.observedAmplitude k) reference.rate t‖ < ε := by
  obtain ⟨reference, x, stock_eq, background, kernel, admitted, initial_eq, equation, convergence⟩ :=
    exists_refining_horizon_solutions_of_fourier_background m D diffusion v transport volume position
      weights T p r stock profile nonnegative saturation conductance initial budget
  refine ⟨reference, x, stock_eq, background, kernel, admitted, initial_eq, equation, convergence, ?_⟩
  intro k
  apply trajectory_coefficient_uniform m D v transport position weights T x k
    ((L : ℂ) * profile.observedAmplitude k) reference.rate (p.rateCap r)
    (fun n => rate_continuous (m n) p (saturation n) (conductance n)
      (HasDerivWithinAt.continuousOn (equation n))) equation
  · convert! profile.initialAmount_coefficient_tendsto ⟨L, Fact.out⟩
      (fun n => (m n).inverseVolume) volume k using 1
    funext n
    rw [initial_eq n]
    rfl
  · exact reference.rate_continuous
  · intro t ht
    rw [admitted.equation t ht]
    exact p.rate_bound r (admitted.stock t ht) (admitted.concentration t ht)
  · intro ε positive
    filter_upwards [convergence ε positive] with n hn
    exact fun t ht => (hn t ht).1

end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.CyclicTransport.fieldCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.fieldCoefficient

/-- info: 'Navier.Semantics.CyclicTransport.fieldCoefficient_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.fieldCoefficient_zero

/-- info: 'Navier.Semantics.CyclicTransport.fieldCoefficient_zero_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicTransport.fieldCoefficient_zero_mode

/-- info: 'Navier.Semantics.VolterraDiffusion.history_zero_mode_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.history_zero_mode_inventory

/-- info: 'Navier.Semantics.VolterraDiffusion.trajectory_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.trajectory_coefficient

/-- info: 'Navier.Semantics.VolterraDiffusion.trajectory_zero_mode_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.trajectory_zero_mode_inventory

/-- info: 'Navier.Semantics.VolterraDiffusion.trajectory_coefficient_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.trajectory_coefficient_error

/-- info: 'Navier.Semantics.VolterraDiffusion.trajectory_coefficient_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.trajectory_coefficient_uniform

/-- info: 'Navier.Semantics.VolterraDiffusion.exists_observed_horizon_solutions_of_fourier_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.exists_observed_horizon_solutions_of_fourier_background
