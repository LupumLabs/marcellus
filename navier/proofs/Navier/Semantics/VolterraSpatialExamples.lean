import Navier.Semantics.VolterraIntegralObservation
import Mathlib.Analysis.Real.Pi.Bounds

/-! Physical refinement over supplied schedules and automatically partitioned horizons. -/

namespace Navier.Semantics.VolterraSpatialExamples

open Filter Set MeasureTheory HybridModel CoupledAmount CyclicSpectrum CyclicTransport
open VolterraComparison VolterraDiffusion DissolutionKinetics
open scoped NNReal Topology Fin.IntCast

noncomputable section

theorem zero_duration_error (f g : ℝ → ℝ) : (∫ t in 0..0, |f t - g t|) = 0 := by simp

private def deposited (cells : ℕ) [NeZero cells] (position : AddCircle (1 : ℝ)) : Model cells Unit where
  transport := coefficients 1 (-2) (meshSpacing cells ⟨1, by norm_num⟩)
  weight j _ := deposit (0 : HybridModel.Field cells) ⟨position, 1⟩ j
  weight_nonneg _ _ := deposit_nonnegative _ _ (fun _ => le_rfl) (by norm_num) _
  weight_sum _ := by simpa using deposit_mass (0 : HybridModel.Field cells) ⟨position, 1⟩
  inverseVolume := ⟨cells, Nat.cast_pos.mpr (NeZero.pos cells)⟩
  saturation := 1
  conductance _ s := s ^ (1 / 3 : ℝ)

theorem reverse_drift_integrated (position : AddCircle (1 : ℝ)) (T : ℝ≥0)
    {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
      (∫ u in 0..t, |(deposited (n + 1) position).responseKernel () () (t - u) -
        continuumSelfKernel 1 (-2) ⟨1, by norm_num⟩ (t - u)|) < ε := by
  apply Model.selfResponse_deposit_integral_uniform (fun n => deposited (n + 1) position)
    1 (by norm_num) (-2) (fun _ => rfl) (fun n => by simp [deposited]) () position
    (fun _ => rfl) T.property positive

private def law : Law := ⟨1, 1⟩

private def stocks : StockRange := ⟨⟨1, by norm_num⟩, 1, by norm_num⟩

private def window : ℝ≥0 := 1 / 16

private def discrete (n : ℕ) (position : AddCircle (1 : ℝ)) : History window where
  initialStock := 1
  background _ := 1
  kernel := (deposited (n + 1) position).responseKernel () ()
  rate _ := 0
  rate_continuous := continuousOn_const
  kernel_integrable t _ := (((deposited (n + 1) position).responseKernel_continuous () ()).comp
    (continuous_const.sub continuous_id)).intervalIntegrable 0 t

private def reference : History window :=
  continuumHistory 1 (by norm_num) (-2) ⟨1, by norm_num⟩ window 1 (fun _ => 1) (fun _ => 0) continuousOn_const

private theorem discrete_admitted (n : ℕ) (position : AddCircle (1 : ℝ)) :
    Admissible law stocks (discrete n position) := by
  constructor
  · intro t _
    simp [discrete, History.stock, stocks, StockRange.Contains]
  · intro t _
    simp [discrete, History.sample]
  · intro t _
    simp [discrete, History.stock, History.sample, Law.rate, law]

theorem continuum_saturated_admitted : Admissible law stocks reference := by
  constructor
  · intro t _
    simp [reference, continuumHistory, History.stock, stocks, StockRange.Contains]
  · intro t _
    simp [reference, continuumHistory, History.sample]
  · intro t _
    simp [reference, continuumHistory, History.stock, History.sample, Law.rate, law]

private theorem mass_cap : smoothingMass 2 1 window ≤ 5 / 16 := by
  have pi_bound : Real.sqrt (Real.pi / 16) ≤ 1 / 2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    nlinarith [Real.pi_le_four]
  have root : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  change smoothingMass 2 1 (1 / 16) ≤ 5 / 16
  unfold smoothingMass
  rw [root]
  norm_num only [NNReal.coe_one, one_mul, mul_one, show (8 : ℝ) * 2 = 16 by norm_num]
  nlinarith

theorem reverse_drift_short_lag_mass :
    (∫ t in 0..(window : ℝ), |continuumSelfKernel 1 (-2) ⟨1, by norm_num⟩ t|) ≤ 5 / 16 := by
  have bound := continuumSelfKernel_mass 1 (by norm_num) (-2) ⟨1, by norm_num⟩ window.property
  simp only [NNReal.coe_one, mul_one, one_pow, div_one] at bound
  have mass : smoothingMass 2 ⟨1, by norm_num⟩ window ≤ 5 / 16 := by
    change smoothingMass 2 1 window ≤ 5 / 16
    exact mass_cap
  exact bound.trans mass

theorem positive_window_gain : (law.stockLip stocks : ℝ) * window +
    law.sampleLip stocks * smoothingMass 2 1 window < 1 := by
  have stock : (law.stockLip stocks : ℝ) = 1 / 3 := by
    change (1 : ℝ) * 1 * (1 / 3) * 1 ^ (-(2 / 3) : ℝ) = 1 / 3
    norm_num
  have sample : (law.sampleLip stocks : ℝ) = 1 := by
    change (1 : ℝ) * 1 ^ (1 / 3 : ℝ) = 1
    norm_num
  rw [stock, sample, one_mul]
  have cap := mass_cap
  change (1 / 3 : ℝ) * (1 / 16) + smoothingMass 2 1 window < 1
  linarith

theorem saturated_histories_converge (position : AddCircle (1 : ℝ)) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (window : ℝ),
      |(discrete n position).rate t - reference.rate t| < ε ∧
      |(discrete n position).stock t - reference.stock t| < ε := by
  apply histories_converge_of_physical_self_kernel (fun n => deposited (n + 1) position)
    1 (by norm_num) (-2) (fun _ => rfl) (fun n => by simp [deposited]) position
    (fun _ => rfl) window law stocks (fun n => discrete n position) reference
    (fun n => discrete_admitted n position) continuum_saturated_admitted
    (fun _ => rfl) rfl (fun _ => 0) (fun _ => 0)
    (by intro n; simp [discrete, reference, continuumHistory])
    (by intro n t _; simp [discrete, reference, continuumHistory])
    tendsto_const_nhds tendsto_const_nhds ?_ positive
  simp only [NNReal.coe_one, mul_one, one_pow, div_one]
  change (law.stockLip stocks : ℝ) * window + law.sampleLip stocks * smoothingMass 2 1 window < 1
  exact positive_window_gain


private def admissionStocks : StockRange := ⟨⟨1 / 8, by norm_num⟩, 1, by norm_num⟩

private def equilibrium (n : ℕ) (position : AddCircle (1 : ℝ)) (_ : ℝ) : State (n + 1) Unit :=
  Sum.elim (fun _ => 1 / (deposited (n + 1) position).inverseVolume) (fun _ => 1)

private theorem equilibrium_sample (n : ℕ) (position : AddCircle (1 : ℝ)) (t : ℝ) :
    (deposited (n + 1) position).sample (equilibrium n position t) () = 1 := by
  simp only [Model.sample, equilibrium, Sum.elim_inl, ← Finset.sum_mul, Model.weight_sum, one_mul]
  field_simp [(deposited (n + 1) position).inverseVolume.property.ne']

private theorem equilibrium_rate (n : ℕ) (position : AddCircle (1 : ℝ)) (t : ℝ) :
    (deposited (n + 1) position).rate (equilibrium n position t) () = 0 := by
  rw [Model.rate, equilibrium_sample]
  simp [deposited]

theorem saturated_ode_solution (n : ℕ) (position : AddCircle (1 : ℝ)) (T t : ℝ) :
    HasDerivWithinAt (equilibrium n position)
      ((deposited (n + 1) position).rhs (equilibrium n position t)) (Icc 0 T) t := by
  have zero : (deposited (n + 1) position).rhs (equilibrium n position t) = 0 := by
    funext i
    cases i with
    | inl j =>
      simp only [Model.rhs, Fintype.sum_unique, equilibrium_rate n position t, mul_zero, add_zero, Pi.zero_apply]
      simp only [equilibrium, Sum.elim_inl, generator_apply]
      ring
    | inr i =>
      cases i
      simp only [Model.rhs, equilibrium_rate n position t, neg_zero, Pi.zero_apply]
  rw [zero]
  exact (hasDerivAt_const t _).hasDerivWithinAt

private theorem admission_stock_lip : (law.stockLip admissionStocks : ℝ) = 4 / 3 := by
  have inverse_power : (1 / 8 : ℝ) ^ (-(2 / 3) : ℝ) = 4 := by
    rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  change (1 : ℝ) * 1 * (1 / 3) * (1 / 8) ^ (-(2 / 3) : ℝ) = 4 / 3
  rw [inverse_power]
  norm_num

private theorem admission_sample_lip : (law.sampleLip admissionStocks : ℝ) = 1 := by
  change (1 : ℝ) * 1 ^ (1 / 3 : ℝ) = 1
  norm_num

private theorem admission_gain : (law.stockLip admissionStocks : ℝ) * window +
    law.sampleLip admissionStocks * smoothingMass 2 1 window < 1 := by
  rw [admission_stock_lip, admission_sample_lip, one_mul]
  have cap := mass_cap
  change (4 / 3 : ℝ) * (1 / 16) + smoothingMass 2 1 window < 1
  linarith

/-- The physical mesh family supplies actual ODE solutions and the normalized initial bath. -/
theorem saturated_solutions_converge (position : AddCircle (1 : ℝ)) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (window : ℝ),
      |(deposited (n + 1) position).rate (equilibrium n position t) () - reference.rate t| < ε ∧
      |equilibrium n position t (.inr ()) - reference.stock t| < ε := by
  apply solutions_converge_of_uniform_background (fun n => deposited (n + 1) position)
    1 (by norm_num) (-2) (fun _ => rfl) (fun n => by simp [deposited]) position (fun _ => rfl)
    window law admissionStocks 1 1 (fun _ => rfl) (fun _ _ => by simp [deposited, law])
    (fun n => equilibrium n position) (fun n t _ => saturated_ode_solution n position window t)
    (fun _ => rfl) (fun _ => 0) continuousOn_const continuum_saturated_admitted.equation
    (by norm_num [admissionStocks]) ?_ ?_ positive
  · change (1 / 16 : ℝ) * (1 * 1 ^ (1 / 3 : ℝ) * 1) < 1 - 1 / 8
    norm_num
  · simp only [NNReal.coe_one, mul_one, one_pow, div_one]
    change (law.stockLip admissionStocks : ℝ) * window + law.sampleLip admissionStocks * smoothingMass 2 1 window < 1
    exact admission_gain

theorem nonzero_solutions_converge (position : AddCircle (1 : ℝ)) :
    ∃ (reference : History window) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = 1 ∧ reference.background = (fun _ => 0) ∧
      reference.kernel = continuumSelfKernel 1 (-2) ⟨1, by norm_num⟩ ∧
      Admissible law admissionStocks reference ∧ reference.rate 0 = 1 ∧
      (∀ n, x n 0 = Sum.elim (fun _ => 0) (fun _ => 1)) ∧
      (∀ n t, t ∈ Icc 0 (window : ℝ) →
        HasDerivWithinAt (x n) ((deposited (n + 1) position).rhs (x n t)) (Icc 0 (window : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (window : ℝ),
        |(deposited (n + 1) position).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  have solutions := exists_refining_solutions_of_uniform_background (fun n => deposited (n + 1) position)
    1 (by norm_num) (-2) (fun _ => rfl) (fun n => by simp [deposited]) position (fun _ => rfl)
    window law admissionStocks 1 0 (fun _ => rfl) (fun _ _ => by simp [deposited, law])
    (by norm_num [admissionStocks]) ?_ ?_
  · obtain ⟨reference, x, stock, background, kernel, admitted, initial, equation, limit⟩ := solutions
    refine ⟨reference, x, stock, background, kernel, admitted, ?_, ?_, equation, limit⟩
    · have at_zero := admitted.equation 0 ⟨le_rfl, window.coe_nonneg⟩
      simpa [History.stock, History.sample, stock, background, Law.rate, law] using at_zero
    · simpa only [NNReal.coe_zero, zero_div] using initial
  · change (1 / 16 : ℝ) * (1 * 1 ^ (1 / 3 : ℝ) * 1) < 1 - 1 / 8
    norm_num
  · simp only [NNReal.coe_one, mul_one, one_pow, div_one]
    change (law.stockLip admissionStocks : ℝ) * window + law.sampleLip admissionStocks * smoothingMass 2 1 window < 1
    exact admission_gain

private def zeroWindowProblem : Problem 0 where
  law := law
  stocks := admissionStocks
  initialStock := 1
  initial_upper := by norm_num [admissionStocks]
  depletion := by norm_num [admissionStocks]
  background := ⟨fun _ => 0, continuous_const⟩
  background_nonnegative _ _ := le_rfl
  kernel := continuumSelfKernel 1 (-2) ⟨1, by norm_num⟩
  kernel_integrable := by simp
  kernel_nonnegative t ht := by
    have zero : t = 0 := le_antisymm ht.2 ht.1
    simp [zero, continuumSelfKernel_zero]
  kernelMass := 0
  kernel_mass := by simp
  gain := by simp

theorem zero_window_preserves_initial_rate : zeroWindowProblem.solution.rate 0 = 1 := by
  rw [zeroWindowProblem.solution_rate_zero]
  norm_num [zeroWindowProblem, Law.rate, law]

theorem constructed_solution_unique (h : History 0) (admitted : Admissible law admissionStocks h)
    (initial : h.initialStock = 1) (background : h.background 0 = 0)
    (kernel : h.kernel = continuumSelfKernel 1 (-2) ⟨1, by norm_num⟩) :
    h.rate 0 = zeroWindowProblem.solution.rate 0 := by
  apply zeroWindowProblem.solution_unique h admitted initial ?_ kernel 0 ⟨le_rfl, le_rfl⟩
  intro t ht
  have zero : t = 0 := le_antisymm ht.2 ht.1
  change h.background t = 0
  rw [zero]
  exact background

private def cosineProfile : FourierBackground.Profile where
  amplitude k := if k = 0 then 1 / 2 else if k = 1 then 1 / 4 else 0
  summable_norm := summable_of_ne_finset_zero (s := {0, 1}) (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2])

private theorem cosine_density (x : ℝ) :
    cosineProfile.density ⟨1, by norm_num⟩ x = 1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * x) := by
  rw [FourierBackground.Profile.density, tsum_eq_sum (s := {0, 1}) (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [cosineProfile, hk.1, hk.2])]
  norm_num [cosineProfile, phase, waveNumber, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  rw [show -(2 * (Real.pi : ℂ) * x * Complex.I) =
    (((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private theorem cosine_nonnegative (x : ℝ) :
    0 ≤ cosineProfile.density ⟨1, by norm_num⟩ x := by
  rw [cosine_density]
  nlinarith [Real.neg_one_le_cos (2 * Real.pi * x)]

/-- Coarse meshes retain aliases rather than silently discarding unresolved modes. -/
theorem cosine_one_cell_alias :
    cosineProfile.initialAmount ⟨1, by norm_num⟩ (0 : Fin 1) = 3 / 4 := by
  change (1 / (1 : ℝ)) * cosineProfile.nodes (0 : Fin 1) = _
  rw [cosineProfile.nodes_apply ⟨1, by norm_num⟩, cosine_density]
  norm_num

theorem cosine_two_cell_normalization :
    cosineProfile.initialAmount ⟨2, by norm_num⟩ (1 : Fin 2) = 1 / 8 := by
  change (1 / (2 : ℝ)) * cosineProfile.nodes (1 : Fin 2) = _
  rw [cosineProfile.nodes_apply ⟨1, by norm_num⟩, cosine_density]
  norm_num [meshSpacing]
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  norm_num

theorem nonuniform_solutions_converge (position : AddCircle (1 : ℝ)) :
    ∃ (reference : History window) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = 1 ∧
      reference.background = cosineProfile.background 1 (-2) ⟨1, by norm_num⟩
        (AddCircle.equivIco 1 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel 1 (-2) ⟨1, by norm_num⟩ ∧
      Admissible law admissionStocks reference ∧ 1 / 4 ≤ reference.rate 0 ∧
      (∀ n, x n 0 = Sum.elim (cosineProfile.initialAmount (deposited (n + 1) position).inverseVolume)
        (fun _ => 1)) ∧
      (∀ n t, t ∈ Icc 0 (window : ℝ) →
        HasDerivWithinAt (x n) ((deposited (n + 1) position).rhs (x n t)) (Icc 0 (window : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (window : ℝ),
        |(deposited (n + 1) position).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  have solutions := exists_refining_solutions_of_fourier_background (fun n => deposited (n + 1) position)
    1 (by norm_num) (-2) (fun _ => rfl) (fun n => by simp [deposited]) position (fun _ => rfl)
    window law admissionStocks 1 cosineProfile cosine_nonnegative
    (fun _ => rfl) (fun _ _ => by simp [deposited, law]) (by norm_num [admissionStocks]) ?_ ?_
  · obtain ⟨reference, x, stock, background, kernel, admitted, initial, equation, limit⟩ := solutions
    refine ⟨reference, x, stock, background, kernel, admitted, ?_, initial, equation, limit⟩
    have at_zero := admitted.equation 0 ⟨le_rfl, window.coe_nonneg⟩
    simp only [History.stock, intervalIntegral.integral_same, sub_zero, History.sample, add_zero,
      stock, background, FourierBackground.Profile.background_zero, cosine_density] at at_zero
    rw [at_zero]
    norm_num [Law.rate, law]
    have bound := Real.cos_le_one (2 * Real.pi * (AddCircle.equivIco 1 0 position : ℝ))
    have lower := le_max_left (1 - (1 / 2 + 1 / 4 * Real.cos
      (2 * Real.pi * (AddCircle.equivIco 1 0 position : ℝ)))) (0 : ℝ)
    linarith
  · change (1 / 16 : ℝ) * (1 * 1 ^ (1 / 3 : ℝ) * 1) < 1 - 1 / 8
    norm_num
  · simp only [NNReal.coe_one, mul_one, one_pow, div_one]
    change (law.stockLip admissionStocks : ℝ) * window + law.sampleLip admissionStocks * smoothingMass 2 1 window < 1
    exact admission_gain


theorem continued_window_gain : (law.stockLip admissionStocks : ℝ) * (1 / 8) +
    law.sampleLip admissionStocks * smoothingMass 2 1 (1 / 8) < 1 := by
  have root : Real.sqrt (1 / 8 : ℝ) ≤ 3 / 8 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    norm_num
  have pi_bound : Real.sqrt (Real.pi / 16) ≤ 1 / 2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    nlinarith [Real.pi_le_four]
  rw [admission_stock_lip, admission_sample_lip]
  unfold smoothingMass
  norm_num only [NNReal.coe_one, one_mul, mul_one, show (8 : ℝ) * 2 = 16 by norm_num]
  nlinarith [Real.sqrt_nonneg (Real.pi / 16), Real.sqrt_nonneg (1 / 8 : ℝ)]

/-- The continued physical solution extends beyond the corresponding single-window condition. -/
theorem combined_window_gain_fails : ¬ ((law.stockLip admissionStocks : ℝ) * (1 / 4) +
    law.sampleLip admissionStocks * smoothingMass 2 1 (1 / 4) < 1) := by
  have root : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  have pi_nonnegative : 0 ≤ Real.pi / 16 := by positivity
  have lower : 5 / 12 < Real.sqrt (Real.pi / 16) := by
    nlinarith [Real.sq_sqrt pi_nonnegative, Real.sqrt_nonneg (Real.pi / 16), Real.pi_gt_three]
  rw [admission_stock_lip, admission_sample_lip]
  unfold smoothingMass
  rw [root]
  norm_num only [NNReal.coe_one, one_mul, mul_one, show (8 : ℝ) * 2 = 16 by norm_num]
  linarith

theorem continued_nonuniform_solutions_converge (position : AddCircle (1 : ℝ)) :
    ∃ (reference : History (1 / 4)) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = 1 ∧
      reference.background = cosineProfile.background 1 (-2) ⟨1, by norm_num⟩
        (AddCircle.equivIco 1 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel 1 (-2) ⟨1, by norm_num⟩ ∧
      Admissible law admissionStocks reference ∧ 1 / 4 ≤ reference.rate 0 ∧
      (∀ n, x n 0 = Sum.elim (cosineProfile.initialAmount (deposited (n + 1) position).inverseVolume)
        (fun _ => 1)) ∧
      (∀ n t, t ∈ Icc 0 (1 / 4 : ℝ) →
        HasDerivWithinAt (x n) ((deposited (n + 1) position).rhs (x n t)) (Icc 0 (1 / 4 : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (1 / 4 : ℝ),
        |(deposited (n + 1) position).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  have solutions := exists_refining_continued_solutions_of_fourier_background (fun n => deposited (n + 1) position)
    1 (by norm_num) (-2) (fun _ => rfl) (fun n => by simp [deposited]) position (fun _ => rfl)
    (1 / 8) (1 / 8) law admissionStocks 1 cosineProfile cosine_nonnegative
    (fun _ => rfl) (fun _ _ => by simp [deposited, law]) (by norm_num [admissionStocks]) ?_ ?_ ?_
  · rw [show ((1 / 8 + 1 / 8 : ℝ≥0) : ℝ) = 1 / 4 by norm_num] at solutions
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num] at solutions
    obtain ⟨reference, x, stock, background, kernel, admitted, initial, equation, limit⟩ := solutions
    refine ⟨reference, x, stock, background, kernel, admitted, ?_, initial, equation, limit⟩
    have at_zero := admitted.equation 0 ⟨le_rfl, by norm_num⟩
    simp only [History.stock, intervalIntegral.integral_same, sub_zero, History.sample, add_zero,
      stock, background, FourierBackground.Profile.background_zero, cosine_density] at at_zero
    rw [at_zero]
    norm_num [Law.rate, law]
    have bound := Real.cos_le_one (2 * Real.pi * (AddCircle.equivIco 1 0 position : ℝ))
    have lower := le_max_left (1 - (1 / 2 + 1 / 4 * Real.cos
      (2 * Real.pi * (AddCircle.equivIco 1 0 position : ℝ)))) (0 : ℝ)
    linarith
  · change ((1 / 8 : ℝ) + 1 / 8) * (1 * 1 ^ (1 / 3 : ℝ) * 1) < 1 - 1 / 8
    norm_num
  · simp only [NNReal.coe_one, mul_one, one_pow, div_one, NNReal.coe_div, NNReal.coe_ofNat]
    exact continued_window_gain
  · simp only [NNReal.coe_one, mul_one, one_pow, div_one, NNReal.coe_div, NNReal.coe_ofNat]
    exact continued_window_gain

private def eighth : Window law admissionStocks where
  duration := 1 / 8
  kernelMass := ⟨smoothingMass 2 1 (1 / 8), smoothingMass_nonnegative _ _ (by norm_num)⟩
  gain := by
    change (law.stockLip admissionStocks : ℝ) * ((1 / 8 : ℝ≥0) : ℝ) +
      law.sampleLip admissionStocks * smoothingMass 2 1 (1 / 8) < 1
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using continued_window_gain

private def sixteenth : Window law admissionStocks :=
  ⟨window, ⟨smoothingMass 2 1 window, smoothingMass_nonnegative _ _ window.coe_nonneg⟩, admission_gain⟩

private def zeroStep : Window law admissionStocks := ⟨0, 0, by simp⟩

private def schedule : List (Window law admissionStocks) := [eighth, zeroStep, eighth, sixteenth]

theorem schedule_duration : Window.endTime 0 schedule = 5 / 16 := by
  norm_num [Window.endTime, schedule, eighth, zeroStep, sixteenth, window]

theorem partitioned_combined_gain_fails : ¬ ((law.stockLip admissionStocks : ℝ) * (5 / 16) +
    law.sampleLip admissionStocks * smoothingMass 2 1 (5 / 16) < 1) := by
  intro gain
  apply combined_window_gain_fails
  have duration : (1 / 4 : ℝ) ≤ 5 / 16 := by norm_num
  exact (add_le_add (mul_le_mul_of_nonneg_left duration (law.stockLip admissionStocks).coe_nonneg)
    (mul_le_mul_of_nonneg_left (smoothingMass_mono 2 1 duration)
      (law.sampleLip admissionStocks).coe_nonneg)).trans_lt gain

theorem partitioned_nonuniform_solutions_converge (position : AddCircle (1 : ℝ)) :
    ∃ (reference : History (5 / 16)) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = 1 ∧
      reference.background = cosineProfile.background 1 (-2) ⟨1, by norm_num⟩
        (AddCircle.equivIco 1 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel 1 (-2) ⟨1, by norm_num⟩ ∧
      Admissible law admissionStocks reference ∧ 1 / 4 ≤ reference.rate 0 ∧
      (∀ n, x n 0 = Sum.elim (cosineProfile.initialAmount (deposited (n + 1) position).inverseVolume)
        (fun _ => 1)) ∧
      (∀ n t, t ∈ Icc 0 (5 / 16 : ℝ) →
        HasDerivWithinAt (x n) ((deposited (n + 1) position).rhs (x n t)) (Icc 0 (5 / 16 : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (5 / 16 : ℝ),
        |(deposited (n + 1) position).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  have solutions := exists_refining_partitioned_solutions_of_fourier_background (fun n => deposited (n + 1) position)
    1 (by norm_num) (-2) (fun _ => rfl) (fun n => by simp [deposited]) position (fun _ => rfl)
    law admissionStocks schedule 1 cosineProfile cosine_nonnegative
    (fun _ => rfl) (fun _ _ => by simp [deposited, law]) (by norm_num [admissionStocks]) ?_ ?_
  · rw [schedule_duration] at solutions
    norm_num only [NNReal.coe_div, NNReal.coe_ofNat] at solutions
    obtain ⟨reference, x, stock, background, kernel, admitted, initial, equation, limit⟩ := solutions
    refine ⟨reference, x, stock, background, kernel, admitted, ?_, initial, equation, limit⟩
    have at_zero := admitted.equation 0 ⟨le_rfl, by norm_num⟩
    simp only [History.stock, intervalIntegral.integral_same, sub_zero, History.sample, add_zero,
      stock, background, FourierBackground.Profile.background_zero, cosine_density] at at_zero
    rw [at_zero]
    norm_num [Law.rate, law]
    have bound := Real.cos_le_one (2 * Real.pi * (AddCircle.equivIco 1 0 position : ℝ))
    have lower := le_max_left (1 - (1 / 2 + 1 / 4 * Real.cos
      (2 * Real.pi * (AddCircle.equivIco 1 0 position : ℝ)))) (0 : ℝ)
    linarith
  · rw [schedule_duration]
    change (5 / 16 : ℝ) * (1 * 1 ^ (1 / 3 : ℝ) * 1) < 1 - 1 / 8
    norm_num
  · intro w hw
    simp only [schedule, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;>
      dsimp only [eighth, zeroStep, sixteenth]
    all_goals simp only [NNReal.coe_one, mul_one, one_pow, div_one, NNReal.coe_zero, smoothingMass_zero]
    all_goals exact le_rfl

theorem empty_schedule_initial_state (position : AddCircle (1 : ℝ)) :
    ∃ (reference : History 0) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = 1 ∧ Admissible law admissionStocks reference ∧
      (∀ n, x n 0 = Sum.elim (cosineProfile.initialAmount (deposited (n + 1) position).inverseVolume)
        (fun _ => 1)) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        |(deposited (n + 1) position).rate (x n 0) () - reference.rate 0| < ε ∧
        |x n 0 (.inr ()) - reference.stock 0| < ε := by
  have solutions := exists_refining_partitioned_solutions_of_fourier_background (fun n => deposited (n + 1) position)
    1 (by norm_num) (-2) (fun _ => rfl) (fun n => by simp [deposited]) position (fun _ => rfl)
    law admissionStocks [] 1 cosineProfile cosine_nonnegative
    (fun _ => rfl) (fun _ _ => by simp [deposited, law]) (by norm_num [admissionStocks])
    (by norm_num [Window.endTime, admissionStocks]) (by simp)
  obtain ⟨reference, x, stock, background, kernel, admitted, initial, equation, limit⟩ := solutions
  refine ⟨reference, x, stock, admitted, initial, ?_⟩
  intro ε positive
  filter_upwards [limit ε positive] with n hn
  exact hn 0 ⟨le_rfl, le_rfl⟩

theorem half_horizon_gain_fails : ¬ ((law.stockLip admissionStocks : ℝ) * (1 / 2) +
    law.sampleLip admissionStocks * smoothingMass 2 1 (1 / 2) < 1) := by
  intro gain
  apply combined_window_gain_fails
  have duration : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  exact (add_le_add (mul_le_mul_of_nonneg_left duration (law.stockLip admissionStocks).coe_nonneg)
    (mul_le_mul_of_nonneg_left (smoothingMass_mono 2 1 duration)
      (law.sampleLip admissionStocks).coe_nonneg)).trans_lt gain

/-- The same nonuniform physical family reaches every horizon admitted by the total stock budget. -/
theorem horizon_nonuniform_solutions_converge (position : AddCircle (1 : ℝ))
    (T : ℝ≥0) (budget : (T : ℝ) < 7 / 8) :
    ∃ (reference : History T) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = 1 ∧
      reference.background = cosineProfile.background 1 (-2) ⟨1, by norm_num⟩
        (AddCircle.equivIco 1 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel 1 (-2) ⟨1, by norm_num⟩ ∧
      Admissible law admissionStocks reference ∧ 1 / 4 ≤ reference.rate 0 ∧
      (∀ n, x n 0 = Sum.elim (cosineProfile.initialAmount (deposited (n + 1) position).inverseVolume)
        (fun _ => 1)) ∧
      (∀ n t, t ∈ Icc 0 (T : ℝ) →
        HasDerivWithinAt (x n) ((deposited (n + 1) position).rhs (x n t)) (Icc 0 (T : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
        |(deposited (n + 1) position).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  have solutions := exists_refining_horizon_solutions_of_fourier_background (fun n => deposited (n + 1) position)
    1 (by norm_num) (-2) (fun _ => rfl) (fun n => by simp [deposited]) position (fun _ => rfl)
    T law admissionStocks 1 cosineProfile cosine_nonnegative
    (fun _ => rfl) (fun _ _ => by simp [deposited, law]) (by norm_num [admissionStocks]) ?_
  · obtain ⟨reference, x, stock, background, kernel, admitted, initial, equation, limit⟩ := solutions
    refine ⟨reference, x, stock, background, kernel, admitted, ?_, initial, equation, limit⟩
    have at_zero := admitted.equation 0 ⟨le_rfl, T.coe_nonneg⟩
    simp only [History.stock, intervalIntegral.integral_same, sub_zero, History.sample, add_zero,
      stock, background, FourierBackground.Profile.background_zero, cosine_density] at at_zero
    rw [at_zero]
    norm_num [Law.rate, law]
    have bound := Real.cos_le_one (2 * Real.pi * (AddCircle.equivIco 1 0 position : ℝ))
    have lower := le_max_left (1 - (1 / 2 + 1 / 4 * Real.cos
      (2 * Real.pi * (AddCircle.equivIco 1 0 position : ℝ)))) (0 : ℝ)
    linarith
  · change (T : ℝ) * (1 * 1 ^ (1 / 3 : ℝ) * 1) < 1 - 1 / 8
    norm_num at *
    exact budget

theorem half_horizon_nonuniform_solutions_converge (position : AddCircle (1 : ℝ)) :
    ∃ (reference : History (1 / 2)) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = 1 ∧
      reference.background = cosineProfile.background 1 (-2) ⟨1, by norm_num⟩
        (AddCircle.equivIco 1 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel 1 (-2) ⟨1, by norm_num⟩ ∧
      Admissible law admissionStocks reference ∧ 1 / 4 ≤ reference.rate 0 ∧
      (∀ n, x n 0 = Sum.elim (cosineProfile.initialAmount (deposited (n + 1) position).inverseVolume)
        (fun _ => 1)) ∧
      (∀ n t, t ∈ Icc 0 (1 / 2 : ℝ) →
        HasDerivWithinAt (x n) ((deposited (n + 1) position).rhs (x n t)) (Icc 0 (1 / 2 : ℝ)) t) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (1 / 2 : ℝ),
        |(deposited (n + 1) position).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε := by
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
    horizon_nonuniform_solutions_converge position (1 / 2) (by norm_num)

theorem horizon_nonuniform_observations_converge (position : AddCircle (1 : ℝ))
    (T : ℝ≥0) (budget : (T : ℝ) < 7 / 8) :
    ∃ (reference : History T) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = 1 ∧
      reference.background = cosineProfile.background 1 (-2) ⟨1, by norm_num⟩
        (AddCircle.equivIco 1 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel 1 (-2) ⟨1, by norm_num⟩ ∧
      Admissible law admissionStocks reference ∧ 1 / 4 ≤ reference.rate 0 ∧
      (∀ n, x n 0 = Sum.elim (cosineProfile.initialAmount (deposited (n + 1) position).inverseVolume)
        (fun _ => 1)) ∧
      (∀ n t, t ∈ Icc 0 (T : ℝ) →
        HasDerivWithinAt (x n) ((deposited (n + 1) position).rhs (x n t)) (Icc 0 (T : ℝ)) t) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
        |(deposited (n + 1) position).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε) ∧
      ∀ k : ℤ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (T : ℝ),
        ‖coefficient (frequency (k : Fin (n + 1))) (fun j => x n t (.inl j)) -
          fieldCoefficient 1 (-2) ⟨1, by norm_num⟩ (AddCircle.equivIco 1 0 position : ℝ) k
            (cosineProfile.observedAmplitude k) reference.rate t‖ < ε := by
  have solutions := exists_observed_horizon_solutions_of_fourier_background (fun n => deposited (n + 1) position)
    1 (by norm_num) (-2) (fun _ => rfl) (fun n => by simp [deposited]) position (fun _ => rfl)
    T law admissionStocks 1 cosineProfile cosine_nonnegative
    (fun _ => rfl) (fun _ _ => by simp [deposited, law]) (by norm_num [admissionStocks]) ?_
  · obtain ⟨reference, x, stock, background, kernel, admitted, initial, equation, limit, observation⟩ := solutions
    refine ⟨reference, x, stock, background, kernel, admitted, ?_, initial, equation, limit, ?_⟩
    · have at_zero := admitted.equation 0 ⟨le_rfl, T.coe_nonneg⟩
      simp only [History.stock, intervalIntegral.integral_same, sub_zero, History.sample, add_zero,
        stock, background, FourierBackground.Profile.background_zero, cosine_density] at at_zero
      rw [at_zero]
      norm_num [Law.rate, law]
      have bound := Real.cos_le_one (2 * Real.pi * (AddCircle.equivIco 1 0 position : ℝ))
      have lower := le_max_left (1 - (1 / 2 + 1 / 4 * Real.cos
        (2 * Real.pi * (AddCircle.equivIco 1 0 position : ℝ)))) (0 : ℝ)
      linarith
    · simpa only [Complex.ofReal_one, one_mul] using observation
  · change (T : ℝ) * (1 * 1 ^ (1 / 3 : ℝ) * 1) < 1 - 1 / 8
    norm_num at *
    exact budget

theorem cosine_observed_modes :
    cosineProfile.observedAmplitude 0 = 1 / 2 ∧
    cosineProfile.observedAmplitude 1 = 1 / 8 ∧
    cosineProfile.observedAmplitude (-1) = 1 / 8 := by
  norm_num [FourierBackground.Profile.observedAmplitude, cosineProfile]

private def complexProfile : FourierBackground.Profile where
  amplitude k := if k = 1 then 1 + Complex.I else 0
  summable_norm := summable_of_ne_finset_zero (s := {1}) (by
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [hk])

theorem complex_observed_modes :
    complexProfile.observedAmplitude 1 = (1 + Complex.I) / 2 ∧
    complexProfile.observedAmplitude (-1) = (1 - Complex.I) / 2 := by
  norm_num [FourierBackground.Profile.observedAmplitude, complexProfile, Complex.star_def,
    map_add, sub_eq_add_neg]

theorem two_cell_mode_alias (a : ℂ) :
    (1 / 2 : ℂ) * coefficient (frequency (1 : Fin 2)) (mode (frequency (1 : Fin 2)) a) = a.re := by
  have same : frequency (1 : Fin 2) = -frequency (1 : Fin 2) := by
    rw [← frequency_neg]
    rfl
  have projection := coefficient_mode (frequency (1 : Fin 2)) (frequency (1 : Fin 2)) a
  rw [if_pos rfl, if_pos same] at projection
  simpa only [Nat.cast_ofNat, Complex.re_eq_add_conj, Complex.star_def] using projection

theorem half_horizon_nonuniform_observations (position : AddCircle (1 : ℝ)) :
    ∃ (reference : History (1 / 2)) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      1 / 4 ≤ reference.rate 0 ∧
      (∀ n t, t ∈ Icc 0 (1 / 2 : ℝ) →
        HasDerivWithinAt (x n) ((deposited (n + 1) position).rhs (x n t)) (Icc 0 (1 / 2 : ℝ)) t) ∧
      ∀ k : ℤ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (1 / 2 : ℝ),
        ‖coefficient (frequency (k : Fin (n + 1))) (fun j => x n t (.inl j)) -
          fieldCoefficient 1 (-2) ⟨1, by norm_num⟩ (AddCircle.equivIco 1 0 position : ℝ) k
            (cosineProfile.observedAmplitude k) reference.rate t‖ < ε := by
  obtain ⟨reference, x, _, _, _, _, positive, _, equation, _, observation⟩ :=
    horizon_nonuniform_observations_converge position (1 / 2) (by norm_num)
  exact ⟨reference, x, positive, equation, observation⟩

theorem zero_horizon_nonuniform_observations (position : AddCircle (1 : ℝ)) :
    ∃ x : ∀ n : ℕ, ℝ → State (n + 1) Unit,
      (∀ n, x n 0 = Sum.elim (cosineProfile.initialAmount (deposited (n + 1) position).inverseVolume)
        (fun _ => 1)) ∧
      ∀ k : ℤ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        ‖coefficient (frequency (k : Fin (n + 1))) (fun j => x n 0 (.inl j)) -
          cosineProfile.observedAmplitude k‖ < ε := by
  obtain ⟨reference, x, _, _, _, _, _, initial, _, _, observation⟩ :=
    horizon_nonuniform_observations_converge position 0 (by norm_num)
  refine ⟨x, initial, ?_⟩
  intro k ε positive
  filter_upwards [observation k ε positive] with n hn
  simpa only [fieldCoefficient_zero] using hn 0 ⟨le_rfl, le_rfl⟩

private def sineProfile : FourierBackground.Profile where
  amplitude k := if k = 0 then 1 / 2 else if k = 1 then Complex.I / 4 else 0
  summable_norm := summable_of_ne_finset_zero (s := {0, 1}) (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2])

private theorem sine_density (x : ℝ) :
    sineProfile.density ⟨2, by norm_num⟩ x =
      1 / 2 + (Complex.I / 4 * phase ⟨2, by norm_num⟩ 1 x).re := by
  have zero : phase ⟨2, by norm_num⟩ 0 x = 1 := by simp [phase, waveNumber]
  rw [FourierBackground.Profile.density, tsum_eq_sum (s := {0, 1}) (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [sineProfile, hk.1, hk.2])]
  norm_num [sineProfile, zero]

private theorem sine_density_bounds (x : ℝ) :
    1 / 4 ≤ sineProfile.density ⟨2, by norm_num⟩ x ∧
      sineProfile.density ⟨2, by norm_num⟩ x ≤ 3 / 4 := by
  rw [sine_density]
  have bound := Complex.abs_re_le_norm (Complex.I / 4 * phase ⟨2, by norm_num⟩ 1 x)
  norm_num [norm_mul, norm_div, phase_norm] at bound
  norm_num [Complex.mul_re]
  constructor <;> linarith [(abs_le.mp bound).1, (abs_le.mp bound).2]

local instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

private def doubleLengthModel (cells : ℕ) [NeZero cells]
    (position : AddCircle (2 : ℝ)) : Model cells Unit where
  transport := coefficients 1 (-2) (meshSpacing cells ⟨2, by norm_num⟩)
  weight j _ := deposit (0 : HybridModel.Field cells) ⟨position, 1⟩ j
  weight_nonneg _ _ := deposit_nonnegative _ _ (fun _ => le_rfl) (by norm_num) _
  weight_sum _ := by simpa using deposit_mass (0 : HybridModel.Field cells) ⟨position, 1⟩
  inverseVolume := ⟨cells / 2, div_pos (Nat.cast_pos.mpr (NeZero.pos cells)) (by norm_num)⟩
  saturation := 1
  conductance _ s := s ^ (1 / 3 : ℝ)

/-- Length two exposes amount normalization; the sine mode retains a nonzero imaginary coefficient. -/
theorem double_length_sine_observations (position : AddCircle (2 : ℝ)) :
    ∃ (reference : History (1 / 2)) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = 1 ∧
      reference.background = sineProfile.background 1 (-2) ⟨2, by norm_num⟩
        (AddCircle.equivIco 2 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel 1 (-2) ⟨2, by norm_num⟩ ∧
      Admissible law admissionStocks reference ∧ 1 / 4 ≤ reference.rate 0 ∧
      (∀ n, x n 0 = Sum.elim (sineProfile.initialAmount (doubleLengthModel (n + 1) position).inverseVolume)
        (fun _ => 1)) ∧
      (∀ n t, t ∈ Icc 0 (1 / 2 : ℝ) →
        HasDerivWithinAt (x n) ((doubleLengthModel (n + 1) position).rhs (x n t)) (Icc 0 (1 / 2 : ℝ)) t) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (1 / 2 : ℝ),
        |(doubleLengthModel (n + 1) position).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (1 / 2 : ℝ),
        ‖coefficient (frequency (1 : Fin (n + 1))) (fun j => x n t (.inl j)) -
          fieldCoefficient 1 (-2) ⟨2, by norm_num⟩ (AddCircle.equivIco 2 0 position : ℝ) 1
            (Complex.I / 4) reference.rate t‖ < ε := by
  have solutions := exists_observed_horizon_solutions_of_fourier_background
    (fun n => doubleLengthModel (n + 1) position) 1 (by norm_num) (-2)
    (fun _ => rfl) (fun _ => rfl) position (fun _ => rfl) (1 / 2) law admissionStocks 1 sineProfile
    (fun x => (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (sine_density_bounds x).1)
    (fun _ => rfl) (fun _ _ => by simp [doubleLengthModel, law])
    (by norm_num [admissionStocks]) (by
      change (1 / 2 : ℝ) * (1 * 1 ^ (1 / 3 : ℝ) * 1) < 1 - 1 / 8
      norm_num)
  obtain ⟨reference, x, stock, background, kernel, admitted, initial, equation, limit, observation⟩ := solutions
  refine ⟨reference, x, stock, background, kernel, admitted, ?_, initial, equation, limit, ?_⟩
  · have at_zero := admitted.equation 0 ⟨le_rfl, by norm_num⟩
    simp only [History.stock, intervalIntegral.integral_same, sub_zero, History.sample, add_zero,
      stock, background, FourierBackground.Profile.background_zero] at at_zero
    rw [at_zero]
    norm_num [Law.rate, law]
    have upper := (sine_density_bounds (AddCircle.equivIco 2 0 position : ℝ)).2
    have lower := le_max_left (1 - sineProfile.density ⟨2, by norm_num⟩
      (AddCircle.equivIco 2 0 position : ℝ)) (0 : ℝ)
    linarith
  · have amplitude : (2 : ℂ) * sineProfile.observedAmplitude 1 = Complex.I / 4 := by
      norm_num [FourierBackground.Profile.observedAmplitude, sineProfile]
      ring
    have one (n : ℕ) : frequency ((1 : ℤ) : Fin (n + 1)) = frequency (1 : Fin (n + 1)) := rfl
    simpa only [Complex.ofReal_ofNat, amplitude, one, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] using observation 1

/-- A positive-rate trajectory admits every fixed summable probe, with the same witnesses. -/
theorem double_length_sine_probes (position : AddCircle (2 : ℝ)) :
    ∃ (reference : History (1 / 2)) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit),
      reference.initialStock = 1 ∧
      reference.background = sineProfile.background 1 (-2) ⟨2, by norm_num⟩
        (AddCircle.equivIco 2 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel 1 (-2) ⟨2, by norm_num⟩ ∧
      Admissible law admissionStocks reference ∧ 1 / 4 ≤ reference.rate 0 ∧
      (∀ n, x n 0 = Sum.elim (sineProfile.initialAmount (doubleLengthModel (n + 1) position).inverseVolume)
        (fun _ => 1)) ∧
      (∀ n t, t ∈ Icc 0 (1 / 2 : ℝ) →
        HasDerivWithinAt (x n) ((doubleLengthModel (n + 1) position).rhs (x n t)) (Icc 0 (1 / 2 : ℝ)) t) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (1 / 2 : ℝ),
        |(doubleLengthModel (n + 1) position).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε) ∧
      ∀ probe : FourierBackground.Profile, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        ∀ t ∈ Icc 0 (1 / 2 : ℝ),
        |FieldSampling.sample probe.nodes (fun j => x n t (.inl j)) -
          probe.observe (fun k => fieldCoefficient 1 (-2) ⟨2, by norm_num⟩
            (AddCircle.equivIco 2 0 position : ℝ) k
            ((2 : ℂ) * sineProfile.observedAmplitude k) reference.rate t)| < ε := by
  have solutions := exists_probe_observed_horizon_solutions_of_fourier_background
    (fun n => doubleLengthModel (n + 1) position) 1 (by norm_num) (-2)
    (fun _ => rfl) (fun _ => rfl) position (fun _ => rfl) (1 / 2) law admissionStocks 1 sineProfile
    (fun x => (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (sine_density_bounds x).1)
    (fun _ => rfl) (fun _ _ => by simp [doubleLengthModel, law])
    (by norm_num [admissionStocks]) (by
      change (1 / 2 : ℝ) * (1 * 1 ^ (1 / 3 : ℝ) * 1) < 1 - 1 / 8
      norm_num)
  obtain ⟨reference, x, stock, background, kernel, admitted, initial, equation, limit, observation⟩ := solutions
  refine ⟨reference, x, stock, background, kernel, admitted, ?_, initial, equation, limit, ?_⟩
  · have at_zero := admitted.equation 0 ⟨le_rfl, by norm_num⟩
    simp only [History.stock, intervalIntegral.integral_same, sub_zero, History.sample, add_zero,
      stock, background, FourierBackground.Profile.background_zero] at at_zero
    rw [at_zero]
    norm_num [Law.rate, law]
    have upper := (sine_density_bounds (AddCircle.equivIco 2 0 position : ℝ)).2
    have lower := le_max_left (1 - sineProfile.density ⟨2, by norm_num⟩
      (AddCircle.equivIco 2 0 position : ℝ)) (0 : ℝ)
    linarith
  · simpa only [Complex.ofReal_ofNat, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using observation

/-- The same positive-rate family converges to spatial integrals with its full inventory. -/
theorem double_length_sine_integrals (position : AddCircle (2 : ℝ)) :
    ∃ (reference : History (1 / 2)) (x : ∀ n : ℕ, ℝ → State (n + 1) Unit)
      (field : Icc (0 : ℝ) (1 / 2 : ℝ) → FourierBackground.Profile),
      reference.initialStock = 1 ∧
      reference.background = sineProfile.background 1 (-2) ⟨2, by norm_num⟩
        (AddCircle.equivIco 2 0 position : ℝ) ∧
      reference.kernel = continuumSelfKernel 1 (-2) ⟨2, by norm_num⟩ ∧
      Admissible law admissionStocks reference ∧ 1 / 4 ≤ reference.rate 0 ∧
      (∀ n, x n 0 = Sum.elim (sineProfile.initialAmount (doubleLengthModel (n + 1) position).inverseVolume)
        (fun _ => 1)) ∧
      (∀ n t, t ∈ Icc 0 (1 / 2 : ℝ) →
        HasDerivWithinAt (x n) ((doubleLengthModel (n + 1) position).rhs (x n t)) (Icc 0 (1 / 2 : ℝ)) t) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 (1 / 2 : ℝ),
        |(doubleLengthModel (n + 1) position).rate (x n t) () - reference.rate t| < ε ∧
        |x n t (.inr ()) - reference.stock t| < ε) ∧
      (∀ z, (field ⟨0, by norm_num⟩).density ⟨2, by norm_num⟩ z = sineProfile.density ⟨2, by norm_num⟩ z) ∧
      (∀ t : Icc (0 : ℝ) (1 / 2 : ℝ),
        (∫ z in 0..(2 : ℝ), (field t).density ⟨2, by norm_num⟩ z) + reference.stock t = 2) ∧
      (∀ t : Icc (0 : ℝ) (1 / 2 : ℝ),
        (field t).density ⟨2, by norm_num⟩ (AddCircle.equivIco 2 0 position : ℝ) = reference.sample t ∧
        reference.rate t = law.rate (reference.stock t)
          ((field t).density ⟨2, by norm_num⟩ (AddCircle.equivIco 2 0 position : ℝ))) ∧
      FourierBackground.WeakBalance 1 (-2) ⟨2, by norm_num⟩ (AddCircle.equivIco 2 0 position : ℝ)
        (1 / 2) reference.rate field ∧
      Continuous (fun z : Icc (0 : ℝ) (1 / 2 : ℝ) × ℝ => (field z.1).density ⟨2, by norm_num⟩ z.2) ∧
      (∀ t : Icc (0 : ℝ) (1 / 2 : ℝ), ∀ z, 0 ≤ (field t).density ⟨2, by norm_num⟩ z) ∧
      (∀ probe : FourierBackground.Profile, (∀ z, 0 ≤ probe.density ⟨2, by norm_num⟩ z) →
        ∀ t : Icc (0 : ℝ) (1 / 2 : ℝ),
          0 ≤ ∫ z in 0..(2 : ℝ), probe.density ⟨2, by norm_num⟩ z * (field t).density ⟨2, by norm_num⟩ z) ∧
      ∀ probe : FourierBackground.Profile, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        ∀ t : Icc (0 : ℝ) (1 / 2 : ℝ),
        |FieldSampling.sample probe.nodes (fun j => x n t (.inl j)) -
          ∫ z in 0..(2 : ℝ), probe.density ⟨2, by norm_num⟩ z * (field t).density ⟨2, by norm_num⟩ z| < ε := by
  have solutions := exists_integral_observed_horizon_solutions_of_fourier_background
    (fun n => doubleLengthModel (n + 1) position) 1 (by norm_num) (-2)
    (fun _ => rfl) (fun _ => rfl) position (fun _ => rfl) (1 / 2) law admissionStocks 1 sineProfile
    (fun x => (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (sine_density_bounds x).1)
    (fun _ => rfl) (fun _ _ => by simp [doubleLengthModel, law])
    (by norm_num [admissionStocks]) (by
      change (1 / 2 : ℝ) * (1 * 1 ^ (1 / 3 : ℝ) * 1) < 1 - 1 / 8
      norm_num)
  obtain ⟨reference, x, field, stock, background, kernel, admitted, initial, equation, limit, _, initial_field, inventory, feedback, weak, continuous, nonnegative, positive, observation⟩ := solutions
  refine ⟨reference, x, field, stock, background, kernel, admitted, ?_, initial, equation, limit, initial_field, ?_, feedback, weak, continuous, nonnegative, positive, ?_⟩
  · have at_zero := admitted.equation 0 ⟨le_rfl, by norm_num⟩
    simp only [History.stock, intervalIntegral.integral_same, sub_zero, History.sample, add_zero,
      stock, background, FourierBackground.Profile.background_zero] at at_zero
    rw [at_zero]
    norm_num [Law.rate, law]
    have upper := (sine_density_bounds (AddCircle.equivIco 2 0 position : ℝ)).2
    have lower := le_max_left (1 - sineProfile.density ⟨2, by norm_num⟩
      (AddCircle.equivIco 2 0 position : ℝ)) (0 : ℝ)
    linarith
  · intro t
    have identity := inventory t
    rw [sineProfile.density_integral] at identity
    norm_num [sineProfile] at identity
    exact identity
  · simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using observation

end
end Navier.Semantics.VolterraSpatialExamples


/-- info: 'Navier.Semantics.VolterraSpatialExamples.zero_duration_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.zero_duration_error

/-- info: 'Navier.Semantics.VolterraSpatialExamples.reverse_drift_integrated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.reverse_drift_integrated

/-- info: 'Navier.Semantics.VolterraSpatialExamples.continuum_saturated_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.continuum_saturated_admitted

/-- info: 'Navier.Semantics.VolterraSpatialExamples.reverse_drift_short_lag_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.reverse_drift_short_lag_mass

/-- info: 'Navier.Semantics.VolterraSpatialExamples.positive_window_gain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.positive_window_gain

/-- info: 'Navier.Semantics.VolterraSpatialExamples.saturated_histories_converge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.saturated_histories_converge


/-- info: 'Navier.Semantics.VolterraSpatialExamples.saturated_ode_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.saturated_ode_solution

/-- info: 'Navier.Semantics.VolterraSpatialExamples.saturated_solutions_converge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.saturated_solutions_converge

/-- info: 'Navier.Semantics.VolterraSpatialExamples.nonzero_solutions_converge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.nonzero_solutions_converge

/-- info: 'Navier.Semantics.VolterraSpatialExamples.zero_window_preserves_initial_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.zero_window_preserves_initial_rate

/-- info: 'Navier.Semantics.VolterraSpatialExamples.constructed_solution_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.constructed_solution_unique

/-- info: 'Navier.Semantics.VolterraSpatialExamples.cosine_one_cell_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.cosine_one_cell_alias

/-- info: 'Navier.Semantics.VolterraSpatialExamples.cosine_two_cell_normalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.cosine_two_cell_normalization

/-- info: 'Navier.Semantics.VolterraSpatialExamples.nonuniform_solutions_converge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.nonuniform_solutions_converge

/-- info: 'Navier.Semantics.VolterraSpatialExamples.continued_window_gain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.continued_window_gain

/-- info: 'Navier.Semantics.VolterraSpatialExamples.combined_window_gain_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.combined_window_gain_fails

/-- info: 'Navier.Semantics.VolterraSpatialExamples.continued_nonuniform_solutions_converge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.continued_nonuniform_solutions_converge

/-- info: 'Navier.Semantics.VolterraSpatialExamples.schedule_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.schedule_duration

/-- info: 'Navier.Semantics.VolterraSpatialExamples.partitioned_combined_gain_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.partitioned_combined_gain_fails

/-- info: 'Navier.Semantics.VolterraSpatialExamples.partitioned_nonuniform_solutions_converge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.partitioned_nonuniform_solutions_converge

/-- info: 'Navier.Semantics.VolterraSpatialExamples.empty_schedule_initial_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.empty_schedule_initial_state

/-- info: 'Navier.Semantics.VolterraSpatialExamples.half_horizon_gain_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.half_horizon_gain_fails

/-- info: 'Navier.Semantics.VolterraSpatialExamples.horizon_nonuniform_solutions_converge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.horizon_nonuniform_solutions_converge

/-- info: 'Navier.Semantics.VolterraSpatialExamples.half_horizon_nonuniform_solutions_converge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.half_horizon_nonuniform_solutions_converge

/-- info: 'Navier.Semantics.VolterraSpatialExamples.horizon_nonuniform_observations_converge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.horizon_nonuniform_observations_converge

/-- info: 'Navier.Semantics.VolterraSpatialExamples.cosine_observed_modes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.cosine_observed_modes

/-- info: 'Navier.Semantics.VolterraSpatialExamples.complex_observed_modes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.complex_observed_modes

/-- info: 'Navier.Semantics.VolterraSpatialExamples.two_cell_mode_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.two_cell_mode_alias

/-- info: 'Navier.Semantics.VolterraSpatialExamples.half_horizon_nonuniform_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.half_horizon_nonuniform_observations

/-- info: 'Navier.Semantics.VolterraSpatialExamples.zero_horizon_nonuniform_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.zero_horizon_nonuniform_observations

/-- info: 'Navier.Semantics.VolterraSpatialExamples.double_length_sine_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.double_length_sine_observations

/-- info: 'Navier.Semantics.VolterraSpatialExamples.double_length_sine_probes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.double_length_sine_probes

/-- info: 'Navier.Semantics.VolterraSpatialExamples.double_length_sine_integrals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraSpatialExamples.double_length_sine_integrals
