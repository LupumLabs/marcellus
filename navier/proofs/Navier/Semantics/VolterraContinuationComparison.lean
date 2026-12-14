import Navier.Semantics.VolterraContinuation

/-! Quantitative refinement across a restart with retained emissions. -/

namespace Navier.Semantics.VolterraDiffusion

open Filter Set MeasureTheory DissolutionKinetics VolterraComparison
open scoped NNReal Topology

noncomputable section

/-- The denominator is positive by the local contraction condition. -/
def rateError (law : Law) (stocks : StockRange) (T mass : ℝ≥0)
    (gain : (law.stockLip stocks : ℝ) * T + law.sampleLip stocks * mass < 1)
    (initial background kernel : ℝ≥0) : ℝ≥0 :=
  ⟨(law.stockLip stocks * initial + law.sampleLip stocks * (background + kernel * law.rateCap stocks)) /
    (1 - ((law.stockLip stocks : ℝ) * T + law.sampleLip stocks * mass)),
    div_nonneg (by positivity) (sub_pos.mpr gain).le⟩

theorem rateError_tendsto_zero (law : Law) (stocks : StockRange) (T mass : ℝ≥0)
    (gain : (law.stockLip stocks : ℝ) * T + law.sampleLip stocks * mass < 1)
    (initial background kernel : ℕ → ℝ≥0)
    (hi : Tendsto (fun n => (initial n : ℝ)) atTop (𝓝 0))
    (hb : Tendsto (fun n => (background n : ℝ)) atTop (𝓝 0))
    (hk : Tendsto (fun n => (kernel n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (rateError law stocks T mass gain (initial n) (background n) (kernel n) : ℝ))
      atTop (𝓝 0) := by
  have limit := ((hi.const_mul (law.stockLip stocks : ℝ)).add
    ((hb.add (hk.mul_const (law.rateCap stocks : ℝ))).const_mul (law.sampleLip stocks : ℝ))).div_const
      (1 - ((law.stockLip stocks : ℝ) * T + law.sampleLip stocks * mass))
  change Tendsto (fun n =>
    ((law.stockLip stocks : ℝ) * initial n + law.sampleLip stocks *
      ((background n : ℝ) + kernel n * law.rateCap stocks)) /
      (1 - ((law.stockLip stocks : ℝ) * T + law.sampleLip stocks * mass))) atTop (𝓝 0)
  simpa only [mul_zero, zero_mul, add_zero, zero_div] using limit

namespace Continuation

variable {T S : ℝ≥0} {law : Law} {stocks : StockRange} {a b : History T}
variable (ca : Continuation law stocks a S) (cb : Continuation law stocks b S)

/-- Full elapsed kernel error is required, including lags outside the new local window. -/
theorem background_difference (mass kernelError backgroundError priorError : ℝ≥0)
    (mass_bound : (∫ u in 0..(T + S : ℝ), |a.kernel u|) ≤ mass)
    (kernel_bound : (∫ u in 0..(T + S : ℝ), |a.kernel u - b.kernel u|) ≤ kernelError)
    (background_bound : ∀ t ∈ Icc (T : ℝ) (T + S), |a.background t - b.background t| ≤ backgroundError)
    (prior_bound : ∀ t ∈ Icc 0 (T : ℝ), |a.rate t - b.rate t| ≤ priorError)
    {t : ℝ} (time : t ∈ Icc 0 (S : ℝ)) :
    |ca.background t - cb.background t| ≤ backgroundError + mass * priorError + kernelError * law.rateCap stocks := by
  rw [ca.background_apply time, cb.background_apply time]
  have retained := memory_difference T.coe_nonneg time ca.kernel_integrable cb.kernel_integrable
    ca.rate_continuous cb.rate_continuous priorError (law.rateCap stocks) prior_bound
    (fun u _ => by rw [abs_of_nonneg (cb.rate_bound u).1]; exact (cb.rate_bound u).2)
  have bound := retained.trans (add_le_add
    (mul_le_mul_of_nonneg_right mass_bound priorError.coe_nonneg)
    (mul_le_mul_of_nonneg_right kernel_bound (law.rateCap stocks).coe_nonneg))
  calc
    _ ≤ |a.background (T + t) - b.background (T + t)| +
        |memory a.kernel a.rate T t - memory b.kernel b.rate T t| := by
      rw [show a.background (T + t) + memory a.kernel a.rate T t -
        (b.background (T + t) + memory b.kernel b.rate T t) =
        (a.background (T + t) - b.background (T + t)) +
        (memory a.kernel a.rate T t - memory b.kernel b.rate T t) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by
      have bg := background_bound (T + t) ⟨by linarith [time.1], by linarith [time.2]⟩
      linarith

/-- The maximum retains the already proved prefix bound. -/
def continuedError (mass localMass : ℝ≥0)
    (gain : (law.stockLip stocks : ℝ) * S + law.sampleLip stocks * localMass < 1)
    (initial background kernel prior : ℝ≥0) : ℝ≥0 :=
  max prior (rateError law stocks S localMass gain (initial + T * prior)
    (background + mass * prior + kernel * law.rateCap stocks) kernel)

theorem rate_difference (mass localMass kernelError backgroundError initialError priorError : ℝ≥0)
    (gain : (law.stockLip stocks : ℝ) * S + law.sampleLip stocks * localMass < 1)
    (local_mass : ca.kernelMass ≤ localMass)
    (mass_bound : (∫ u in 0..(T + S : ℝ), |a.kernel u|) ≤ mass)
    (kernel_bound : (∫ u in 0..(T + S : ℝ), |a.kernel u - b.kernel u|) ≤ kernelError)
    (background_bound : ∀ t ∈ Icc (T : ℝ) (T + S), |a.background t - b.background t| ≤ backgroundError)
    (initial_bound : |a.initialStock - b.initialStock| ≤ initialError)
    (prior_bound : ∀ t ∈ Icc 0 (T : ℝ), |a.rate t - b.rate t| ≤ priorError) :
    ∀ t ∈ Icc 0 ((T + S : ℝ≥0) : ℝ), |ca.history.rate t - cb.history.rate t| ≤
      continuedError (T := T) mass localMass gain initialError backgroundError kernelError priorError := by
  have initial : |ca.problem.solution.initialStock - cb.problem.solution.initialStock| ≤
      (initialError + T * priorError : ℝ≥0) := by
    have bound := stock_difference a b ⟨T.coe_nonneg, le_rfl⟩ prior_bound
    exact bound.trans (add_le_add initial_bound le_rfl)
  have local_bound := rate_stability S.coe_nonneg law stocks ca.problem.solution cb.problem.solution
    ca.problem.solution_admissible cb.problem.solution_admissible localMass kernelError
    (backgroundError + mass * priorError + kernelError * law.rateCap stocks) (initialError + T * priorError)
    initial (fun t ht => ca.background_difference cb mass kernelError backgroundError priorError
      mass_bound kernel_bound background_bound prior_bound ht) ?_ ?_ gain
  · intro t ht
    by_cases before : t ≤ T
    · change |ca.rate t - cb.rate t| ≤ _
      rw [ca.rate_before before, cb.rate_before before]
      exact (prior_bound t ⟨ht.1, before⟩).trans (by exact_mod_cast le_max_left priorError _)
    · have time : t - T ∈ Icc 0 (S : ℝ) := ⟨by linarith, by
        simp only [NNReal.coe_add] at ht
        linarith [ht.2]⟩
      have eq : t = (T : ℝ) + (t - T) := by ring
      change |ca.rate t - cb.rate t| ≤ _
      rw [eq, ca.rate_after time.1, cb.rate_after time.1]
      apply (local_bound _ time).trans
      change (rateError law stocks S localMass gain (initialError + T * priorError)
        (backgroundError + mass * priorError + kernelError * law.rateCap stocks) kernelError : ℝ) ≤ _
      exact_mod_cast le_max_right priorError _
  · intro t ht
    change (∫ u in 0..t, |a.kernel (t - u)|) ≤ localMass
    rw [intervalIntegral.integral_comp_sub_left (f := fun u => |a.kernel u|), sub_self, sub_zero]
    exact ((intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall (fun _ => abs_nonneg _)) ca.problem.kernel_integrable.abs).trans
      ca.kernel_mass).trans (by exact_mod_cast local_mass)
  · intro t ht
    change (∫ u in 0..t, |a.kernel (t - u) - b.kernel (t - u)|) ≤ kernelError
    rw [intervalIntegral.integral_comp_sub_left (f := fun u => |a.kernel u - b.kernel u|), sub_self, sub_zero]
    exact (intervalIntegral.integral_mono_interval le_rfl ht.1 (by linarith [ht.2, T.coe_nonneg])
      (Eventually.of_forall (fun _ => abs_nonneg _)) (ca.kernel_integrable.sub cb.kernel_integrable).abs).trans kernel_bound

theorem continuedError_tendsto_zero (mass localMass : ℝ≥0)
    (gain : (law.stockLip stocks : ℝ) * S + law.sampleLip stocks * localMass < 1)
    (initial background kernel prior : ℕ → ℝ≥0)
    (hi : Tendsto (fun n => (initial n : ℝ)) atTop (𝓝 0))
    (hb : Tendsto (fun n => (background n : ℝ)) atTop (𝓝 0))
    (hk : Tendsto (fun n => (kernel n : ℝ)) atTop (𝓝 0))
    (hp : Tendsto (fun n => (prior n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (continuedError (T := T) mass localMass gain
      (initial n) (background n) (kernel n) (prior n) : ℝ)) atTop (𝓝 0) := by
  have initial_limit : Tendsto (fun n => ((initial n + T * prior n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_add, NNReal.coe_mul, mul_zero, add_zero] using hi.add (hp.const_mul (T : ℝ))
  have background_limit : Tendsto (fun n =>
      ((background n + mass * prior n + kernel n * law.rateCap stocks : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_add, NNReal.coe_mul, mul_zero, zero_mul, add_zero] using
      (hb.add (hp.const_mul (mass : ℝ))).add (hk.mul_const (law.rateCap stocks : ℝ))
  simpa only [continuedError, NNReal.coe_max, max_self] using hp.max
    (rateError_tendsto_zero law stocks S localMass gain _ _ kernel initial_limit background_limit hk)

end Continuation
end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.rateError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.rateError

/-- info: 'Navier.Semantics.VolterraDiffusion.rateError_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.rateError_tendsto_zero

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.background_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.background_difference

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.continuedError' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.continuedError

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.rate_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.rate_difference

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.continuedError_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.continuedError_tendsto_zero
