import Navier.Stokes3Analytic.Observation.HeatTerminal

/-! Weighted heat integrals with almost-everywhere time majorants. -/

namespace Navier.Stokes3Analytic.Observation.HeatIntegral

open Set MeasureTheory Mild Trace HeatBilinear

/-- A time-integrable majorant need only control the weighted heat source almost everywhere.
Coefficientwise heat integrability and almost-everywhere summability are separate hypotheses;
no finite majorant or weighted source bound is required at the terminal endpoint. -/
theorem weighted_integral_le_ae {nu s t T : ℝ} {L : Lengths} {f : ℝ → Coeff} {M : ℝ → ℝ}
    {q : Mode → ℝ} (order : s ≤ t) (q_nonneg : ∀ l, 0 ≤ q l)
    (integrable : HeatTerminal.IntegrableOn nu L T f s t)
    (majorant : IntervalIntegrable M volume s t)
    (bound : ∀ᵐ τ ∂volume.restrict (Icc s t), let F l := q l * ‖S nu (T - τ) L (f τ) l‖
      Summable F ∧ ∑' l, F l ≤ M τ) :
    let F l := q l * ‖heatIntegral nu L T s t f l‖
    Summable F ∧ ∑' l, F l ≤ ∫ τ in s..t, M τ := by
  let F (l : Mode) (τ : ℝ) := q l * ‖S nu (T - τ) L (f τ) l‖
  have F_nonneg (l : Mode) (τ : ℝ) : 0 ≤ F l τ := mul_nonneg (q_nonneg l) (norm_nonneg _)
  have Fint (l : Mode) : IntervalIntegrable (F l) volume s t := (integrable l).norm.const_mul (q l)
  have norm_le (l : Mode) : q l * ‖heatIntegral nu L T s t f l‖ ≤ ∫ τ in s..t, F l τ := by
    simp only [heatIntegral, F, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm order) (q_nonneg l)
  have finite (J : Finset Mode) : ∑ l ∈ J, ∫ τ in s..t, F l τ ≤ ∫ τ in s..t, M τ := by
    rw [← intervalIntegral.integral_finsetSum (fun l _ => Fint l)]
    have int_sum : IntervalIntegrable (fun τ => ∑ l ∈ J, F l τ) volume s t := by
      rw [show (fun τ => ∑ l ∈ J, F l τ) = ∑ l ∈ J, F l from
        funext fun τ => (Finset.sum_apply τ J F).symm]
      exact IntervalIntegrable.sum J (fun l _ => Fint l)
    apply intervalIntegral.integral_mono_ae_restrict order int_sum majorant
    filter_upwards [bound] with τ hτ
    exact (hτ.1.sum_le_tsum J (fun l _ => F_nonneg l τ)).trans hτ.2
  have nonneg : 0 ≤ fun l => ∫ τ in s..t, F l τ := fun l =>
    intervalIntegral.integral_nonneg order fun τ _ => F_nonneg l τ
  have summable := summable_of_sum_le nonneg finite
  have member : Summable (fun l => q l * ‖heatIntegral nu L T s t f l‖) :=
    summable.of_nonneg_of_le (fun l => mul_nonneg (q_nonneg l) (norm_nonneg _)) norm_le
  exact ⟨member, (Summable.tsum_le_tsum norm_le member summable).trans
    (Real.tsum_le_of_sum_le nonneg finite)⟩

/-- The final time panel can be bounded on `[s, t)` while its whole integral is retained.
In particular, a heat envelope singular as `τ → t` need not bound its endpoint value. -/
theorem weighted_integral_le_of_Ico {nu s t T : ℝ} {L : Lengths} {f : ℝ → Coeff} {M : ℝ → ℝ}
    {q : Mode → ℝ} (order : s ≤ t) (q_nonneg : ∀ l, 0 ≤ q l)
    (integrable : HeatTerminal.IntegrableOn nu L T f s t)
    (majorant : IntervalIntegrable M volume s t)
    (bound : ∀ τ ∈ Ico s t, let F l := q l * ‖S nu (T - τ) L (f τ) l‖
      Summable F ∧ ∑' l, F l ≤ M τ) :
    let F l := q l * ‖heatIntegral nu L T s t f l‖
    Summable F ∧ ∑' l, F l ≤ ∫ τ in s..t, M τ := by
  apply weighted_integral_le_ae order q_nonneg integrable majorant
  rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume) (a := s) (b := t))]
  exact ae_restrict_of_forall_mem measurableSet_Ico bound

/-- Endpoint regression: replacing the terminal value of the majorant by any real number
preserves the bound, even when the source estimate is available only before that endpoint. -/
theorem weighted_integral_le_terminal_update {nu s t T endpoint : ℝ} {L : Lengths}
    {f : ℝ → Coeff} {M : ℝ → ℝ} {q : Mode → ℝ}
    (order : s ≤ t) (q_nonneg : ∀ l, 0 ≤ q l)
    (integrable : HeatTerminal.IntegrableOn nu L T f s t)
    (majorant : IntervalIntegrable M volume s t)
    (bound : ∀ τ ∈ Ico s t, let F l := q l * ‖S nu (T - τ) L (f τ) l‖
      Summable F ∧ ∑' l, F l ≤ M τ) :
    let F l := q l * ‖heatIntegral nu L T s t f l‖
    Summable F ∧ ∑' l, F l ≤ ∫ τ in s..t, Function.update M t endpoint τ := by
  have equal : M =ᵐ[volume] Function.update M t endpoint := by
    filter_upwards [volume.ae_ne t] with τ hτ
    simp [Function.update, hτ]
  have integral_eq : (∫ τ in s..t, M τ) = ∫ τ in s..t, Function.update M t endpoint τ :=
    intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae equal)
  rw [← integral_eq]
  exact weighted_integral_le_of_Ico order q_nonneg integrable majorant bound

end Navier.Stokes3Analytic.Observation.HeatIntegral

/-- info: 'Navier.Stokes3Analytic.Observation.HeatIntegral.weighted_integral_le_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatIntegral.weighted_integral_le_ae

/-- info: 'Navier.Stokes3Analytic.Observation.HeatIntegral.weighted_integral_le_of_Ico' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatIntegral.weighted_integral_le_of_Ico

/-- info: 'Navier.Stokes3Analytic.Observation.HeatIntegral.weighted_integral_le_terminal_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatIntegral.weighted_integral_le_terminal_update
