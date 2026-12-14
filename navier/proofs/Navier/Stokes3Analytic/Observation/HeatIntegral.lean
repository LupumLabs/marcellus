import Navier.Stokes3Analytic.Error
import Navier.Stokes3Analytic.Observation.HeatBilinear

/-! A first-moment bound for one heat-smoothed Duhamel interval. -/

namespace Navier.Stokes3Analytic.Observation.HeatIntegral

open Set MeasureTheory Mild Trace HeatBilinear

/-- Source contribution of `[s, t]` at terminal time `T`. -/
noncomputable def heatIntegral (nu : ℝ) (L : Lengths) (T s t : ℝ) (f : ℝ → Coeff) : Coeff :=
  fun l => ∫ τ in s..t, S nu (T - τ) L (f τ) l

/-- A nonnegative mode weight passes through the coefficientwise integral.
Only finite sums pass through the time integral. -/
theorem weighted_integral_le {nu s t T : ℝ} {L : Lengths} {f : ℝ → Coeff} {M : ℝ → ℝ}
    {q : Mode → ℝ} (order : s ≤ t) (q_nonneg : ∀ l, 0 ≤ q l)
    (integrable : ∀ l, IntervalIntegrable (fun τ => S nu (T - τ) L (f τ) l) volume s t)
    (majorant : IntervalIntegrable M volume s t)
    (bound : ∀ τ ∈ Icc s t, let F l := q l * ‖S nu (T - τ) L (f τ) l‖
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
    refine intervalIntegral.integral_mono_on order int_sum majorant fun τ hτ => ?_
    exact ((bound τ hτ).1.sum_le_tsum J (fun l _ => F_nonneg l τ)).trans (bound τ hτ).2
  have nonneg : 0 ≤ fun l => ∫ τ in s..t, F l τ := fun l =>
    intervalIntegral.integral_nonneg order fun τ _ => F_nonneg l τ
  have summable := summable_of_sum_le nonneg finite
  have member : Summable (fun l => q l * ‖heatIntegral nu L T s t f l‖) :=
    summable.of_nonneg_of_le (fun l => mul_nonneg (q_nonneg l) (norm_nonneg _)) norm_le
  exact ⟨member, (Summable.tsum_le_tsum norm_le member summable).trans
    (Real.tsum_le_of_sum_le nonneg finite)⟩

/-- A scalar majorant of the integrand's first moment bounds the moment of the integral. -/
theorem moment_le {nu s t T : ℝ} {L : Lengths} {f : ℝ → Coeff} {M : ℝ → ℝ} (order : s ≤ t)
    (integrable : ∀ l, IntervalIntegrable (fun τ => S nu (T - τ) L (f τ) l) volume s t)
    (majorant : IntervalIntegrable M volume s t)
    (bound : ∀ τ ∈ Icc s t, InH 0 L (S nu (T - τ) L (f τ)) ∧ H 0 L (S nu (T - τ) L (f τ)) ≤ M τ) :
    InH 0 L (heatIntegral nu L T s t f) ∧ H 0 L (heatIntegral nu L T s t f) ≤ ∫ τ in s..t, M τ :=
  weighted_integral_le order (fun l => mul_nonneg (weight_pos 0 L l).le (norm_nonneg (kappa L l)))
    integrable majorant bound

/-- Apply the heat semigroup to the coefficientwise Duhamel identity. -/
theorem duhamel_eq {nu a b s t T : ℝ} {L : Lengths} {w f : ℝ → Coeff}
    (duhamel : Error.Duhamel nu L a b w f) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s ≤ t) :
    S nu (T - t) L (w t) - S nu (T - s) L (w s) = heatIntegral nu L T s t f := by
  funext l
  have heat_product (τ : ℝ) : (heat nu (T - t) L l : ℂ) * (heat nu (t - τ) L l : ℂ) =
      (heat nu (T - τ) L l : ℂ) := by
    rw [← Complex.ofReal_mul, heat_add, show T - t + (t - τ) = T - τ by ring]
  simp only [Pi.sub_apply, S, heatIntegral]
  rw [duhamel l s hs t ht order, smul_add, smul_smul, heat_product, add_sub_cancel_left,
    ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun τ _ => by rw [smul_smul, heat_product]

/-- Bound the two tangential viscous components of a Duhamel increment, with heat propagation
to `T`. Coefficientwise continuity suffices for the source integrals. -/
theorem tangential_duhamel_le {nu a b s t T : ℝ} {L : Lengths} (P : Patch) {w f : ℝ → Coeff}
    {M : ℝ → ℝ} (viscosity : 0 ≤ nu) (duhamel : Error.Duhamel nu L a b w f)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s ≤ t)
    (solenoidal_s : Solenoidal L (w s)) (solenoidal_t : Solenoidal L (w t))
    (cont : ∀ l, ContinuousOn (fun τ => f τ l) (Icc a b)) (majorant : IntervalIntegrable M volume s t)
    (bound : ∀ τ ∈ Icc s t, InH 0 L (S nu (T - τ) L (f τ)) ∧ H 0 L (S nu (T - τ) L (f τ)) ≤ M τ) :
    ‖tangentialPart P.axis (viscous nu L P (S nu (T - t) L (w t) - S nu (T - s) L (w s)))‖ ≤
      P.area * nu * ∫ τ in s..t, M τ := by
  have integrable (l : Mode) : IntervalIntegrable (fun τ => S nu (T - τ) L (f τ) l) volume s t :=
    Error.integrable_heat (cont l) hs.1 order ht.2 T
  obtain ⟨member, moment⟩ := moment_le order integrable majorant bound
  have identity := duhamel_eq (T := T) duhamel hs ht order
  rw [← identity] at member moment
  have solenoidal := Mild.Solenoidal.sub (S_solenoidal nu (T - t) L solenoidal_t)
    (S_solenoidal nu (T - s) L solenoidal_s)
  exact (norm_tangentialPart_le P.axis _).trans ((viscous_le_moment P viscosity member solenoidal).trans
    (mul_le_mul_of_nonneg_left moment (mul_nonneg P.area_nonneg viscosity)))

end Navier.Stokes3Analytic.Observation.HeatIntegral

/-- info: 'Navier.Stokes3Analytic.Observation.HeatIntegral.weighted_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatIntegral.weighted_integral_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatIntegral.moment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatIntegral.moment_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatIntegral.duhamel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatIntegral.duhamel_eq

/-- info: 'Navier.Stokes3Analytic.Observation.HeatIntegral.tangential_duhamel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatIntegral.tangential_duhamel_le
