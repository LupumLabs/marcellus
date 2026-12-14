import Navier.FreeSurface.Meaning

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.Semantics

namespace Navier.FreeSurface.MeaningRegressions

open Meaning

theorem actual_chart_data (chart : free_surface.Chart) (swap : Bool) :
    ∃ coefficients beta charge,
      free_surface.profile.Chart.coefficients_q48 chart = ok coefficients ∧
      free_surface.profile.Chart.beta_q48 chart = ok beta ∧
      free_surface.profile.Chart.charge chart swap = ok charge ∧
      coefficientWords coefficients = semanticWords chart ∧
      (beta.val : ℚ) / 2 ^ 48 = FreeSurfacePolynomial.beta (coefficientWords coefficients) ∧
      ChargeWords chart swap charge ∧
      ∀ phi : FreeSurfaceVertical.Profile,
        |phi.top - (FreeSurfacePolynomial.profile (coefficientWords coefficients)).form phi| ≤
          (staticCap chart : ℝ) * phi.energyNorm := by
  obtain ⟨coefficients, coefficients_called, words⟩ := coefficients_success chart
  obtain ⟨beta, beta_called, _⟩ := beta_success chart
  obtain ⟨charge, charge_called, charge_words⟩ := charge_success chart swap
  exact ⟨coefficients, beta, charge, coefficients_called, beta_called, charge_called,
    words, beta_denotes coefficients_called beta_called, charge_words,
    static_residual_of_coefficients coefficients_called⟩

theorem cubic_charge_words (swap : Bool) :
    ∃ charge, free_surface.profile.Chart.charge .Cubic swap = ok charge ∧
      charge.forcing_squared.val = 36877368136023967 ∧
      charge.residual_squared.val = 199424442726489 ∧
      charge.kinematic.val = 829518518227 ∧
      charge.jump.val = (if swap then 32753539334144 else 0) ∧
      charge.events.val = (if swap then 1 else 0) := by
  simpa only [ChargeWords] using charge_success .Cubic swap

theorem quintic_charge_words (swap : Bool) :
    ∃ charge, free_surface.profile.Chart.charge .Quintic swap = ok charge ∧
      charge.forcing_squared.val = 36877368136023967 ∧
      charge.residual_squared.val = 138013731186640 ∧
      charge.kinematic.val = 830572410819 ∧
      charge.jump.val = (if swap then 32753539334144 else 0) ∧
      charge.events.val = (if swap then 1 else 0) := by
  simpa only [ChargeWords] using charge_success .Quintic swap

theorem cubic_original_static_cap :
    ∃ coefficients, free_surface.profile.Chart.coefficients_q48 .Cubic = ok coefficients ∧
      ∀ phi : FreeSurfaceVertical.Profile,
        |phi.top - (FreeSurfacePolynomial.profile (coefficientWords coefficients)).form phi| ≤
          (2795546015273 / 2 ^ 48 : ℝ) * phi.energyNorm := by
  have checked := cubic_accessor_static_residual
  norm_num [FreeSurfacePolynomial.cubicStaticCap] at checked ⊢
  exact checked

theorem quintic_original_static_cap :
    ∃ coefficients, free_surface.profile.Chart.coefficients_q48 .Quintic = ok coefficients ∧
      ∀ phi : FreeSurfaceVertical.Profile,
        |phi.top - (FreeSurfacePolynomial.profile (coefficientWords coefficients)).form phi| ≤
          (19524317753 / 2 ^ 48 : ℝ) * phi.energyNorm := by
  have checked := quintic_accessor_static_residual
  norm_num [FreeSurfacePolynomial.quinticStaticCap] at checked ⊢
  exact checked

end Navier.FreeSurface.MeaningRegressions
