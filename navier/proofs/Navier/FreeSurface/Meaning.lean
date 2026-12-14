import Navier.FreeSurfaceSource.Funs
import Navier.Semantics.FreeSurfaceRiesz

/-! Exact chart words and static residuals of the emitted accessors.

Charge words have numeric meanings here. Physical parameter transport and
rounded cell-charge interpretation are separate bridges.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.Semantics

namespace Navier.FreeSurface.Meaning

abbrev Coefficients := Aeneas.Std.Array Aeneas.Std.I64 4#usize

def coefficientWords (coefficients : Coefficients) : FreeSurfacePolynomial.Words :=
  fun i => (coefficients.val[i.val]'(by
    rw [coefficients.property]
    exact i.isLt)).val

def semanticWords (chart : free_surface.Chart) : FreeSurfacePolynomial.Words :=
  match chart with
  | .Cubic => FreeSurfacePolynomial.cubicWords
  | .Quintic => FreeSurfacePolynomial.quinticWords

def staticCap (chart : free_surface.Chart) : ℚ :=
  match chart with
  | .Cubic => FreeSurfacePolynomial.cubicStaticCap
  | .Quintic => FreeSurfacePolynomial.quinticStaticCap

def sourceWords (chart : free_surface.Chart) : Result FreeSurfacePolynomial.Words := do
  let coefficients ← free_surface.profile.Chart.coefficients_q48 chart
  ok (coefficientWords coefficients)

theorem coefficients_success (chart : free_surface.Chart) :
    ∃ coefficients, free_surface.profile.Chart.coefficients_q48 chart = ok coefficients ∧
      coefficientWords coefficients = semanticWords chart := by
  cases chart <;> refine ⟨_, rfl, ?_⟩ <;>
    funext i <;> fin_cases i <;> rfl

theorem coefficient_words_of_success {chart : free_surface.Chart} {coefficients : Coefficients}
    (actual : free_surface.profile.Chart.coefficients_q48 chart = ok coefficients) :
    coefficientWords coefficients = semanticWords chart := by
  obtain ⟨expected, called, meaning⟩ := coefficients_success chart
  have same := Result.ok.inj (called.symm.trans actual)
  subst coefficients
  exact meaning

theorem sourceWords_exact (chart : free_surface.Chart) :
    sourceWords chart = ok (semanticWords chart) := by
  obtain ⟨coefficients, called, meaning⟩ := coefficients_success chart
  simp only [sourceWords, called, bind_tc_ok, meaning]

theorem beta_success (chart : free_surface.Chart) :
    ∃ beta, free_surface.profile.Chart.beta_q48 chart = ok beta ∧
      (beta.val : ℤ) = ∑ i, semanticWords chart i := by
  cases chart <;> refine ⟨_, rfl, ?_⟩ <;>
    norm_num [semanticWords, FreeSurfacePolynomial.cubicWords,
      FreeSurfacePolynomial.quinticWords, Fin.sum_univ_succ]

theorem beta_sum {chart : free_surface.Chart} {coefficients : Coefficients} {beta : Std.U64}
    (actual_coefficients : free_surface.profile.Chart.coefficients_q48 chart = ok coefficients)
    (actual_beta : free_surface.profile.Chart.beta_q48 chart = ok beta) :
    (beta.val : ℤ) = ∑ i, coefficientWords coefficients i := by
  obtain ⟨expected, called, value⟩ := beta_success chart
  have same := Result.ok.inj (called.symm.trans actual_beta)
  subst beta
  rw [coefficient_words_of_success actual_coefficients]
  exact value

theorem beta_denotes {chart : free_surface.Chart} {coefficients : Coefficients} {beta : Std.U64}
    (actual_coefficients : free_surface.profile.Chart.coefficients_q48 chart = ok coefficients)
    (actual_beta : free_surface.profile.Chart.beta_q48 chart = ok beta) :
    (beta.val : ℚ) / 2 ^ 48 = FreeSurfacePolynomial.beta (coefficientWords coefficients) := by
  have value := beta_sum actual_coefficients actual_beta
  have words := coefficient_words_of_success actual_coefficients
  rw [words] at value ⊢
  cases chart
  · have returned : beta.val = 33831096821131 := by
      norm_num [semanticWords, FreeSurfacePolynomial.cubicWords, Fin.sum_univ_succ] at value
      exact_mod_cast value
    norm_num [semanticWords, returned, FreeSurfacePolynomial.cubic_beta]
  · have returned : beta.val = 33858860199658 := by
      norm_num [semanticWords, FreeSurfacePolynomial.quinticWords, Fin.sum_univ_succ] at value
      exact_mod_cast value
    norm_num [semanticWords, returned, FreeSurfacePolynomial.quintic_beta]

/-- F/R words are Q80 squared quantities; K/D words are additive Q64 quantities. -/
def ChargeWords (chart : free_surface.Chart) (swap : Bool)
    (charge : free_surface.CellCharge) : Prop :=
  charge.forcing_squared.val = 36877368136023967 ∧
  charge.residual_squared.val = (match chart with
    | .Cubic => 199424442726489
    | .Quintic => 138013731186640) ∧
  charge.kinematic.val = (match chart with
    | .Cubic => 829518518227
    | .Quintic => 830572410819) ∧
  charge.jump.val = (if swap then 32753539334144 else 0) ∧
  charge.events.val = (if swap then 1 else 0)

theorem charge_success (chart : free_surface.Chart) (swap : Bool) :
    ∃ charge, free_surface.profile.Chart.charge chart swap = ok charge ∧
      ChargeWords chart swap charge := by
  cases chart <;> cases swap <;> refine ⟨_, rfl, ?_⟩ <;>
    norm_num [ChargeWords, free_surface.profile.EVENT_JUMP_Q64]

theorem charge_words_of_success {chart : free_surface.Chart} {swap : Bool}
    {charge : free_surface.CellCharge}
    (actual : free_surface.profile.Chart.charge chart swap = ok charge) :
    ChargeWords chart swap charge := by
  obtain ⟨expected, called, meaning⟩ := charge_success chart swap
  have same := Result.ok.inj (called.symm.trans actual)
  subst charge
  exact meaning

theorem static_residual_of_coefficients {chart : free_surface.Chart}
    {coefficients : Coefficients}
    (actual : free_surface.profile.Chart.coefficients_q48 chart = ok coefficients) :
    ∀ phi : FreeSurfaceVertical.Profile,
      |phi.top - (FreeSurfacePolynomial.profile (coefficientWords coefficients)).form phi| ≤
        (staticCap chart : ℝ) * phi.energyNorm := by
  rw [coefficient_words_of_success actual]
  cases chart
  · simpa only [semanticWords, staticCap] using FreeSurfaceRiesz.cubic_q48_continuum_residual
  · simpa only [semanticWords, staticCap] using FreeSurfaceRiesz.quintic_q48_continuum_residual

theorem accessor_static_residual (chart : free_surface.Chart) :
    ∃ coefficients, free_surface.profile.Chart.coefficients_q48 chart = ok coefficients ∧
      ∀ phi : FreeSurfaceVertical.Profile,
        |phi.top - (FreeSurfacePolynomial.profile (coefficientWords coefficients)).form phi| ≤
          (staticCap chart : ℝ) * phi.energyNorm := by
  obtain ⟨coefficients, called, _⟩ := coefficients_success chart
  exact ⟨coefficients, called, static_residual_of_coefficients called⟩

theorem cubic_accessor_static_residual :
    ∃ coefficients, free_surface.profile.Chart.coefficients_q48 .Cubic = ok coefficients ∧
      ∀ phi : FreeSurfaceVertical.Profile,
        |phi.top - (FreeSurfacePolynomial.profile (coefficientWords coefficients)).form phi| ≤
          (FreeSurfacePolynomial.cubicStaticCap : ℝ) * phi.energyNorm := by
  simpa only [staticCap] using accessor_static_residual .Cubic

theorem quintic_accessor_static_residual :
    ∃ coefficients, free_surface.profile.Chart.coefficients_q48 .Quintic = ok coefficients ∧
      ∀ phi : FreeSurfaceVertical.Profile,
        |phi.top - (FreeSurfacePolynomial.profile (coefficientWords coefficients)).form phi| ≤
          (FreeSurfacePolynomial.quinticStaticCap : ℝ) * phi.energyNorm := by
  simpa only [staticCap] using accessor_static_residual .Quintic

end Navier.FreeSurface.Meaning
