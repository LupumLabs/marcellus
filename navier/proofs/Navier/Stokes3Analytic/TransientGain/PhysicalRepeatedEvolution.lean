import Navier.Stokes3Analytic.TransientGain.PhysicalRepeatedOperator
import Navier.Stokes3Analytic.TransientGain.PhysicalSynthesis

/-! The ordinary projected equation for the synthesized real velocity in spatial `L²`. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

open MeasureTheory

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Fourier coefficients in physical coordinates divided by the repeated periods. -/
def repeatedFieldCoefficients (u : RepeatedVelocityL2) : Coeff :=
  fun l => WithLp.toLp 2 fun j => UnitAddTorus.mFourierCoeff (u j) l

theorem repeatedFieldCoefficients_synthesis (p : FourierL2) :
    repeatedFieldCoefficients (repeatedSynthesis p) = ⇑p := by
  funext l
  ext j
  exact repeatedSynthesis_coefficients p l j

private theorem repeatedFieldCoefficients_injective : Function.Injective repeatedFieldCoefficients := by
  intro u v h
  refine PiLp.ext fun j => UnitAddTorus.mFourierBasis.repr.injective (lp.ext (funext fun l => ?_))
  rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr]
  exact congrArg (fun p : Coeff => p l j) h

private theorem repeatedFieldCoefficients_add (u v : RepeatedVelocityL2) :
    repeatedFieldCoefficients (u + v) = repeatedFieldCoefficients u + repeatedFieldCoefficients v := by
  funext l
  ext j
  change UnitAddTorus.mFourierCoeff ((u + v) j) l =
    UnitAddTorus.mFourierCoeff (u j) l + UnitAddTorus.mFourierCoeff (v j) l
  simp only [← UnitAddTorus.mFourierBasis_repr, PiLp.add_apply, map_add, lp.coeFn_add, Pi.add_apply]

private theorem repeatedFieldCoefficients_smul (c : ℂ) (v : RepeatedVelocityL2) :
    repeatedFieldCoefficients (c • v) = c • repeatedFieldCoefficients v := by
  funext l
  ext j
  change UnitAddTorus.mFourierCoeff ((c • v) j) l = c * UnitAddTorus.mFourierCoeff (v j) l
  simp only [← UnitAddTorus.mFourierBasis_repr, PiLp.smul_apply, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]

private def repeatedSynthesisIsometry : FourierL2 →ₗᵢ[ℂ] RepeatedVelocityL2 where
  toFun := repeatedSynthesis
  map_add' p q := repeatedFieldCoefficients_injective (by
    rw [repeatedFieldCoefficients_add, repeatedFieldCoefficients_synthesis,
      repeatedFieldCoefficients_synthesis, repeatedFieldCoefficients_synthesis, lp.coeFn_add])
  map_smul' c p := repeatedFieldCoefficients_injective (by
    rw [repeatedFieldCoefficients_smul, repeatedFieldCoefficients_synthesis,
      repeatedFieldCoefficients_synthesis, lp.coeFn_smul, RingHom.id_apply])
  norm_map' := repeatedSynthesis_norm

private theorem realRepeatedField_coefficients (w : PositiveFibre) :
    repeatedFieldCoefficients (realRepeatedField w) = ⇑(realRepeatedPerturbation w) :=
  repeatedFieldCoefficients_synthesis _

/-- The spatial `L²` derivative has the ordinary projected Fourier coefficients at
every positive time, with the physical periods of the repeated torus. -/
theorem realRepeatedField_strong_equation {z : SelectedEquilibrium}
    (flow : PositiveLinearizedSemigroup z) (w : positiveStrongDomain) (t : ℝ) (ht : 0 < t) :
    let u := fun s => realRepeatedField (flow.evolve s w)
    IsReal (repeatedFieldCoefficients (u t)) ∧
      Solenoidal repeatedEquilibriumLengths (repeatedFieldCoefficients (u t)) ∧
      Memℓp (Momentum.lapCoeff repeatedEquilibriumLengths (repeatedFieldCoefficients (u t))) 2 ∧
      ∃ v : RepeatedVelocityL2, HasDerivAt u v t ∧
        repeatedFieldCoefficients v = repeatedLinearizedAction z (repeatedFieldCoefficients (u t)) := by
  dsimp only
  rw [realRepeatedField_coefficients]
  obtain ⟨hdom, v, hderiv, hcoeff⟩ := realRepeatedPerturbation_strong_equation flow w t ht
  refine ⟨realRepeatedPerturbation_isReal _, realRepeatedPerturbation_solenoidal _,
    (mem_repeatedStrongDomain _).mp hdom, repeatedSynthesis v, ?_, ?_⟩
  · exact (repeatedSynthesisIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t hderiv
  · exact (repeatedFieldCoefficients_synthesis v).trans hcoeff

end

end Navier.Stokes3Analytic.TransientGain
