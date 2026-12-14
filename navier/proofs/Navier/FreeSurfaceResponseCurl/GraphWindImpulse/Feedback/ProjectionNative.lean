import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Projection
import Navier.FreeSurfaceResponseCurl.GraphKinetic.SpectrumCoefficients

/-! Coefficient contact for the native dense-phase evaluation and the signed
Fourier derivative used at a quadrature node. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum GaussianRadical)
open GraphFlux.ExactSpectrum (band pair rational value value_rational value_band phases)
open GraphKinetic (horizontalRotation)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section

def phaseAt {n : ℕ} (a : Fin n → Fin 3 → Fin 2 → ℚ) (θ : ℚ) (m : Fin 3) (ph : Fin 2) : ℚ :=
  ∑ j, a j m ph * θ ^ j.val

private theorem spectrum_eq_of_value {a b : ExactSpectrum} (same : ∀ x, value x a = value x b) : a = b := by
  have sameLifted := GraphFlux.Spectrum.evaluate_ext (a := GraphFlux.ExactSpectrum.lift a)
    (b := GraphFlux.ExactSpectrum.lift b) same
  apply AddMonoidAlgebra.ext
  intro k
  apply GraphFlux.ExactSpectrum.complexRadical_injective
  simpa only [GraphFlux.ExactSpectrum.lift_coeff] using
    congrArg (fun s : GraphFlux.Spectrum => s k) sameLifted

theorem atTime_timeBand {n : ℕ} (a : Fin n → Fin 3 → Fin 2 → ℚ) (θ : ℚ) :
    atTime θ (timeBand a) = band (phaseAt a θ) := by
  apply spectrum_eq_of_value
  intro x
  have evaluate (f : TimeSpectrum) : value x (atTime θ f) = f.eval₂ (value x) (θ : ℂ) := by
    change value x (f.eval₂ (RingHom.id _) (rational θ)) = _
    rw [Polynomial.hom_eval₂, RingHom.comp_id, value_rational]
    rfl
  rw [evaluate]
  simp only [timeBand, eval₂_finsetSum, eval₂_monomial, value_band, ← Complex.ofReal_ratCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  simp only [bandHeight, phases, height_apply, phaseAt, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- At a positive wave the real and imaginary rational limbs use b/2,
and the root-two limbs use a/2. The negative wave is the conjugate. -/
def splitPair (k : Wavevector) (a b : Fin 2 → ℚ) : ExactSpectrum :=
  AddMonoidAlgebra.single k (⟨⟨b 0 / 2, a 0 / 2⟩, ⟨-(b 1 / 2), -(a 1 / 2)⟩⟩ : GaussianRadical) +
  AddMonoidAlgebra.single (-k) (⟨⟨b 0 / 2, a 0 / 2⟩, ⟨b 1 / 2, a 1 / 2⟩⟩ : GaussianRadical)

private theorem splitPair_eq (k : Wavevector) (a b : Fin 2 → ℚ) (distinct : k ≠ -k) :
    splitPair k a b = pair k a + inverseRootTwoSpectrum * pair k b := by
  classical
  have sum (x y : ExactSpectrum) (l : Wavevector) : (x + y) l = x l + y l := rfl
  apply AddMonoidAlgebra.ext
  intro l
  simp only [splitPair, inverseRootTwoSpectrum, pair, sum, AddMonoidAlgebra.single_zero_mul_apply,
    AddMonoidAlgebra.single_apply]
  by_cases hp : k = l
  · subst l
    simp only [if_neg distinct.symm, add_zero]
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp
  · by_cases hn : -k = l
    · subst l
      simp only [if_neg distinct, zero_add]
      apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp
    · simp [hp, hn]

private theorem atTime_constant (θ : ℚ) (s : ExactSpectrum) : atTime θ (C s) = s := eval_C

theorem Path.heightTime_at (path : Path) (θ : ℚ) : atTime θ path.heightTime =
    ∑ m, splitPair (responseBand.frequency m).wavevector
      (phaseAt path.rationalHeight θ m) (phaseAt path.inverseRootTwoHeight θ m) := by
  simp only [Path.heightTime, splitTimeBand, map_add, map_mul, atTime_constant, atTime_timeBand, band,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => (splitPair_eq _ _ _ (responseBand.noOpposite m m)).symm

theorem loadTime_at (c : Trajectory) (θ : ℚ) (a : Fin 3) :
    atTime θ (loadTime c a) = band (fun m ph =>
      (1 - θ) * Trajectory.cartesianPhase (c.startLoad m) a ph +
        θ * Trajectory.cartesianPhase (c.endLoad m) a ph) := by
  rw [loadTime, atTime_timeBand]
  congr 1
  funext m ph
  simp [phaseAt, Trajectory.loadCoefficient, Fin.sum_univ_two]
  ring

private theorem phaseAt_slopePowers (path : Path) (a : Fin 2) (h : HeightPowers) (θ : ℚ) (m : Fin 3) (ph : Fin 2) :
    phaseAt (path.slopePowers a h) θ m ph =
      Projection.waveQ path.trajectory.parametersQ.fundamental m a *
        Stretching.quarterTurn (phaseAt h θ m) ph := by
  fin_cases ph <;> simp [phaseAt, Path.slopePowers, Stretching.quarterTurn, Finset.mul_sum,
    ← Finset.sum_neg_distrib] <;> exact Finset.sum_congr rfl fun _ _ => by ring

private theorem band_rotation (c : Trajectory) (a : Fin 3 → Fin 2 → ℚ) (j : Fin 2) (k : Wavevector) :
    band (fun m ph => Projection.waveQ c.parametersQ.fundamental m j * Stretching.quarterTurn (a m) ph) k =
      horizontalRotation c.parametersQ.fundamental j k * band a k := by
  have rotate := GraphKinetic.coeff_modeDerivative_horizontal c.parametersQ (fun m ph => C (a m ph)) 0 j k
  simp only [GraphKinetic.coeff_modePolynomial, GraphKinetic.modeDerivative, Fin.lastCases_castSucc,
    coeff_C_mul, coeff_C_zero] at rotate
  convert rotate using 2
  congr 1
  funext m ph
  fin_cases ph <;> simp [Stretching.quarterTurn]

/-- The physical slope polynomial at a node agrees with the native i·k
multiplier on every signed Fourier row. -/
theorem Path.slopeTime_at (path : Path) (θ : ℚ) (a : Fin 2) (k : Wavevector) :
    atTime θ (path.slopeTime a) k =
      horizontalRotation path.trajectory.parametersQ.fundamental a k * (atTime θ path.heightTime) k := by
  have sum (x y : ExactSpectrum) : (x + y) k = x k + y k := rfl
  have rotation (h : HeightPowers) : (band (phaseAt (path.slopePowers a h) θ)) k =
      horizontalRotation path.trajectory.parametersQ.fundamental a k * (band (phaseAt h θ)) k := by
    rw [show phaseAt (path.slopePowers a h) θ = fun m ph =>
      Projection.waveQ path.trajectory.parametersQ.fundamental m a *
        Stretching.quarterTurn (phaseAt h θ m) ph from funext fun m => funext (phaseAt_slopePowers path a h θ m)]
    exact band_rotation _ _ _ _
  simp only [Path.slopeTime, Path.heightTime, splitTimeBand, map_add, map_mul, atTime_timeBand,
    atTime_constant, sum, inverseRootTwoSpectrum, AddMonoidAlgebra.single_zero_mul_apply, rotation]
  ring

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback
