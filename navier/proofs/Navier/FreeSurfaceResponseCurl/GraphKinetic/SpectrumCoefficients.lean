import Navier.FreeSurfaceResponseCurl.GraphKinetic.SpectrumDepth

/-! Coefficient contact for the dense depth profiles. The native Cartesian
partial rotates and scales the signed modes horizontally, or shifts the depth
index and multiplies by its physical monomial derivative vertically. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open ResidualPolynomial (RationalParameters)
open GraphFlux (ExactSpectrum GaussianRadical)
open GraphFlux.ExactSpectrum (rational value pair band)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

private theorem exactSpectrum_eq_of_value {a b : ExactSpectrum} (h : ∀ x, value x a = value x b) :
    a = b := by
  have same := GraphFlux.Spectrum.evaluate_ext (a := GraphFlux.ExactSpectrum.lift a)
    (b := GraphFlux.ExactSpectrum.lift b) h
  apply AddMonoidAlgebra.ext
  intro k
  apply GraphFlux.ExactSpectrum.complexRadical_injective
  simpa only [GraphFlux.ExactSpectrum.lift_coeff] using
    congrArg (fun s : GraphFlux.Spectrum => s k) same

private theorem pair_linear (k : Wavevector) (a : Fin 2 → ℚ) :
    rational (a 0) * pair k ![1, 0] + rational (a 1) * pair k ![0, 1] = pair k a := by
  apply exactSpectrum_eq_of_value
  intro x
  simp only [map_add, map_mul, GraphFlux.ExactSpectrum.value_rational, GraphFlux.ExactSpectrum.value_pair,
    height_apply, GraphFlux.ExactSpectrum.phases, Matrix.cons_val_zero, Matrix.cons_val_one,
    Rat.cast_one, Rat.cast_zero]
  norm_cast
  ring

theorem coeff_modePolynomial (a : Projection.RatModes) (n : ℕ) :
    (modePolynomial a).coeff n = band (fun m ph => (a m ph).coeff n) := by
  simp only [modePolynomial, band, Polynomial.finsetSum_coeff, Polynomial.coeff_add,
    Polynomial.coeff_mul_C, Polynomial.coeff_map]
  apply Finset.sum_congr rfl
  intro m _
  exact pair_linear (responseBand.frequency m).wavevector (fun ph => (a m ph).coeff n)

private theorem band_scale (a : Fin 3 → Fin 2 → ℚ) (c : ℚ) :
    band (fun m ph => c * a m ph) = rational c * band a := by
  apply exactSpectrum_eq_of_value
  intro x
  simp only [map_mul, GraphFlux.ExactSpectrum.value_rational, GraphFlux.ExactSpectrum.value_band,
    bandHeight, height_apply, GraphFlux.ExactSpectrum.phases, Rat.cast_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- The coefficient at depth power n is obtained from the input's n + 1 slot. -/
theorem coeff_modeDerivative_vertical (p : RationalParameters) (a : Projection.RatModes) (n : ℕ) :
    (modePolynomial (modeDerivative p a (Fin.last 2))).coeff n =
      rational ((n + 1 : ℚ) / p.depth) * (modePolynomial a).coeff (n + 1) := by
  rw [coeff_modePolynomial, coeff_modePolynomial]
  have scale (m : Fin 3) (ph : Fin 2) :
      (modeDerivative p a (Fin.last 2) m ph).coeff n = ((n + 1 : ℚ) / p.depth) * (a m ph).coeff (n + 1) := by
    simp only [modeDerivative, Fin.lastCases_last, Polynomial.coeff_C_mul,
      Polynomial.coeff_derivative, div_eq_mul_inv]
    ring
  simp_rw [scale, band_scale]

/-- The native Gaussian multiplier i · k₀ · kⱼ for one signed wave. -/
def horizontalRotation (k₀ : ℚ) (j : Fin 2) (k : Wavevector) : GaussianRadical :=
  ⟨0, ⟨k₀ * (k j : ℚ), 0⟩⟩

private theorem pair_coeff (k l : Wavevector) (a : Fin 2 → ℚ) :
    pair k a l =
      (if k = l then (⟨⟨0, a 0 / 2⟩, ⟨0, -(a 1 / 2)⟩⟩ : GaussianRadical) else 0) +
      (if -k = l then (⟨⟨0, a 0 / 2⟩, ⟨0, a 1 / 2⟩⟩ : GaussianRadical) else 0) := by
  have add (x y : ExactSpectrum) : (x + y) l = x l + y l := rfl
  simp only [pair, add, AddMonoidAlgebra.single_apply]

private theorem pair_rotation (k₀ : ℚ) (j : Fin 2) (k l : Wavevector) (a : Fin 2 → ℚ)
    (distinct : k ≠ -k) :
    pair k (fun ph => k₀ * (k j : ℚ) * Stretching.quarterTurn a ph) l =
      horizontalRotation k₀ j l * pair k a l := by
  classical
  simp only [pair_coeff]
  by_cases hp : k = l
  · subst l
    simp only [if_neg distinct.symm, add_zero]
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
      simp [horizontalRotation, Stretching.quarterTurn] <;> ring
  · by_cases hn : -k = l
    · subst l
      simp only [if_neg distinct, zero_add]
      apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
        simp [horizontalRotation, Stretching.quarterTurn, Pi.neg_apply] <;> ring
    · simp only [if_neg hp, if_neg hn, add_zero, mul_zero]

private theorem band_coeff (a : Fin 3 → Fin 2 → ℚ) (k : Wavevector) :
    band a k = ∑ m, pair (responseBand.frequency m).wavevector (a m) k := by
  change (band a).coeff k = _
  simp only [band, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rfl

/-- The horizontal partial uses the signed Fourier mode of each input
coefficient and preserves the allowed frequencies. -/
theorem coeff_modeDerivative_horizontal (p : RationalParameters) (a : Projection.RatModes)
    (n : ℕ) (j : Fin 2) (k : Wavevector) :
    (modePolynomial (modeDerivative p a j.castSucc)).coeff n k =
      horizontalRotation p.fundamental j k * (modePolynomial a).coeff n k := by
  simp only [coeff_modePolynomial]
  have turn (m : Fin 3) (ph : Fin 2) :
      (modeDerivative p a j.castSucc m ph).coeff n =
        p.fundamental * ((responseBand.frequency m).wavevector j : ℚ) *
          Stretching.quarterTurn (fun ps => (a m ps).coeff n) ph := by
    simp only [modeDerivative, Fin.lastCases_castSucc, Polynomial.coeff_C_mul, Projection.waveQ,
      catalogue_words]
    fin_cases ph <;> simp [Stretching.quarterTurn, Projection.integerWave]
  simp_rw [turn]
  simp only [band_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ =>
    pair_rotation _ _ _ _ _ (responseBand.noOpposite m m)

/-- The originally reconstructed velocity and its fixed-depth Cartesian
gradient use the same coefficient derivative. -/
theorem gradientPolynomials_eq_modeDerivative (p : RationalParameters) (w b : Projection.RatModes)
    (i j : Fin 3) :
    (fun m ph => Projection.gradientPolynomials p.depth p.fundamental w b m i j ph) =
      modeDerivative p (fun m ph => Projection.velocityPolynomials p.depth p.fundamental w b m i ph) j := by
  funext m ph
  refine Fin.lastCases ?_ (fun a => ?_) j
  · simp only [Projection.gradientPolynomials, Projection.velocityPolynomials,
      Stretching.scaledGradientEntry, Fin.lastCases_last, modeDerivative]
    congr 1
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rfl
    · simp only [Stretching.scaledVelocityEntry, Fin.lastCases_castSucc]
      fin_cases i <;> fin_cases ph <;> simp [Stretching.quarterTurn, Polynomial.derivative_mul]
  · simp only [Projection.gradientPolynomials, Projection.velocityPolynomials,
      Stretching.scaledGradientEntry, Fin.lastCases_castSucc, modeDerivative]

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
