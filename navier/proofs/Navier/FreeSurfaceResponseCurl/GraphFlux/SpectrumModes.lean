import Navier.FreeSurfaceResponseCurl.GraphFlux.SpectrumExact
import Navier.FreeSurfaceResponseCurl.Projection.Operands

/-! Preparing exact Cartesian Fourier operands from real-phase rational
polynomials and evaluating their depth chart by convolution. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux.ExactSpectrum

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open scoped BigOperators ComplexConjugate

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def rational : ℚ →+* ExactSpectrum :=
  AddMonoidAlgebra.singleZeroRingHom.comp
    ((algebraMap Radical GaussianRadical).comp (algebraMap ℚ Radical))

def value (x : Horizontal) : ExactSpectrum →+* ℂ := (Spectrum.evaluate x).comp lift

@[simp] theorem value_rational (x : Horizontal) (q : ℚ) :
    value x (rational q) = ((q : ℝ) : ℂ) := by
  change value x (AddMonoidAlgebra.single 0 (⟨⟨q, 0⟩, 0⟩ : GaussianRadical)) = _
  simp [value, Complex.ext_iff]

def phases (a : Fin 2 → ℚ) : PhaseVector := WithLp.toLp 2 (fun i => (a i : ℝ))

/-- Convert an orthonormal real cosine/sine pair to the two signed FFT
coefficients `(c - i s)/√2` and its conjugate. -/
def pair (k : Wavevector) (a : Fin 2 → ℚ) : ExactSpectrum :=
  AddMonoidAlgebra.single k ⟨⟨0, a 0 / 2⟩, ⟨0, -(a 1 / 2)⟩⟩ +
  AddMonoidAlgebra.single (-k) ⟨⟨0, a 0 / 2⟩, ⟨0, a 1 / 2⟩⟩

theorem value_pair (k : Wavevector) (a : Fin 2 → ℚ) (x : Horizontal) :
    value x (pair k a) = (height k (phases a) x : ℂ) := by
  rw [height_apply]
  apply Complex.ext <;>
    simp [value, pair, phases, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

def band (a : Fin 3 → Fin 2 → ℚ) : ExactSpectrum :=
  ∑ m, pair (responseBand.frequency m).wavevector (a m)

theorem value_band (a : Fin 3 → Fin 2 → ℚ) (x : Horizontal) :
    value x (band a) = (bandHeight responseBand (fun m => phases (a m)) x : ℂ) := by
  simp [band, bandHeight, value_pair]

/-- Polynomial substitution into the signed spectrum has the finite power
form used when a single list of chart powers is shared across components. -/
theorem polynomial_convolution (p : Polynomial ℚ) (r : ExactSpectrum) :
    p.eval₂ rational r = ∑ n ∈ p.support, rational (p.coeff n) * r ^ n :=
  Polynomial.eval₂_eq_sum

theorem value_polynomial (p : Polynomial ℚ) (r : ExactSpectrum) (s : ℝ) (x : Horizontal)
    (hr : value x r = (s : ℂ)) :
    value x (p.eval₂ rational r) = (Projection.evalQ s p : ℂ) := by
  have constants : (value x).comp rational = Complex.ofRealHom.comp (algebraMap ℚ ℝ) := by
    exact RingHom.ext (value_rational x)
  rw [Polynomial.hom_eval₂, constants, hr]
  exact (Polynomial.hom_eval₂ p (algebraMap ℚ ℝ) Complex.ofRealHom s).symm

/-- Both phase polynomials are evaluated in the chart spectrum, then shifted
by the signed carrier waves. All generated waves are kept. -/
def modalAt (v : Projection.Modal) (r : ExactSpectrum) (i : Fin 3) : ExactSpectrum :=
  ∑ m, ((v m i 0).eval₂ rational r * pair (responseBand.frequency m).wavevector ![1, 0] +
    (v m i 1).eval₂ rational r * pair (responseBand.frequency m).wavevector ![0, 1])

theorem value_modalAt (v : Projection.Modal) (r : ExactSpectrum) (s : ℝ) (i : Fin 3)
    (x : Horizontal) (hr : value x r = (s : ℂ)) :
    value x (modalAt v r i) =
      (bandHeight responseBand (fun m => Projection.evaluateModal v s m i) x : ℂ) := by
  rw [modalAt, map_sum, bandHeight, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [map_add, map_mul, value_polynomial _ _ s _ hr, value_pair, height_apply,
    phases, Projection.evaluateModal, Matrix.cons_val_zero,
    Matrix.cons_val_one, Rat.cast_one, Rat.cast_zero]
  norm_cast
  ring

end
end Navier.FreeSurfaceResponseCurl.GraphFlux.ExactSpectrum
