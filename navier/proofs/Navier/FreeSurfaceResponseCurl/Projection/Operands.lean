import Navier.FreeSurfaceResponseCurl.Projection.Basis
import Navier.FreeSurfaceResponseCurl.Stretching.CellPolynomial

/-! Cartesian modal polynomials formed by exact arithmetic on the original vertical shapes. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceModeTraction Stretching Transport

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev Modal := Fin 3 → Fin 3 → Fin 2 → Polynomial ℚ
abbrev ModalGradient := Fin 3 → Fin 3 → Fin 3 → Fin 2 → Polynomial ℚ

def integerWave : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![0, 2], ![1, 2]]

def waveQ (k₀ : ℚ) (m : Fin 3) (i : Fin 2) : ℚ := k₀ * (integerWave m i : ℚ)

def squareQ (k₀ : ℚ) (m : Fin 3) : ℚ := (waveQ k₀ m 0) ^ 2 + (waveQ k₀ m 1) ^ 2

theorem waveQ_cast (p : Parameters) (k₀ : ℚ) (hk : (k₀ : ℝ) = p.fundamental)
    (m : Fin 3) (i : Fin 2) :
    (waveQ k₀ m i : ℝ) = wave p (responseBand.frequency m) i := by
  rw [waveQ, Rat.cast_mul, Rat.cast_intCast, hk, wave, catalogue_words]
  rfl

theorem squareQ_cast (p : Parameters) (k₀ : ℚ) (hk : (k₀ : ℝ) = p.fundamental)
    (m : Fin 3) : (squareQ k₀ m : ℝ) = p.waveSquare (responseBand.frequency m) := by
  simp only [squareQ, Rat.cast_add, Rat.cast_pow, waveQ_cast p k₀ hk, wave, Parameters.waveSquare,
    FreeSurfaceModeFamily.waveSquare]
  ring

/-- Physical components, in Cartesian order, in the orthonormal cosine/sine basis. -/
def velocityPolynomials (h k₀ : ℚ) (w b : RatModes) : Modal := fun m i ph =>
  scaledVelocityEntry (fun j => C (waveQ k₀ m j))
    (fun j => C (waveQ k₀ m j / (squareQ k₀ m * h))) (w m)
      (fun s => (w m s).derivative) (b m) i ph

def gradientPolynomials (h k₀ : ℚ) (w b : RatModes) : ModalGradient := fun m i j ph =>
  scaledGradientEntry (C h⁻¹) (fun j => C (waveQ k₀ m j))
    (fun j => C (waveQ k₀ m j / (squareQ k₀ m * h))) (w m)
      (fun s => (w m s).derivative) (fun s => (w m s).derivative.derivative)
      (b m) (fun s => (b m s).derivative) i j ph

def curlPolynomials (h k₀ : ℚ) (w b : RatModes) : Modal := fun m i ph =>
  curlEntry (fun a j => gradientPolynomials h k₀ w b m a j ph) i

abbrev evalQ (r : ℝ) : Polynomial ℚ →+* ℝ := CellPolynomial.timeValueRingHom r

@[simp] theorem evalQ_C (r : ℝ) (q : ℚ) : evalQ r (C q) = (q : ℝ) := by
  simp [CellPolynomial.timeValueRingHom]

def evaluateModal (f : Modal) (r : ℝ) (m i : Fin 3) : PhaseVector :=
  WithLp.toLp 2 (fun ph => evalQ r (f m i ph))

def evaluateModalGradient (f : ModalGradient) (r : ℝ) (m i j : Fin 3) : PhaseVector :=
  WithLp.toLp 2 (fun ph => evalQ r (f m i j ph))

theorem evaluateDepth_realProfiles (f : RatModes) (r : ℝ) (m : Fin 3) (ph : Fin 2) :
    evaluateDepth (realProfiles f) m r ph = evalQ r (f m ph) := by
  simp [evaluateDepth, realProfiles, CellPolynomial.timeValueRingHom, eval_map]

theorem differentiateDepth_realProfiles (f : RatModes) :
    differentiateDepth (realProfiles f) = realProfiles (fun m ph => (f m ph).derivative) := by
  funext m ph
  exact Polynomial.derivative_map (f m ph) (algebraMap ℚ ℝ)

theorem evaluate_velocityPolynomials (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (w b : RatModes) (r : ℝ) (m i : Fin 3) :
    evaluateModal (velocityPolynomials h k₀ w b) r m i =
      modalVelocity p (responseBand.frequency m) (evaluateDepth (realProfiles w) m r)
        (evaluateDepth (differentiateDepth (realProfiles w)) m r)
        (evaluateDepth (realProfiles b) m r) i := by
  apply PiLp.ext
  intro ph
  rw [modalVelocity_entry]
  simp [evaluateModal, velocityPolynomials, scaledVelocityEntry_map, Function.comp_def,
    waveQ_cast p k₀ hk, squareQ_cast p k₀ hk, hh, evaluateDepth_realProfiles,
    differentiateDepth_realProfiles]

theorem evaluate_gradientPolynomials (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (w b : RatModes) (r : ℝ) (m i j : Fin 3) :
    evaluateModalGradient (gradientPolynomials h k₀ w b) r m i j =
      depthGradient p (realProfiles w) (realProfiles b) r m i j := by
  apply PiLp.ext
  intro ph
  rw [depthGradient, modalGradient_entry]
  simp [evaluateModalGradient, gradientPolynomials, scaledGradientEntry_map, gradientEntry,
    Function.comp_def, waveQ_cast p k₀ hk, squareQ_cast p k₀ hk, hh, evaluateDepth_realProfiles,
    differentiateDepth_realProfiles]

theorem physicalVelocity_polynomials (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (w b : RatModes) (z : ℝ) (x : Horizontal) (i : Fin 3) :
    physicalVelocity p (realProfiles w) (realProfiles b) z x i =
      physicalHeight p (fun m => evaluateModal (velocityPolynomials h k₀ w b)
        (depthCoordinate p z) m i) x := by
  rw [physicalVelocity_eq_height]
  simp_rw [evaluate_velocityPolynomials p h k₀ hh hk]

theorem physicalGradient_polynomials (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (w b : RatModes) (z : ℝ) (x : Horizontal) (i j : Fin 3) :
    cartesianGradient (physicalVelocity p (realProfiles w) (realProfiles b)) z x i j =
      physicalHeight p (fun m => evaluateModalGradient (gradientPolynomials h k₀ w b)
        (depthCoordinate p z) m i j) x := by
  rw [cartesianGradient_eq]
  simp_rw [evaluate_gradientPolynomials p h k₀ hh hk]

end
end Navier.FreeSurfaceResponseCurl.Projection
