import Navier.FreeSurfaceResponseCurl.WetVolume.Forms
import Navier.WetVolumeSource.Meaning

/-! Signed Fourier convolution and depth primitives for the wet Gram entries. -/

namespace Navier.FreeSurfaceResponseCurl.WetVolume

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Stretching (cartesianGradient)
open Transport (SlabVelocity SlabScalar)
open GraphKinetic (DepthSpectrum depthValue columnSpectrum constantCoefficient)
open GraphFlux (ExactSpectrum Radical)
open GraphFlux.ExactSpectrum (rational value realRadical)
open ResidualPolynomial (RationalParameters)
open Aeneas.Std (U32)
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The exact frozen graph is supplied in metres as a signed finite spectrum. -/
def chart (h : ℚ) (height : ExactSpectrum) : ExactSpectrum :=
  1 + rational h⁻¹ * height

theorem chart_value (p : Parameters) (h : ℚ) (hh : (h : ℝ) = p.physical.1.depth)
    (height : ExactSpectrum) (eta : Horizontal → ℝ)
    (height_value : ∀ x, value (p.fundamental • x) height = (eta x : ℂ)) (x : Horizontal) :
    value (p.fundamental • x) (chart h height) = (depthCoordinate p (eta x) : ℂ) := by
  simp only [chart, map_add, map_one, map_mul, GraphFlux.ExactSpectrum.value_rational,
    height_value, Rat.cast_inv, hh, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_add, depthCoordinate]
  congr 1
  field_simp [p.physical.2.depth.ne']
  ring

/-- The bounded native loop can keep zero coefficient slots and obtains both
primitive labels from an actual successful extracted call. -/
theorem columnSpectrum_words (h : ℚ) (r : ExactSpectrum) (a : DepthSpectrum)
    {size : ℕ} (covers : a.support ⊆ Finset.range size)
    (degree primitive : Fin size → U32) (input : ∀ n, (degree n).val = n.val)
    (called : ∀ n, NavierWetVolumeSource.column_primitive (degree n) = .ok (some (primitive n))) :
    columnSpectrum h r a =
      ∑ n : Fin size, rational (h / ((primitive n).val : ℚ)) * a.coeff n.val * r ^ (primitive n).val := by
  have output (n : Fin size) : (primitive n).val = n.val + 1 := by
    rw [NavierWetVolumeSource.column_primitive_words (called n), input]
  simp only [output, Nat.cast_add, Nat.cast_one]
  rw [GraphKinetic.columnSpectrum_eq_range _ _ _ _ covers]
  exact (Fin.sum_univ_eq_sum_range
    (fun n => rational (h / (n + 1 : ℚ)) * a.coeff n * r ^ (n + 1)) size).symm

/-- Exact evaluation of the native upper-triangle descriptor on Cartesian
axis labels. -/
theorem strainWeight_words (i j : Fin 3) (first second : U32)
    (i_word : first.val = i.val) (j_word : second.val = j.val) :
    ∃ result, NavierWetVolumeSource.strain_weight first second = .ok result ∧
      result.val = strainWeight i j := by
  obtain ⟨result, called, value_eq⟩ := NavierWetVolumeSource.strain_weight_words first second
  exact ⟨result, called, by simpa [strainWeight, i_word, j_word, Fin.val_inj] using value_eq⟩

/-- Evaluate the primitive followed by the zero-mode projection. -/
theorem columnMoment_eq (p : Parameters) (h : ℚ) (hh : (h : ℝ) = p.physical.1.depth)
    (r : ExactSpectrum) (eta : Horizontal → ℝ)
    (chart_value : ∀ x, value (p.fundamental • x) r = (depthCoordinate p (eta x) : ℂ))
    (a : DepthSpectrum) (f : SlabScalar)
    (value_eq : ∀ z x, (depthValue p z x a).re = f z x) :
    realRadical (constantCoefficient (columnSpectrum h r a)) = GraphKinetic.columnMean p eta f := by
  apply GraphKinetic.constantCoefficient_mean
  intro x
  rw [GraphKinetic.columnSpectrum_value p h hh a r (eta x) x (chart_value x)]
  simp only [GraphKinetic.columnIntegral, value_eq]

abbrev VelocityProfiles := Fin 3 → DepthSpectrum
abbrev GradientProfiles := Fin 3 → Fin 3 → DepthSpectrum

/-- These contracts relate fixed Eulerian profiles to the basis field and
its Cartesian derivatives before substituting the frozen top. -/
def VelocityMatch (p : Parameters) (profiles : VelocityProfiles) (u : SlabVelocity) : Prop :=
  ∀ z x i, depthValue p z x (profiles i) = (u z x i : ℂ)

def GradientMatch (p : Parameters) (profiles : GradientProfiles) (u : SlabVelocity) : Prop :=
  ∀ z x i j, depthValue p z x (profiles i j) = (cartesianGradient u z x i j : ℂ)

def massDensity (density : ℚ) (u v : VelocityProfiles) : DepthSpectrum :=
  Polynomial.C (rational density) * ∑ i, u i * v i

def strainDensity (viscosity : ℚ) (u v : GradientProfiles) : DepthSpectrum :=
  Polynomial.C (rational viscosity) * ∑ i, ∑ j, if i ≤ j then
    Polynomial.C (rational (strainWeight i j : ℚ)) * (strainSlot u i j * strainSlot v i j) else 0

private theorem depthValue_constant (p : Parameters) (z : ℝ) (x : Horizontal) (q : ℚ) :
    depthValue p z x (Polynomial.C (rational q)) = ((q : ℝ) : ℂ) := by
  simp [depthValue]

theorem massMoment_eq (p : RationalParameters) (r : ExactSpectrum) (eta : Horizontal → ℝ)
    (chart_value : ∀ x, value (p.parameters.fundamental • x) r =
      (depthCoordinate p.parameters (eta x) : ℂ))
    (U V : VelocityProfiles) (u v : SlabVelocity)
    (u_match : VelocityMatch p.parameters U u) (v_match : VelocityMatch p.parameters V v) :
    realRadical (constantCoefficient (columnSpectrum p.depth r (massDensity p.density U V))) =
      massPair p.parameters eta u v := by
  apply columnMoment_eq _ _ rfl _ _ chart_value
  intro z x
  simp only [massDensity, map_mul, map_sum, depthValue_constant, u_match z x, v_match z x,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  rfl

private theorem strainSlot_value (p : Parameters) (z : ℝ) (x : Horizontal) (G : GradientProfiles)
    (u : SlabVelocity) (contact : GradientMatch p G u) (i j : Fin 3) :
    depthValue p z x (strainSlot G i j) =
      Complex.ofReal (strainSlot (cartesianGradient u z x) i j) := by
  by_cases diagonal : i = j <;> simp [strainSlot, diagonal, contact z x]

theorem viscosityMoment_eq (p : RationalParameters) (r : ExactSpectrum) (eta : Horizontal → ℝ)
    (chart_value : ∀ x, value (p.parameters.fundamental • x) r =
      (depthCoordinate p.parameters (eta x) : ℂ))
    (U V : GradientProfiles) (u v : SlabVelocity)
    (u_match : GradientMatch p.parameters U u) (v_match : GradientMatch p.parameters V v) :
    realRadical (constantCoefficient (columnSpectrum p.depth r (strainDensity p.viscosity U V))) =
      viscousPair p.parameters eta u v := by
  apply columnMoment_eq _ _ rfl _ _ chart_value
  intro z x
  have each (i j : Fin 3) : depthValue p.parameters z x (if i ≤ j then
      Polynomial.C (rational (strainWeight i j : ℚ)) * (strainSlot U i j * strainSlot V i j)
      else 0) = ((if i ≤ j then (strainWeight i j : ℝ) *
      (strainSlot (cartesianGradient u z x) i j * strainSlot (cartesianGradient v z x) i j)
      else 0 : ℝ) : ℂ) := by
    by_cases upper : i ≤ j
    · simp only [if_pos upper, map_mul, depthValue_constant, strainSlot_value _ _ _ _ _ u_match,
        strainSlot_value _ _ _ _ _ v_match, Rat.cast_natCast, Complex.ofReal_mul]
    · simp [upper]
  simp only [strainDensity, map_mul, map_sum, depthValue_constant, each, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re, upper_strain_eq, ReciprocalGraph.strain]
  change (p.viscosity : ℝ) * _ = (p.viscosity : ℝ) / 2 * _
  ring

end
end Navier.FreeSurfaceResponseCurl.WetVolume
