import Navier.FreeSurfaceResponseCurl.GraphStress.SpectrumNorm
import Navier.FreeSurfaceResponseCurl.GraphFlux.ReportWords

/-! Exact signed-row accumulation for the stress report. Vector norms sum
component powers over a common denominator before the square root. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open GraphFlux (ExactSpectrum IntegerSpectrum)
open GraphFlux.ExactSpectrum (decodeLimbs realRadical power)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Every numerator needed by the report matches the full signed spectrum of
its polynomial field, including any generated constant coefficient. -/
structure SpectraMatch (integer : StressFields IntegerSpectrum) (exact : StressFields ExactSpectrum) : Prop where
  normalFlat : integer.normalFlat.Matches exact.normalFlat
  normalFull : integer.normalFull.Matches exact.normalFull
  normalDifference : integer.normalDifference.Matches exact.normalDifference
  tangentFlat : ∀ i, (integer.tangentFlat i).Matches (exact.tangentFlat i)
  tangentFull : ∀ i, (integer.tangentFull i).Matches (exact.tangentFull i)
  tangentDifference : ∀ i, (integer.tangentDifference i).Matches (exact.tangentDifference i)
  normalViscous : integer.normalViscous.Matches exact.normalViscous
  curvature : integer.curvature.Matches exact.curvature
  normalApplied : integer.normalApplied.Matches exact.normalApplied
  tangentViscous : ∀ i, (integer.tangentViscous i).Matches (exact.tangentViscous i)
  tangentApplied : ∀ i, (integer.tangentApplied i).Matches (exact.tangentApplied i)

structure PowerPacket where
  rationalNumerator : ℤ
  radicalNumerator : ℤ
  denominator : ℤ
  denominator_pos : 0 < denominator

namespace PowerPacket

def value (p : PowerPacket) : ℝ :=
  ((p.rationalNumerator : ℝ) + (p.radicalNumerator : ℝ) * Real.sqrt 2) / (p.denominator : ℝ)

def scalar (s : IntegerSpectrum) : PowerPacket :=
  ⟨s.powerNumerators.1, s.powerNumerators.2, s.denominator * s.denominator,
    mul_pos s.denominator_pos s.denominator_pos⟩

def add (p q : PowerPacket) : PowerPacket :=
  ⟨p.rationalNumerator * q.denominator + q.rationalNumerator * p.denominator,
    p.radicalNumerator * q.denominator + q.radicalNumerator * p.denominator,
    p.denominator * q.denominator, mul_pos p.denominator_pos q.denominator_pos⟩

def tangent (s : Fin 3 → IntegerSpectrum) : PowerPacket :=
  ((scalar (s 0)).add (scalar (s 1))).add (scalar (s 2))

theorem scalar_value (s : IntegerSpectrum) {a : ExactSpectrum} (checked : s.Matches a) :
    (scalar s).value = realRadical (power a) := by
  rw [← s.decode_powerNumerators checked, GraphFlux.ExactSpectrum.realRadical_decodeLimbs]
  rfl

theorem value_add (p q : PowerPacket) : (p.add q).value = p.value + q.value := by
  have dp : (p.denominator : ℝ) ≠ 0 := by exact_mod_cast p.denominator_pos.ne'
  have dq : (q.denominator : ℝ) ≠ 0 := by exact_mod_cast q.denominator_pos.ne'
  simp only [add, value, Int.cast_add, Int.cast_mul]
  field_simp [dp, dq]
  ring

theorem tangent_value (s : Fin 3 → IntegerSpectrum) {a : Fin 3 → ExactSpectrum}
    (checked : ∀ i, (s i).Matches (a i)) : (tangent s).value = realRadical (vectorPower a) := by
  rw [tangent, value_add, value_add, vectorPower, Fin.sum_univ_three, map_add, map_add,
    scalar_value (s 0) (checked 0), scalar_value (s 1) (checked 1), scalar_value (s 2) (checked 2)]

theorem scalar_nonneg (s : IntegerSpectrum) {a : ExactSpectrum} (checked : s.Matches a) :
    0 ≤ (scalar s).value := by
  rw [scalar_value _ checked, GraphFlux.ExactSpectrum.power_cast]
  exact GraphFlux.Spectrum.power_nonneg _

theorem tangent_nonneg (s : Fin 3 → IntegerSpectrum) {a : Fin 3 → ExactSpectrum}
    (checked : ∀ i, (s i).Matches (a i)) : 0 ≤ (tangent s).value := by
  rw [tangent, value_add, value_add]
  exact add_nonneg (add_nonneg (scalar_nonneg _ (checked 0)) (scalar_nonneg _ (checked 1)))
    (scalar_nonneg _ (checked 2))

end PowerPacket

end
end Navier.FreeSurfaceResponseCurl.GraphStress
