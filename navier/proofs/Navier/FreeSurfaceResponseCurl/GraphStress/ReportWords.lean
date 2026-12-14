import Navier.FreeSurfaceResponseCurl.GraphStress.ReportPower
import Navier.FreeSurfaceResponseCurl.GraphStress.Rounding
import Navier.FreeSurfaceResponseCurl.GraphStress.Norm
import Navier.FreeSurfaceResponseCurl.GraphStress.SpectrumCaps

/-! The six Q96 intervals in Pa use a directed square root of the whole
spectral power. A single allowance widens each graph interval of a kind. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Navier.FreeSurfaceResponse Navier.Semantics.FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum IntegerSpectrum)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

structure RmsWords where
  lower : ℤ
  upper : ℤ

namespace RmsWords

def Encloses (w : RmsWords) (rms : ℝ) : Prop :=
  (w.lower : ℝ) / 2 ^ 96 ≤ rms ∧ rms ≤ (w.upper : ℝ) / 2 ^ 96

def expand (proxy : RmsWords) (error : ℤ) : RmsWords :=
  ⟨Rounding.expandLower proxy.lower error, Rounding.expandUpper proxy.upper error⟩

theorem expanded_encloses (w : RmsWords) (error : ℤ) (proxy actual : ℝ)
    (ha : 0 ≤ actual) (hw : w.Encloses proxy) (he : |actual - proxy| ≤ (error : ℝ) / 2 ^ 96) :
    (w.expand error).Encloses actual :=
  Rounding.expanded_encloses w.lower w.upper error proxy actual ha hw he

end RmsWords

namespace PowerPacket

def rmsWords (a : PowerPacket) : RmsWords :=
  ⟨Rounding.rmsLower a.rationalNumerator a.radicalNumerator a.denominator,
    Rounding.rmsUpper a.rationalNumerator a.radicalNumerator a.denominator⟩

theorem rmsWords_encloses (a : PowerPacket) (nonnegative : 0 ≤ a.value) :
    a.rmsWords.Encloses (Real.sqrt a.value) :=
  Rounding.rms_encloses _ _ _ a.denominator_pos nonnegative

/-- Reducing or expanding the common denominator gives the same words. -/
theorem rmsWords_eq_of_value (a b : PowerPacket) (same : a.value = b.value) : a.rmsWords = b.rmsWords := by
  exact congrArg (fun w : ℤ × ℤ => RmsWords.mk w.1 w.2)
    (Rounding.rms_words_eq_of_ratio a.rationalNumerator a.radicalNumerator a.denominator
      b.rationalNumerator b.radicalNumerator b.denominator a.denominator_pos b.denominator_pos same)

theorem scalar_encloses (p : Parameters) (s : IntegerSpectrum) {a : ExactSpectrum}
    {f : Horizontal → ℝ} (checked : s.Matches a)
    (equal : ∀ x, GraphFlux.ExactSpectrum.value (p.fundamental • x) a = (f x : ℂ)) :
    (scalar s).rmsWords.Encloses (normRMS p f) := by
  rw [normRMS, ← scalar_meanSquare_of_values p equal, ← scalar_value s checked]
  exact (scalar s).rmsWords_encloses (scalar_nonneg s checked)

theorem tangent_encloses (p : Parameters) (s : Fin 3 → IntegerSpectrum) {a : Fin 3 → ExactSpectrum}
    {f : Horizontal → Vector} (checked : ∀ i, (s i).Matches (a i))
    (equal : ∀ x i, GraphFlux.ExactSpectrum.value (p.fundamental • x) (a i) = (f x i : ℂ)) :
    (tangent s).rmsWords.Encloses (tangentRMS p f) := by
  rw [tangentRMS, ← vector_meanSquare_of_values p equal, ← tangent_value s checked]
  exact (tangent s).rmsWords_encloses (tangent_nonneg s checked)

end PowerPacket

structure StressReport where
  normalFlat : RmsWords
  normalFull : RmsWords
  normalDifference : RmsWords
  tangentFlat : RmsWords
  tangentFull : RmsWords
  tangentDifference : RmsWords
  normalRemainderUpper : ℤ
  tangentRemainderUpper : ℤ

def normalScaledRemainder (o : Operands) (s : StressFields IntegerSpectrum) : ℚ :=
  o.slopeCap ^ 3 * ((PowerPacket.scalar s.normalViscous).rmsWords.upper +
    (35 * o.parameters.surfaceTension / 16) * (PowerPacket.scalar s.curvature).rmsWords.upper +
    (5 / 16) * (PowerPacket.scalar s.normalApplied).rmsWords.upper)

def tangentScaledRemainder (o : Operands) (s : StressFields IntegerSpectrum) : ℚ :=
  o.slopeCap ^ 3 * ((PowerPacket.tangent s.tangentViscous).rmsWords.upper +
    (5 / 16) * (PowerPacket.tangent s.tangentApplied).rmsWords.upper)

def stressReport (o : Operands) (s : StressFields IntegerSpectrum) : StressReport :=
  let normalError := Rounding.remainderWord (normalScaledRemainder o s)
  let tangentError := Rounding.remainderWord (tangentScaledRemainder o s)
  ⟨(PowerPacket.scalar s.normalFlat).rmsWords,
    (PowerPacket.scalar s.normalFull).rmsWords.expand normalError,
    (PowerPacket.scalar s.normalDifference).rmsWords.expand normalError,
    (PowerPacket.tangent s.tangentFlat).rmsWords,
    (PowerPacket.tangent s.tangentFull).rmsWords.expand tangentError,
    (PowerPacket.tangent s.tangentDifference).rmsWords.expand tangentError,
    normalError, tangentError⟩

end
end Navier.FreeSurfaceResponseCurl.GraphStress
