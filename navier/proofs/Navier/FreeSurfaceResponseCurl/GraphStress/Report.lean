import Navier.FreeSurfaceResponseCurl.GraphStress.ReportWords
import Navier.FreeSurfaceResponseCurl.GraphStress.Enclosure
import Navier.FreeSurfaceResponseCurl.GraphStress.Source

/-! The receipt report encloses the true flat, graph and graph-minus-flat
traction RMS values. Its external input check is on signed spectral rows. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open GraphFlux (IntegerSpectrum)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

structure StressReport.Encloses (r : StressReport) (o : Operands) : Prop where
  normalFlat : r.normalFlat.Encloses (normRMS o.p (fun x => (o.physicalFields x).normalFlat))
  normalFull : r.normalFull.Encloses (normRMS o.p o.exactNormal)
  normalDifference : r.normalDifference.Encloses
    (normRMS o.p (fun x => o.exactNormal x - (o.physicalFields x).normalFlat))
  tangentFlat : r.tangentFlat.Encloses (tangentRMS o.p (fun x => (o.physicalFields x).tangentFlat))
  tangentFull : r.tangentFull.Encloses (tangentRMS o.p o.exactTangent)
  tangentDifference : r.tangentDifference.Encloses
    (tangentRMS o.p (fun x => o.exactTangent x - (o.physicalFields x).tangentFlat))
  normalRemainder : o.normalAllowance ≤ (r.normalRemainderUpper : ℝ) / 2 ^ 96
  tangentRemainder : o.tangentAllowance ≤ (r.tangentRemainderUpper : ℝ) / 2 ^ 96

private theorem normal_allowance_le_word (o : Operands) (s : StressFields IntegerSpectrum)
    (checked : SpectraMatch s o.spectra) :
    o.normalAllowance ≤ ((stressReport o s).normalRemainderUpper : ℝ) / 2 ^ 96 := by
  have viscous := (PowerPacket.scalar_encloses o.p s.normalViscous
    checked.normalViscous o.value_normalViscous).2
  have curvature := (PowerPacket.scalar_encloses o.p s.curvature
    checked.curvature o.value_curvatureNumerator).2
  have applied := (PowerPacket.scalar_encloses o.p s.normalApplied
    checked.normalApplied o.value_normalApplied).2
  have scale : 0 < (2 : ℝ) ^ 96 := by positivity
  have cap : 0 ≤ (o.slopeCap : ℝ) :=
    (slopeSquare_nonneg (o.slope 0)).trans (o.slopeSquare_le 0)
  let γ : ℝ := o.p.physical.1.surfaceTension
  have gamma : 0 ≤ 35 * γ / 16 := by
    have hγ : 0 ≤ γ := o.p.physical.2.surfaceTension.le
    positivity
  apply Rounding.remainderWord_encloses o.normalAllowance (normalScaledRemainder o s)
  unfold Operands.normalAllowance normalScaledRemainder
  push_cast
  calc
    _ = (o.slopeCap : ℝ) ^ 3 *
        (normRMS o.p (fun x => (o.physicalFields x).normalViscous) * (2 : ℝ) ^ 96 +
          (35 * γ / 16) * (normRMS o.p (fun x => (o.physicalFields x).curvature) * (2 : ℝ) ^ 96) +
          (5 / 16) * (normRMS o.p (fun x => (o.physicalFields x).normalApplied) * (2 : ℝ) ^ 96)) := by
        dsimp only [γ]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add ((le_div_iff₀ scale).mp viscous)
        (mul_le_mul_of_nonneg_left ((le_div_iff₀ scale).mp curvature) gamma))
        (mul_le_mul_of_nonneg_left ((le_div_iff₀ scale).mp applied) (by norm_num)))
      (pow_nonneg cap 3)

private theorem tangent_allowance_le_word (o : Operands) (s : StressFields IntegerSpectrum)
    (checked : SpectraMatch s o.spectra) :
    o.tangentAllowance ≤ ((stressReport o s).tangentRemainderUpper : ℝ) / 2 ^ 96 := by
  have viscous := (PowerPacket.tangent_encloses o.p s.tangentViscous
    checked.tangentViscous o.value_tangentViscous).2
  have applied := (PowerPacket.tangent_encloses o.p s.tangentApplied
    checked.tangentApplied o.value_tangentApplied).2
  have scale : 0 < (2 : ℝ) ^ 96 := by positivity
  have cap : 0 ≤ (o.slopeCap : ℝ) :=
    (slopeSquare_nonneg (o.slope 0)).trans (o.slopeSquare_le 0)
  apply Rounding.remainderWord_encloses o.tangentAllowance (tangentScaledRemainder o s)
  unfold Operands.tangentAllowance tangentScaledRemainder
  push_cast
  calc
    _ = (o.slopeCap : ℝ) ^ 3 *
        (tangentRMS o.p (fun x => (o.physicalFields x).tangentViscous) * (2 : ℝ) ^ 96 +
          (5 / 16) * (tangentRMS o.p (fun x => (o.physicalFields x).tangentApplied) * (2 : ℝ) ^ 96)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add ((le_div_iff₀ scale).mp viscous)
        (mul_le_mul_of_nonneg_left ((le_div_iff₀ scale).mp applied) (by norm_num)))
      (pow_nonneg cap 3)

/-- Each reported interval encloses an RMS of the signed normal scalar or
rotated tangent vector, over one normalized horizontal period. -/
theorem stressReport_encloses (o : Operands) (s : StressFields IntegerSpectrum)
    (checked : SpectraMatch s o.spectra) : (stressReport o s).Encloses o := by
  have normal := normal_allowance_le_word o s checked
  have tangent := tangent_allowance_le_word o s checked
  refine ⟨PowerPacket.scalar_encloses o.p s.normalFlat checked.normalFlat o.value_normalFlat,
    ?_, ?_, PowerPacket.tangent_encloses o.p s.tangentFlat checked.tangentFlat o.value_tangentFlat,
    ?_, ?_, normal, tangent⟩
  · exact RmsWords.expanded_encloses _ _ _ _ (Real.sqrt_nonneg _)
      (PowerPacket.scalar_encloses o.p s.normalFull checked.normalFull o.value_normalFull)
      (o.normalRMS_full_le_error.trans normal)
  · exact RmsWords.expanded_encloses _ _ _ _ (Real.sqrt_nonneg _)
      (PowerPacket.scalar_encloses o.p s.normalDifference checked.normalDifference o.value_normalDifference)
      (o.normalRMS_difference_le_error.trans normal)
  · exact RmsWords.expanded_encloses _ _ _ _ (Real.sqrt_nonneg _)
      (PowerPacket.tangent_encloses o.p s.tangentFull checked.tangentFull o.value_tangentFull)
      (o.tangentRMS_full_le_error.trans tangent)
  · exact RmsWords.expanded_encloses _ _ _ _ (Real.sqrt_nonneg _)
      (PowerPacket.tangent_encloses o.p s.tangentDifference checked.tangentDifference o.value_tangentDifference)
      (o.tangentRMS_difference_le_error.trans tangent)

/-- The only report check is equality of each signed integer coefficient with
the convolution derived from the receipt's original endpoint operands. -/
theorem successful_source_q96_enclosures (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (s : StressFields IntegerSpectrum) (checked : SpectraMatch s (sourceOperands receipt admitted).spectra) :
    (stressReport (sourceOperands receipt admitted) s).Encloses (sourceOperands receipt admitted) :=
  stressReport_encloses _ _ checked

theorem successful_commit_q96_enclosures (prepared : Prepared) (below : prepared.state.steps.val < U64.max)
    (admitted : AdmittedParameters prepared.receipt) (s : StressFields IntegerSpectrum)
    (checked : SpectraMatch s (sourceOperands prepared.receipt admitted).spectra) :
    let o := sourceOperands prepared.receipt admitted
    let committed := Navier.FreeSurfaceResponseDetailSource.Commit.committed prepared below
    Prepared.commit prepared = Result.ok (prepared.receipt, committed) ∧
      o.volume = GraphFlux.operandsFromState prepared.receipt (Continuation.wordState committed.state.values) ∧
      (stressReport o s).Encloses o := by
  obtain ⟨call, state⟩ := sourceOperands_of_commit prepared below admitted
  exact ⟨call, state, successful_source_q96_enclosures prepared.receipt admitted s checked⟩

end
end Navier.FreeSurfaceResponseCurl.GraphStress
