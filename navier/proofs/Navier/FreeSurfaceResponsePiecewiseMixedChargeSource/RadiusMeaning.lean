import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls
import Mathlib.Analysis.Real.Sqrt

/-! Real outward meaning of the actual mixed checker. Radius is sqrt(J/m²),
I_mix is J/m², J is J/(m² s), and duration is the original positive word in
seconds. Physical initial discrepancy and history custody are separate. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseMixedChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning

open free_surface.response.piecewise_flow.charge
open Navier.FreeSurfaceResponsePiecewiseChargeSource
open Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Rational dyadic meaning followed by the exact rational-to-real map. -/
def radiusReal (word : Words) : ℝ := (radiusValue word : ℝ)

theorem radius_real_nonnegative (word : Words) : 0≤radiusReal word := by
  unfold radiusReal
  exact_mod_cast radius_nonnegative word

theorem canonical_zero_words (word : Words) (canonical : Canonical word)
    (zero : radiusValue word=0) :
    word={significand := 0#u64,exponent := 0#i32} := by
  have significandZero : word.significand=0#u64 :=
    UScalar.eq_of_val_eq ((radius_zero_iff word).mp zero)
  have exponentZero : word.exponent=0#i32 := by
    simpa only [Canonical,Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.Canonical,
      if_pos significandZero] using canonical
  cases word with
  | mk significand exponent =>
    dsimp only at significandZero exponentZero ⊢
    rw [significandZero,exponentZero]

structure SuccessfulRadius (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : Charge) (candidates : Candidates) (output : radius.RadiusAssessment) : Prop
    extends EvaluationMeaning prior durationWord charge candidates output where
  prior_exponent_bounds : -1024≤prior.words.exponent.val ∧ prior.words.exponent.val≤1024
  returned_exponent_bounds : -1024≤output.radius.words.exponent.val ∧ output.radius.words.exponent.val≤1024
  prior_nonnegative : 0≤radiusReal prior.words
  returned_nonnegative : 0≤radiusReal output.radius.words
  duration_real_positive : 0<(OriginalWords.wordRational durationWord : ℝ)
  strain_real_nonnegative : 0≤(OriginalWords.quotient charge.strain_dual : ℝ)
  hilbert_real_nonnegative : 0≤(OriginalWords.quotient charge.hilbert : ℝ)
  recurrence :
    Real.sqrt (radiusReal prior.words^2+(OriginalWords.quotient charge.strain_dual : ℝ)/4)+
      Real.sqrt ((OriginalWords.wordRational durationWord : ℝ)*(OriginalWords.quotient charge.hilbert : ℝ)/2)≤
        radiusReal output.radius.words

/-- No arithmetic correctness or candidate inequality is a caller premise.
Both roots and their sum are enclosed by actual successful guarded calls. -/
theorem evaluate_radius_successful (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : Charge) (candidates : Candidates) (output : radius.RadiusAssessment)
    (actual : radius.kernel.mixed.evaluate_radius prior durationWord charge candidates=ok (.Ok output)) :
    SuccessfulRadius prior durationWord charge candidates output := by
  have contact := RadiusCalls.evaluate_radius_successful prior durationWord charge candidates output actual
  have combinedBound : radiusReal prior.words^2+(OriginalWords.quotient charge.strain_dual : ℝ)/4≤
      radiusReal candidates.combined_root^2 := by
    dsimp only [radiusReal]
    exact_mod_cast contact.combined_bound
  have hilbertBound : (OriginalWords.wordRational durationWord : ℝ)*
      (OriginalWords.quotient charge.hilbert : ℝ)/2≤radiusReal candidates.hilbert_root^2 := by
    dsimp only [radiusReal]
    exact_mod_cast contact.hilbert_bound
  have sumBound : radiusReal candidates.combined_root+radiusReal candidates.hilbert_root≤
      radiusReal output.radius.words := by
    dsimp only [radiusReal]
    exact_mod_cast contact.sum_bound
  have firstRoot := Real.sqrt_le_iff.mpr
    ⟨radius_real_nonnegative candidates.combined_root,combinedBound⟩
  have secondRoot := Real.sqrt_le_iff.mpr
    ⟨radius_real_nonnegative candidates.hilbert_root,hilbertBound⟩
  exact {
    toEvaluationMeaning := contact
    prior_exponent_bounds := canonical_exponent_bounds prior.words contact.prior_canonical
    returned_exponent_bounds := canonical_exponent_bounds output.radius.words contact.returned_canonical
    prior_nonnegative := radius_real_nonnegative prior.words
    returned_nonnegative := radius_real_nonnegative output.radius.words
    duration_real_positive := by exact_mod_cast contact.duration_positive
    strain_real_nonnegative := by exact_mod_cast contact.strain_nonnegative
    hilbert_real_nonnegative := by exact_mod_cast contact.hilbert_nonnegative
    recurrence := (add_le_add firstRoot secondRoot).trans sumBound
  }

/-- Each zero-target root is itself the canonical zero word. -/
theorem zero_root_words (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : Charge) (candidates : Candidates) (output : radius.RadiusAssessment)
    (actual : radius.kernel.mixed.evaluate_radius prior durationWord charge candidates=ok (.Ok output)) :
    (radiusValue prior.words^2+OriginalWords.quotient charge.strain_dual/4=0 →
      candidates.combined_root={significand := 0#u64,exponent := 0#i32}) ∧
    (OriginalWords.wordRational durationWord*OriginalWords.quotient charge.hilbert/2=0 →
      candidates.hilbert_root={significand := 0#u64,exponent := 0#i32}) := by
  have contact := RadiusCalls.evaluate_radius_successful prior durationWord charge candidates output actual
  exact ⟨fun zero => canonical_zero_words candidates.combined_root contact.combined_canonical
      (contact.combined_zero zero),
    fun zero => canonical_zero_words candidates.hilbert_root contact.hilbert_canonical
      (contact.hilbert_zero zero)⟩

theorem zero_targets_words (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : Charge) (candidates : Candidates) (output : radius.RadiusAssessment)
    (actual : radius.kernel.mixed.evaluate_radius prior durationWord charge candidates=ok (.Ok output))
    (combinedZero : radiusValue prior.words^2+OriginalWords.quotient charge.strain_dual/4=0)
    (hilbertZero : OriginalWords.wordRational durationWord*OriginalWords.quotient charge.hilbert/2=0) :
    output.radius.words={significand := 0#u64,exponent := 0#i32} := by
  have contact := RadiusCalls.evaluate_radius_successful prior durationWord charge candidates output actual
  exact canonical_zero_words output.radius.words contact.returned_canonical
    (contact.zero_targets combinedZero hilbertZero)

/-- This equality requires zero incoming radius as well as zero charges.
Positive incoming radii may accept loose outward candidates even with no charge. -/
theorem zero_charge_from_zero (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : Charge) (candidates : Candidates) (output : radius.RadiusAssessment)
    (actual : radius.kernel.mixed.evaluate_radius prior durationWord charge candidates=ok (.Ok output))
    (priorZero : radiusValue prior.words=0)
    (strainZero : OriginalWords.quotient charge.strain_dual=0)
    (hilbertZero : OriginalWords.quotient charge.hilbert=0) :
    output.radius.words={significand := 0#u64,exponent := 0#i32} := by
  apply zero_targets_words prior durationWord charge candidates output actual
  · rw [priorZero,strainZero]
    norm_num
  · rw [hilbertZero,mul_zero,zero_div]

end
end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning.evaluate_radius_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning.evaluate_radius_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning.zero_root_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning.zero_root_words

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning.zero_targets_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning.zero_targets_words

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning.zero_charge_from_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning.zero_charge_from_zero
