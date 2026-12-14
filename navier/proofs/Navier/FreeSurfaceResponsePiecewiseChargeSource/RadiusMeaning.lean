import Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls
import Mathlib.Analysis.Real.Sqrt

/-! The real recurrence enforced by the actual emitted radius checker.
Radius has units sqrt(J/m²), momentum charge J/m², kinematic charge J/(m² s),
and the unchanged original duration seconds. This theorem describes the pure
checker; source custody and the continuum hypotheses belong to its caller. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning

open free_surface.response.piecewise_flow.charge
open RadiusCalls

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Exact dyadic meaning, followed by the canonical rational-to-real map. -/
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
    simpa only [Canonical,if_pos significandZero] using canonical
  cases word with
  | mk significand exponent =>
    dsimp only at significandZero exponentZero ⊢
    rw [significandZero,exponentZero]

/-- All rational fields come from the successful emitted calls. The real
recurrence uses the same original duration and the same actual I/K quotients. -/
structure SuccessfulRadius (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : ExactCellCharge) (candidates : radius.RadiusCandidates) (output : radius.RadiusAssessment) : Prop
    extends EvaluationMeaning prior durationWord charge candidates output where
  prior_nonnegative : 0≤radiusReal prior.words
  returned_nonnegative : 0≤radiusReal output.radius.words
  duration_real_positive : 0<(OriginalWords.wordRational durationWord : ℝ)
  momentum_real_nonnegative : 0≤(OriginalWords.quotient charge.momentum : ℝ)
  kinematic_real_nonnegative : 0≤(OriginalWords.quotient charge.kinematic : ℝ)
  recurrence :
    Real.sqrt (radiusReal prior.words^2+(OriginalWords.quotient charge.momentum : ℝ)/4)+
      Real.sqrt ((OriginalWords.wordRational durationWord : ℝ)*(OriginalWords.quotient charge.kinematic : ℝ)/2)≤
        radiusReal output.radius.words

/-- No candidate inequality or arithmetic interface is assumed. Both square
bounds and the final sum bound follow from actual successful comparisons. -/
theorem evaluate_radius_successful (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : ExactCellCharge) (candidates : radius.RadiusCandidates) (output : radius.RadiusAssessment)
    (actual : radius.kernel.evaluate_radius prior durationWord charge candidates=ok (.Ok output)) :
    SuccessfulRadius prior durationWord charge candidates output := by
  have contact := RadiusCalls.evaluate_radius_successful prior durationWord charge candidates output actual
  have combinedBound : radiusReal prior.words^2+(OriginalWords.quotient charge.momentum : ℝ)/4≤
      radiusReal candidates.combined_root^2 := by
    dsimp only [radiusReal]
    exact_mod_cast contact.combined_bound
  have kinematicBound : (OriginalWords.wordRational durationWord : ℝ)*
      (OriginalWords.quotient charge.kinematic : ℝ)/2≤radiusReal candidates.kinematic_root^2 := by
    dsimp only [radiusReal]
    exact_mod_cast contact.kinematic_bound
  have sumBound : radiusReal candidates.combined_root+radiusReal candidates.kinematic_root≤
      radiusReal output.radius.words := by
    dsimp only [radiusReal]
    exact_mod_cast contact.sum_bound
  have firstRoot := Real.sqrt_le_iff.mpr ⟨radius_real_nonnegative candidates.combined_root,combinedBound⟩
  have secondRoot := Real.sqrt_le_iff.mpr ⟨radius_real_nonnegative candidates.kinematic_root,kinematicBound⟩
  exact {
    toEvaluationMeaning := contact
    prior_nonnegative := radius_real_nonnegative prior.words
    returned_nonnegative := radius_real_nonnegative output.radius.words
    duration_real_positive := by exact_mod_cast contact.duration_positive
    momentum_real_nonnegative := by exact_mod_cast contact.momentum_nonnegative
    kinematic_real_nonnegative := by exact_mod_cast contact.kinematic_nonnegative
    recurrence := (add_le_add firstRoot secondRoot).trans sumBound
  }

/-- The zero-only branches reject nonzero root/next words for zero targets. -/
theorem zero_targets_words (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : ExactCellCharge) (candidates : radius.RadiusCandidates) (output : radius.RadiusAssessment)
    (actual : radius.kernel.evaluate_radius prior durationWord charge candidates=ok (.Ok output))
    (combinedZero : radiusValue prior.words^2+OriginalWords.quotient charge.momentum/4=0)
    (kinematicZero : OriginalWords.wordRational durationWord*OriginalWords.quotient charge.kinematic/2=0) :
    output.radius.words={significand := 0#u64,exponent := 0#i32} := by
  have contact := RadiusCalls.evaluate_radius_successful prior durationWord charge candidates output actual
  exact canonical_zero_words output.radius.words contact.returned_canonical
    (contact.zero_targets combinedZero kinematicZero)

/-- Exact zero prior and zero charges force the exact canonical zero word.
For a positive prior, the checker permits loose outward candidates. -/
theorem zero_charge_from_zero (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : ExactCellCharge) (candidates : radius.RadiusCandidates) (output : radius.RadiusAssessment)
    (actual : radius.kernel.evaluate_radius prior durationWord charge candidates=ok (.Ok output))
    (priorZero : radiusValue prior.words=0)
    (momentumZero : OriginalWords.quotient charge.momentum=0)
    (kinematicZero : OriginalWords.quotient charge.kinematic=0) :
    output.radius.words={significand := 0#u64,exponent := 0#i32} := by
  apply zero_targets_words prior durationWord charge candidates output actual
  · rw [priorZero,momentumZero]
    norm_num
  · rw [kinematicZero,mul_zero,zero_div]

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning.evaluate_radius_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning.evaluate_radius_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning.zero_targets_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning.zero_targets_words

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning.zero_charge_from_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning.zero_charge_from_zero
