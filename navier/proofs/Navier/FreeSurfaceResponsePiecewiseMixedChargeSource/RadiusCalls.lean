import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CommonCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls

/-! Actual successful calls of the mixed radius checker. The shared helper
meanings cross namespaces only through CommonCalls' emitted-call equalities.
The mixed target construction and complete public return are proved here. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseMixedChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls

open Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev Words := Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.Words
abbrev Ratio := Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.Ratio
abbrev Charge := kernel.mixed.ExactMixedCellCharge
abbrev Candidates := radius.kernel.mixed.MixedRadiusCandidates
abbrev Targets := radius.kernel.mixed.MixedTargets

abbrev radiusValue : Words → ℚ :=
  Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.radiusValue
abbrev ratioValue : Ratio → ℚ :=
  Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.ratioValue
abbrev Canonical : Words → Prop :=
  Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.Canonical
abbrev PositiveDenominator : Ratio → Prop :=
  Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.PositiveDenominator

theorem radius_nonnegative (word : Words) : 0≤radiusValue word :=
  Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.radius_nonnegative word

theorem radius_zero_iff (word : Words) : radiusValue word=0 ↔ word.significand.val=0 :=
  Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.radius_zero_iff word

theorem canonical_exponent_bounds (word : Words) (canonical : Canonical word) :
    -1024≤word.exponent.val ∧ word.exponent.val≤1024 :=
  Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.canonical_exponent_bounds word canonical

theorem validate_successful (word : Words)
    (actual : radius.validate word=ok (.Ok ())) : Canonical word := by
  rw [CommonCalls.radius_validate_call] at actual
  exact Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.validate_successful word actual

theorem represented_successful (ctx : Context) (word : Words) (output : Ratio) (next : Context)
    (actual : radius.kernel.represented ctx word=ok (.Ok output,next)) :
    Canonical word ∧ PositiveDenominator output ∧ ratioValue output=radiusValue word := by
  rw [CommonCalls.radius_represented_call] at actual
  exact Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.represented_successful
    ctx word output next actual

theorem square_successful (ctx : Context) (input output : Ratio)
    (positive : PositiveDenominator input) (next : Context)
    (actual : radius.kernel.square ctx input=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=ratioValue input^2 := by
  rw [CommonCalls.radius_square_call] at actual
  exact Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.square_successful
    ctx input output positive next actual

theorem original_ratio_successful (ctx : Context) (value : ExactChargeRatio)
    (output : Ratio) (next : Context)
    (actual : radius.kernel.original_ratio ctx value=ok (.Ok output,next)) :
    0<natDenote value.denominator ∧ PositiveDenominator output ∧
      ratioValue output=Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords.quotient value := by
  rw [CommonCalls.radius_original_ratio_call] at actual
  exact Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.original_ratio_successful
    ctx value output next actual

theorem divided_successful (ctx : Context) (input output : Ratio) (divisor : U64)
    (positive : PositiveDenominator input) (divisorPositive : 0<divisor.val) (next : Context)
    (actual : radius.kernel.divided ctx input divisor=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=ratioValue input/(divisor.val : ℚ) := by
  rw [CommonCalls.radius_divided_call] at actual
  exact Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.divided_successful
    ctx input output divisor positive divisorPositive next actual

theorem add_successful (ctx : Context) (left right output : Ratio)
    (leftPositive : PositiveDenominator left) (rightPositive : PositiveDenominator right) (next : Context)
    (actual : radius.kernel.add ctx left right=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=ratioValue left+ratioValue right := by
  rw [CommonCalls.radius_add_call] at actual
  exact Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.add_successful
    ctx left right output leftPositive rightPositive next actual

theorem duration_successful (ctx : Context) (word : U64) (output : Ratio) (next : Context)
    (actual : radius.kernel.duration ctx word=ok (.Ok output,next)) :
    Navier.SourceProofs.Word.exponent word<2047 ∧
      0<Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords.wordRational word ∧
      PositiveDenominator output ∧
      ratioValue output=Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords.wordRational word := by
  rw [CommonCalls.radius_duration_call] at actual
  exact Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.duration_successful
    ctx word output next actual

theorem product_successful (ctx : Context) (left right output : Ratio)
    (leftPositive : PositiveDenominator left) (rightPositive : PositiveDenominator right) (next : Context)
    (actual : radius.kernel.product ctx left right=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=ratioValue left*ratioValue right := by
  rw [CommonCalls.radius_product_call] at actual
  exact Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.product_successful
    ctx left right output leftPositive rightPositive next actual

theorem root_check_successful (ctx : Context) (target : Ratio)
    (positive : PositiveDenominator target) (word : Words) (output : Ratio) (next : Context)
    (actual : radius.kernel.root_check ctx target word=ok (.Ok output,next)) :
    Canonical word ∧ PositiveDenominator output ∧ ratioValue output=radiusValue word ∧
      ratioValue target≤radiusValue word^2 ∧ (ratioValue target=0 → radiusValue word=0) := by
  rw [CommonCalls.radius_root_check_call] at actual
  exact Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.root_check_successful
    ctx target positive word output next actual

theorem sum_check_successful (ctx : Context) (first second : Ratio)
    (firstPositive : PositiveDenominator first) (secondPositive : PositiveDenominator second)
    (word : Words) (next : Context)
    (actual : radius.kernel.sum_check ctx first second word=ok (.Ok (),next)) :
    Canonical word ∧ ratioValue first+ratioValue second≤radiusValue word ∧
      (ratioValue first+ratioValue second=0 → radiusValue word=0) := by
  rw [CommonCalls.radius_sum_check_call] at actual
  exact Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.sum_check_successful
    ctx first second firstPositive secondPositive word next actual

/- These tuple/Try decompositions use the new emitted branch functions. Error
branches cannot yield the public Ok return, including conversions of errors. -/
private theorem converted_error_impossible {B E F : Type} (convert : core.convert.From F E)
    (error : E) (context : Context) (output : B) (final : Context)
    (actual : (do
      let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual B convert (.Err error)
      ok (refused,context))=ok (.Ok output,final)) : False := by
  unfold core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual at actual
  cases converted : convert.from error <;> simp [converted] at actual

private theorem converted_error_result_impossible {B E F : Type} (convert : core.convert.From F E)
    (error : E) (output : B)
    (actual : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      B convert (.Err error)=ok (.Ok output)) : False := by
  unfold core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual at actual
  cases converted : convert.from error <;> simp [converted] at actual

syntax "mixed_radius_context_step " ident ident ident ident " at " ident : tactic
macro_rules
  | `(tactic| mixed_radius_context_step $value:ident $context:ident $called:ident $tail:ident at $actual:ident) =>
    `(tactic|
      (obtain ⟨⟨returned,$context⟩,$called,$tail⟩ := bind_success _ _ _ $actual
       simp only [uncurry_apply_pair] at $tail:ident
       have has_value : ∃ input,returned=core.result.Result.Ok input := by
         cases returned with
         | Ok input => exact ⟨input,rfl⟩
         | Err error =>
           rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
           exact False.elim (converted_error_impossible _ _ _ _ _ $tail)
       obtain ⟨$value,returnedEq⟩ := has_value
       rw [returnedEq] at $called:ident $tail:ident
       rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
       dsimp! only at $tail:ident))

syntax "mixed_radius_pure_step " ident ident ident " at " ident : tactic
macro_rules
  | `(tactic| mixed_radius_pure_step $value:ident $called:ident $tail:ident at $actual:ident) =>
    `(tactic|
      (obtain ⟨returned,$called,$tail⟩ := bind_success _ _ _ $actual
       have has_value : ∃ input,returned=core.result.Result.Ok input := by
         cases returned with
         | Ok input => exact ⟨input,rfl⟩
         | Err error =>
           rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
           simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at $tail:ident
       obtain ⟨$value,returnedEq⟩ := has_value
       rw [returnedEq] at $called:ident $tail:ident
       rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
       dsimp! only at $tail:ident))

syntax "mixed_radius_context_result_step " ident ident ident ident " at " ident : tactic
macro_rules
  | `(tactic| mixed_radius_context_result_step $value:ident $context:ident $called:ident $tail:ident at $actual:ident) =>
    `(tactic|
      (obtain ⟨⟨returned,$context⟩,$called,$tail⟩ := bind_success _ _ _ $actual
       simp only [uncurry_apply_pair] at $tail:ident
       have has_value : ∃ input,returned=core.result.Result.Ok input := by
         cases returned with
         | Ok input => exact ⟨input,rfl⟩
         | Err error =>
           rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
           exact False.elim (converted_error_result_impossible _ _ _ $tail)
       obtain ⟨$value,returnedEq⟩ := has_value
       rw [returnedEq] at $called:ident $tail:ident
       rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
       dsimp! only at $tail:ident))

open Navier.FreeSurfaceResponsePiecewiseChargeSource

structure TargetsMeaning (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : Charge) (output : Targets) : Prop where
  prior_canonical : Canonical prior.words
  duration_finite : Navier.SourceProofs.Word.exponent durationWord<2047
  duration_positive : 0<OriginalWords.wordRational durationWord
  strain_denominator : 0<natDenote charge.strain_dual.denominator
  hilbert_denominator : 0<natDenote charge.hilbert.denominator
  strain_nonnegative : 0≤OriginalWords.quotient charge.strain_dual
  hilbert_nonnegative : 0≤OriginalWords.quotient charge.hilbert
  combined_positive : PositiveDenominator output.combined
  hilbert_positive : PositiveDenominator output.hilbert
  combined_value : ratioValue output.combined=radiusValue prior.words^2+OriginalWords.quotient charge.strain_dual/4
  hilbert_value : ratioValue output.hilbert=OriginalWords.wordRational durationWord*OriginalWords.quotient charge.hilbert/2

theorem targets_successful (ctx : Context) (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : Charge) (output : Targets) (next : Context)
    (actual : radius.kernel.mixed.targets ctx prior durationWord charge=ok (.Ok output,next)) :
    TargetsMeaning prior durationWord charge output := by
  unfold radius.kernel.mixed.targets at actual
  mixed_radius_context_step represented afterPrior representedCall tail at actual
  have representedMeaning := represented_successful ctx prior.words represented afterPrior representedCall
  mixed_radius_context_step squared afterSquare squareCall tail at tail
  have squareMeaning := square_successful afterPrior represented squared representedMeaning.2.1 afterSquare squareCall
  simp only [kernel.mixed.ExactMixedCellCharge.impl.strain_dual,bind_tc_ok] at tail
  mixed_radius_context_step strain afterStrain strainCall tail at tail
  have strainMeaning := original_ratio_successful afterSquare charge.strain_dual strain afterStrain strainCall
  mixed_radius_context_step quarter afterQuarter quarterCall tail at tail
  have quarterMeaning := divided_successful afterStrain strain quarter 4#u64 strainMeaning.2.1 (by decide) afterQuarter quarterCall
  mixed_radius_context_step combined afterCombined combinedCall tail at tail
  have combinedMeaning := add_successful afterQuarter squared quarter combined squareMeaning.1 quarterMeaning.1 afterCombined combinedCall
  mixed_radius_context_step duration afterDuration durationCall tail at tail
  have durationMeaning := duration_successful afterCombined durationWord duration afterDuration durationCall
  simp only [kernel.mixed.ExactMixedCellCharge.impl.hilbert,bind_tc_ok] at tail
  mixed_radius_context_step hilbert afterHilbert hilbertCall tail at tail
  have hilbertMeaning := original_ratio_successful afterDuration charge.hilbert hilbert afterHilbert hilbertCall
  mixed_radius_context_step product afterProduct productCall tail at tail
  have productMeaning := product_successful afterHilbert duration hilbert product durationMeaning.2.2.1 hilbertMeaning.2.1 afterProduct productCall
  mixed_radius_context_step half afterHalf halfCall tail at tail
  have halfMeaning := divided_successful afterProduct product half 2#u64 productMeaning.1 (by decide) afterHalf halfCall
  have same : ({combined,hilbert := half} : Targets)=output := by
    exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
  rw [←same]
  refine {
    prior_canonical := representedMeaning.1
    duration_finite := durationMeaning.1
    duration_positive := durationMeaning.2.1
    strain_denominator := strainMeaning.1
    hilbert_denominator := hilbertMeaning.1
    strain_nonnegative := by unfold OriginalWords.quotient; positivity
    hilbert_nonnegative := by unfold OriginalWords.quotient; positivity
    combined_positive := combinedMeaning.1
    hilbert_positive := halfMeaning.1
    combined_value := ?_
    hilbert_value := ?_
  }
  · simpa only [squareMeaning.2,representedMeaning.2.2,quarterMeaning.2,strainMeaning.2.2,
      show (4#u64 : U64).val=4 from rfl,Nat.cast_ofNat] using combinedMeaning.2
  · simpa only [productMeaning.2,durationMeaning.2.2.2,hilbertMeaning.2.2,
      show (2#u64 : U64).val=2 from rfl,Nat.cast_ofNat] using halfMeaning.2

structure EvaluationMeaning (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : Charge) (candidates : Candidates) (output : radius.RadiusAssessment) : Prop where
  prior_canonical : Canonical prior.words
  combined_canonical : Canonical candidates.combined_root
  hilbert_canonical : Canonical candidates.hilbert_root
  next_canonical : Canonical candidates.next
  returned_canonical : Canonical output.radius.words
  duration_finite : Navier.SourceProofs.Word.exponent durationWord<2047
  duration_positive : 0<OriginalWords.wordRational durationWord
  strain_denominator : 0<natDenote charge.strain_dual.denominator
  hilbert_denominator : 0<natDenote charge.hilbert.denominator
  strain_nonnegative : 0≤OriginalWords.quotient charge.strain_dual
  hilbert_nonnegative : 0≤OriginalWords.quotient charge.hilbert
  returned_words : output.radius.words=candidates.next
  combined_bound : radiusValue prior.words^2+OriginalWords.quotient charge.strain_dual/4≤
    radiusValue candidates.combined_root^2
  hilbert_bound : OriginalWords.wordRational durationWord*OriginalWords.quotient charge.hilbert/2≤
    radiusValue candidates.hilbert_root^2
  sum_bound : radiusValue candidates.combined_root+radiusValue candidates.hilbert_root≤
    radiusValue output.radius.words
  combined_zero : radiusValue prior.words^2+OriginalWords.quotient charge.strain_dual/4=0 →
    radiusValue candidates.combined_root=0
  hilbert_zero : OriginalWords.wordRational durationWord*OriginalWords.quotient charge.hilbert/2=0 →
    radiusValue candidates.hilbert_root=0
  zero_targets : radiusValue prior.words^2+OriginalWords.quotient charge.strain_dual/4=0 →
    OriginalWords.wordRational durationWord*OriginalWords.quotient charge.hilbert/2=0 →
    radiusValue output.radius.words=0

/-- Every root and sum bound is a consequence of actual accepted comparisons.
Loose outward candidates remain valid whenever their guarded targets permit. -/
theorem evaluate_radius_successful (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : Charge) (candidates : Candidates) (output : radius.RadiusAssessment)
    (actual : radius.kernel.mixed.evaluate_radius prior durationWord charge candidates=ok (.Ok output)) :
    EvaluationMeaning prior durationWord charge candidates output := by
  unfold radius.kernel.mixed.evaluate_radius at actual
  mixed_radius_pure_step priorValidated priorCall tail at actual
  cases priorValidated
  have priorCanonical := validate_successful prior.words priorCall
  mixed_radius_pure_step combinedValidated combinedValidateCall tail at tail
  cases combinedValidated
  have combinedCanonical := validate_successful candidates.combined_root combinedValidateCall
  mixed_radius_pure_step hilbertValidated hilbertValidateCall tail at tail
  cases hilbertValidated
  have hilbertCanonical := validate_successful candidates.hilbert_root hilbertValidateCall
  mixed_radius_pure_step nextValidated nextValidateCall tail at tail
  cases nextValidated
  have nextCanonical := validate_successful candidates.next nextValidateCall
  obtain ⟨context,_,tail⟩ := bind_success _ _ _ tail
  mixed_radius_context_result_step targets afterTargets targetsCall tail at tail
  have targetsMeaning := targets_successful {context with stage := ChargeStage.Combine}
    prior durationWord charge targets afterTargets targetsCall
  mixed_radius_context_result_step first afterFirst firstCall tail at tail
  have firstMeaning := root_check_successful afterTargets targets.combined targetsMeaning.combined_positive
    candidates.combined_root first afterFirst firstCall
  mixed_radius_context_result_step second afterSecond secondCall tail at tail
  have secondMeaning := root_check_successful afterFirst targets.hilbert targetsMeaning.hilbert_positive
    candidates.hilbert_root second afterSecond secondCall
  mixed_radius_context_result_step accepted afterSum sumCall tail at tail
  cases accepted
  have sumMeaning := sum_check_successful afterSecond first second firstMeaning.2.1
    secondMeaning.2.1 candidates.next afterSum sumCall
  have outputEq := core.result.Result.Ok.inj (Result.ok.inj tail)
  have wordsEq : output.radius.words=candidates.next := by rw [←outputEq]
  have firstZero : radiusValue prior.words^2+OriginalWords.quotient charge.strain_dual/4=0 →
      radiusValue candidates.combined_root=0 := by
    intro zero
    exact firstMeaning.2.2.2.2 (targetsMeaning.combined_value.trans zero)
  have secondZero : OriginalWords.wordRational durationWord*OriginalWords.quotient charge.hilbert/2=0 →
      radiusValue candidates.hilbert_root=0 := by
    intro zero
    exact secondMeaning.2.2.2.2 (targetsMeaning.hilbert_value.trans zero)
  refine {
    prior_canonical := priorCanonical
    combined_canonical := combinedCanonical
    hilbert_canonical := hilbertCanonical
    next_canonical := nextCanonical
    returned_canonical := by rw [wordsEq]; exact nextCanonical
    duration_finite := targetsMeaning.duration_finite
    duration_positive := targetsMeaning.duration_positive
    strain_denominator := targetsMeaning.strain_denominator
    hilbert_denominator := targetsMeaning.hilbert_denominator
    strain_nonnegative := targetsMeaning.strain_nonnegative
    hilbert_nonnegative := targetsMeaning.hilbert_nonnegative
    returned_words := wordsEq
    combined_bound := by simpa only [targetsMeaning.combined_value] using firstMeaning.2.2.2.1
    hilbert_bound := by simpa only [targetsMeaning.hilbert_value] using secondMeaning.2.2.2.1
    sum_bound := ?_
    combined_zero := firstZero
    hilbert_zero := secondZero
    zero_targets := ?_
  }
  · rw [wordsEq]
    simpa only [firstMeaning.2.2.1,secondMeaning.2.2.1] using sumMeaning.2.1
  · intro combinedZero hilbertZero
    rw [wordsEq]
    apply sumMeaning.2.2
    rw [firstMeaning.2.2.1,secondMeaning.2.2.1,firstZero combinedZero,secondZero hilbertZero,add_zero]

end
end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls.targets_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls.targets_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls.root_check_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls.root_check_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls.sum_check_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls.sum_check_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls.evaluate_radius_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusCalls.evaluate_radius_successful
