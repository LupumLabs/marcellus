import Max.Heat.HeatFold
import Max.Heat.EnclosureArithmetic
import Max.Heat.PortHeat

/-! The production norm computation retains finite lower evidence even when
its upper estimate is temporarily positive infinity. -/

namespace Max.HeatPortBounds

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.RootOrder
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open Max.EnclosureArithmetic (Contains RoundsCorrectly)
open Max.HeatFold Max.HeatWord
open MaxEnclosureArithmeticSource (FloatOps)
open scoped max.binary64

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
  core.convert.FromSame MaxHeatEnclosureSource.core.option.Option.ok_or bind_tc_ok

abbrev rangeError : heat.HeatCertificateError := .EnclosureRange none

abbrev pairWords (a b : U64) : Slice U64 := (Array.make 2#usize [a, b]).to_slice
abbrev fourWords (a b c d : U64) : Slice U64 := (Array.make 4#usize [a, b, c, d]).to_slice

@[simp] theorem pairWords_value (a b : U64) :
    ((pairWords a b).val.map wordValue).sum = wordValue a + wordValue b := by
  simp [Array.to_slice, Array.make]

@[simp] theorem fourWords_value (a b c d : U64) :
    ((fourWords a b c d).val.map wordValue).sum =
      wordValue a + wordValue b + wordValue c + wordValue d := by
  simp [Array.to_slice, Array.make, add_assoc]

/-- The triangle and reverse triangle interval before binary64 endpoint
construction. Its lower bound also supplies nonnegativity of the heat. -/
def NormEvidence (replay : Bounds) (gap : U64) (heat : ℝ) : Prop :=
  (max 0 (Real.sqrt (wordValue replay.lower) - Real.sqrt (wordValue gap))) ^ 2 ≤ heat ∧
    heat ≤ (Real.sqrt (wordValue replay.upper) + Real.sqrt (wordValue gap)) ^ 2

/-- The lower word is finite. The upper word can be a finite bound or the
temporary positive infinity sentinel used during tightening. -/
structure CandidatesContain (bounds : Bounds) (heat : ℝ) : Prop where
  lowerFinite : FiniteWord bounds.lower
  lower_le : wordValue bounds.lower ≤ heat
  upper : UpperCandidate bounds.upper heat

theorem CandidatesContain.finite {bounds : Bounds} {heat : ℝ}
    (evidence : CandidatesContain bounds heat) (upperFinite : FiniteWord bounds.upper) :
    Contains bounds heat :=
  ⟨evidence.lowerFinite, upperFinite, evidence.lower_le, evidence.upper.finite upperFinite⟩

theorem norm_zero_gap {replay : Bounds} {gap : U64} {heat : ℝ}
    (lowerFinite : FiniteWord replay.lower) (upperFinite : FiniteWord replay.upper)
    (replayNonneg : 0 ≤ wordValue replay.upper) (zero : wordValue gap = 0)
    (norm : NormEvidence replay gap heat) :
    Contains replay heat := by
  obtain ⟨lower, upper⟩ := norm
  rw [zero, Real.sqrt_zero, sub_zero, max_eq_right (Real.sqrt_nonneg _)] at lower
  rw [zero, Real.sqrt_zero, add_zero, Real.sq_sqrt replayNonneg] at upper
  refine ⟨lowerFinite, upperFinite, ?_, upper⟩
  rcases le_or_gt 0 (wordValue replay.lower) with nonnegative | negative
  · rwa [Real.sq_sqrt nonnegative] at lower
  · exact negative.le.trans ((sq_nonneg _).trans lower)

open core.result.Result.Insts.CoreOpsTry (branch)
open core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible (from_residual)

private abbrev returnError :=
  from_residual Bounds (core.convert.FromSame heat.HeatCertificateError)

private def normWithUpper (available : Allocation) (float : FloatOps)
    (replay : Bounds) (gap gapRoot upper : U64) : Result (HeatResult Bounds) := do
  if valueUnits gap < valueUnits replay.lower then do
    let proposed ← sqrt_bounds float replay.lower
    let rootResult ← MaxHeatEnclosureSource.core.option.Option.ok_or proposed rangeError
    let rootBranch ← branch rootResult
    match rootBranch with
    | .Continue root => do
      let added ← add_bounds available (pairWords root.lower (gapRoot ^^^ 9223372036854775808#u64)) none
      let sumBranch ← branch added
      match sumBranch with
      | .Continue delta => do
        let radius := maxWord delta.lower 0#u64
        let squared ← product_bounds float radius radius
        let squaredResult ← MaxHeatEnclosureSource.core.option.Option.ok_or squared rangeError
        let squaredBranch ← branch squaredResult
        match squaredBranch with
        | .Continue result => ok (.Ok { result with upper })
        | .Break error => returnError error
      | .Break error => returnError error
    | .Break error => returnError error
  else ok (.Ok ⟨0#u64, upper⟩)

private theorem normWithUpper_sound {available : Allocation} {float : FloatOps}
    (rounding : RoundsCorrectly float) {replay : Bounds} {gap gapRoot upper : U64}
    {heat : ℝ} {out : Bounds}
    (lowerFinite : FiniteWord replay.lower)
    (gapNonnegative : 0 ≤ wordValue gap)
    (gapRootBound : Real.sqrt (wordValue gap) ≤ wordValue gapRoot)
    (norm : NormEvidence replay gap heat) (upperBound : UpperCandidate upper heat)
    (accepted : normWithUpper available float replay gap gapRoot upper = ok (.Ok out)) :
    CandidatesContain out heat := by
  unfold normWithUpper at accepted
  by_cases above : valueUnits gap < valueUnits replay.lower
  · have lowerNonnegative : 0 ≤ wordValue replay.lower :=
      gapNonnegative.trans (Max.HeatWord.value_lt_iff _ _ |>.2 above).le
    simp only [if_pos above] at accepted
    cases rootRun : sqrt_bounds float replay.lower with
    | fail | div => simp [rootRun] at accepted
    | ok rootOption =>
      cases rootOption with
      | none => simp [rootRun] at accepted
      | some root =>
        have rootBound := Max.EnclosureArithmetic.sqrt_bounds_sound lowerFinite lowerNonnegative rootRun
        simp only [rootRun, MaxHeatEnclosureSource.core.option.Option.ok_or, branch, bind_tc_ok] at accepted
        cases deltaRun : add_bounds available (pairWords root.lower (gapRoot ^^^ 9223372036854775808#u64)) none with
        | fail | div => simp [deltaRun] at accepted
        | ok deltaResult =>
          cases deltaResult with
          | Err error => simp [deltaRun] at accepted
          | Ok delta =>
            have deltaBound := add_bounds_sound deltaRun
            have deltaLower : wordValue delta.lower ≤ wordValue root.lower - wordValue gapRoot := by
              simpa only [pairWords_value, value_opposite, sub_eq_add_neg] using deltaBound.lower_le
            let radius := maxWord delta.lower 0#u64
            have radiusFinite : FiniteWord radius := max_finite deltaBound.lowerFinite zero_finite
            have radiusNonneg : 0 ≤ wordValue radius := by
              simp [radius, max_value]
            have radius_le :
                wordValue radius ≤ max 0 (Real.sqrt (wordValue replay.lower) - Real.sqrt (wordValue gap)) := by
              rw [show wordValue radius = max (wordValue delta.lower) 0 by simp [radius, max_value]]
              apply max_le
              · refine le_max_of_le_right ?_
                linarith only [deltaLower, rootBound.lower_le, gapRootBound]
              · exact le_max_left _ _
            cases squareRun : product_bounds float radius radius with
            | fail | div => simp [deltaRun, radius, squareRun, returnError] at accepted
            | ok squareOption =>
              cases squareOption with
              | none => simp [deltaRun, radius, squareRun, returnError] at accepted
              | some square =>
                have squareBound := Max.EnclosureArithmetic.product_bounds_sound rounding
                  radiusFinite radiusFinite squareRun
                have same : { square with upper } = out := by simpa [deltaRun, radius, squareRun] using accepted
                subst out
                have squared := pow_le_pow_left₀ radiusNonneg radius_le 2
                exact ⟨squareBound.lowerFinite,
                  (by simpa only [pow_two] using squareBound.lower_le : wordValue square.lower ≤ wordValue radius ^ 2)
                    |>.trans (squared.trans norm.1), upperBound⟩
  · have same : (⟨0#u64, upper⟩ : Bounds) = out := by simpa [above] using accepted
    subst out
    exact ⟨zero_finite, by simpa only [value_zero] using (sq_nonneg _).trans norm.1, upperBound⟩

private theorem norm_upper_cross {replay : Bounds} {gap gapRoot : U64} {heat : ℝ}
    {replayRoot product : Bounds} (replayNonnegative : 0 ≤ wordValue replay.upper)
    (gapNonnegative : 0 ≤ wordValue gap)
    (gapRootBound : Real.sqrt (wordValue gap) ≤ wordValue gapRoot)
    (norm : NormEvidence replay gap heat)
    (replayRootBound : Contains replayRoot (Real.sqrt (wordValue replay.upper)))
    (productBound : Contains product (wordValue replayRoot.upper * wordValue gapRoot)) :
    heat ≤ wordValue replay.upper + wordValue gap + wordValue product.upper + wordValue product.upper := by
  have crossed : Real.sqrt (wordValue replay.upper) * Real.sqrt (wordValue gap) ≤ wordValue product.upper :=
    (mul_le_mul replayRootBound.le_upper gapRootBound (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans replayRootBound.le_upper)).trans productBound.le_upper
  nlinarith only [norm.2, crossed, Real.sq_sqrt replayNonnegative, Real.sq_sqrt gapNonnegative]

/-- Every successful norm run supplies a finite lower endpoint and an
upper candidate containing the heat specified by the exact norm bounds. -/
theorem enclose_norm_heat_sound {available : Allocation} {float : FloatOps}
    (rounding : RoundsCorrectly float) {replay : Bounds} {gap gapRoot : U64}
    {heat : ℝ} {out : Bounds} (lowerFinite : FiniteWord replay.lower)
    (upperFinite : FiniteWord replay.upper) (replayNonnegative : 0 ≤ wordValue replay.upper)
    (gapNonnegative : 0 ≤ wordValue gap) (gapRootFinite : FiniteWord gapRoot)
    (gapRootBound : Real.sqrt (wordValue gap) ≤ wordValue gapRoot)
    (norm : NormEvidence replay gap heat)
    (accepted : enclose_norm_heat available float replay gap gapRoot = ok (.Ok out)) :
    CandidatesContain out heat := by
  unfold enclose_norm_heat at accepted
  cases rootRun : sqrt_bounds float replay.upper with
  | fail | div => simp [rootRun] at accepted
  | ok rootResult =>
    cases rootResult with
    | none => simp [rootRun] at accepted
    | some root =>
      have rootBound := Max.EnclosureArithmetic.sqrt_bounds_sound upperFinite replayNonnegative rootRun
      simp only [rootRun, bind_tc_ok, MaxHeatEnclosureSource.core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch] at accepted
      cases crossRun : product_bounds float root.upper gapRoot with
      | fail | div => simp [crossRun] at accepted
      | ok crossOption =>
        cases crossOption with
        | none =>
          have finish : normWithUpper available float replay gap gapRoot infinityWord = ok (.Ok out) := by
            simp [crossRun, core.f64.U64.INFINITY, binary64.less, binary64.max, normWithUpper,
              lift, returnError, rangeError, pairWords] at accepted ⊢
            convert accepted using 1
            rfl
          exact normWithUpper_sound rounding lowerFinite gapNonnegative gapRootBound norm (Or.inl rfl) finish
        | some cross =>
          have crossBound := Max.EnclosureArithmetic.product_bounds_sound rounding rootBound.upperFinite
            gapRootFinite crossRun
          let terms := fourWords replay.upper gap cross.upper cross.upper
          cases upperRun : upper_sum available terms with
          | fail | div => simp [crossRun, terms, upperRun, lift] at accepted
          | ok upperResult =>
            cases upperResult with
            | Err err => simp [crossRun, terms, upperRun, lift] at accepted
            | Ok upper =>
              have upperCandidate := upper_sum_sound upperRun
              have trueBound := norm_upper_cross replayNonnegative gapNonnegative gapRootBound norm
                rootBound crossBound
              have candidate : UpperCandidate upper heat :=
                upperCandidate.weaken (by simpa only [terms, fourWords_value] using trueBound)
              have finish : normWithUpper available float replay gap gapRoot upper = ok (.Ok out) := by
                simp [crossRun, terms, upperRun, binary64.less, binary64.max, normWithUpper,
                  lift, returnError, rangeError, pairWords] at accepted ⊢
                convert accepted using 1
                rfl
              exact normWithUpper_sound rounding lowerFinite gapNonnegative gapRootBound norm candidate finish

end Max.HeatPortBounds

/-- info: 'Max.HeatPortBounds.enclose_norm_heat_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.HeatPortBounds.enclose_norm_heat_sound
