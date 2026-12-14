import Max.Heat.HeatPortBoundsNorm

/-! Independent signed endpoints of the captured loaded-port tightening. -/

namespace Max.HeatPortBounds

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.RootOrder
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open Max.EnclosureArithmetic (Contains RoundsCorrectly)
open Max.HeatFold Max.HeatWord
open MaxEnclosureArithmeticSource (FloatOps)
open Max.CurrentCertificate (portHeatCorrectionUpper)
open scoped max.binary64

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
  core.convert.FromSame MaxHeatEnclosureSource.core.option.Option.ok_or bind_tc_ok

abbrev PortResult := HeatResult (Option U64)

/-- Signed port estimates for the particular energy word returned by the
optional port computation. -/
structure SignedEvidence (replay : Bounds) (gap port : U64) (heat : ℝ) : Prop where
  finite : FiniteWord port
  nonnegative : 0 ≤ wordValue port
  lower : wordValue replay.lower - wordValue gap -
    2 * Real.sqrt (wordValue gap * wordValue port) ≤ heat
  upper : heat ≤ wordValue replay.upper + portHeatCorrectionUpper (wordValue gap) (wordValue port)

private theorem SignedEvidence.raw_upper {replay : Bounds} {gap port : U64} {heat : ℝ}
    (evidence : SignedEvidence replay gap port heat) (gapNonnegative : 0 ≤ wordValue gap) :
    heat ≤ wordValue replay.upper + wordValue port := by
  refine evidence.upper.trans (add_le_add le_rfl ?_)
  unfold portHeatCorrectionUpper
  split
  · exact le_rfl
  · rw [Real.sqrt_mul gapNonnegative]
    nlinarith only [sq_nonneg (Real.sqrt (wordValue gap) - Real.sqrt (wordValue port)),
      Real.sq_sqrt gapNonnegative, Real.sq_sqrt evidence.nonnegative]

private theorem SignedEvidence.small_gap_upper {replay : Bounds} {gap port : U64} {heat : ℝ}
    (evidence : SignedEvidence replay gap port heat) (small : wordValue gap < wordValue port) :
    heat ≤ wordValue replay.upper - wordValue gap + 2 * Real.sqrt (wordValue gap * wordValue port) := by
  have upper := evidence.upper
  rw [portHeatCorrectionUpper, if_neg (not_le_of_gt small)] at upper
  linarith only [upper]

private theorem work_above {gap port gapRoot : U64} {root work : Bounds}
    (gapNonnegative : 0 ≤ wordValue gap)
    (gapRootBound : Real.sqrt (wordValue gap) ≤ wordValue gapRoot)
    (rootBound : Contains root (Real.sqrt (wordValue port)))
    (workBound : Contains work (wordValue gapRoot * wordValue root.upper)) :
    Real.sqrt (wordValue gap * wordValue port) ≤ wordValue work.upper := by
  rw [Real.sqrt_mul gapNonnegative]
  exact (mul_le_mul gapRootBound rootBound.le_upper (Real.sqrt_nonneg _)
    ((Real.sqrt_nonneg _).trans gapRootBound)).trans workBound.le_upper

private abbrev signedLowerWords (replay : Bounds) (gap work : U64) :=
  fourWords replay.lower (gap ^^^ 9223372036854775808#u64)
    (work ^^^ 9223372036854775808#u64) (work ^^^ 9223372036854775808#u64)

private abbrev signedUpperWords (replay : Bounds) (gap work : U64) :=
  fourWords replay.upper (gap ^^^ 9223372036854775808#u64) work work

private def signedLower (norm : Bounds) (candidate : Option Bounds) : U64 :=
  match candidate with
  | none => norm.lower
  | some signed => maxWord norm.lower signed.lower

private theorem signed_lower_sound {available : Allocation} {replay norm : Bounds}
    {gap port work : U64} {heat : ℝ} {candidate : Option Bounds}
    (normEvidence : CandidatesContain norm heat) (evidence : SignedEvidence replay gap port heat)
    (workBound : Real.sqrt (wordValue gap * wordValue port) ≤ wordValue work)
    (ran : add_bounds_if_finite available (signedLowerWords replay gap work) none = ok (.Ok candidate)) :
    FiniteWord (signedLower norm candidate) ∧ wordValue (signedLower norm candidate) ≤ heat := by
  cases candidate with
  | none => exact ⟨normEvidence.lowerFinite, normEvidence.lower_le⟩
  | some candidate =>
    have enclosed := add_bounds_if_finite_sound ran
    have finite := max_finite normEvidence.lowerFinite enclosed.lowerFinite
    have signedLowerBound : wordValue candidate.lower ≤ heat := by
      have lower := enclosed.lower_le
      simp only [signedLowerWords, fourWords_value, value_opposite] at lower
      linarith only [evidence.lower, lower, workBound]
    exact ⟨finite, by rw [signedLower, max_value]; exact max_le normEvidence.lower_le signedLowerBound⟩

private theorem signed_upper_sound {available : Allocation} {replay : Bounds}
    {gap port work upper : U64} {heat : ℝ}
    (evidence : SignedEvidence replay gap port heat) (small : wordValue gap < wordValue port)
    (workBound : Real.sqrt (wordValue gap * wordValue port) ≤ wordValue work)
    (ran : upper_sum available (signedUpperWords replay gap work) = ok (.Ok upper)) :
    UpperCandidate upper heat := by
  refine (upper_sum_sound ran).weaken ?_
  have upperBound := evidence.small_gap_upper small
  simp only [signedUpperWords, fourWords_value, value_opposite]
  linarith only [upperBound, workBound]

/-- The captured intersection can use the signed Q cap when a port word
is available. A work product gives separate lower evidence and, when the
gap is less than the port energy, another upper candidate. -/
theorem tighten_port_heat_sound {available : Allocation} {float : FloatOps}
    (rounding : RoundsCorrectly float) {replay norm out : Bounds} {gap gapRoot : U64}
    {port : PortResult} {heat : ℝ} (gapNonnegative : 0 ≤ wordValue gap)
    (gapRootFinite : FiniteWord gapRoot) (gapRootBound : Real.sqrt (wordValue gap) ≤ wordValue gapRoot)
    (normEvidence : CandidatesContain norm heat)
    (signed : ∀ q : U64, port = .Ok (some q) → SignedEvidence replay gap q heat)
    (accepted : tighten_port_heat available float replay gap gapRoot norm port = ok (.Ok out)) :
    CandidatesContain out heat := by
  unfold tighten_port_heat at accepted
  cases port with
  | Err error => simp at accepted
  | Ok optional =>
    cases optional with
    | none =>
      have equal : norm = out := by simpa using accepted
      exact equal ▸ normEvidence
    | some q =>
      have evidence := signed q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at accepted
      cases rootRun : sqrt_bounds float q with
      | fail | div => simp [rootRun] at accepted
      | ok rootOption =>
        cases rootOption with
        | none => simp [rootRun] at accepted
        | some root =>
          have rootBound := Max.EnclosureArithmetic.sqrt_bounds_sound evidence.finite evidence.nonnegative rootRun
          simp only [rootRun, bind_tc_ok, MaxHeatEnclosureSource.core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry.branch, lift] at accepted
          cases qRun : upper_sum available (pairWords replay.upper q) with
          | fail | div => simp [qRun] at accepted
          | ok qResult =>
            cases qResult with
            | Err err => simp [qRun] at accepted
            | Ok qUpper =>
              have qBound := upper_sum_sound qRun
              have cap : UpperCandidate qUpper heat :=
                qBound.weaken (by simpa only [pairWords_value] using evidence.raw_upper gapNonnegative)
              have upperCandidate := normEvidence.upper.min cap
              simp only [qRun, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
                binary64.min] at accepted
              cases workRun : product_bounds float gapRoot root.upper with
              | fail | div => simp [workRun] at accepted
              | ok workOption =>
                cases workOption with
                | none =>
                  have equal : { norm with upper := minWord norm.upper qUpper } = out := by
                    simpa [workRun] using accepted
                  subst out
                  exact ⟨normEvidence.lowerFinite, normEvidence.lower_le, upperCandidate⟩
                | some work =>
                  have workBounds := Max.EnclosureArithmetic.product_bounds_sound rounding
                    gapRootFinite rootBound.upperFinite workRun
                  have workBound := work_above gapNonnegative gapRootBound rootBound workBounds
                  simp only [workRun, bind_tc_ok, lift] at accepted
                  cases lowerRun : add_bounds_if_finite available (signedLowerWords replay gap work.upper) none with
                  | fail | div => simp [lowerRun] at accepted
                  | ok lowerResult =>
                    cases lowerResult with
                    | Err error => simp [lowerRun] at accepted
                    | Ok lowerOption =>
                      have lower := signed_lower_sound normEvidence evidence workBound lowerRun
                      simp only [lowerRun, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at accepted
                      simp only [bind_tc_ok, binary64.less] at accepted
                      by_cases small : valueUnits gap < valueUnits q
                      · simp only [small, decide_true, if_true, lift] at accepted
                        cases upperRun : upper_sum available (signedUpperWords replay gap work.upper) with
                        | fail | div => cases lowerOption <;> simp [upperRun, binary64.max] at accepted
                        | ok upperResult =>
                          cases upperResult with
                          | Err error => cases lowerOption <;> simp [upperRun, binary64.max] at accepted
                          | Ok upper =>
                            have extra := signed_upper_sound evidence ((value_lt_iff _ _).2 small) workBound upperRun
                            have equal : (⟨signedLower norm lowerOption,
                                minWord (minWord norm.upper qUpper) upper⟩ : Bounds) = out := by
                              cases lowerOption <;>
                                simpa [upperRun, binary64.max, binary64.min, signedLower] using accepted
                            subst out
                            exact ⟨lower.1, lower.2, upperCandidate.min extra⟩
                      · have equal : (⟨signedLower norm lowerOption, minWord norm.upper qUpper⟩ : Bounds) = out := by
                          cases lowerOption <;> simpa [small, binary64.max, signedLower] using accepted
                        subst out
                        exact ⟨lower.1, lower.2, upperCandidate⟩

end Max.HeatPortBounds

/-- info: 'Max.HeatPortBounds.tighten_port_heat_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.HeatPortBounds.tighten_port_heat_sound
