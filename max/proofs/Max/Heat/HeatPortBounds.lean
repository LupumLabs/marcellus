import Max.Heat.HeatPortBoundsTighten

/-! Success and refusal of the captured loaded-port enclosure. -/

namespace Max.HeatPortBounds

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.RootOrder
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open Max.EnclosureArithmetic (Contains RoundsCorrectly)
open Max.HeatFold Max.HeatWord
open MaxEnclosureArithmeticSource (FloatOps)
open scoped max.binary64

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
  core.convert.FromSame MaxHeatEnclosureSource.core.option.Option.ok_or bind_tc_ok

abbrev PortCall (T : Type) := core.ops.function.FnOnce T Unit PortResult

def recoverablePortError : heat.HeatCertificateError → Bool
  | .Allocation | .WitnessRange _ | .EnclosureRange _ => true
  | _ => false

def verifyPortBounds (bounds : Bounds) : HeatResult Bounds :=
  if FiniteWord bounds.upper then
    if valueUnits bounds.upper < valueUnits bounds.lower then .Err rangeError else .Ok bounds
  else .Err rangeError

def selectPortBounds (norm : Bounds) (tightened : HeatResult Bounds) : HeatResult Bounds :=
  match tightened with
  | .Ok bounds => verifyPortBounds bounds
  | .Err error =>
    if recoverablePortError error && decide (FiniteWord norm.upper) then verifyPortBounds norm
    else .Err error

/-- Preserve the order of the captured calls, including the zero-gap bypass
and the distinction between optional refusal and an outer computation failure. -/
def enclosePortSteps (available availableTighten : Allocation) (float : FloatOps)
    {T : Type} (call : PortCall T) (replay : Bounds) (gap : U64) (portEnergy : T) :
    Result (HeatResult Bounds) := do
  if valueUnits gap = 0 then ok (.Ok replay)
  else do
    let proposed ← sqrt_bounds float gap
    match proposed with
    | none => ok (.Err rangeError)
    | some root => do
      let attempted ← enclose_norm_heat available float replay gap root.upper
      match attempted with
      | .Err error => ok (.Err error)
      | .Ok norm => do
        let port ← call.call_once portEnergy ()
        let tightened ← tighten_port_heat availableTighten float replay gap root.upper norm port
        ok (selectPortBounds norm tightened)

/-- This characterization includes every success and failure branch. In
particular the port callback is reached only after a nonzero gap and a
successful norm computation. -/
theorem enclose_port_heat_execution (available availableTighten : Allocation) (float : FloatOps)
    {T : Type} (call : PortCall T) (replay : Bounds) (gap : U64) (portEnergy : T) :
    enclose_port_heat available availableTighten float call replay gap portEnergy =
      enclosePortSteps available availableTighten float call replay gap portEnergy := by
  have zeroWord : valueUnits 0#u64 = 0 := rfl
  simp only [enclose_port_heat, enclosePortSteps, binary64.equal, zeroWord, bind_tc_ok]
  by_cases zero : valueUnits gap = 0
  · simp [zero]
  simp only [zero, decide_false, Bool.false_eq_true, if_false]
  cases rootRun : sqrt_bounds float gap with
  | fail | div => simp [rootRun]
  | ok rootOption =>
    cases rootOption with
    | none => simp [rootRun]
    | some root =>
      simp only [rootRun, bind_tc_ok, MaxHeatEnclosureSource.core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch]
      cases normRun : enclose_norm_heat available float replay gap root.upper with
      | fail | div => simp [normRun]
      | ok normResult =>
        cases normResult with
        | Err error => simp [normRun]
        | Ok norm =>
          simp only [normRun, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
          cases portRun : call.call_once portEnergy () with
          | fail | div => simp [portRun]
          | ok port =>
            simp only [portRun, bind_tc_ok]
            cases attempt : tighten_port_heat availableTighten float replay gap root.upper norm port with
            | fail | div => simp [attempt]
            | ok answer =>
              cases answer with
              | Ok bounds =>
                by_cases finite : FiniteWord bounds.upper <;>
                  by_cases crossed : valueUnits bounds.upper < valueUnits bounds.lower <;>
                  simp [attempt, selectPortBounds, verifyPortBounds, binary64.is_finite,
                    binary64.less, finite, crossed, rangeError]
              | Err error =>
                cases error <;> by_cases finite : FiniteWord norm.upper <;>
                  by_cases crossed : valueUnits norm.upper < valueUnits norm.lower <;>
                  simp [attempt, selectPortBounds, verifyPortBounds, recoverablePortError,
                    binary64.is_finite, binary64.less, finite, crossed, rangeError]

theorem verifyPortBounds_of_finite {bounds : Bounds} {heat : ℝ}
    (contained : CandidatesContain bounds heat) (finite : FiniteWord bounds.upper) :
    verifyPortBounds bounds = .Ok bounds := by
  have noncrossed : wordValue bounds.lower ≤ wordValue bounds.upper :=
    contained.lower_le.trans (contained.upper.finite finite)
  have ordered : ¬ valueUnits bounds.upper < valueUnits bounds.lower :=
    not_lt_of_ge ((value_le_iff _ _).mp noncrossed)
  simp [verifyPortBounds, finite, ordered]

private theorem verifyPortBounds_sound {bounds out : Bounds} {heat : ℝ}
    (contained : CandidatesContain bounds heat) (accepted : verifyPortBounds bounds = .Ok out) :
    Contains out heat := by
  by_cases finite : FiniteWord bounds.upper
  · rw [verifyPortBounds_of_finite contained finite] at accepted
    have equal : bounds = out := by simpa using accepted
    exact equal ▸ contained.finite finite
  · simp [verifyPortBounds, finite] at accepted

private theorem selectPortBounds_sound {norm out : Bounds} {tightened : HeatResult Bounds} {heat : ℝ}
    (original : CandidatesContain norm heat)
    (refined : ∀ bounds, tightened = .Ok bounds → CandidatesContain bounds heat)
    (accepted : selectPortBounds norm tightened = .Ok out) :
    Contains out heat := by
  cases tightened with
  | Ok bounds =>
    exact verifyPortBounds_sound (refined bounds rfl) accepted
  | Err error =>
    by_cases fallback : (recoverablePortError error && decide (FiniteWord norm.upper)) = true
    · exact verifyPortBounds_sound original (by simpa [selectPortBounds, fallback] using accepted)
    · simp [selectPortBounds, fallback] at accepted

/-- The final native response publishes only finite bounds. The norm
evidence applies throughout. The signed premise is used only for the energy
word actually returned by a successful callback. -/
theorem enclose_port_heat_sound {available availableTighten : Allocation} {float : FloatOps}
    (rounding : RoundsCorrectly float) {T : Type} {call : PortCall T} {portEnergy : T}
    {replay out : Bounds} {gap : U64} {heat : ℝ}
    (lowerFinite : FiniteWord replay.lower) (upperFinite : FiniteWord replay.upper)
    (replayNonnegative : 0 ≤ wordValue replay.upper) (gapFinite : FiniteWord gap)
    (gapNonnegative : 0 ≤ wordValue gap) (norm : NormEvidence replay gap heat)
    (signed : ∀ q : U64, call.call_once portEnergy () = ok (.Ok (some q)) → SignedEvidence replay gap q heat)
    (accepted : enclose_port_heat available availableTighten float call replay gap portEnergy = ok (.Ok out)) :
    Contains out heat := by
  rw [enclose_port_heat_execution, enclosePortSteps] at accepted
  by_cases zero : valueUnits gap = 0
  · have replayEq : replay = out := by simpa [zero] using accepted
    subst out
    have gapZero : wordValue gap = 0 := by simp [wordValue, zero]
    exact norm_zero_gap lowerFinite upperFinite replayNonnegative gapZero norm
  · simp only [if_neg zero] at accepted
    cases rootRun : sqrt_bounds float gap with
    | fail | div => simp [rootRun] at accepted
    | ok rootOption =>
      cases rootOption with
      | none => simp [rootRun] at accepted
      | some root =>
        have rootBound := Max.EnclosureArithmetic.sqrt_bounds_sound gapFinite gapNonnegative rootRun
        simp only [rootRun, bind_tc_ok] at accepted
        cases normRun : enclose_norm_heat available float replay gap root.upper with
        | fail | div => simp [normRun] at accepted
        | ok normResult =>
          cases normResult with
          | Err error => simp [normRun] at accepted
          | Ok original =>
            have originalBound := enclose_norm_heat_sound rounding lowerFinite upperFinite replayNonnegative
              gapNonnegative rootBound.upperFinite rootBound.le_upper norm normRun
            simp only [normRun, bind_tc_ok] at accepted
            cases portRun : call.call_once portEnergy () with
            | fail | div => simp [portRun] at accepted
            | ok port =>
              simp only [portRun, bind_tc_ok] at accepted
              cases attempt : tighten_port_heat availableTighten float replay gap root.upper original port with
              | fail | div => simp [attempt] at accepted
              | ok tightened =>
                simp only [attempt, bind_tc_ok] at accepted
                have selected : selectPortBounds original tightened = .Ok out := Result.ok.inj accepted
                refine selectPortBounds_sound originalBound (fun candidate eq => ?_) selected
                apply tighten_port_heat_sound rounding gapNonnegative rootBound.upperFinite rootBound.le_upper
                  originalBound (fun q returned => signed q (returned ▸ portRun))
                exact eq ▸ attempt

end Max.HeatPortBounds

/-- info: 'Max.HeatPortBounds.enclose_port_heat_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.HeatPortBounds.enclose_port_heat_sound
