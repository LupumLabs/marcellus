import Max.Heat.HeatCertificate
import Max.Heat.HeatFlow
import Max.Heat.HeatPortBounds
import Max.Heat.PortHeat

/-! Loaded certification uses the checked seeded flow and admits a second
checked flow only when the optional energy computation supplies a finite word. -/

namespace Max.HeatPortCertificate

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.RootOrder
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open MaxEnclosureArithmeticSource (FloatOps)
open Max.EnclosureArithmetic Max.HeatFold Max.HeatReplay Max.HeatReturn
open Max.HeatCertificate Max.HeatPortBounds

set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def wordRat (word : U64) : Rat := Max.Rescan.unitsToAmps (valueUnits word)

@[simp] theorem wordRat_cast (word : U64) : (wordRat word : ℝ) = wordValue word :=
  casts_units (valueUnits word)

theorem model_flow_heat {data : ReplayWords} {evaluation : Motion} {c : Physical data}
    {p : Potential data} (model : ModelMatch data evaluation c p) (values : Fin data.faces.length → Int) :
    (c.heat (flowValue values) : ℝ) = (List.ofFn (Max.HeatFlow.energy data values)).sum := by
  rw [Max.CurrentCertificate.Circuit.heat, cast_finite_sum]
  congr 1
  apply congrArg List.ofFn
  funext e
  rw [Max.CurrentCertificate.Circuit.faceHeat, Rat.cast_div, Rat.cast_pow, ← model.conductanceValue,
    flowValue, casts_units]
  rfl

abbrev RawFlow := Slice sum.ExactSum
abbrev PortProducer := Result (HeatResult RawFlow)

noncomputable def port_energy (available : Allocation) (float : FloatOps) (data : ReplayWords)
    (portOnly : PortProducer) : Unit → Result (HeatResult (Option U64)) :=
  fun _ => do
    let result ← portOnly
    match result with
    | .Err error => ok (.Err error)
    | .Ok flow => flow_energy_upper available float data.conductance flow

noncomputable def loaded_after_check (replayAllocation normAllocation tightenAllocation
    portAllocation returnAllocation : Allocation) (float : FloatOps) (evaluation : Motion)
    (data : ReplayWords) (seeded : RawFlow) (portOnly : PortProducer) (reported : U64) :
    Result (HeatResult heat.HeatCertificate) := do
  let totals ← replay_totals replayAllocation float evaluation data.faces data.conductance data.input
    data.potential seeded
  match totals with
  | .Err error => ok (.Err error)
  | .Ok (replay, gap) =>
    let candidate ← enclose_port_heat normAllocation tightenAllocation float
      (BuiltinFnOnce Unit (HeatResult (Option U64))) replay gap
      (port_energy portAllocation float data portOnly)
    match candidate with
    | .Err error => ok (.Err error)
    | .Ok steady => finish_certificate returnAllocation replay steady gap reported

private theorem optional_port_sound {data : ReplayWords} {evaluation : Motion} {c : Physical data}
    {p : Potential data} (model : ModelMatch data evaluation c p)
    (samePorts : ∀ v : Fin data.potential.length,
      c.portInflow v = Max.Rescan.unitsToAmps (Max.Rescan.portValue (some data.input.boundary_inflow) v.val))
    {values : Fin data.faces.length → Int} (feasible : c.Feasible (flowValue values))
    {pStar : Potential data} (steady : c.Steady pStar) {replay : Bounds} {gap : U64}
    (replayContains : Contains replay (c.heat (c.replay p) : ℝ))
    (gapBound : c.gap p (flowValue values) ≤ wordRat gap)
    {portAllocation : Allocation} {float : FloatOps} (rounded : RoundsCorrectly float)
    {portOnly : PortProducer}
    (produces : ∀ flow, portOnly = ok (.Ok flow) →
      ∃ values, CheckedFlow data (some data.input.boundary_inflow) flow values)
    {upper : U64} (accepted : port_energy portAllocation float data portOnly () = ok (.Ok (some upper))) :
    SignedEvidence replay gap upper (c.heat (c.replay pStar) : ℝ) := by
  rw [port_energy] at accepted
  cases flowRun : portOnly <;> simp [flowRun] at accepted
  rename_i flowResult
  cases returned : flowResult <;> simp [returned] at accepted
  rename_i flow
  obtain ⟨portValues, checked⟩ := produces flow (flowRun.trans (congrArg ok returned))
  obtain ⟨portFinite, portHeat⟩ := Max.HeatFlow.flow_energy_upper_sound data flow portValues
    checked.represented.toFacesShaped portAllocation rounded model.conducting accepted
  rw [← model_flow_heat model portValues, ← wordRat_cast upper] at portHeat
  have portHeatRat : c.heat (flowValue portValues) ≤ wordRat upper := by exact_mod_cast portHeat
  have portFeasible := checked.feasible model samePorts
  obtain ⟨lower, upperBound⟩ := c.portHeatBiasBounds steady feasible portFeasible gapBound portHeatRat
  simp only [wordRat_cast] at lower upperBound
  have nonnegative : 0 ≤ wordValue upper := by
    have rat := (c.heat_nonneg (flowValue portValues)).trans portHeatRat
    simpa only [wordRat_cast, Rat.cast_zero] using (show (0 : ℝ) ≤ (wordRat upper : ℝ) by exact_mod_cast rat)
  exact ⟨portFinite, nonnegative, by linarith only [lower, replayContains.lower_le],
    by linarith only [upperBound, replayContains.le_upper]⟩

/-- The outward loaded certificate includes all optional tightening and
norm-only recovery outcomes of the captured branch. -/
theorem loaded_certificate_success {data : ReplayWords} {evaluation : Motion} {c : Physical data}
    {p : Potential data} (model : ModelMatch data evaluation c p)
    (samePorts : ∀ v : Fin data.potential.length,
      c.portInflow v = Max.Rescan.unitsToAmps (Max.Rescan.portValue (some data.input.boundary_inflow) v.val))
    {seeded : RawFlow} {values : Fin data.faces.length → Int}
    (checked : CheckedFlow data (some data.input.boundary_inflow) seeded values)
    {portOnly : PortProducer}
    (produces : ∀ flow, portOnly = ok (.Ok flow) →
      ∃ values, CheckedFlow data (some data.input.boundary_inflow) flow values)
    {replayAllocation normAllocation tightenAllocation portAllocation returnAllocation : Allocation}
    {float : FloatOps} (rounded : RoundsCorrectly float)
    {reported : U64} {certificate : heat.HeatCertificate}
    (ran : loaded_after_check replayAllocation normAllocation tightenAllocation portAllocation
      returnAllocation float evaluation data seeded portOnly reported = ok (.Ok certificate)) :
    CertificateClaim c p reported certificate := by
  rw [loaded_after_check] at ran
  cases evaluated : replay_totals replayAllocation float evaluation data.faces data.conductance
      data.input data.potential seeded <;> simp [evaluated] at ran
  rename_i totals
  cases result : totals <;> simp [result] at ran
  rename_i pair
  obtain ⟨replay, gap⟩ := pair
  obtain ⟨inside, finite, gapBound⟩ := replay_totals_sound data seeded values checked.represented.toFacesShaped
    replayAllocation rounded evaluation model.conducting (evaluated.trans (congrArg ok result))
  rw [← model.replayHeat] at inside
  rw [← model.gapHeat] at gapBound
  have feasible := checked.feasible model samePorts
  obtain ⟨pStar, hStar⟩ := c.steady_exists_of_feasible feasible
  let H := c.heat (c.replay pStar)
  have heatExists : c.IsSteadyHeat H := ⟨pStar, hStar, rfl⟩
  have gapRat : c.gap p (flowValue values) ≤ wordRat gap := by
    rw [← wordRat_cast] at gapBound
    exact_mod_cast gapBound
  have errorBound : c.heat (c.replay p - c.replay pStar) ≤ wordRat gap :=
    (c.currentError_le_gap hStar feasible).trans gapRat
  have lBound : wordRat replay.lower ≤ c.heat (c.replay p) := by
    have decoded := inside.lower_le
    rw [← wordRat_cast] at decoded
    exact_mod_cast decoded
  have uBound : c.heat (c.replay p) ≤ wordRat replay.upper := by
    have decoded := inside.le_upper
    rw [← wordRat_cast] at decoded
    exact_mod_cast decoded
  have gapNonnegative : 0 ≤ wordValue gap := by
    apply le_trans _ gapBound
    exact_mod_cast c.heat_nonneg (fun e => c.replay p e - flowValue values e)
  have replayNonnegative : 0 ≤ wordValue replay.upper := by
    apply le_trans _ inside.le_upper
    exact_mod_cast c.heat_nonneg (c.replay p)
  have norm : NormEvidence replay gap (H : ℝ) := by
    simpa [NormEvidence, H] using c.normHeatBounds errorBound lBound uBound
  let callback := BuiltinFnOnce Unit (HeatResult (Option U64))
  let optional := port_energy portAllocation float data portOnly
  change (do
    let candidate ← enclose_port_heat normAllocation tightenAllocation float callback replay gap optional
    match candidate with
    | .Err problem => ok (core.result.Result.Err problem : HeatResult heat.HeatCertificate)
    | .Ok steady => finish_certificate returnAllocation replay steady gap reported) = _ at ran
  cases built : enclose_port_heat normAllocation tightenAllocation float callback replay gap optional <;>
    simp [built] at ran
  rename_i builtResult
  cases builtOk : builtResult <;> simp [builtOk] at ran
  rename_i steady
  have signed : ∀ upper, callback.call_once optional () = ok (.Ok (some upper)) →
      SignedEvidence replay gap upper (H : ℝ) := by
    intro upper reached
    exact optional_port_sound model samePorts feasible hStar inside gapRat rounded produces reached
  have contained : Contains steady (H : ℝ) :=
    enclose_port_heat_sound rounded inside.lowerFinite inside.upperFinite replayNonnegative finite
      gapNonnegative norm signed (built.trans (congrArg ok builtOk))
  have returned := finish_certificate_sound contained ran
  refine ⟨returned.reportedHeat, returned.replayHeat ▸ inside, returned.gapUpper ▸ finite, ?_, ?_⟩
  · intro target hTarget
    rw [returned.gapUpper]
    exact (show (c.currentErrorSq p target : ℝ) ≤ (c.gap p (flowValue values) : ℝ) by
      exact_mod_cast c.currentError_le_gap hTarget feasible).trans gapBound
  · exact ⟨H, ⟨heatExists, returned.steadyHeat, returned.reportedError⟩,
      fun other h => c.isSteadyHeat_unique h.1 heatExists⟩

end Max.HeatPortCertificate
