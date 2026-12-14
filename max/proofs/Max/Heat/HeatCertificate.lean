import Max.Heat.HeatReplay
import Max.Heat.HeatReturn
import Max.Heat.SteadyHeat
import Mathlib.Data.Rat.BigOperators

/-! Zero-port certification after measured solver acceptance. The physical
circuit uses stored conductances and the evaluator's motional voltage words. -/

namespace Max.HeatCertificate

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.RootOrder
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open MaxEnclosureArithmeticSource (FloatOps)
open Max.EnclosureArithmetic Max.HeatFold Max.HeatReplay Max.HeatReturn
open Max.CurrentCertificate (Circuit Node finiteSum)

set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

abbrev Physical (data : ReplayWords) :=
  Circuit data.potential.length data.input.electrode_potential.length data.faces.length

abbrev Potential (data : ReplayWords) := Fin data.potential.length → Rat

/-- Identify each native input with its exact rational value in the circuit.
The motional input is the evaluator's resulting word for this face. -/
structure ModelMatch (data : ReplayWords) (evaluation : Motion)
    (c : Physical data) (p : Potential data) : Prop where
  conductanceFinite : ∀ e, FiniteWord (data.gain e)
  conductanceValue : ∀ e, wordValue (data.gain e) = (c.conductance e : ℝ)
  tails : ∀ e : Fin data.faces.length, Max.Rescan.EndpointMatches data.faces.val[e.val].tail (c.tail e)
  heads : ∀ e : Fin data.faces.length, Max.Rescan.EndpointMatches data.faces.val[e.val].head (c.head e)
  cellVoltage : ∀ v : Fin data.potential.length, wordValue data.potential.val[v.val] = (p v : ℝ)
  electrodeVoltage : ∀ v : Fin data.input.electrode_potential.length,
    wordValue data.input.electrode_potential.val[v.val] = (c.electrodePotential v : ℝ)
  motionalVoltage : ∀ e, wordValue (data.motion evaluation e) = (c.motionalVoltage e : ℝ)

/-- The successful rescan is on the same original face and witness slices used
by replay. Its optional ports are kept with the checked witness. -/
structure CheckedFlow (data : ReplayWords) (ports : Option (Slice U64))
    (state : Slice sum.ExactSum) (values : Fin data.faces.length → Int) : Prop where
  represented : Max.Rescan.FacesRepresent data.faces state data.potential.length values
  portsValid : Max.Rescan.ValidPorts data.potential.length ports
  rescan : ∃ available before after initial,
    Max.Rescan.RowsRepresent before data.potential.length initial ∧
      MaxRescanSource.heat.forest.check_witness available data.faces state ports before =
        ok (.Ok (), after)

def flowValue {data : ReplayWords} (values : Fin data.faces.length → Int) :
    Fin data.faces.length → Rat :=
  fun e => Max.Rescan.unitsToAmps (values e)

theorem casts_units (units : Int) : (Max.Rescan.unitsToAmps units : ℝ) = unitsValue units := by
  simp [Max.Rescan.unitsToAmps, Max.Rescan.binary64UnitAmps, unitsValue, div_eq_mul_inv]

theorem CheckedFlow.feasible {data : ReplayWords} {evaluation : Motion} {c : Physical data}
    {p : Potential data} (model : ModelMatch data evaluation c p)
    {ports : Option (Slice U64)} {state : Slice sum.ExactSum} {values : Fin data.faces.length → Int}
    (checked : CheckedFlow data ports state values)
    (portWords : ∀ v : Fin data.potential.length,
      c.portInflow v = Max.Rescan.unitsToAmps (Max.Rescan.portValue ports v.val)) :
    c.Feasible (flowValue values) := by
  obtain ⟨available, before, after, initial, rows, ran⟩ := checked.rescan
  have balances := Max.Rescan.check_witness_success available data.faces state before after
    data.potential.length values checked.represented ports checked.portsValid initial rows ran
  apply (Max.Rescan.originalOutflow_guard_iff_feasible c
    (fun e : Fin data.faces.length => data.faces.val[e.val]) values
    (fun v : Fin data.potential.length => Max.Rescan.portValue ports v.val)
    model.tails model.heads portWords).mp
  exact balances

def endpointPotential {data : ReplayWords} (c : Physical data) (p : Potential data) :
    Node data.potential.length data.input.electrode_potential.length → Rat
  | .cell v => p v
  | .electrode v => c.electrodePotential v

private theorem match_endpoint {data : ReplayWords} {evaluation : Motion} {c : Physical data}
    {p : Potential data} (model : ModelMatch data evaluation c p) (native : circuit.Node)
    (node : Node data.potential.length data.input.electrode_potential.length)
    (same : Max.Rescan.EndpointMatches native node) :
    wordValue (endpointWord data.potential data.input.electrode_potential native) =
      (endpointPotential c p node : ℝ) := by
  cases native <;> cases node <;> simp [Max.Rescan.EndpointMatches] at same
  · rename_i index v
    simp [endpointWord, endpointPotential, same, List.getElem?_eq_getElem v.isLt, model.cellVoltage]
  · rename_i index v
    simp [endpointWord, endpointPotential, same, List.getElem?_eq_getElem v.isLt, model.electrodeVoltage]

theorem replay_drop {data : ReplayWords} (c : Physical data) (p : Potential data)
    (e : Fin data.faces.length) :
    c.replay p e = c.conductance e *
      (endpointPotential c p (c.tail e) - endpointPotential c p (c.head e) + c.motionalVoltage e) := by
  unfold Circuit.replay Circuit.gradient Circuit.offset
  congr 1
  cases a : c.tail e <;> cases b : c.head e
  · rename_i tail head
    change (p tail - p head) + (c.motionalVoltage e + (0 - 0)) =
      p tail - p head + c.motionalVoltage e
    ring
  · rename_i tail head
    change (p tail - 0) + (c.motionalVoltage e + (0 - c.electrodePotential head)) =
      p tail - c.electrodePotential head + c.motionalVoltage e
    ring
  · rename_i tail head
    change (0 - p head) + (c.motionalVoltage e + (c.electrodePotential tail - 0)) =
      c.electrodePotential tail - p head + c.motionalVoltage e
    ring
  · rename_i tail head
    change (0 - 0) + (c.motionalVoltage e + (c.electrodePotential tail - c.electrodePotential head)) =
      c.electrodePotential tail - c.electrodePotential head + c.motionalVoltage e
    ring

theorem ModelMatch.current {data : ReplayWords} {evaluation : Motion} {c : Physical data}
    {p : Potential data} (model : ModelMatch data evaluation c p) (e : Fin data.faces.length) :
    (c.replay p e : ℝ) = data.current evaluation e := by
  rw [replay_drop, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, ReplayWords.current, ReplayWords.voltage,
    model.conductanceValue, model.motionalVoltage]
  unfold ReplayWords.tail ReplayWords.head
  rw [match_endpoint model _ _ (model.tails e), match_endpoint model _ _ (model.heads e)]

theorem ModelMatch.conducting {data : ReplayWords} {evaluation : Motion} {c : Physical data}
    {p : Potential data} (model : ModelMatch data evaluation c p) :
    ∀ e, FiniteWord (data.gain e) ∧ 0 < wordValue (data.gain e) := by
  intro e
  refine ⟨model.conductanceFinite e, ?_⟩
  rw [model.conductanceValue]
  exact_mod_cast c.conductance_pos e

theorem cast_finite_sum {n : Nat} (f : Fin n → Rat) :
    (finiteSum f : ℝ) = (List.ofFn (fun e => (f e : ℝ))).sum := by
  simp [finiteSum, Function.comp_def]

theorem ModelMatch.replayHeat {data : ReplayWords} {evaluation : Motion} {c : Physical data}
    {p : Potential data} (model : ModelMatch data evaluation c p) :
    (c.heat (c.replay p) : ℝ) = (List.ofFn (data.heat evaluation)).sum := by
  rw [Circuit.heat, cast_finite_sum]
  congr 1
  apply congrArg List.ofFn
  funext e
  rw [Circuit.faceHeat, Rat.cast_div, Rat.cast_pow, model.current, ← model.conductanceValue]
  have positive := (model.conducting e).2
  unfold ReplayWords.current ReplayWords.heat
  field_simp

theorem ModelMatch.gapHeat {data : ReplayWords} {evaluation : Motion} {c : Physical data}
    {p : Potential data} (model : ModelMatch data evaluation c p) (values : Fin data.faces.length → Int) :
    (c.gap p (flowValue values) : ℝ) = (List.ofFn (data.gap evaluation values)).sum := by
  rw [Circuit.gap, Circuit.heat, cast_finite_sum]
  congr 1
  apply congrArg List.ofFn
  funext e
  rw [Circuit.faceHeat, Rat.cast_div, Rat.cast_pow, Rat.cast_sub, model.current,
    ← model.conductanceValue, flowValue, casts_units]
  rfl

/-- Public success preserves the reported word and encloses exact replay heat,
the resistance error and the unique steady heat on the represented circuit. -/
structure CertificateClaim {data : ReplayWords} (c : Physical data) (p : Potential data)
    (reported : U64) (certificate : heat.HeatCertificate) : Prop where
  reportedWord : certificate.reported_heat = reported
  replay : Contains (watts certificate.replay_heat) (c.heat (c.replay p) : ℝ)
  finiteGap : FiniteWord certificate.gap_upper
  solveGap : ∀ pStar, c.Steady pStar → (c.currentErrorSq p pStar : ℝ) ≤ wordValue certificate.gap_upper
  steady : ∃! H : Rat, c.IsSteadyHeat H ∧
    Contains (watts certificate.steady_heat) (H : ℝ) ∧
    Contains (watts certificate.reported_error) (wordValue reported - (H : ℝ))

/-- The zero-port path after solve acceptance and its checked witness. -/
noncomputable def zero_after_check (replayAllocation returnAllocation : Allocation) (float : FloatOps)
    (evaluation : Motion) (data : ReplayWords) (witness : Slice sum.ExactSum) (reported : U64) :
    Result (HeatResult heat.HeatCertificate) := do
  let totals ← replay_totals replayAllocation float evaluation data.faces data.conductance data.input
    data.potential witness
  match totals with
  | .Err error => ok (.Err error)
  | .Ok (replay, gap) => finish_zero_port_certificate returnAllocation replay gap reported

theorem zero_certificate_success {data : ReplayWords} {evaluation : Motion} {c : Physical data}
    {p : Potential data} (model : ModelMatch data evaluation c p)
    (zeroPorts : ∀ v, c.portInflow v = 0)
    {witness : Slice sum.ExactSum} {values : Fin data.faces.length → Int}
    (checked : CheckedFlow data none witness values)
    {replayAllocation returnAllocation : Allocation} {float : FloatOps} (rounded : RoundsCorrectly float)
    {reported : U64} {certificate : heat.HeatCertificate}
    (ran : zero_after_check replayAllocation returnAllocation float evaluation data witness reported =
      ok (.Ok certificate)) :
    CertificateClaim c p reported certificate := by
  rw [zero_after_check] at ran
  cases evaluated : replay_totals replayAllocation float evaluation data.faces data.conductance
      data.input data.potential witness <;> simp [evaluated] at ran
  rename_i totals
  cases result : totals <;> simp [result] at ran
  rename_i pair
  obtain ⟨replay, gap⟩ := pair
  obtain ⟨inside, finite, gapBound⟩ := replay_totals_sound data witness values checked.represented.toFacesShaped
    replayAllocation rounded evaluation model.conducting (evaluated.trans (congrArg ok result))
  rw [← model.replayHeat] at inside
  rw [← model.gapHeat] at gapBound
  have feasible := checked.feasible model (by
    intro v
    rw [zeroPorts]
    simp [Max.Rescan.portValue, Max.Rescan.unitsToAmps])
  obtain ⟨pStar, hStar⟩ := c.zeroPort_steady_exists zeroPorts
  let H := c.heat (c.replay pStar)
  have steadyHeat : c.IsSteadyHeat H := ⟨pStar, hStar, rfl⟩
  obtain ⟨physicalLower, physicalUpper⟩ := c.zeroPortHeatBounds (p := p) hStar feasible zeroPorts
  have heatLower : (c.heat (c.replay p) : ℝ) - (c.gap p (flowValue values) : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast physicalLower
  have heatUpper : (H : ℝ) ≤ (c.heat (c.replay p) : ℝ) := by exact_mod_cast physicalUpper
  have heatNonnegative : 0 ≤ (H : ℝ) := by exact_mod_cast c.heat_nonneg (c.replay pStar)
  have returned := finish_zero_port_certificate_sound inside.upperFinite
    (max_le heatNonnegative ((sub_le_sub inside.lower_le gapBound).trans heatLower))
    (heatUpper.trans inside.le_upper) ran
  refine ⟨returned.reportedHeat, returned.replayHeat ▸ inside, returned.gapUpper ▸ finite, ?_, ?_⟩
  · intro target hTarget
    rw [returned.gapUpper]
    exact (show (c.currentErrorSq p target : ℝ) ≤ (c.gap p (flowValue values) : ℝ) by
      exact_mod_cast c.currentError_le_gap hTarget feasible).trans gapBound
  · exact ⟨H, ⟨steadyHeat, returned.steadyHeat, returned.reportedError⟩,
      fun other h => c.isSteadyHeat_unique h.1 steadyHeat⟩

end Max.HeatCertificate
