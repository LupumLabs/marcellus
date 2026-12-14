import Max.Heat.HeatFace
import Max.Heat.Rescan

/-! The captured ordered face loop sums the endpoints selected by the native
replay and gap routines. The target is exact replay of the stored words. -/

namespace Max.HeatReplay

open Aeneas Aeneas.Std Result WP ControlFlow Max.CompactBinary64 Max.RootOrder
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open MaxEnclosureArithmeticSource (FloatOps)
open Max.EnclosureArithmetic Max.HeatFold Max.HeatFace

set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
  core.convert.FromSame MaxHeatEnclosureSource.core.option.Option.ok_or bind_tc_ok

def EndpointIn (cells electrodes : Slice U64) : circuit.Node → Prop
  | .Cell index => index.val < cells.length
  | .Electrode index => index.val < electrodes.length

def endpointWord (cells electrodes : Slice U64) : circuit.Node → U64
  | .Cell index => cells.val[index.val]?.getD 0#u64
  | .Electrode index => electrodes.val[index.val]?.getD 0#u64

/-- Slices and their sizing invariants at an accepted potential. -/
structure ReplayWords where
  faces : Slice circuit.Face
  conductance : Slice U64
  input : solve.PotentialInputs
  potential : Slice U64
  conductanceCount : conductance.length = faces.length
  velocityCount : input.velocity.length = faces.length
  inductionCount : input.magnetic_induction.length = faces.length
  tailIn : ∀ f : Fin faces.length, EndpointIn potential input.electrode_potential faces.val[f.val].tail
  headIn : ∀ f : Fin faces.length, EndpointIn potential input.electrode_potential faces.val[f.val].head

def ReplayWords.gain (data : ReplayWords) (face : Fin data.faces.length) : U64 :=
  data.conductance.val[face.val]'(by change face.val < data.conductance.length; rw [data.conductanceCount]; exact face.isLt)

def ReplayWords.velocity (data : ReplayWords) (face : Fin data.faces.length) : Array U64 3#usize :=
  data.input.velocity.val[face.val]'(by change face.val < data.input.velocity.length; rw [data.velocityCount]; exact face.isLt)

def ReplayWords.induction (data : ReplayWords) (face : Fin data.faces.length) : Array U64 3#usize :=
  data.input.magnetic_induction.val[face.val]'(by change face.val < data.input.magnetic_induction.length; rw [data.inductionCount]; exact face.isLt)

def ReplayWords.tail (data : ReplayWords) (face : Fin data.faces.length) : U64 :=
  endpointWord data.potential data.input.electrode_potential data.faces.val[face.val].tail

def ReplayWords.head (data : ReplayWords) (face : Fin data.faces.length) : U64 :=
  endpointWord data.potential data.input.electrode_potential data.faces.val[face.val].head

def ReplayWords.motion (data : ReplayWords) (evaluation : Motion) (face : Fin data.faces.length) : U64 :=
  (evaluation data.faces.val[face.val] (data.velocity face) (data.induction face)).1

noncomputable def ReplayWords.voltage (data : ReplayWords) (evaluation : Motion)
    (face : Fin data.faces.length) : ℝ :=
  wordValue (data.tail face) - wordValue (data.head face) + wordValue (data.motion evaluation face)

noncomputable def ReplayWords.current (data : ReplayWords) (evaluation : Motion)
    (face : Fin data.faces.length) : ℝ :=
  wordValue (data.gain face) * data.voltage evaluation face

noncomputable def ReplayWords.heat (data : ReplayWords) (evaluation : Motion)
    (face : Fin data.faces.length) : ℝ :=
  wordValue (data.gain face) * data.voltage evaluation face ^ 2

noncomputable def ReplayWords.gap (data : ReplayWords) (evaluation : Motion)
    (values : Fin data.faces.length → Int) (face : Fin data.faces.length) : ℝ :=
  (data.current evaluation face - unitsValue (values face)) ^ 2 / wordValue (data.gain face)

theorem read_at {α : Type} (slice : Slice α) (index : Usize) (valid : index.val < slice.length) :
    Slice.index_usize slice index = ok slice.val[index.val] := by
  obtain ⟨value, read, exactWord⟩ := spec_imp_exists (Slice.index_usize_spec slice index valid)
  rwa [exactWord] at read

theorem get_at {α : Type} (slice : Slice α) (index : Usize) (valid : index.val < slice.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) slice index =
      ok (some slice.val[index.val]) := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, List.getElem?_eq_getElem valid]

theorem endpoint_execution (cells electrodes : Slice U64) (node : circuit.Node)
    (bounded : EndpointIn cells electrodes node) :
    endpoint_potential node cells electrodes = ok (endpointWord cells electrodes node) := by
  cases node with
  | Cell index =>
    simpa [endpoint_potential, endpointWord, List.getElem?_eq_getElem bounded] using read_at cells index bounded
  | Electrode index =>
    simpa [endpoint_potential, endpointWord, List.getElem?_eq_getElem bounded] using read_at electrodes index bounded

noncomputable def suffix {n : Nat} (f : Fin n → ℝ) (index : Nat) : ℝ :=
  ((List.ofFn f).drop index).sum

theorem suffix_step {n : Nat} (f : Fin n → ℝ) {index : Nat} (bound : index < n) :
    suffix f index = f ⟨index, bound⟩ + suffix f (index + 1) := by
  unfold suffix
  rw [List.drop_eq_getElem_cons (by simpa using bound), List.getElem_ofFn, List.sum_cons]

theorem suffix_end {n : Nat} (f : Fin n → ℝ) {index : Nat} (bound : n ≤ index) :
    suffix f index = 0 := by
  have atEnd : (List.ofFn f).length ≤ index := by simpa using bound
  simp [suffix, List.drop_eq_nil_iff.mpr atEnd]

private theorem bind_first {α β γ : Type} (a : α) (b : β) (k : α → Result γ) :
    (do let (first, _) ← ok (a, b); k first) = k a := rfl

private theorem replay_loop_sound
    (data : ReplayWords) (witness : Slice sum.ExactSum) (values : Fin data.faces.length → Int)
    (represented : Max.Rescan.FacesShaped data.faces witness data.potential.length values)
    (available : Allocation) {float : FloatOps} (rounded : RoundsCorrectly float)
    (evaluation : Motion)
    (conducting : ∀ face, FiniteWord (data.gain face) ∧ 0 < wordValue (data.gain face))
    (lo hi gap : sum.ExactSum) (index : Usize) {L U G : Int}
    (loExact : Represents L lo) (hiExact : Represents U hi) (gapExact : Represents G gap)
    {replay : Bounds} {upperGap : U64}
    (ran : replay_totals_loop available float evaluation data.faces data.conductance
      data.input.electrode_potential data.input.velocity data.input.magnetic_induction
      data.potential witness lo hi gap index = ok (.Ok (replay, upperGap))) :
    FiniteWord replay.lower ∧ FiniteWord replay.upper ∧ FiniteWord upperGap ∧
      wordValue replay.lower ≤ unitsValue L + suffix (data.heat evaluation) index.val ∧
      unitsValue U + suffix (data.heat evaluation) index.val ≤ wordValue replay.upper ∧
      unitsValue G + suffix (data.gap evaluation values) index.val ≤ wordValue upperGap := by
  rw [replay_totals_loop, loop.eq_1] at ran
  by_cases within : index.val < data.faces.length
  · let f : Fin data.faces.length := ⟨index.val, within⟩
    have condition : index < Slice.len data.faces := (UScalar.lt_equiv _ _).mpr within
    have faceRead := read_at data.faces index within
    have gRead : Slice.index_usize data.conductance index = ok (data.gain f) :=
      read_at data.conductance index (by rw [data.conductanceCount]; exact within)
    have vRead : Slice.index_usize data.input.velocity index = ok (data.velocity f) :=
      read_at data.input.velocity index (by rw [data.velocityCount]; exact within)
    have bRead : Slice.index_usize data.input.magnetic_induction index = ok (data.induction f) :=
      read_at data.input.magnetic_induction index (by rw [data.inductionCount]; exact within)
    have tailRead : endpoint_potential data.faces.val[index.val].tail data.potential
        data.input.electrode_potential = ok (data.tail f) :=
      endpoint_execution _ _ _ (data.tailIn f)
    have headRead : endpoint_potential data.faces.val[index.val].head data.potential
        data.input.electrode_potential = ok (data.head f) :=
      endpoint_execution _ _ _ (data.headIn f)
    rcases evaluated : evaluation data.faces.val[index.val] (data.velocity f) (data.induction f)
      with ⟨motionWord, cross⟩
    have motionRun : circuit.Face.motional_voltage_and_cross evaluation data.faces.val[index.val]
        (data.velocity f) (data.induction f) = ok (data.motion evaluation f, cross) := by
      rw [circuit.Face.motional_voltage_and_cross, evaluated]
      exact congrArg (fun word => ok (word, cross)) ((congrArg Prod.fst evaluated).symm)
    have wb : index.val < witness.length := by rw [represented.length]; exact within
    let witnessWord := witness.val[index.val]
    have witnessRead : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sum.ExactSum)
        witness index = ok (some witnessWord) := get_at witness index wb
    have witnessValue : Represents (values f) witnessWord := represented.exact f
    simp only [replay_totals_loop.body, condition, if_true] at ran
    rw [faceRead, bind_tc_ok, vRead, bind_tc_ok, bRead, bind_tc_ok] at ran
    erw [motionRun, bind_first, gRead, bind_tc_ok, tailRead, bind_tc_ok, headRead, bind_tc_ok] at ran
    cases bodyRun : enclose_face_replay available float (data.tail f) (data.head f)
        (data.motion evaluation f) (data.gain f) (some index) <;>
      (try erw [bodyRun] at ran) <;> simp [bodyRun, witnessRead] at ran
    rename_i faceResult
    cases faceStatus : faceResult <;> simp [faceStatus, witnessRead] at ran
    rename_i row
    obtain ⟨currentInside, heatInside⟩ :=
      face_replay_sound rounded (conducting f).1 (conducting f).2
        (bodyRun.trans (congrArg ok faceStatus))
    obtain ⟨lowerStatus, loNext, lowerRun, loRep⟩ :=
      add_term_execution available lo loExact row.heat.lower (some index)
    cases lower : lowerStatus <;> simp [lowerRun, lower, witnessRead] at ran
    obtain ⟨upperStatus, hiNext, upperRun, hiRep⟩ :=
      add_term_execution available hi hiExact row.heat.upper (some index)
    cases upper : upperStatus <;> simp [upperRun, upper, witnessRead] at ran
    cases gapRun : enclose_face_gap available float row.current witnessWord (data.gain f)
        (some index) <;> simp [gapRun] at ran
    rename_i gapResult
    cases gapStatus : gapResult <;> simp [gapStatus] at ran
    rename_i gapWord
    obtain ⟨_, gapInside⟩ := face_gap_sound rounded currentInside witnessValue
      (conducting f).1 (conducting f).2 (gapRun.trans (congrArg ok gapStatus))
    obtain ⟨finalStatus, gapNext, addGap, gapRep⟩ := add_term_execution available gap gapExact gapWord (some index)
    obtain ⟨indexNext, incremented, next⟩ := successor within data.faces.length_ineq
    cases final : finalStatus <;> simp [addGap, final, incremented] at ran
    have ranNext : replay_totals_loop available float evaluation data.faces data.conductance
        data.input.electrode_potential data.input.velocity data.input.magnetic_induction
        data.potential witness loNext hiNext gapNext indexNext = ok (.Ok (replay, upperGap)) := by
      simpa [replay_totals_loop, replay_totals_loop.body] using ran
    obtain ⟨finiteLo, finiteHi, finiteGap, leLo, leHi, leGap⟩ :=
      replay_loop_sound data witness values represented available rounded evaluation conducting
        loNext hiNext gapNext indexNext (loRep (by simpa using lower)) (hiRep (by simpa using upper))
        (gapRep (by simpa using final)) ranNext
    refine ⟨finiteLo, finiteHi, finiteGap, ?_, ?_, ?_⟩
    · rw [units_add, next] at leLo
      rw [suffix_step _ within]
      have compare := heatInside.lower_le
      change wordValue row.heat.lower ≤ data.heat evaluation f at compare
      change unitsValue L + wordValue row.heat.lower + suffix (data.heat evaluation) (index.val + 1) ≥
        wordValue replay.lower at leLo
      linarith
    · rw [units_add, next] at leHi
      rw [suffix_step _ within]
      have compare := heatInside.le_upper
      change data.heat evaluation f ≤ wordValue row.heat.upper at compare
      change unitsValue U + wordValue row.heat.upper + suffix (data.heat evaluation) (index.val + 1) ≤
        wordValue replay.upper at leHi
      linarith
    · rw [units_add, next] at leGap
      rw [suffix_step _ within]
      change data.gap evaluation values f ≤ wordValue gapWord at gapInside
      change unitsValue G + wordValue gapWord + suffix (data.gap evaluation values) (index.val + 1) ≤
        wordValue upperGap at leGap
      linarith
  · have stopping : ¬ index < Slice.len data.faces := by
      simpa only [UScalar.lt_equiv, Slice.len_val] using within
    simp only [replay_totals_loop.body, stopping, if_false] at ran
    cases low : exact_sum_bounds lo <;> simp [low] at ran
    rename_i lowOption
    cases lowFound : lowOption <;> simp [lowFound] at ran
    rename_i lowBounds
    cases high : exact_sum_bounds hi <;> simp [high] at ran
    rename_i highOption
    cases highFound : highOption <;> simp [highFound] at ran
    rename_i highBounds
    cases gapRun : exact_sum_bounds gap <;> simp [gapRun] at ran
    rename_i gapOption
    cases gapFound : gapOption <;> simp [gapFound] at ran
    rename_i gapBounds
    obtain ⟨rfl, rfl⟩ := ran
    have outLo := sum_export loExact (low.trans (congrArg ok lowFound))
    have outHi := sum_export hiExact (high.trans (congrArg ok highFound))
    have outGap := sum_export gapExact (gapRun.trans (congrArg ok gapFound))
    refine ⟨outLo.lowerFinite, outHi.upperFinite, outGap.upperFinite, ?_, ?_, ?_⟩
    · simpa [suffix_end _ (Nat.le_of_not_gt within)] using outLo.lower_le
    · simpa [suffix_end _ (Nat.le_of_not_gt within)] using outHi.le_upper
    · simpa [suffix_end _ (Nat.le_of_not_gt within)] using outGap.le_upper
termination_by data.faces.length - index.val
decreasing_by omega

/-- Successful captured totals enclose all original face contributions, with
the two replay endpoints and the gap endpoint taken from their own ExactSums. -/
theorem replay_totals_sound (data : ReplayWords) (witness : Slice sum.ExactSum)
    (values : Fin data.faces.length → Int)
    (represented : Max.Rescan.FacesShaped data.faces witness data.potential.length values)
    (available : Allocation) {float : FloatOps} (rounded : RoundsCorrectly float)
    (evaluation : Motion)
    (conducting : ∀ face, FiniteWord (data.gain face) ∧ 0 < wordValue (data.gain face))
    {replay : Bounds} {upperGap : U64}
    (ran : replay_totals available float evaluation data.faces data.conductance data.input
      data.potential witness = ok (.Ok (replay, upperGap))) :
    Contains replay (List.ofFn (data.heat evaluation)).sum ∧ FiniteWord upperGap ∧
      (List.ofFn (data.gap evaluation values)).sum ≤ wordValue upperGap := by
  simp only [replay_totals, sum.ExactSum.Insts.CoreDefaultDefault.default, bind_tc_ok] at ran
  obtain ⟨lo, hi, gap, lb, ub, gb⟩ := replay_loop_sound data witness values represented available
    rounded evaluation conducting _ _ _ 0#usize default_represents default_represents default_represents ran
  refine ⟨⟨lo, hi, ?_, ?_⟩, gap, ?_⟩
  · simpa [suffix, unitsValue] using lb
  · simpa [suffix, unitsValue] using ub
  · simpa [suffix, unitsValue] using gb

end Max.HeatReplay

/-- info: 'Max.HeatReplay.replay_totals_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.HeatReplay.replay_totals_sound
