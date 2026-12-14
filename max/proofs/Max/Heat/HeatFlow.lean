import Max.Heat.HeatReplay

/-! Successful optional flow energy sums the outward resistance energy for
each original face, with the same stored conductances as replay. -/

namespace Max.HeatFlow

open Aeneas Aeneas.Std Result WP ControlFlow Max.CompactBinary64 Max.RootOrder
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open MaxEnclosureArithmeticSource (FloatOps)
open Max.EnclosureArithmetic Max.HeatFold Max.HeatFace Max.HeatReplay

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
  core.convert.FromSame MaxHeatEnclosureSource.core.option.Option.ok_or bind_tc_ok

noncomputable def energy (data : ReplayWords) (values : Fin data.faces.length → Int)
    (e : Fin data.faces.length) : ℝ :=
  unitsValue (values e) ^ 2 / wordValue (data.gain e)

private def FlowTransition (term : ℝ) (subtotal : Int) (index : Usize) :
    Result (ControlFlow (sum.ExactSum × Usize) (HeatResult (Option U64))) → Prop
  | .ok (.cont (next, following)) =>
    ∃ word, Represents (subtotal + valueUnits word) next ∧ term ≤ wordValue word ∧
      following.val = index.val + 1
  | .ok (.done (.Ok (some _))) => False
  | _ => True

private theorem flow_body_sound (data : ReplayWords) (flow : Slice sum.ExactSum)
    (values : Fin data.faces.length → Int)
    (represented : Max.Rescan.FacesShaped data.faces flow data.potential.length values)
    (available : Allocation) {float : FloatOps} (rounded : RoundsCorrectly float)
    (conducting : ∀ e, FiniteWord (data.gain e) ∧ 0 < wordValue (data.gain e))
    (state : sum.ExactSum) (index : Usize) {exact : Int} (valid : Represents exact state)
    (within : index.val < data.faces.length) :
    FlowTransition (energy data values ⟨index.val, within⟩) exact index
      (flow_energy_upper_loop.body available float data.conductance flow state index) := by
  let e : Fin data.faces.length := ⟨index.val, within⟩
  have gc : index.val < data.conductance.length := by rwa [data.conductanceCount]
  have fc : index.val < flow.length := by rwa [represented.length]
  have condition : index < Slice.len data.conductance := (UScalar.lt_equiv _ _).mpr gc
  have gRead : Slice.index_usize data.conductance index = ok (data.gain e) :=
    read_at data.conductance index gc
  have fRead := get_at flow index fc
  have exactFlow : Represents (values e) flow.val[index.val] := represented.exact e
  simp only [flow_energy_upper_loop.body, condition, if_true, gRead, fRead,
    MaxHeatEnclosureSource.core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_ok]
  cases exported : exact_sum_bounds flow.val[index.val] <;> simp [exported, FlowTransition]
  rename_i options
  cases opp : options <;> simp [opp, FlowTransition]
  rename_i bounds
  have inside := sum_export exactFlow (exported.trans (congrArg ok opp))
  obtain ⟨radius, radiusRan, radiusSound⟩ := absolute_execution bounds
  obtain ⟨enclosed, _⟩ := radiusSound inside
  simp only [radiusRan, bind_tc_ok]
  cases computed : square_div_upper float radius.upper (data.gain e) <;> simp [computed, FlowTransition]
  rename_i results
  cases outcome : results <;> simp [outcome, FlowTransition]
  rename_i contribution
  have radiusSign : 0 ≤ wordValue radius.upper := (abs_nonneg _).trans enclosed.le_upper
  have contributionBound := (square_div_upper_sound rounded enclosed.upperFinite (conducting e).1
    radiusSign (conducting e).2 (computed.trans (congrArg ok outcome))).2
  have faceBound : energy data values e ≤ wordValue contribution := by
    have sq := pow_le_pow_left₀ (abs_nonneg _) enclosed.le_upper 2
    rw [sq_abs] at sq
    exact (div_le_div_of_nonneg_right sq (conducting e).2.le).trans contributionBound
  obtain ⟨status, next, step, nextExact⟩ := add_term_execution available state valid contribution (some index)
  obtain ⟨following, incremented, followingEq⟩ := successor gc data.conductance.length_ineq
  cases result : status <;> simp [step, result, incremented, FlowTransition]
  exact ⟨contribution, nextExact (by simpa using result), faceBound, followingEq⟩

private theorem flow_loop_sound (data : ReplayWords) (flow : Slice sum.ExactSum)
    (values : Fin data.faces.length → Int)
    (represented : Max.Rescan.FacesShaped data.faces flow data.potential.length values)
    (available : Allocation) {float : FloatOps} (rounded : RoundsCorrectly float)
    (conducting : ∀ e, FiniteWord (data.gain e) ∧ 0 < wordValue (data.gain e))
    (state : sum.ExactSum) (index : Usize) {exact : Int} (valid : Represents exact state)
    {upper : U64}
    (ran : flow_energy_upper_loop available float data.conductance flow state index = ok (.Ok (some upper))) :
    FiniteWord upper ∧
      unitsValue exact + suffix (energy data values) index.val ≤ wordValue upper := by
  have unrolled : (match flow_energy_upper_loop.body available float data.conductance flow state index with
    | ok (.cont (next, following)) => flow_energy_upper_loop available float data.conductance flow next following
    | ok (.done result) => ok result
    | fail error => fail error
    | div => div) = ok (.Ok (some upper)) := by
      rw [flow_energy_upper_loop, loop.eq_1] at ran
      cases step : flow_energy_upper_loop.body available float data.conductance flow state index with
      | fail error => simp [step] at ran
      | div => simp [step] at ran
      | ok reply =>
        try simp only [step] at ran
        cases reply with
        | done result => exact ran
        | cont pair => rcases pair with ⟨next, following⟩; exact ran
  by_cases within : index.val < data.faces.length
  · have transition := flow_body_sound data flow values represented available rounded conducting
      state index valid within
    cases ranStep : flow_energy_upper_loop.body available float data.conductance flow state index with
    | fail error => simp [ranStep] at unrolled
    | div => simp [ranStep] at unrolled
    | ok reply =>
      simp only [ranStep] at unrolled transition
      cases reply with
      | done response =>
        have same : response = .Ok (some upper) := Result.ok.inj unrolled
        subst response
        exact transition.elim
      | cont pair =>
        rcases pair with ⟨next, following⟩
        obtain ⟨word, after, term, followingEq⟩ := transition
        obtain ⟨finite, le⟩ := flow_loop_sound data flow values represented available rounded conducting next
          following after unrolled
        refine ⟨finite, ?_⟩
        rw [units_add, followingEq] at le
        rw [suffix_step _ within]
        have rest : unitsValue exact + wordValue word +
            suffix (energy data values) (index.val + 1) ≤ wordValue upper := le
        linarith
  · have stopping : ¬ index < Slice.len data.conductance := by
      simpa only [UScalar.lt_equiv, Slice.len_val, data.conductanceCount] using within
    simp only [flow_energy_upper_loop.body, stopping, if_false] at unrolled
    cases exported : exact_sum_bounds state <;> simp [exported] at unrolled
    rename_i optional
    cases result : optional <;> simp [result] at unrolled
    rename_i bounds
    subst upper
    have upperBound := sum_export valid (exported.trans (congrArg ok result))
    exact ⟨upperBound.upperFinite,
      by simpa [suffix_end _ (Nat.le_of_not_gt within)] using upperBound.le_upper⟩
termination_by data.faces.length - index.val
decreasing_by omega

theorem flow_energy_upper_sound (data : ReplayWords) (flow : Slice sum.ExactSum)
    (values : Fin data.faces.length → Int)
    (represented : Max.Rescan.FacesShaped data.faces flow data.potential.length values)
    (available : Allocation) {float : FloatOps} (rounded : RoundsCorrectly float)
    (conducting : ∀ e, FiniteWord (data.gain e) ∧ 0 < wordValue (data.gain e)) {upper : U64}
    (ran : flow_energy_upper available float data.conductance flow = ok (.Ok (some upper))) :
    FiniteWord upper ∧ (List.ofFn (energy data values)).sum ≤ wordValue upper := by
  simp only [flow_energy_upper, sum.ExactSum.Insts.CoreDefaultDefault.default, bind_tc_ok] at ran
  obtain ⟨finite, le⟩ := flow_loop_sound data flow values represented available rounded conducting
    _ 0#usize default_represents ran
  exact ⟨finite, by simpa [suffix, unitsValue] using le⟩

end Max.HeatFlow

/-- info: 'Max.HeatFlow.flow_energy_upper_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.HeatFlow.flow_energy_upper_sound
