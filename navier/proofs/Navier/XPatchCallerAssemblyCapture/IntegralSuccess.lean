import Navier.XPatchIntegralCapture.IntegralEnclosure

/-! Successful tangent traversal consumes the exact original-span schedule
of observations and phase evaluations, including whole-period skips. -/

open Aeneas Aeneas.Std Result ControlFlow WP
open NavierXPatchIntegralCapture

namespace Navier.XPatchCallerAssemblyCapture.IntegralSuccess

open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch (RationalTurn3 TurnSpan3)
open cartesian.stokes3.stress.patch.geometry (Ratio)
open cartesian.stokes3.stress.patch.weights (PatchWeight3 WeightWork integral integral_loop)
open Navier.XPatchWeightPointCapture.PointCharge (Covers)
open Navier.XPatchIntegralCapture
open IntegralControl (band band_words debit_returns period_words wholePeriod)
open IntegralLoop (Returned phaseModes_mono)
open IntegralPrefix (phaseMode phaseModes phaseModes_next)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false

private theorem add_value {kind : UScalarTy} (a b out : UScalar kind)
    (called : a + b = ok out) : out.val = a.val + b.val := by
  have eq := UScalar.add_equiv a b
  rw [called] at eq
  exact eq.2.1

private theorem debit_trace (before after : Stokes3Budget) (amount : Usize)
    (charged : cartesian.stokes3.Stokes3Budget.charge before amount = ok (.Ok (), after)) :
    Covers before 1 ∧ after.observations = before.observations.map (List.drop 1) := by
  have enough : Covers before 1 := by
    intro trace same
    cases trace with
    | nil =>
      change NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge before amount = _ at charged
      rw [NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge, same] at charged
      cases charged
    | cons head tail => simp
  obtain ⟨status, finished, debit⟩ := debit_returns before amount enough
  have same : finished = after := congrArg Prod.snd (Result.ok.inj (debit.actual.symm.trans charged))
  rw [← same]
  exact ⟨enough, debit.observation⟩

private theorem covers_join {before after : Stokes3Budget} {taken future : Nat}
    (prior : Covers before taken) (later : Covers after future)
    (trace : after.observations = before.observations.map (List.drop taken)) :
    Covers before (taken + future) := by
  intro original known
  have beforeFits := prior original known
  have afterTrace : after.observations = some (original.drop taken) := by rw [trace, known]; rfl
  have afterFits := later _ afterTrace
  rw [List.length_drop] at afterFits
  omega

private structure Step (span : TurnSpan3) (m : Nat) (before after : WeightWork) : Prop where
  modes : after.modes.val = before.modes.val + 1
  phases : after.calls.val = before.calls.val + 2 * phaseMode span m
  covered : Covers before.budget (1 + phaseMode span m)
  trace : after.budget.observations = before.budget.observations.map (List.drop (1 + phaseMode span m))

private abbrev State := Stokes3Budget × U64 × U64 × I128 × I128 × Usize

private theorem body_progress (count less limit : Usize)
    (sub : count - 1#usize = ok less) (divide : less / 2#usize = ok limit)
    (limitValue : limit.val = band count) (bounded : count.val ≤ 2^53)
    (scale numerator denominator : I128) (span : TurnSpan3) (first last : Ratio)
    (budget : Stokes3Budget) (modes calls : U64) (lower upper : I128) (m : Usize)
    (flow : ControlFlow State Returned)
    (actual : integral_loop.body scale count span numerator denominator first last
      budget modes calls lower upper m = ok flow) :
    match flow with
    | .cont next => m.val ≤ band count ∧ next.2.2.2.2.2.val = m.val + 1 ∧
        Step span m.val ⟨budget, modes, calls⟩ ⟨next.1, next.2.1, next.2.2.1⟩
    | .done finish => (∃ weight, finish.1 = .Ok weight) → band count < m.val := by
  unfold integral_loop.body at actual
  rw [sub, bind_tc_ok, divide, bind_tc_ok] at actual
  by_cases active : m ≤ limit
  · rw [if_pos active] at actual
    have inBand : m.val ≤ band count := limitValue ▸ (UScalar.le_equiv _ _).1 active
    have small : m.val ≤ 2^52 := by unfold band at inBand; omega
    obtain ⟨⟨modeStatus, middle⟩, firstCharged, rest⟩ :=
      bind_success (cartesian.stokes3.Stokes3Budget.charge budget 1#usize) _ _ actual
    cases modeStatus with
    | Err reason =>
      have same := Result.ok.inj rest
      subst flow
      rintro ⟨_, accepted⟩
      cases accepted
    | Ok accepted =>
      cases accepted
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at rest
      obtain ⟨nextModes, counted, rest⟩ := bind_success (modes + 1#u64) _ _ rest
      have debit₁ := debit_trace budget middle 1#usize firstCharged
      obtain ⟨product, whole, multiplied, tested, meaning⟩ := period_words span m small
      simp only [lift, cartesian.stokes3.stress.patch.geometry.TurnSpan3.numerator,
        cartesian.stokes3.stress.patch.geometry.TurnSpan3.denominator, bind_tc_ok] at rest
      rw [multiplied, bind_tc_ok, tested, bind_tc_ok] at rest
      by_cases skip : wholePeriod span m.val
      · have wholeTrue := meaning.2 skip
        simp only [wholeTrue, if_true] at rest
        obtain ⟨nextM, advanced, returned⟩ := bind_success (m + 1#usize) _ _ rest
        have same := Result.ok.inj returned
        subst flow
        refine ⟨inBand, add_value _ _ _ advanced, ?_⟩
        exact ⟨add_value _ _ _ counted, by simp [phaseMode, skip],
          by simpa [phaseMode, skip] using debit₁.1, by simpa [phaseMode, skip] using debit₁.2⟩
      · have wholeFalse : whole = false := by
          cases whole
          · rfl
          · exact (skip (meaning.1 rfl)).elim
        simp only [wholeFalse, Bool.false_eq_true, if_false] at rest
        obtain ⟨⟨phaseStatus, finishBudget⟩, secondCharged, rest⟩ :=
          bind_success (cartesian.stokes3.Stokes3Budget.charge middle 2#usize) _ _ rest
        cases phaseStatus with
        | Err reason =>
          have same := Result.ok.inj rest
          subst flow
          rintro ⟨_, accepted⟩
          cases accepted
        | Ok accepted =>
          cases accepted
          obtain ⟨nextCalls, evaluated, rest⟩ := bind_success (calls + 2#u64) _ _ rest
          obtain ⟨firstMode, _, rest⟩ := bind_success (cartesian.stokes3.stress.patch.geometry.Ratio.mode first m) _ _ rest
          obtain ⟨firstStatus, _, rest⟩ := bind_success (cartesian.stokes3.stress.patch.weights.trig firstMode) _ _ rest
          cases firstStatus with
          | Err reason =>
            have same := Result.ok.inj rest
            subst flow
            rintro ⟨_, accepted⟩
            cases accepted
          | Ok firstWeights =>
            simp only [bind_tc_ok] at rest
            obtain ⟨_, _, rest⟩ := bind_success (Std.Array.index_usize firstWeights 1#usize) _ _ rest
            obtain ⟨lastMode, _, rest⟩ := bind_success (cartesian.stokes3.stress.patch.geometry.Ratio.mode last m) _ _ rest
            obtain ⟨lastStatus, _, rest⟩ := bind_success (cartesian.stokes3.stress.patch.weights.trig lastMode) _ _ rest
            cases lastStatus with
            | Err reason =>
              have same := Result.ok.inj rest
              subst flow
              rintro ⟨_, accepted⟩
              cases accepted
            | Ok lastWeights =>
              simp only [bind_tc_ok] at rest
              obtain ⟨_, _, rest⟩ := bind_success (Std.Array.index_usize lastWeights 1#usize) _ _ rest
              iterate 13
                obtain ⟨_, _, rest⟩ := bind_success _ _ _ rest
              obtain ⟨nextM, advanced, returned⟩ := bind_success (m + 1#usize) _ _ rest
              have same := Result.ok.inj returned
              subst flow
              have debit₂ := debit_trace middle finishBudget 2#usize secondCharged
              have covered := covers_join debit₁.1 debit₂.1 debit₁.2
              have observed : finishBudget.observations = budget.observations.map (List.drop (1+1)) := by
                rw [debit₂.2, debit₁.2, Option.map_map]
                congr 1
                funext observations
                exact List.drop_drop
              refine ⟨inBand, add_value _ _ _ advanced, add_value _ _ _ counted, ?_, ?_, ?_⟩
              · simpa [phaseMode, skip] using add_value _ _ _ evaluated
              · simpa [phaseMode, skip] using covered
              · simpa [phaseMode, skip] using observed
  · rw [if_neg active] at actual
    simp only [lift, bind_tc_ok] at actual
    iterate 6
      obtain ⟨_, _, actual⟩ := bind_success _ _ _ actual
    have same := Result.ok.inj actual
    subst flow
    intro _
    have greater : limit.val < m.val := Nat.lt_of_not_ge (fun h => active ((UScalar.le_equiv _ _).2 h))
    exact limitValue ▸ greater

private theorem loop_unroll (scale : I128) (count : Usize) (span : TurnSpan3)
    (work : WeightWork) (numerator denominator lower upper : I128) (first last : Ratio) (m : Usize) :
    integral_loop scale count span work.budget work.modes work.calls numerator denominator lower upper first last m =
      match integral_loop.body scale count span numerator denominator first last
          work.budget work.modes work.calls lower upper m with
      | .ok (.cont (budget, modes, calls, lo, hi, next)) =>
        integral_loop scale count span budget modes calls numerator denominator lo hi first last next
      | .ok (.done result) => ok result
      | .fail error => .fail error
      | .div => .div := by
  unfold integral_loop
  rw (occs := [1]) [loop.eq_def]
  dsimp only
  cases integral_loop.body scale count span numerator denominator first last
    work.budget work.modes work.calls lower upper m with
  | fail error => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | done returned => rfl
    | cont state =>
      rcases state with ⟨budget, modes, calls, lo, hi, next⟩
      rfl

/-- Exact tangent headroom in terms of the visited modes and the subset where
a phase call is reached. -/
structure Fits (work : WeightWork) (visits phases : Nat) : Prop where
  covered : Covers work.budget (visits + phases)
  modes : work.modes.val + visits ≤ U64.max
  calls : work.calls.val + 2 * phases ≤ U64.max

private theorem loop_success (scale : I128) (count : Usize) (span : TurnSpan3)
    (positive : 0 < count.val) (bounded : count.val ≤ 2^53)
    (before : WeightWork) (numerator denominator lower upper : I128) (first last : Ratio)
    (finish : Returned) (accepted : ∃ weight, finish.1 = .Ok weight)
    (actual : integral_loop scale count span before.budget before.modes before.calls
      numerator denominator lower upper first last 1#usize = ok finish) :
    Fits before (band count) (phaseModes span (band count)) := by
  obtain ⟨less, limit, sub, divide, limitValue⟩ := band_words count positive
  have walk : ∀ remaining : Nat, ∀ (work : WeightWork) (lo hi : I128) (cursor : Usize),
      band count + 1 - cursor.val = remaining → 0 < cursor.val →
      integral_loop scale count span work.budget work.modes work.calls numerator denominator
        lo hi first last cursor = ok finish →
      Fits work remaining (phaseModes span (band count) - phaseModes span (cursor.val - 1)) := by
    intro remaining
    induction remaining using Nat.strong_induction_on with
    | h remaining earlier =>
      intro work lo hi cursor rank cursorPositive current
      rw [loop_unroll] at current
      cases body : integral_loop.body scale count span numerator denominator first last
        work.budget work.modes work.calls lo hi cursor with
      | fail reason => rw [body] at current; cases current
      | div => rw [body] at current; cases current
      | ok flow =>
        have progress := body_progress count less limit sub divide limitValue bounded scale
          numerator denominator span first last work.budget work.modes work.calls lo hi cursor flow body
        rw [body] at current
        cases flow with
        | done returned =>
          have same := Result.ok.inj current
          subst returned
          have pastEnd := progress accepted
          have zero : remaining = 0 := by omega
          have noPhases : phaseModes span (band count) - phaseModes span (cursor.val - 1) = 0 :=
            Nat.sub_eq_zero_of_le (phaseModes_mono span (by omega))
          rw [zero, noPhases]
          exact ⟨fun _ _ => by simp, by scalar_tac, by scalar_tac⟩
        | cont state =>
          rcases state with ⟨budget, modes, calls, low, high, following⟩
          let next : WeightWork := ⟨budget, modes, calls⟩
          obtain ⟨inBand, nextValue, step⟩ := progress
          change following.val = cursor.val + 1 at nextValue
          change Step span cursor.val work next at step
          let nextRank := band count + 1 - following.val
          have decrease : nextRank < remaining := by dsimp [nextRank]; omega
          have advance : remaining = nextRank + 1 := by dsimp [nextRank]; omega
          let nextPhases := phaseModes span (band count) - phaseModes span (following.val - 1)
          have followingPrefix : following.val - 1 = cursor.val := by omega
          have mNext := phaseModes_next span (cursor.val - 1)
          rw [show cursor.val - 1 + 1 = cursor.val by omega] at mNext
          have phasesFit := phaseModes_mono span inBand
          have phaseAdvance : phaseModes span (band count) - phaseModes span (cursor.val - 1) =
              nextPhases + phaseMode span cursor.val := by
            dsimp only [nextPhases]
            rw [followingPrefix]
            omega
          have rest := earlier nextRank decrease next low high following rfl (by omega) current
          rw [advance, phaseAdvance]
          have covered := covers_join step.covered rest.covered step.trace
          refine ⟨?_, ?_, ?_⟩
          · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using covered
          · have := rest.modes; have := step.modes; omega
          · have := rest.calls; have := step.phases; omega
  have initial := walk _ before lower upper 1#usize rfl (by decide) actual
  simpa [phaseModes, show (1#usize).val = 1 from rfl] using initial

/-- Partial-span success supplies its exact native observation and counter
allowances. Whole-period modes consume the first observation only. -/
theorem resources (count index : Usize) (offset : U8) (start : RationalTurn3) (span : TurnSpan3)
    (before after : WeightWork) (weight : PatchWeight3) (back : WeightWork → WeightWork)
    (positive : 0 < count.val) (bounded : count.val ≤ 2^53)
    (nonfull : span.numerator.val ≠ span.denominator.val)
    (actual : integral count index offset start span before = ok (.Ok weight, after, back)) :
    Fits before (band count) (phaseModes span (band count)) := by
  unfold integral at actual
  simp only [IntegralEnclosure.full_flag, nonfull, decide_false, bind_tc_ok, Bool.false_eq_true, if_false] at actual
  obtain ⟨_, _, rest⟩ := bind_success _ _ _ actual
  obtain ⟨_, _, rest⟩ := bind_success _ _ _ rest
  obtain ⟨scale, _, rest⟩ := bind_success cartesian.stokes3.stress.patch.weights.SCALE _ _ rest
  obtain ⟨numerator, _, rest⟩ := bind_success _ _ _ rest
  obtain ⟨_, _, rest⟩ := bind_success _ _ _ rest
  obtain ⟨denominator, _, rest⟩ := bind_success _ _ _ rest
  obtain ⟨lower, _, rest⟩ := bind_success _ _ _ rest
  obtain ⟨upper, _, rest⟩ := bind_success _ _ _ rest
  obtain ⟨turn, _, rest⟩ := bind_success (cartesian.stokes3.stress.patch.geometry.Ratio.turn start) _ _ rest
  obtain ⟨relative, _, rest⟩ :=
    bind_success (cartesian.stokes3.stress.patch.geometry.Ratio.relative turn index count offset) _ _ rest
  cases relative with
  | Err reason => cases rest
  | Ok first =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
    obtain ⟨lastTurn, _, rest⟩ := bind_success (cartesian.stokes3.stress.patch.geometry.Ratio.end start span) _ _ rest
    cases lastTurn with
    | Err reason => cases rest
    | Ok lastTurn =>
      simp only [bind_tc_ok] at rest
      obtain ⟨lastRelative, _, rest⟩ :=
        bind_success (cartesian.stokes3.stress.patch.geometry.Ratio.relative lastTurn index count offset) _ _ rest
      cases lastRelative with
      | Err reason => cases rest
      | Ok last =>
        simp only [bind_tc_ok] at rest
        obtain ⟨⟨status, budget, modes, calls⟩, traversed, returned⟩ := bind_success
          (integral_loop scale count span before.budget before.modes before.calls
            numerator denominator lower upper first last 1#usize) _ _ rest
        have accepted : status = .Ok weight := congrArg Prod.fst (Result.ok.inj returned)
        exact loop_success scale count span positive bounded before numerator denominator lower upper
          first last (status, budget, modes, calls) ⟨weight, accepted⟩ traversed

/-- An actual successful slot-zero tangent interval outwardly encloses
its exact integral on the requested span. -/
theorem encloses (count index : Usize) (start : RationalTurn3) (span : TurnSpan3)
    (before after : WeightWork) (weight : PatchWeight3) (back : WeightWork → WeightWork)
    (reduced : start.numerator.val < start.denominator.val)
    (spanPositive : 0 < span.numerator.val) (spanUnit : span.numerator.val ≤ span.denominator.val)
    (countMin : 3 ≤ count.val) (countCap : count.val ≤ 2^53) (inside : index.val < count.val)
    (actual : integral count index 1#u8 start span before = ok (.Ok weight, after, back)) :
    Navier.Grid3.XPatchPressure.StoredWeight.contains ⟨weight.lower, weight.upper⟩
      (Navier.Grid3.XPatchPressure.integral count.val ((start.numerator.val : ℝ) / start.denominator.val)
        (IntegralBase.spanValue span) ⟨index.val, inside⟩) := by
  have fits nonfull := resources count index 1#u8 start span before after weight back (by omega) countCap nonfull actual
  obtain ⟨status, finish, called, meaning⟩ := IntegralEnclosure.integral_returns
    start span count index before reduced spanPositive spanUnit countMin countCap inside
    (fun h => (fits h).covered) (fun h => (fits h).modes) (fun h => (fits h).calls)
  have same : status = .Ok weight := congrArg Prod.fst (Result.ok.inj (called.symm.trans actual))
  rw [same] at meaning
  exact meaning.1


/-- Both successful branches of the emitted tangent call pass the later
budget through the callback, at either offset. -/
theorem preserves_budget (count index : Usize) (offset : U8) (start : RationalTurn3) (span : TurnSpan3)
    (before after : WeightWork) (weight : PatchWeight3) (back : WeightWork → WeightWork)
    (actual : integral count index offset start span before = ok (.Ok weight, after, back)) :
    ∀ later, (back later).budget = later.budget := by
  have preserve (status : IntegralLoop.Status) (current : WeightWork)
      (returned : ok (status, current, fun later : WeightWork => {before with budget := later.budget}) =
        ok (.Ok weight, after, back)) : ∀ later, (back later).budget = later.budget := by
    have same : (fun later : WeightWork => {before with budget := later.budget}) = back :=
      congrArg (fun value => value.2.2) (Result.ok.inj returned)
    rw [← same]
    intro later
    rfl
  unfold integral at actual
  simp only [lift, bind_tc_ok] at actual
  iterate 8
    obtain ⟨_, _, actual⟩ := bind_success _ _ _ actual
  obtain ⟨full, _, rest⟩ :=
    bind_success (cartesian.stokes3.stress.patch.geometry.TurnSpan3.is_full span) _ _ actual
  cases full
  · simp only [Bool.false_eq_true, if_false] at rest
    obtain ⟨turn, _, rest⟩ := bind_success (cartesian.stokes3.stress.patch.geometry.Ratio.turn start) _ _ rest
    obtain ⟨relative, _, rest⟩ :=
      bind_success (cartesian.stokes3.stress.patch.geometry.Ratio.relative turn index count offset) _ _ rest
    cases relative with
    | Err reason => cases rest
    | Ok first =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
      obtain ⟨lastTurn, _, rest⟩ := bind_success (cartesian.stokes3.stress.patch.geometry.Ratio.end start span) _ _ rest
      cases lastTurn with
      | Err reason => cases rest
      | Ok lastTurn =>
        simp only [bind_tc_ok] at rest
        obtain ⟨lastRelative, _, rest⟩ :=
          bind_success (cartesian.stokes3.stress.patch.geometry.Ratio.relative lastTurn index count offset) _ _ rest
        cases lastRelative with
        | Err reason => cases rest
        | Ok last =>
          simp only [bind_tc_ok] at rest
          obtain ⟨⟨status, budget, modes, calls⟩, _, returned⟩ := bind_success _ _ _ rest
          exact preserve status ⟨budget, modes, calls⟩ returned
  · simp only [if_true] at rest
    iterate 5
      obtain ⟨_, _, rest⟩ := bind_success _ _ _ rest
    exact preserve _ before rest

end Navier.XPatchCallerAssemblyCapture.IntegralSuccess

/-- info: 'Navier.XPatchCallerAssemblyCapture.IntegralSuccess.resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.IntegralSuccess.resources

/-- info: 'Navier.XPatchCallerAssemblyCapture.IntegralSuccess.encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.IntegralSuccess.encloses

/-- info: 'Navier.XPatchCallerAssemblyCapture.IntegralSuccess.preserves_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.IntegralSuccess.preserves_budget
