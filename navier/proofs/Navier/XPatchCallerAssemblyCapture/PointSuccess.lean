import Navier.XPatchWeightPointCapture.PointEnclosure
import Navier.PeriodicPatchTractionSource.SharedArithmetic

/-! A successful emitted point call has enough replay observations and
counter headroom for its full band. -/

namespace Navier.XPatchCallerAssemblyCapture.PointSuccess

open Aeneas Aeneas.Std Result ControlFlow WP
open NavierXPatchWeightPointCapture
open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch (RationalTurn3)
open cartesian.stokes3.stress.patch.geometry (Ratio)
open cartesian.stokes3.stress.patch.weights (PatchWeight3 WeightWork point point_loop point_mode)
open Navier.XPatchWeightPointCapture.PointLoop (Returned band)
open Navier.XPatchWeightPointCapture.PointCharge (Covers)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false

private theorem add_value {kind : UScalarTy} (a b out : UScalar kind)
    (called : a + b = ok out) : out.val = a.val + b.val := by
  have eq := UScalar.add_equiv a b
  rw [called] at eq
  exact eq.2.1

private theorem debit_trace (before after : Stokes3Budget)
    (charged : cartesian.stokes3.Stokes3Budget.charge before 1#usize = ok (.Ok (), after)) :
    Covers before 1 ∧ after.observations = before.observations.map (List.drop 1) := by
  have enough : Covers before 1 := by
    intro trace same
    cases trace with
    | nil =>
      change NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge before 1#usize = _ at charged
      rw [NavierXPatchReductionSource.cartesian.stokes3.Stokes3Budget.charge, same] at charged
      cases charged
    | cons head tail => simp
  obtain ⟨status, finished, debit⟩ := Navier.XPatchWeightPointCapture.PointCharge.returns before enough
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

private structure Step (before after : WeightWork) : Prop where
  modes : after.modes.val = before.modes.val + 1
  phases : after.calls.val = before.calls.val + 1
  covered : Covers before.budget 2
  trace : after.budget.observations = before.budget.observations.map (List.drop 2)

private theorem mode_success (relative : Ratio) (mode : Usize) (before after : WeightWork)
    (weight : PatchWeight3) (back : WeightWork → WeightWork)
    (actual : point_mode relative mode before = ok (.Ok weight, after, back)) :
    Step before after ∧ (∀ later, (back later).budget = later.budget) := by
  unfold point_mode at actual
  obtain ⟨⟨first, middle⟩, charged, rest⟩ :=
    bind_success (cartesian.stokes3.Stokes3Budget.charge before.budget 1#usize) _ _ actual
  cases first
  case Err reason => cases rest
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at rest
  obtain ⟨modes, counted, rest⟩ := bind_success (before.modes + 1#u64) _ _ rest
  obtain ⟨⟨second, last⟩, chargedAgain, rest⟩ :=
    bind_success (cartesian.stokes3.Stokes3Budget.charge middle 1#usize) _ _ rest
  cases second
  case Err reason => cases rest
  obtain ⟨calls, evaluated, rest⟩ := bind_success (before.calls + 1#u64) _ _ rest
  obtain ⟨modeTurn, _, rest⟩ := bind_success (cartesian.stokes3.stress.patch.geometry.Ratio.mode relative mode) _ _ rest
  obtain ⟨trig, trigCall, rest⟩ := bind_success (cartesian.stokes3.stress.patch.weights.trig modeTurn) _ _ rest
  cases trig with
  | Err reason => cases rest
  | Ok weights =>
    simp only [bind_tc_ok] at rest
    obtain ⟨_, _, returned⟩ := bind_success (Std.Array.index_usize weights 0#usize) _ _ rest
    have same : ({ budget := last, modes, calls } : WeightWork) = after :=
      congrArg (fun result => result.2.1) (Result.ok.inj returned)
    have sameBack : (fun later : WeightWork => {before with budget := later.budget}) = back :=
      congrArg (fun result => result.2.2) (Result.ok.inj returned)
    refine ⟨?_, ?_⟩
    · have d₁ := debit_trace before.budget middle charged
      have d₂ := debit_trace middle last chargedAgain
      rw [← same]
      refine ⟨add_value _ _ _ counted, add_value _ _ _ evaluated, covers_join d₁.1 d₂.1 d₁.2, ?_⟩
      rw [d₂.2, d₁.2, Option.map_map]
      congr 1
      funext observations
      exact List.drop_drop
    · rw [← sameBack]
      intro later
      rfl

private abbrev Back := WeightWork → Stokes3Budget
private def ReadsBudget (back : Back) : Prop := ∀ later, back later = later.budget

private abbrev State := Back × WeightWork × I128 × I128 × Usize

private theorem band_limit (count : Usize) (positive : 0 < count.val) :
    ∃ less limit : Usize, count - 1#usize = ok less ∧ less / 2#usize = ok limit ∧ limit.val = band count := by
  obtain ⟨less, sub, lessValue, _⟩ := spec_imp_exists
    (Usize.sub_spec (x := count) (y := 1#usize) (by change 1 ≤ count.val; omega))
  obtain ⟨limit, divide, dividedValue⟩ := spec_imp_exists (Usize.div_spec less (y := 2#usize) (by decide))
  exact ⟨less, limit, sub, divide, by rw [dividedValue, lessValue]; rfl⟩

private theorem body_progress (count less limit : Usize)
    (sub : count - 1#usize = ok less) (divide : less / 2#usize = ok limit)
    (limitValue : limit.val = band count) (relative : Ratio) (back : Back)
    (before : WeightWork) (lower upper : I128) (m : Usize)
    (flow : ControlFlow State Returned) (preserves : ReadsBudget back)
    (actual : point_loop.body count relative back before lower upper m = ok flow) :
    match flow with
    | .cont next => m.val ≤ band count ∧ next.2.2.2.2.val = m.val + 1 ∧ Step before next.2.1 ∧ ReadsBudget next.1
    | .done finish => finish.2.2.2.1 = .Ok () → band count < m.val ∧ ReadsBudget finish.2.2.2.2 := by
  unfold point_loop.body at actual
  rw [sub, bind_tc_ok, divide, bind_tc_ok] at actual
  by_cases active : m ≤ limit
  · rw [if_pos active] at actual
    obtain ⟨⟨status, after, stepBack⟩, called, finish⟩ := bind_success (point_mode relative m before) _ _ actual
    cases status with
    | Err reason =>
      have same := Result.ok.inj finish
      subst flow
      intro accepted
      cases accepted
    | Ok weight =>
      simp only [lift, bind_tc_ok] at finish
      obtain ⟨_, _, finish⟩ := bind_success _ _ _ finish
      obtain ⟨_, _, finish⟩ := bind_success _ _ _ finish
      obtain ⟨_, _, finish⟩ := bind_success _ _ _ finish
      obtain ⟨_, _, finish⟩ := bind_success _ _ _ finish
      obtain ⟨next, increment, finish⟩ := bind_success (m + 1#usize) _ _ finish
      have same := Result.ok.inj finish
      subst flow
      obtain ⟨step, keeps⟩ := mode_success relative m before after weight stepBack called
      refine ⟨limitValue ▸ (UScalar.le_equiv _ _).1 active, add_value _ _ _ increment, step, ?_⟩
      intro later
      exact (preserves {before with budget := (stepBack later).budget}).trans (keeps later)
  · rw [if_neg active] at actual
    have same := Result.ok.inj actual
    subst flow
    intro _
    have greater : limit.val < m.val := Nat.lt_of_not_ge (fun h => active ((UScalar.le_equiv _ _).2 h))
    exact ⟨limitValue ▸ greater, fun later => preserves {before with budget := later.budget}⟩

private theorem loop_unroll (count : Usize) (relative : Ratio) (back : Back)
    (work : WeightWork) (lower upper : I128) (m : Usize) :
    point_loop back count work relative lower upper m =
      match point_loop.body count relative back work lower upper m with
      | .ok (.cont (resume, next, lo, hi, following)) => point_loop resume count next relative lo hi following
      | .ok (.done result) => ok result
      | .fail error => .fail error
      | .div => .div := by
  unfold point_loop
  rw (occs := [1]) [loop.eq_def]
  dsimp only
  cases point_loop.body count relative back work lower upper m with
  | fail error => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | done returned => rfl
    | cont state =>
      rcases state with ⟨restore, next, lo, hi, following⟩
      rfl

/-- The resource fit recovered from the exact successful prefix. -/
structure Fits (work : WeightWork) (visited : Nat) : Prop where
  covered : Covers work.budget (2 * visited)
  modes : work.modes.val + visited ≤ U64.max
  phases : work.calls.val + visited ≤ U64.max

private theorem loop_success (count : Usize) (positive : 0 < count.val) (relative : Ratio)
    (before : WeightWork) (back : Back) (lower upper : I128) (m : Usize)
    (finish : Returned) (accepted : finish.2.2.2.1 = .Ok ()) (lawful : ReadsBudget back)
    (actual : point_loop back count before relative lower upper m = ok finish) :
    Fits before (band count + 1 - m.val) ∧ ReadsBudget finish.2.2.2.2 := by
  obtain ⟨less, limit, sub, divide, limitValue⟩ := band_limit count positive
  have walk : ∀ remaining : Nat, ∀ (current : WeightWork) (restore : Back) (lo hi : I128) (cursor : Usize),
      band count + 1 - cursor.val = remaining → ReadsBudget restore →
      point_loop restore count current relative lo hi cursor = ok finish →
      Fits current remaining ∧ ReadsBudget finish.2.2.2.2 := by
    intro remaining
    induction remaining using Nat.strong_induction_on with
    | h remaining earlier =>
      intro current restore lo hi cursor rank preserves called
      rw [loop_unroll] at called
      cases body : point_loop.body count relative restore current lo hi cursor with
      | fail reason => rw [body] at called; cases called
      | div => rw [body] at called; cases called
      | ok flow =>
        have progress := body_progress count less limit sub divide limitValue relative restore
          current lo hi cursor flow preserves body
        rw [body] at called
        cases flow with
        | done returned =>
          have same := Result.ok.inj called
          subst returned
          obtain ⟨endReached, keeps⟩ := progress accepted
          have zero : remaining = 0 := by omega
          rw [zero]
          refine ⟨⟨fun _ _ => by simp, ?_, ?_⟩, keeps⟩
          · scalar_tac
          · scalar_tac
        | cont state =>
          rcases state with ⟨resume, next, low, high, following⟩
          obtain ⟨inBand, followingValue, step, keeps⟩ := progress
          change following.val = cursor.val + 1 at followingValue
          change Step current next at step
          let nextRank := band count + 1 - following.val
          have decrease : nextRank < remaining := by dsimp [nextRank]; omega
          have advance : remaining = nextRank + 1 := by dsimp [nextRank]; omega
          obtain ⟨rest, preserved⟩ := earlier nextRank decrease next resume low high following rfl keeps called
          have covered := covers_join step.covered rest.covered step.trace
          refine ⟨⟨?_, ?_, ?_⟩, preserved⟩
          · rwa [show 2 * remaining = 2 + 2 * nextRank by omega]
          · have := rest.modes; have := step.modes; omega
          · have := rest.phases; have := step.phases; omega
  exact walk _ before back lower upper m rfl lawful actual

private theorem details (count index : Usize) (offset : U8) (plane : RationalTurn3)
    (before after : WeightWork) (weight : PatchWeight3) (back : WeightWork → WeightWork)
    (actual : point count index offset plane before = ok (.Ok weight, after, back)) :
    Fits before (band count) ∧ (∀ later, (back later).budget = later.budget) := by
  unfold point at actual
  obtain ⟨turn, _, rest⟩ := bind_success (cartesian.stokes3.stress.patch.geometry.Ratio.turn plane) _ _ actual
  obtain ⟨relativeStatus, relativeCalled, rest⟩ :=
    bind_success (cartesian.stokes3.stress.patch.geometry.Ratio.relative turn index count offset) _ _ rest
  cases relativeStatus with
  | Err reason => cases rest
  | Ok relative =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
    obtain ⟨scale, _, rest⟩ := bind_success cartesian.stokes3.stress.patch.weights.SCALE _ _ rest
    obtain ⟨⟨work, lower, upper, status, resume⟩, ran, ending⟩ :=
      bind_success (point_loop (fun w => w.budget) count before relative scale scale 1#usize) _ _ rest
    cases status
    case Err reason => cases ending
    rename_i accepted
    cases accepted
    have positive : 0 < count.val := by
      by_contra! nonpositive
      have zero : count = 0#usize := UScalar.eq_of_val_eq (by change count.val = 0; omega)
      have fails : (0#usize - 1#usize) = Result.fail .integerOverflow := by
        change UScalar.sub _ _ = _
        unfold UScalar.sub
        rw [if_pos (by decide)]
      rw [loop_unroll] at ran
      simp only [point_loop.body, zero, fails] at ran
      cases ran
    obtain ⟨fit, keeps⟩ := loop_success count positive relative before (fun w => w.budget) scale scale 1#usize
      (work, lower, upper, .Ok (), resume) rfl (fun _ => rfl) ran
    refine ⟨by simpa only [show (1#usize).val = 1 from rfl, Nat.add_sub_cancel] using fit, ?_⟩
    change (do
      let floored ← core.num.I128.div_euclid lower (UScalar.hcast .I128 count)
      let negative ← -. scale
      let lo ← NavierXPatchWeightPointCapture.core.cmp.Ord.max.default core.cmp.OrdI128 floored negative
      let ceiled ← cartesian.stokes3.stress.patch.weights.ceil upper (UScalar.hcast .I128 count)
      let hi ← NavierXPatchWeightPointCapture.core.cmp.Ord.min.trait_default core.cmp.OrdI128 ceiled scale
      let value : PatchWeight3 := ⟨IScalar.cast .I64 lo, IScalar.cast .I64 hi⟩
      let status : core.result.Result PatchWeight3 cartesian.stokes3.stress.patch.PatchTraction3Error := .Ok value
      ok (status, work,
        fun later : WeightWork => {before with budget := resume {work with budget := later.budget}})) =
      ok (.Ok weight, after, back) at ending
    iterate 5
      obtain ⟨_, _, ending⟩ := bind_success _ _ _ ending
    have returned : (fun later : WeightWork =>
        {before with budget := resume {work with budget := later.budget}}) = back :=
      congrArg (fun value => value.2.2) (Result.ok.inj ending)
    intro later
    rw [← returned]
    exact keeps {work with budget := later.budget}

/-- The successful point call supplies its own trace and counter fits. -/
theorem resources (count index : Usize) (offset : U8) (plane : RationalTurn3)
    (before after : WeightWork) (weight : PatchWeight3) (back : WeightWork → WeightWork)
    (actual : point count index offset plane before = ok (.Ok weight, after, back)) :
    Fits before (band count) :=
  (details count index offset plane before after weight back actual).1

/-- The successful point callback forwards every later budget at either offset. -/
theorem preserves_budget (count index : Usize) (offset : U8) (plane : RationalTurn3)
    (before after : WeightWork) (weight : PatchWeight3) (back : WeightWork → WeightWork)
    (actual : point count index offset plane before = ok (.Ok weight, after, back)) :
    ∀ later, (back later).budget = later.budget :=
  (details count index offset plane before after weight back actual).2

/-- The interval of an actual slot-zero success encloses the exact point
weight at the original rational plane and cell. -/
theorem encloses (count index : Usize) (plane : RationalTurn3)
    (before after : WeightWork) (weight : PatchWeight3) (back : WeightWork → WeightWork)
    (reduced : plane.numerator.val < plane.denominator.val)
    (countMin : 3 ≤ count.val) (countCap : count.val ≤ 2^53) (inside : index.val < count.val)
    (actual : point count index 1#u8 plane before = ok (.Ok weight, after, back)) :
    Navier.Grid3.XPatchPressure.StoredWeight.contains ⟨weight.lower, weight.upper⟩
      (Navier.Grid3.XPatchPressure.point count.val ((plane.numerator.val : ℝ) / plane.denominator.val)
        ⟨index.val, inside⟩) := by
  have fits := resources count index 1#u8 plane before after weight back actual
  obtain ⟨status, finish, called, meaning⟩ := Navier.XPatchWeightPointCapture.PointEnclosure.point_returns
    plane count index before reduced countMin countCap inside fits.covered fits.modes fits.phases
  have same : status = .Ok weight := congrArg Prod.fst (Result.ok.inj (called.symm.trans actual))
  rw [same] at meaning
  exact meaning.1

end Navier.XPatchCallerAssemblyCapture.PointSuccess

/-- info: 'Navier.XPatchCallerAssemblyCapture.PointSuccess.resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.PointSuccess.resources

/-- info: 'Navier.XPatchCallerAssemblyCapture.PointSuccess.encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.PointSuccess.encloses

/-- info: 'Navier.XPatchCallerAssemblyCapture.PointSuccess.preserves_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchCallerAssemblyCapture.PointSuccess.preserves_budget
