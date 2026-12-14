import Navier.Stokes3ArchivedRowMaximumCapture.InputIndex
import Navier.Stokes3MixedCoreCapture.Accumulation

/-! Successful emitted traversal covers every original near input at its actual price. -/

open Aeneas Aeneas.Std Result WP ControlFlow
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation
open NavierStokes3MixedCoreCapture

namespace NavierStokes3ArchivedRowMaximumCapture

open cartesian.stokes3.certificate.observation.row
open NavierStokes3MixedCoreCapture.cartesian.stokes3.certificate.observation.row.mixed_core
  (Refusal Q40 mixed_core_q40)

set_option autoImplicit false

private abbrev Cursor := core.ops.range.Range I32
private abbrev Native (α : Type) := core.result.Result α Refusal

private theorem unroll (iter : Cursor) (count : U16) (peak : I128) :
    mixed_core.fixture_maximum_loop iter count peak =
      match mixed_core.fixture_maximum_loop.body iter count peak with
      | .ok (.cont (next, grown, price)) => mixed_core.fixture_maximum_loop next grown price
      | .ok (.done result) => ok result
      | .fail error => .fail error
      | .div => .div := by
  unfold mixed_core.fixture_maximum_loop
  rw (occs := [1]) [loop.eq_def]
  dsimp only
  cases mixed_core.fixture_maximum_loop.body iter count peak with
  | fail error => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | done result => rfl
    | cont state => rcases state with ⟨next, grown, price⟩; rfl

private theorem next_none (iter : Cursor) (outside : iter.end.val ≤ iter.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter = ok (none, iter) := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32,
    core.iter.range.IScalarStep, core.cmp.PartialOrdI32,
    core.cmp.impls.PartialOrdI32.lt, bind_tc_ok]
  simp [show ¬iter.start.val < iter.end.val from by omega]

private theorem next_some (iter : Cursor) (inside : iter.start.val < iter.end.val) :
    ∃ next, core.iter.range.IteratorRange.next core.iter.range.StepI32 iter =
      ok (some iter.start, next) ∧ next.start.val = iter.start.val + 1 ∧
      next.end = iter.end := by
  have safe : iter.start.val + (1#usize).val ≤ IScalar.max .I32 := by scalar_tac
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32,
    core.iter.range.IScalarStep, core.cmp.PartialOrdI32,
    core.cmp.impls.PartialOrdI32.lt, bind_tc_ok]
  simp only [inside, decide_true, ↓reduceIte, core.clone.impls.CloneI32.clone, bind_tc_ok,
    core.iter.range.IScalarStep.forward_checked, safe, ↓reduceDIte]
  exact ⟨_, rfl, by simp, rfl⟩

private theorem price_mul_value (peak comparison : I128)
    (success : mixed_core.mul 100#i128 peak = ok (.Ok comparison)) :
    comparison.val = 100 * peak.val := by
  have spec := I128.checked_mul_bv_spec 100#i128 peak
  rw [mixed_core.mul, I128.checked_mul] at success
  cases h : Aeneas.Std.core.num.checked_mul_IScalar 100#i128 peak with
  | none =>
    rw [h] at success
    cases success
  | some result =>
    rw [h] at success spec
    change ok (.Ok result : Native I128) = ok (.Ok comparison) at success
    rw [ok.injEq, core.result.Result.Ok.injEq] at success
    subst result
    exact spec.2.2.1

private theorem terminal (iter : Cursor) (count : U16) (peak : I128) (out : mixed_core.Maximum)
    (outside : iter.end.val ≤ iter.start.val)
    (run : mixed_core.fixture_maximum_loop iter count peak = ok (.Ok out)) :
    out.count = 584#u16 ∧ out.q40 = peak ∧ 100 * peak.val < 46 * 2 ^ 40 := by
  rw [unroll] at run
  simp only [mixed_core.fixture_maximum_loop.body, next_none iter outside, bind_tc_ok] at run
  cases checked : (count != mixed_core.CANDIDATE_COUNT) with
  | true => simp [checked] at run
  | false =>
    have countExact : count = 584#u16 := by
      simpa [mixed_core.CANDIDATE_COUNT] using checked
    simp only [checked, Bool.false_eq_true, if_false] at run
    cases multiplied : mixed_core.mul 100#i128 peak with
    | fail error => rw [multiplied, bind_tc_fail] at run; cases run
    | div => rw [multiplied, bind_tc_div] at run; cases run
    | ok result =>
      cases result with
      | Err error =>
        rw [multiplied] at run
        cases run
      | Ok comparison =>
        have q40 : Q40 = ok 1099511627776#i128 := by unfold Q40; with_unfolding_all rfl
        have price : 46#i128 * 1099511627776#i128 = ok 50577534877696#i128 :=
          by with_unfolding_all rfl
        simp only [multiplied, bind_tc_ok, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
          q40, price] at run
        by_cases tooHigh : comparison ≥ 50577534877696#i128
        · rw [if_pos tooHigh] at run
          cases run
        · rw [if_neg tooHigh] at run
          change ok (.Ok ({ count, q40 := peak } : mixed_core.Maximum) :
            Native mixed_core.Maximum) = ok (.Ok out) at run
          rw [ok.injEq, core.result.Result.Ok.injEq] at run
          rw [← run]
          refine ⟨countExact, rfl, ?_⟩
          have value := price_mul_value peak comparison multiplied
          change ¬ 50577534877696 ≤ comparison.val at tooHigh
          simpa [← value] using lt_of_not_ge tooHigh

private theorem active (iter : Cursor) (count : U16) (peak : I128) (out : mixed_core.Maximum)
    (low : 0 ≤ iter.start.val) (high : iter.start.val < 7657) (endWord : iter.end = 7657#i32)
    (run : mixed_core.fixture_maximum_loop iter count peak = ok (.Ok out)) :
    ∃ (next : Cursor) (grown : U16) (newPeak : I128) (a : ModeWords),
      next.start.val = iter.start.val + 1 ∧ next.end = iter.end ∧
      mixed_core.input_at iter.start = ok a ∧
      peak.val ≤ newPeak.val ∧
      (∀ w, mixed_core_q40 a = ok (.Ok (some w)) → w.val ≤ newPeak.val) ∧
      mixed_core.fixture_maximum_loop next grown newPeak = ok (.Ok out) := by
  have inside : iter.start.val < iter.end.val := by rw [endWord]; exact high
  obtain ⟨next, step, start, finish⟩ := next_some iter inside
  obtain ⟨a, input, _⟩ := input_at_returns iter.start low high
  let afterPrice (r : Native (Option I128)) :
      Result (ControlFlow (Cursor × U16 × I128) (Native mixed_core.Maximum)) := do
    let branch ← core.result.Result.Insts.CoreOpsTry.branch r
    match branch with
    | .Continue choice =>
      match choice with
      | none => ok (.cont (next, count, peak))
      | some cost =>
        let option ← lift (U16.checked_add count 1#u16)
        let bumped ← core.option.Option.ok_or option Refusal.TraversalCount
        let counter ← core.result.Result.Insts.CoreOpsTry.branch bumped
        match counter with
        | .Continue grown =>
          if cost > peak then ok (.cont (next, grown, cost)) else ok (.cont (next, grown, peak))
        | .Break residual =>
          let failed ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              mixed_core.Maximum (core.convert.FromSame Refusal) residual
          ok (.done failed)
    | .Break residual =>
      let failed ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          mixed_core.Maximum (core.convert.FromSame Refusal) residual
      ok (.done failed)
  have body :
      mixed_core.fixture_maximum_loop.body iter count peak =
        (do let r ← mixed_core_q40 a; afterPrice r) := by
    unfold mixed_core.fixture_maximum_loop.body
    rw [step, bind_tc_ok]
    change (do let words ← mixed_core.input_at iter.start
               let r ← mixed_core_q40 words
               afterPrice r) = _
    rw [input, bind_tc_ok]
  rw [unroll, body] at run
  unfold afterPrice at run
  cases priced : mixed_core_q40 a with
  | fail error => rw [priced, bind_tc_fail] at run; cases run
  | div => rw [priced, bind_tc_div] at run; cases run
  | ok result =>
    cases result with
    | Err error =>
      rw [priced] at run
      cases run
    | Ok choice =>
      cases choice with
      | none =>
        rw [priced] at run
        change mixed_core.fixture_maximum_loop next count peak = ok (.Ok out) at run
        refine ⟨next, count, peak, a, start, finish, input, le_rfl, ?_, run⟩
        intro w h
        rw [priced] at h
        cases h
      | some cost =>
        rw [priced] at run
        cases bumped : U16.checked_add count 1#u16 with
        | none =>
          simp only [bumped] at run
          cases run
        | some grown =>
          have lifted : (lift (some grown) : Result (Option U16)) = ok (some grown) := rfl
          have accepted : core.option.Option.ok_or (some grown) Refusal.TraversalCount =
              ok (.Ok grown) := rfl
          simp only [bind_tc_ok, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
            bumped, lifted, accepted] at run
          have costEq (w : I128) (h : mixed_core_q40 a = ok (.Ok (some w))) :
              w = cost := by
            rw [priced, ok.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at h
            exact h.symm
          by_cases rise : peak < cost
          · rw [if_pos rise] at run
            refine ⟨next, grown, cost, a, start, finish, input,
              ((IScalar.lt_equiv peak cost).mp rise).le, ?_, run⟩
            intro w called
            exact le_of_eq (congrArg IScalar.val (costEq w called))
          · rw [if_neg rise] at run
            refine ⟨next, grown, peak, a, start, finish, input, le_rfl, ?_, run⟩
            intro w called
            rw [costEq w called]
            exact (IScalar.le_equiv cost peak).mp (le_of_not_gt rise)

private theorem prices_below (iter : Cursor) (count : U16) (peak : I128) (out : mixed_core.Maximum)
    (low : 0 ≤ iter.start.val) (high : iter.start.val ≤ 7657) (endWord : iter.end = 7657#i32)
    (run : mixed_core.fixture_maximum_loop iter count peak = ok (.Ok out)) :
    out.count = 584#u16 ∧ peak.val ≤ out.q40.val ∧ 100 * out.q40.val < 46 * 2 ^ 40 ∧
      ∀ (k : I32), iter.start.val ≤ k.val → k.val < 7657 →
        ∀ (a : ModeWords) (w : I128), mixed_core.input_at k = ok a →
          mixed_core_q40 a = ok (.Ok (some w)) → w.val ≤ out.q40.val := by
  by_cases inside : iter.start.val < 7657
  · obtain ⟨next, grown, newPeak, a, start, finish, input, monotone, current, tail⟩ :=
      active iter count peak out low inside endWord run
    obtain ⟨countWord, peakBound, price, suffix⟩ :=
      prices_below next grown newPeak out (by omega) (by omega) (finish.trans endWord) tail
    refine ⟨countWord, monotone.trans peakBound, price, ?_⟩
    intro k fromCurrent toEnd words w decoded charged
    by_cases currentIndex : iter.start.val = k.val
    · have same : iter.start = k := IScalar.eq_of_val_eq currentIndex
      rw [← same, input, ok.injEq] at decoded
      subst words
      exact (current w charged).trans peakBound
    · exact suffix k (by omega) toEnd words w decoded charged
  · have exhausted : iter.end.val ≤ iter.start.val := by
      rw [endWord]
      change 7657 ≤ iter.start.val
      omega
    obtain ⟨countWord, resultPeak, resultPrice⟩ := terminal iter count peak out exhausted run
    refine ⟨countWord, by rw [resultPeak], by rw [resultPeak]; exact resultPrice, ?_⟩
    intro k fromCurrent toEnd
    omega
termination_by (7657 - iter.start.val).toNat
decreasing_by omega

/-- Successful return certifies the actual native count and strict price threshold.
Every analytically admitted near input has a successful emitted cost below this same peak. -/
theorem fixture_maximum_covers (out : mixed_core.Maximum)
    (run : mixed_core.fixture_maximum = ok (.Ok out)) :
    out.count = 584#u16 ∧ 0 ≤ out.q40.val ∧ 100 * out.q40.val < 46 * 2 ^ 40 ∧
      ∀ j ∈ SharpNormal.candidateInputs, ∃ (a : ModeWords) (w : I128),
        modeOfWords a = j ∧ mixed_core_q40 a = ok (.Ok (some w)) ∧ w.val ≤ out.q40.val := by
  simp only [mixed_core.fixture_maximum, box_points, bind_tc_ok] at run
  obtain ⟨countWord, peak, threshold, visited⟩ :=
    prices_below (⟨0#i32, 7657#i32⟩ : Cursor) 0#u16 0#i128 out
      (by decide) (by decide) rfl run
  refine ⟨countWord, peak, threshold, ?_⟩
  intro j member
  obtain ⟨k, a, low, high, input, decoded⟩ := near_has_index j member
  obtain ⟨w, called, _, _, _⟩ :=
    mixed_core_q40_physical a (decoded.symm ▸ member) true 0 (fun _ => 0)
  exact ⟨a, w, decoded, called, visited k low high a w input called⟩

/-- The same returned peak bounds the actual physical mixed row for each original near mode.
The strict price guard gives the rational ceiling 46/100 for this contribution. -/
theorem fixture_maximum_physical (out : mixed_core.Maximum)
    (run : mixed_core.fixture_maximum = ok (.Ok out))
    (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ)
    (j : Mode) (member : j ∈ SharpNormal.candidateInputs) :
    let P := fixtureNormalPatch positive plane start
    ‖Bilinear.leray Lattice.fixtureLengths j
      (rowPress Lattice.fixtureLengths P Reference.PrimarySeeds.velocity P.axis j)‖
      ≤ (out.q40.val : ℝ) / 2 ^ 40 ∧ (out.q40.val : ℝ) / 2 ^ 40 < 46 / 100 := by
  obtain ⟨_, _, countBound, all⟩ := fixture_maximum_covers out run
  obtain ⟨a, w, mode, called, upper⟩ := all j member
  obtain ⟨cost, charge, _, _, physical⟩ :=
    mixed_core_q40_physical a (mode.symm ▸ member) positive plane start
  rw [called, ok.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at charge
  subst cost
  rw [mode] at physical
  refine ⟨physical.trans (div_le_div_of_nonneg_right (by exact_mod_cast upper) (by positivity)), ?_⟩
  have realPrice : (100 : ℝ) * (out.q40.val : ℝ) < 46 * 2 ^ 40 := by exact_mod_cast countBound
  rw [div_lt_iff₀ (by positivity)]
  norm_num at realPrice ⊢
  linarith

end NavierStokes3ArchivedRowMaximumCapture

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.fixture_maximum_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.fixture_maximum_covers

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.fixture_maximum_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.fixture_maximum_physical
