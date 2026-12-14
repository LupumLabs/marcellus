import Navier.XPatchWeightPointCapture.PointCharge

/-! The ordered prefixes and observed work effects of the emitted point loop. -/

open Aeneas Aeneas.Std Result WP ControlFlow NavierXPatchWeightPointCapture Finset
open Navier.Grid3.XPatchPressure (angle)
open Navier.Grid3.XPatchPointWeights (numerator numerator_next)

namespace Navier.XPatchWeightPointCapture.PointLoop

open cartesian.stokes3 (Stokes3Budget Stokes3Error)
open cartesian.stokes3.stress.patch (PatchTraction3Error)
open cartesian.stokes3.stress.patch.geometry (Ratio)
open cartesian.stokes3.stress.patch.weights (WeightWork PatchWeight3 point_loop)
open PointCharge (Covers Debit)

set_option autoImplicit false

structure Geometry (turn relative : Ratio) (count index : Usize) : Prop where
  reduced : turn.n.val < turn.d.val
  bounded : turn.d.val ≤ 2 ^ 64
  countMin : 3 ≤ count.val
  countCap : count.val ≤ 2 ^ 53
  inside : index.val < count.val
  actual : cartesian.stokes3.stress.patch.geometry.Ratio.relative turn index count 1#u8 =
    ok (.Ok relative)

def band (count : Usize) : ℕ := (count.val - 1) / 2

structure Prefix {turn relative : Ratio} {count index : Usize} (geometry : Geometry turn relative count index)
    (initial : WeightWork) (visited : ℕ) (current : WeightWork) (lower upper : I128)
    (weights : ℕ → PatchWeight3) : Prop where
  modes : current.modes.val = initial.modes.val + visited
  calls : current.calls.val = initial.calls.val + visited
  spent : current.budget.remaining.val + 2 * visited = initial.budget.remaining.val
  observed : current.budget.observations = initial.budget.observations.map (List.drop (2 * visited))
  lowerExact : lower.val = numerator (fun m => (weights m).lower) visited
  upperExact : upper.val = numerator (fun m => (weights m).upper) visited
  enclosed : ∀ k, k < visited →
    let target := Real.cos (angle count.val (k+1) ((turn.n.val : ℝ) / turn.d.val)
      ⟨index.val, geometry.inside⟩)
    ((weights (k+1)).lower.val : ℝ) / 2 ^ 48 ≤ target ∧
      target ≤ ((weights (k+1)).upper.val : ℝ) / 2 ^ 48

/-- The next attempted mode stops at its first refusal, with its exact
observations and the counters updated only after successful debits. -/
inductive Refused : WeightWork → WeightWork → PatchTraction3Error → Prop
  | first (before : WeightWork) (after : Stokes3Budget) (error : Stokes3Error)
      (charged : Debit before.budget (.Err error) after) :
      Refused before {before with budget := after} (.Stokes error)
  | second (before updated : WeightWork) (middle after : Stokes3Budget) (error : Stokes3Error)
      (charged : Debit before.budget (.Ok ()) middle)
      (refused : Debit middle (.Err error) after)
      (budget : updated.budget = after)
      (modes : updated.modes.val = before.modes.val + 1)
      (calls : updated.calls = before.calls) :
      Refused before updated (.Stokes error)

abbrev Returned := WeightWork × I128 × I128 × core.result.Result Unit PatchTraction3Error ×
  (WeightWork → Stokes3Budget)

private abbrev State := (WeightWork → Stokes3Budget) × WeightWork × I128 × I128 × Usize

def Outcome {turn relative : Ratio} {count index : Usize} (geometry : Geometry turn relative count index)
    (initial : WeightWork) (returned : Returned) : Prop :=
  let (current, lower, upper, status, back) := returned
  (∀ work, back work = work.budget) ∧
    ∃ visited completed weights, Prefix geometry initial visited completed lower upper weights ∧
      match status with
      | .Ok _ => visited = band count ∧ current = completed
      | .Err error => visited < band count ∧ Refused completed current error

private def sumCap (k : ℕ) : ℤ := 2 ^ 48 + (k : ℤ) * 2 ^ 64

private theorem numerator_cap (word : ℕ → I64) (k : ℕ) :
    -sumCap k ≤ numerator word k ∧ numerator word k ≤ sumCap k := by
  induction k with
  | zero => norm_num [sumCap, numerator]
  | succ k ih =>
    rw [numerator_next]
    have bound : -(2 : ℤ) ^ 63 ≤ (word (k+1)).val ∧ (word (k+1)).val < 2 ^ 63 :=
      (word (k+1)).hBounds
    simp only [sumCap, Nat.cast_succ] at ih ⊢
    omega

theorem sum_bound (word : ℕ → I64) (k : ℕ) (bounded : k ≤ 2 ^ 52) :
    -(2 : ℤ) ^ 118 ≤ numerator word k ∧ numerator word k ≤ 2 ^ 118 := by
  have bound := numerator_cap word k
  have cast : (k : ℤ) ≤ 2 ^ 52 := by exact_mod_cast bounded
  unfold sumCap at bound
  omega

private theorem push_word (acc : I128) (word : I64) (k : ℕ) (bounded : k + 1 ≤ 2 ^ 52)
    (small : -sumCap k ≤ acc.val ∧ acc.val ≤ sumCap k) :
    ∃ doubled sum,
      (2#i128 * core.convert.num.FromI128I64.from word) = ok doubled ∧
      (acc + doubled) = ok sum ∧ sum.val = acc.val + 2 * word.val := by
  have widened := core.convert.num.FromI128I64.from_val_eq word
  have width : -(2 : ℤ) ^ 63 ≤ word.val ∧ word.val < 2 ^ 63 := word.hBounds
  obtain ⟨doubled, multiplied, scaled⟩ := spec_imp_exists
    (I128.mul_spec (x := 2#i128) (y := core.convert.num.FromI128I64.from word)
      (by rw [widened]; scalar_tac) (by rw [widened]; scalar_tac))
  change doubled.val = 2 * (core.convert.num.FromI128I64.from word).val at scaled
  rw [widened] at scaled
  have cap : (k : ℤ) + 1 ≤ 2 ^ 52 := by exact_mod_cast bounded
  dsimp only [sumCap] at small
  obtain ⟨sum, added, value⟩ := spec_imp_exists
    (I128.add_spec (x := acc) (y := doubled) (by scalar_tac) (by scalar_tac))
  exact ⟨doubled, sum, multiplied, added, value.trans (congrArg (acc.val + ·) scaled)⟩

private theorem numerator_extension {endpoint : PatchWeight3 → I64} (weights : ℕ → PatchWeight3)
    (k : ℕ) (new : PatchWeight3) :
    numerator (fun j => endpoint (Function.update weights (k+1) new j)) (k+1) =
      numerator (fun j => endpoint (weights j)) k + 2 * (endpoint new).val := by
  rw [numerator_next]
  simp only [Function.update_self]
  congr 1
  unfold numerator
  congr 1
  apply sum_congr rfl
  intro j member
  have previous : j + 1 ≠ k + 1 := by have := mem_range.mp member; omega
  change 2 * (endpoint (Function.update weights (k+1) new (j+1))).val =
    2 * (endpoint (weights (j+1))).val
  rw [Function.update_of_ne previous]

private theorem observe_again {initial current after : Stokes3Budget}
    {result : core.result.Result Unit Stokes3Error} {used : ℕ}
    (prior : current.observations = initial.observations.map (List.drop used))
    (charged : Debit current result after) :
    after.observations = initial.observations.map (List.drop (used+1)) := by
  rw [charged.observation, prior, Option.map_map]
  congr 1
  funext observations
  exact List.drop_drop

private theorem band_word (count : Usize) (positive : 0 < count.val) :
    ∃ previous limit : Usize, (count - 1#usize) = ok previous ∧
      (previous / 2#usize) = ok limit ∧ limit.val = band count := by
  obtain ⟨previous, subtracted, value, _⟩ := spec_imp_exists
    (Usize.sub_spec (x := count) (y := 1#usize) (by scalar_tac))
  obtain ⟨limit, divided, exactValue⟩ := spec_imp_exists
    (Usize.div_spec previous (y := 2#usize) (by decide))
  refine ⟨previous, limit, subtracted, divided, ?_⟩
  simpa only [value, band, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl] using exactValue

private theorem loop_spec {turn relative : Ratio} {count index : Usize}
    (geom : Geometry turn relative count index) (initial : WeightWork)
    (observe : Covers initial.budget (2 * band count))
    (modesFit : initial.modes.val + band count ≤ U64.max)
    (callsFit : initial.calls.val + band count ≤ U64.max) :
    point_loop (fun work : WeightWork => work.budget) count initial relative
      281474976710656#i128 281474976710656#i128 1#usize
      ⦃ returned => Outcome geom initial returned ⦄ := by
  have countPositive : 0 < count.val := lt_of_lt_of_le (by decide) geom.countMin
  have bandCap : band count ≤ 2 ^ 52 := by
    have upper := geom.countCap
    unfold band
    omega
  have bandFits : band count + 1 ≤ count.val := by unfold band; omega
  obtain ⟨offset,limitWord,subtracted,divided,limitValue⟩ := band_word count countPositive
  unfold point_loop
  apply loop.spec_decr_nat
    (measure := fun state : State => band count + 1 - state.2.2.2.2.val)
    (inv := fun state : State =>
      let (back, work, lower, upper, m) := state
      (∀ state, back state = state.budget) ∧
      ∃ visited weights, m.val = visited + 1 ∧ visited ≤ band count ∧
        Prefix geom initial visited work lower upper weights)
    (body := fun state : State =>
      let (back,work,lower,upper,m) := state
      point_loop.body count relative back work lower upper m)
    (x := ((fun work : WeightWork => work.budget), initial, 281474976710656#i128, 281474976710656#i128, 1#usize))
  · rintro ⟨back,work,lower,upper,m⟩ ⟨backwards,visited,weights,modeValue,within,prior⟩
    dsimp only at backwards modeValue within prior ⊢
    by_cases active : m ≤ limitWord
    · have activeValue : m.val ≤ band count := by
        rw [← limitValue]
        exact (UScalar.le_equiv _ _).mp active
      have remainingMode : visited < band count := by omega
      have maxModes : work.modes.val + 1 ≤ U64.max := by have := prior.modes; omega
      have maxCalls : work.calls.val + 1 ≤ U64.max := by have := prior.calls; omega
      have observationRoom : Covers initial.budget (2 * visited + 2) := by
        intro trace actual
        have enough := observe trace actual
        omega
      have firstRoom : Covers work.budget 1 := by
        apply PointCharge.covers_after _ prior.observed
        intro trace actual
        have enough := observationRoom trace actual
        omega
      obtain ⟨firstResult,middle,first⟩ := PointCharge.returns work.budget firstRoom
      cases firstResult with
      | Err error =>
        have refused := PointMode.first_refusal relative m work error middle first.actual
        have ret : Refused work {work with budget := middle} (.Stokes error) := .first _ _ _ first
        simp! only [point_loop.body, subtracted, divided, bind_tc_ok, if_pos active, refused, spec_ok]
        exact ⟨fun state => backwards _, visited, work, weights, prior, remainingMode, ret⟩
      | Ok _ =>
        have firstObservation := observe_again prior.observed first
        have secondRoom : Covers middle 1 := by
          apply PointCharge.covers_after _ firstObservation
          intro trace actual
          have enough := observationRoom trace actual
          omega
        obtain ⟨secondResult,after,second⟩ := PointCharge.returns middle secondRoom
        cases secondResult with
        | Err error =>
          obtain ⟨updated,refused,budget,modes,calls⟩ :=
            PointMode.second_refusal relative m work error middle after first.actual second.actual maxModes
          have ret : Refused work updated (.Stokes error) := .second _ _ _ _ _ first second budget modes calls
          simp! only [point_loop.body, subtracted, divided, bind_tc_ok, if_pos active, refused, spec_ok]
          exact ⟨fun state => backwards _, visited, work, weights, prior, remainingMode, ret⟩
        | Ok _ =>
          obtain ⟨cosine,updated,modeCall,budget,modes,calls,encloses⟩ :=
            PointMode.mode_success turn relative count index m work middle after geom.reduced geom.bounded
              geom.countMin geom.countCap geom.inside geom.actual first.actual second.actual maxModes maxCalls
          have cap : visited + 1 ≤ 2 ^ 52 := by omega
          obtain ⟨lo2,lo1,mulLo,addLo,loValue⟩ :=
            push_word lower cosine.lower visited cap (prior.lowerExact.symm ▸ numerator_cap _ _)
          obtain ⟨hi2,hi1,mulHi,addHi,hiValue⟩ :=
            push_word upper cosine.upper visited cap (prior.upperExact.symm ▸ numerator_cap _ _)
          have modeFits : m.val + 1 ≤ Usize.max := by
            have fit : count.val ≤ Usize.max := by scalar_tac
            omega
          obtain ⟨next,advance,nextValue⟩ := spec_imp_exists
            (Usize.add_spec (x := m) (y := 1#usize) modeFits)
          have nextIndex : next.val = visited + 1 + 1 := by scalar_tac
          have decrease : band count + 1 - next.val < band count + 1 - m.val := by omega
          have firstCost : middle.remaining.val + 1 = work.budget.remaining.val := first.remaining
          have secondCost : after.remaining.val + 1 = middle.remaining.val := second.remaining
          let extended := Function.update weights (visited+1) cosine
          have extension : Prefix geom initial (visited+1) updated lo1 hi1 extended := by
            refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
            · rw [modes,prior.modes]; omega
            · rw [calls,prior.calls]; omega
            · rw [budget]; have spent := prior.spent; omega
            · rw [budget]
              have obs := observe_again firstObservation second
              simpa only [show 2 * visited + 1 + 1 = 2*(visited+1) by omega] using obs
            · rw [loValue,prior.lowerExact,numerator_extension weights visited cosine]
            · rw [hiValue,prior.upperExact,numerator_extension weights visited cosine]
            · intro j before
              by_cases last : j = visited
              · subst j
                simpa only [extended,Function.update_self,modeValue] using encloses
              · have earlier : j < visited := by omega
                have notLast : j + 1 ≠ visited + 1 := by omega
                simpa only [extended,Function.update_of_ne notLast] using prior.enclosed j earlier
          simp! only [point_loop.body, subtracted, divided, bind_tc_ok, if_pos active, modeCall,
            lift, mulLo, addLo, mulHi, addHi, advance, spec_ok]
          exact ⟨⟨fun state => backwards _, visited+1, extended, nextIndex, by omega, extension⟩, decrease⟩
    · have complete : visited = band count := by
        have beyond : band count < m.val := by
          rw [← limitValue]
          exact Nat.lt_of_not_ge (fun h => active ((UScalar.le_equiv _ _).mpr h))
        omega
      simp! only [point_loop.body, subtracted, divided, bind_tc_ok, if_neg active, spec_ok]
      exact ⟨fun state => backwards _, visited, work, weights, prior, complete, rfl⟩
  · refine ⟨fun _ => rfl, 0, fun _ => ⟨0#i64,0#i64⟩, rfl, Nat.zero_le _, ?_⟩
    refine ⟨by simp, by simp, by simp, ?_, ?_, ?_, by omega⟩
    · cases initial.budget.observations <;> rfl
    · norm_num [numerator]
    · norm_num [numerator]

/-- The actual loop returns the exact completed prefix or the first ordinary
debit refusal, with its emitted backward budget projection. -/
theorem loop_returns {turn relative : Ratio} {count index : Usize}
    (geometry : Geometry turn relative count index) (initial : WeightWork)
    (observe : Covers initial.budget (2 * band count))
    (modesFit : initial.modes.val + band count ≤ U64.max)
    (callsFit : initial.calls.val + band count ≤ U64.max) :
    ∃ returned : Returned,
      point_loop (fun work : WeightWork => work.budget) count initial relative
        281474976710656#i128 281474976710656#i128 1#usize =
        ok returned ∧ Outcome geometry initial returned :=
  spec_imp_exists (loop_spec geometry initial observe modesFit callsFit)

end Navier.XPatchWeightPointCapture.PointLoop

/-- info: 'Navier.XPatchWeightPointCapture.PointLoop.loop_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchWeightPointCapture.PointLoop.loop_returns
