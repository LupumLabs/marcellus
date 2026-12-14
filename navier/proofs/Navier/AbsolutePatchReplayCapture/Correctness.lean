import Navier.AbsolutePatchReplayCapture.Arithmetic

/-! Accepted replay partitions the complete source stream and sums its signed endpoint products. -/

namespace Navier.AbsolutePatchReplayCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierAbsolutePatchReplayCapture
open replay (ReplayTerm ReplayGroup)

structure Run where
  group : ReplayGroup
  terms : List ReplayTerm

def Run.fits (run : Run) (key : Nat) : Prop :=
  0 < run.group.terms.val ∧ run.terms.length = run.group.terms.val ∧
  (∀ term ∈ run.terms, term.key.val = key) ∧ run.group.lower.val ≤ run.group.upper.val

def Run.lower (run : Run) : Int := lowerProduct run.group run.terms
def Run.upper (run : Run) : Int := upperProduct run.group run.terms

/-- A partition in source order, with one nonempty contiguous run per dense key. -/
def Covers (terms : List ReplayTerm) (groups : List ReplayGroup) (lower upper : Int) : Prop :=
  ∃ runs : List Run,
    runs.map Run.group = groups ∧ runs.flatMap Run.terms = terms ∧
    (∀ key (run : Run), runs[key]? = some run → run.fits key) ∧
    lower = (runs.map Run.lower).sum ∧ upper = (runs.map Run.upper).sum

private theorem bind_accepted {α β : Type} {first : Result α} {rest : α → Result β} {out : β}
    (called : (do let value ← first; rest value) = ok out) :
    ∃ value, first = ok value ∧ rest value = ok out := by
  cases first <;> simp_all

private theorem checked_index_sum {x y z : Usize} (called : Usize.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have spec := Usize.checked_add_bv_spec x y
  rw [called] at spec
  exact spec.2.1

private theorem add_group_accepted {terms : Slice ReplayTerm} {key start : Usize}
    {group : ReplayGroup} {total : I128 × I128} {output : Usize × (I128 × I128)}
    (called : replay.add_group terms key group start total = ok (some output)) :
    let run : Run := ⟨group, termWindow terms.val start.val output.1.val⟩
    output.1.val = start.val + group.terms.val ∧ output.1.val ≤ terms.val.length ∧
    run.fits key.val ∧ output.2.1.val = total.1.val + run.lower ∧
    output.2.2.val = total.2.val + run.upper := by
  by_cases nonempty : group.terms = 0#usize
  · simp only [replay.add_group, if_pos nonempty, Result.ok.injEq, reduceCtorEq] at called
  by_cases reversed : group.lower > group.upper
  · simp only [replay.add_group, if_neg nonempty, if_pos reversed, Result.ok.injEq, reduceCtorEq] at called
  have ordered : group.lower.val ≤ group.upper.val :=
    le_of_not_gt ((IScalar.lt_equiv group.upper group.lower).not.1 reversed)
  have positive : 0 < group.terms.val := by
    have := (UScalar.eq_equiv group.terms 0#usize).not.1 nonempty
    scalar_tac
  simp only [replay.add_group, if_neg nonempty, if_neg reversed, lift, bind_tc_ok] at called
  cases stopCall : Usize.checked_add start group.terms with
  | none => simp [stopCall] at called
  | some stop =>
    rw [stopCall] at called
    by_cases excess : stop > Slice.len terms
    · simp only [if_pos excess, Result.ok.injEq, reduceCtorEq] at called
    have stopBound : stop.val ≤ terms.val.length := by
      simpa only [Slice.len_val] using le_of_not_gt ((UScalar.lt_equiv (Slice.len terms) stop).not.1 excess)
    simp only [if_neg excess] at called
    obtain ⟨summed, sumCall, rest⟩ := bind_accepted called
    cases summed with
    | none => simp at rest
    | some coefficient =>
      obtain ⟨added, intervalCall, rest⟩ := bind_accepted rest
      cases added with
      | none => simp at rest
      | some added =>
        simp only [Result.ok.injEq, Option.some.injEq] at rest
        subst output
        have stopValue := checked_index_sum stopCall
        have startLe : start.val ≤ stop.val := by omega
        obtain ⟨keyValues, coefficientValue⟩ := sum_group_accepted startLe stopBound sumCall
        obtain ⟨lowerValue, upperValue⟩ := add_interval_accepted ordered intervalCall
        have windowLength : (termWindow terms.val start.val stop.val).length = group.terms.val := by
          simp only [termWindow, List.length_take, List.length_drop]
          omega
        exact ⟨stopValue, stopBound, ⟨positive, windowLength, keyValues, ordered⟩,
          by simpa only [Run.lower, lowerProduct, coefficientValue] using lowerValue,
          by simpa only [Run.upper, upperProduct, coefficientValue] using upperValue⟩

private theorem covers_next {terms : List ReplayTerm} {groups : List ReplayGroup}
    {key consumed : Nat} {lower upper : Int} {group : ReplayGroup}
    (inside : key < groups.length) (selected : groups[key] = group)
    (covered : Covers (terms.take consumed) (groups.take key) lower upper)
    (fits : (Run.mk group (termWindow terms consumed (consumed + group.terms.val))).fits key) :
    let run : Run := ⟨group, termWindow terms consumed (consumed + group.terms.val)⟩
    Covers (terms.take (consumed + group.terms.val)) (groups.take (key + 1))
      (lower + run.lower) (upper + run.upper) := by
  dsimp only
  let run : Run := ⟨group, termWindow terms consumed (consumed + group.terms.val)⟩
  obtain ⟨runs, completedGroups, completedTerms, completedFits, completedLower, completedUpper⟩ := covered
  have length : runs.length = key := by
    simpa [List.length_take, min_eq_left inside.le] using congrArg List.length completedGroups
  refine ⟨runs ++ [run], ?_, ?_, ?_, ?_, ?_⟩
  · simp [run, completedGroups, List.take_add_one, List.getElem?_eq_getElem inside, selected]
  · simp [run, completedTerms, termWindow, List.take_add]
  · intro i candidate found
    by_cases prior : i < runs.length
    · rw [List.getElem?_append_left prior] at found
      exact completedFits i candidate found
    · rw [List.getElem?_append_right (le_of_not_gt prior)] at found
      generalize remaining : i - runs.length = offset at found
      cases offset with
      | zero =>
        have at_key : i = key := by omega
        have is_run : run = candidate := by simpa using found
        simpa only [at_key, ← is_run] using fits
      | succ offset => simp at found
  · simp [completedLower, List.sum_append, run]
  · simp [completedUpper, List.sum_append, run]

private abbrev Totals := Usize × (I128 × I128)

private def Prefix (terms : List ReplayTerm) (groups : List ReplayGroup)
    (key : Nat) (current : Option Totals) : Prop :=
  match current with
  | none => True
  | some (consumed, (lower, upper)) =>
      Covers (terms.take consumed.val) (groups.take key) lower.val upper.val

private theorem replay_loop_accepted (terms : Slice ReplayTerm) (groups : Slice ReplayGroup)
    (current : Option Totals) (key : Usize) (output : Totals)
    (key_le : key.val ≤ groups.val.length) (covered : Prefix terms.val groups.val key.val current)
    (called : replay.replay_loop terms groups current key = ok (some output)) :
    Prefix terms.val groups.val groups.val.length (some output) := by
  by_cases running : key < Slice.len groups
  · obtain ⟨next, advance, nextVal⟩ := next_index running
    have inside : key.val < groups.val.length := (UScalar.lt_equiv _ _).1 running
    have next_le : next.val ≤ groups.val.length := by omega
    rw [replay.replay_loop, loop.eq_def] at called
    cases current with
    | none =>
      simp only [replay.replay_loop.body, if_pos running, bind_tc_ok, advance] at called
      exact replay_loop_accepted terms groups none next output next_le trivial called
    | some current =>
      obtain ⟨consumed, lower, upper⟩ := current
      obtain ⟨group, read, selected⟩ := spec_imp_exists (Slice.index_usize_spec groups key inside)
      have bodyCall : replay.replay_loop.body terms groups (some (consumed, lower, upper)) key =
          (do let step ← replay.add_group terms key group consumed (lower, upper)
              ok (cont (step, next))) := by
        simp only [replay.replay_loop.body, if_pos running, bind_tc_ok, read]
        change (do let step ← replay.add_group terms key group consumed (lower, upper)
                   let k ← key + 1#usize
                   ok (cont (step, k))) = _
        simp only [advance, bind_tc_ok]
      simp only [bodyCall] at called
      cases added : replay.add_group terms key group consumed (lower, upper) with
      | div => simp [added] at called
      | fail error => simp [added] at called
      | ok nextCurrent =>
        simp only [added, bind_tc_ok] at called
        have nextPrefix : Prefix terms.val groups.val next.val nextCurrent := by
          cases nextCurrent with
          | none => trivial
          | some updated =>
            obtain ⟨newConsumed, newLower, newUpper⟩ := updated
            obtain ⟨consumedValue, _, fits, lowerValue, upperValue⟩ := add_group_accepted added
            change Covers (terms.val.take newConsumed.val) (groups.val.take next.val)
              newLower.val newUpper.val
            rw [lowerValue, upperValue, nextVal]
            have extended := covers_next inside selected.symm covered (by simpa [consumedValue] using fits)
            simpa only [consumedValue] using extended
        exact replay_loop_accepted terms groups nextCurrent next output next_le nextPrefix called
  · have done : key.val = groups.val.length := by
      have notInside : ¬key.val < groups.val.length := (UScalar.lt_equiv _ _).not.1 running
      omega
    rw [replay.replay_loop, loop.eq_def] at called
    simp only [replay.replay_loop.body, if_neg running, Result.ok.injEq] at called
    simpa only [done, called] using covered
termination_by groups.val.length - key.val
decreasing_by all_goals omega

/-- The actual accepted replay uses every supplied term once, in a unique dense run, and returns
the sums of the exact lower and upper endpoint products. -/
theorem replay_accepted {terms : Slice ReplayTerm} {groups : Slice ReplayGroup} {output : I128 × I128}
    (called : replay.replay terms groups = ok (some output)) :
    terms.val.length ≤ 262144 ∧ groups.val.length ≤ terms.val.length ∧
      Covers terms.val groups.val output.1.val output.2.val := by
  by_cases oversized : Slice.len terms > replay.MAX_TERMS
  · simp only [replay.replay, if_pos oversized, Result.ok.injEq, reduceCtorEq] at called
  by_cases moreGroups : Slice.len groups > Slice.len terms
  · simp only [replay.replay, if_neg oversized, if_pos moreGroups, Result.ok.injEq, reduceCtorEq] at called
  have termsBound : terms.val.length ≤ 262144 := by
    simpa [replay.MAX_TERMS] using (UScalar.le_equiv _ _).1 (le_of_not_gt oversized)
  have groupsBound : groups.val.length ≤ terms.val.length := (UScalar.le_equiv _ _).1 (le_of_not_gt moreGroups)
  simp only [replay.replay, if_neg oversized, if_neg moreGroups] at called
  obtain ⟨completed, ran, remainder⟩ := bind_accepted called
  cases completed with
  | none => simp at remainder
  | some completed =>
    obtain ⟨consumed, total⟩ := completed
    by_cases entirety : consumed = Slice.len terms
    · have totalEqual : total = output := by simpa [entirety] using remainder
      subst total
      have initial : Prefix terms.val groups.val 0 (some (0#usize, (0#i128, 0#i128))) := by
        exact ⟨[], rfl, rfl, by simp, rfl, rfl⟩
      have covers := replay_loop_accepted terms groups _ 0#usize (consumed, output)
        (by scalar_tac) initial ran
      change Covers (terms.val.take consumed.val) (groups.val.take groups.val.length) output.1.val output.2.val at covers
      exact ⟨termsBound, groupsBound, by simpa only [entirety, Slice.len_val, List.take_length] using covers⟩
    · have missing : consumed.val ≠ terms.val.length := (UScalar.eq_equiv _ _).not.1 entirety
      simp [missing] at remainder

/-- For a single group, the two products use the sum of the whole term slice. -/
theorem replay_group_accepted {terms : Slice ReplayTerm} {groups : Slice ReplayGroup}
    {group : ReplayGroup} {output : I128 × I128} (single : groups.val = [group])
    (called : replay.replay terms groups = ok (some output)) :
    (Run.mk group terms.val).fits 0 ∧ output.1.val = lowerProduct group terms.val ∧
      output.2.val = upperProduct group terms.val := by
  obtain ⟨_, _, runs, listed, flattened, fits, lower, upper⟩ := replay_accepted called
  rw [single] at listed
  cases runs with
  | nil => simp at listed
  | cons run tail =>
    simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at listed
    obtain ⟨groupValue, rfl⟩ := listed
    have termsValue : run.terms = terms.val := by simpa using flattened
    have runFits := fits 0 run rfl
    obtain ⟨storedGroup, storedTerms⟩ := run
    dsimp only at groupValue termsValue
    subst storedGroup storedTerms
    exact ⟨runFits, by simpa [Run.lower] using lower, by simpa [Run.upper] using upper⟩

/-- Singleton runs of unit coefficients add the supplied endpoints exactly. -/
theorem replay_unit_runs_accepted {terms : Slice ReplayTerm} {groups : Slice ReplayGroup}
    {output : I128 × I128} (unitTerms : ∀ term ∈ terms.val, term.coefficient.val = 1)
    (unitGroups : ∀ group ∈ groups.val, group.terms.val = 1)
    (called : replay.replay terms groups = ok (some output)) :
    output.1.val = (groups.val.map (fun group => group.lower.val)).sum ∧
      output.2.val = (groups.val.map (fun group => group.upper.val)).sum := by
  obtain ⟨_, _, runs, listed, flattened, fits, lower, upper⟩ := replay_accepted called
  have endpoints (run : Run) (present : run ∈ runs) :
      run.lower = run.group.lower.val ∧ run.upper = run.group.upper.val := by
    obtain ⟨key, stored⟩ := List.mem_iff_getElem?.mp present
    obtain ⟨_, count, _, ordered⟩ := fits key run stored
    have groupPresent : run.group ∈ groups.val := by
      rw [← listed]
      exact List.mem_map.mpr ⟨run, present, rfl⟩
    obtain ⟨term, singleton⟩ := List.length_eq_one_iff.mp (count.trans (unitGroups run.group groupPresent))
    have termPresent : term ∈ terms.val := by
      rw [← flattened]
      exact List.mem_flatMap.mpr ⟨run, present, by simp [singleton]⟩
    have coefficient : coefficientSum run.terms = 1 := by
      simp [coefficientSum, singleton, unitTerms term termPresent]
    simp [Run.lower, Run.upper, lowerProduct, upperProduct, coefficient,
      min_eq_left ordered, max_eq_right ordered]
  have lowerWords : runs.map Run.lower = runs.map (fun run => run.group.lower.val) :=
    List.map_congr_left (fun run present => (endpoints run present).1)
  have upperWords : runs.map Run.upper = runs.map (fun run => run.group.upper.val) :=
    List.map_congr_left (fun run present => (endpoints run present).2)
  constructor
  · rw [lower, lowerWords, ← listed, List.map_map]
    rfl
  · rw [upper, upperWords, ← listed, List.map_map]
    rfl

end Navier.AbsolutePatchReplayCapture
