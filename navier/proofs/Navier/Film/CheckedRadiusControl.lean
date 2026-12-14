import Navier.Film.RadiusTail
import Navier.Film.Sort

/-! A nine-site witness at native checked volume and two merge credits. -/

open Aeneas Aeneas.Std Result WP NavierFilmSource
open Navier.SourceProofs.Film.Coalescence (amount slot)
open Navier.SourceProofs.Film.Contact (squaredDistance touches)
open Navier.SourceProofs.Film.RadiusMap (Cell ReplayBound Window)

namespace Navier.SourceProofs.Film.CheckedRadiusControl

private def drop (x y : U16) (volume : U32 := 1#u32) : film.Drop := ⟨x, y, volume, 0#u64⟩

private def site0 := drop 268#u16   0#u16
private def site1 := drop 121#u16  87#u16
private def site2 := drop 393#u16  89#u16
private def site3 := drop 257#u16 151#u16
private def site4 := drop   0#u16 181#u16
private def site5 := drop 223#u16 233#u16
private def site6 := drop 136#u16 234#u16 4294967294#u32
private def site7 := drop 375#u16 241#u16
private def site8 := drop  88#u16 305#u16 4294967295#u32

/-- The nine physical slots of the input, with birth tick zero throughout. -/
def input : Coalescence.Drops 9#usize :=
  ⟨[some site0, some site1, some site2, some site3, some site4, some site5, some site6, some site7,
    some site8], by simp⟩

theorem input_sorted : input.val.Pairwise Sort.SlotLE := by decide +kernel

theorem input_positive : ∀ i : Fin 9, 0 < amount (slot input i.val) := by decide +kernel

theorem capacity_payloads :
    amount (slot input 6) + 1 = U32.max ∧ amount (slot input 8) = U32.max := by
  rw [U32.max_eq]
  decide +kernel

private abbrev Drops := Coalescence.Drops 9#usize
private abbrev Outcome := Coalescence.Outcome 9#usize
private abbrev State := Drops × film.Work × Usize × Usize

private def work (merges checks : U32) : film.Work := ⟨0#u32, merges, 0#u32, checks⟩

private def body (r : U16) : State → Result (ControlFlow State Outcome)
  | (drops, charged, left, right) =>
    film.coalescence.evaluate_loop.body r 2#u32 drops charged left right

/-- Resolve the platform-dependent index bound before reducing a closed cursor step. -/
private theorem usize_succ (cursor : Usize)
    (fits : cursor.val + 1 ≤ UScalar.cMax .Usize) :
    cursor + 1#usize = ok (Usize.ofNat (cursor.val + 1) fits) := by
  obtain ⟨k, h, hk⟩ := spec_imp_exists (Usize.add_spec (x := cursor) (y := 1#usize)
    (by have bound : cursor.val + 1 ≤ Usize.max := Nat.le_trans fits (by scalar_tac)
        simpa using bound))
  rw [h]
  exact congrArg ok (UScalar.eq_of_val_eq (by simpa using hk))

private theorem loop_cont (r : U16) {here next : State}
    (step : body r here = ok (.cont next)) : loop (body r) here = loop (body r) next := by
  rw [loop.eq_def, step]

private theorem loop_done (r : U16) {here : State} {outcome : Outcome}
    (step : body r here = ok (.done outcome)) : loop (body r) here = ok outcome := by
  rw [loop.eq_def, step]

local macro "replay_next_cursor" : tactic => `(tactic|
  (refine (loop_cont _ (next := ?_) ?_).trans ?_
   swap
   · simp (disch := decide) only [body, film.coalescence.evaluate_loop.body, usize_succ, bind_tc_ok]
     rfl
   conv =>
     lhs
     arg 2
     reduce))

local macro "replay_cursors" count:num : tactic => `(tactic|
  (iterate $count replay_next_cursor
   apply loop_done
   rfl))

/-- An expected committed write retains the anchor's fields and clears its partner's physical slot. -/
private def committed (drops : Drops) (left right : Usize) (anchor : film.Drop) (volume : U32) : Drops :=
  (drops.set left (some {anchor with volume_nl := volume})).set right none

private def after35 := committed input 3#usize 5#usize site3 2#u32
private def after16 := committed input 1#usize 6#usize site1 4294967295#u32
private def after03 := committed input 0#usize 3#usize site0 2#u32

private def accepted (drops : Drops) (merges checks : U32) : Outcome :=
  .Ok (drops, work merges checks)

private def refused (reason : film.RefusalReason) (merges checks : U32) : Outcome :=
  .Err ⟨reason, work merges checks⟩

private inductive Sample
  | r0 | r86 | r88 | r89 | r146 | r147 | r148 | r149 | r150 | r151 | r152 | r153 | r154

private def window : Sample → Window
  | .r0   => ⟨  0#u16,  86, by decide, by decide⟩
  | .r86  => ⟨ 86#u16,  88, by decide, by decide⟩
  | .r88  => ⟨ 88#u16,  89, by decide, by decide⟩
  | .r89  => ⟨ 89#u16, 146, by decide, by decide⟩
  | .r146 => ⟨146#u16, 147, by decide, by decide⟩
  | .r147 => ⟨147#u16, 148, by decide, by decide⟩
  | .r148 => ⟨148#u16, 149, by decide, by decide⟩
  | .r149 => ⟨149#u16, 150, by decide, by decide⟩
  | .r150 => ⟨150#u16, 151, by decide, by decide⟩
  | .r151 => ⟨151#u16, 152, by decide, by decide⟩
  | .r152 => ⟨152#u16, 153, by decide, by decide⟩
  | .r153 => ⟨153#u16, 154, by decide, by decide⟩
  | .r154 => ⟨154#u16, 155, by decide, by decide⟩

private def outcome : Sample → Outcome
  | .r0   => accepted input 0#u32 36#u32
  | .r86  => refused .VolumeOverflow 1#u32 35#u32
  | .r88  => accepted (committed input 5#usize 6#usize site5 4294967295#u32) 1#u32 34#u32
  | .r89  => refused .VolumeOverflow 2#u32 31#u32
  | .r146 => accepted (committed after35 4#usize 6#usize site4 4294967295#u32) 2#u32 30#u32
  | .r147 => refused .VolumeOverflow 2#u32 24#u32
  | .r148 => accepted (committed after16 3#usize 5#usize site3 2#u32) 2#u32 27#u32
  | .r149 => refused .Merges 2#u32 23#u32
  | .r150 => accepted (committed after16 2#usize 3#usize site2 2#u32) 2#u32 26#u32
  | .r151 => refused .VolumeOverflow 2#u32 13#u32
  | .r152 => accepted (committed after03 1#usize 6#usize site1 4294967295#u32) 2#u32 24#u32
  | .r153 => refused .Merges 2#u32 21#u32
  | .r154 => refused .Merges 2#u32 9#u32

set_option maxHeartbeats 2000000 in
private theorem evaluate_sample (sample : Sample) :
    film.coalescence.evaluate input (window sample).start 2#u32 0#u32 0#u32 = ok (outcome sample) := by
  change loop (body (window sample).start) (input, work 0#u32 0#u32, 0#usize, 1#usize) = _
  cases sample <;> simp only [window, outcome]
  case r0 | r88 | r146 | r148 | r150 | r152 => replay_cursors 45
  case r86 | r89 => replay_cursors 40
  case r147 => replay_cursors 26
  case r149 => replay_cursors 27
  case r151 => replay_cursors 13
  case r153 => replay_cursors 33
  case r154 => replay_cursors 11

/-- The attempted merge at slots 6 and 8 spends its first credit before overflowing. -/
theorem evaluate_86 : film.coalescence.evaluate input 86#u16 2#u32 0#u32 0#u32 =
    ok (.Err ⟨.VolumeOverflow, ⟨0#u32, 1#u32, 0#u32, 35#u32⟩⟩) := evaluate_sample .r86

/-- Slots 6 and 8 still cause overflow after slot 3 has absorbed slot 5. -/
theorem evaluate_89 : film.coalescence.evaluate input 89#u16 2#u32 0#u32 0#u32 =
    ok (.Err ⟨.VolumeOverflow, ⟨0#u32, 2#u32, 0#u32, 31#u32⟩⟩) := evaluate_sample .r89

/-- Two committed merges leave the next touching pair at exhausted allowance. -/
theorem evaluate_149 : film.coalescence.evaluate input 149#u16 2#u32 0#u32 0#u32 =
    ok (.Err ⟨.Merges, ⟨0#u32, 2#u32, 0#u32, 23#u32⟩⟩) := evaluate_sample .r149

/-- At the start of the rejected tail, the captured outcome is an allowance refusal. -/
theorem evaluate_153 : film.coalescence.evaluate input 153#u16 2#u32 0#u32 0#u32 =
    ok (.Err ⟨.Merges, ⟨0#u32, 2#u32, 0#u32, 21#u32⟩⟩) := evaluate_sample .r153

/-- The next radius still refuses on allowance, after nine occupied checks. -/
theorem evaluate_154 : film.coalescence.evaluate input 154#u16 2#u32 0#u32 0#u32 =
    ok (.Err ⟨.Merges, ⟨0#u32, 2#u32, 0#u32, 9#u32⟩⟩) := evaluate_sample .r154

/-- Two rejected tail queries have the same reason and charge with different pair-check work. -/
theorem refused_work_changes_in_tail :
    ∃ first second : film.Refusal,
      film.coalescence.evaluate input 153#u16 2#u32 0#u32 0#u32 = ok (.Err first) ∧
      film.coalescence.evaluate input 154#u16 2#u32 0#u32 0#u32 = ok (.Err second) ∧
      first.reason = second.reason ∧ first.work.merges = second.work.merges ∧
      first.work.pair_checks ≠ second.work.pair_checks :=
  ⟨_, _, evaluate_153, evaluate_154, rfl, rfl, by decide +kernel⟩

/-- A reached pair at radius 86 has credit available and a sum above the native cap.
This query rules out charged-prefix volume admission on a domain containing 86. -/
theorem overflow_before_exhaustion_at_86 :
    ∃ drops charged left right first second,
      Coalescence.Prefix input 86#u16 2#u32 0#u32 0#u32 drops charged left right ∧
      left.val < 9 ∧ right.val < 9 ∧
      slot drops left.val = some first ∧ slot drops right.val = some second ∧
      touches first second 86#u16 ∧ charged.merges.val < 2 ∧
      U32.max < first.volume_nl.val + second.volume_nl.val := by
  obtain ⟨drops, charged, left, right, first, second, history, hi, hj, ha, hb, failed⟩ :=
    Coalescence.evaluate_returns input 86#u16 2#u32 0#u32 0#u32 (by decide) _ evaluate_86
  rcases failed with ⟨_, _, reason, _⟩ | ⟨contact, available, overflow, _, _⟩
  · cases reason
  · exact ⟨drops, charged, left, right, first, second, history, hi, hj, ha, hb,
      contact, available, overflow⟩

private theorem extend_occupied_149 {drops : Drops} {charged : film.Work} {left right : Usize}
    {first second : film.Drop} {value : Pair.Value}
    (prior : Coalescence.Prefix input 149#u16 2#u32 0#u32 0#u32 drops charged left right)
    (hi : left.val < 9) (hj : right.val < 9)
    (ha : slot drops left.val = some first) (hb : slot drops right.val = some second)
    (called : film.pair.inspect first second 149#u16 2#u32 charged = ok (.Ok value)) :
    Coalescence.Prefix input 149#u16 2#u32 0#u32 0#u32
      ((drops.set left (some value.1)).set right value.2.1) value.2.2 left
      (Usize.ofNat (right.val + 1) (by change right.val + 1 ≤ 4294967295; omega)) := by
  have admitted := Coalescence.prefix_admitted (by decide) prior hj
  have returned := Pair.inspect_returns first second 149#u16 2#u32 charged admitted (.Ok value) called
  exact Coalescence.Prefix.pair value prior hi hj ha hb returned rfl

local macro "inspect_occupied_149" history:ident : tactic => `(tactic|
  replace $history := extend_occupied_149 $history (by decide) (by decide) (by rfl) (by rfl) (by rfl))

/-- At 149 the scan reaches slots 3 and 7 after 22 checks. Their sum fits, and the pair check
refuses at the allowance. -/
theorem allowance_check_at_149 :
    let drops := committed after16 3#usize 5#usize site3 2#u32
    let anchor := {site3 with volume_nl := 2#u32}
    Coalescence.Prefix input 149#u16 2#u32 0#u32 0#u32 drops (work 2#u32 22#u32) 3#usize 7#usize ∧
      slot drops 3 = some anchor ∧ slot drops 7 = some site7 ∧
      anchor.volume_nl.val + site7.volume_nl.val ≤ U32.max ∧
      film.pair.inspect anchor site7 149#u16 2#u32 (work 2#u32 22#u32) =
        ok (.Err ⟨.Merges, work 2#u32 23#u32⟩) := by
  refine ⟨?_, rfl, rfl, ?_, rfl⟩
  · have reached := Coalescence.Prefix.initial (input := input) (radius := 149#u16)
      (allowance := 2#u32) (arrivals := 0#u32) (moves := 0#u32)
    iterate 8 inspect_occupied_149 reached
    replace reached := Coalescence.Prefix.row (next_left := 1#usize) (next_right := 2#usize)
      reached (by decide) (by decide) rfl rfl
    iterate 7 inspect_occupied_149 reached
    replace reached := Coalescence.Prefix.row (next_left := 2#usize) (next_right := 3#usize)
      reached (by decide) (by decide) rfl rfl
    -- Row 1 cleared slot 6, so rows 2 and 3 skip its comparisons.
    iterate 3 inspect_occupied_149 reached
    replace reached := Coalescence.Prefix.skip (next := 7#usize) reached
      (by decide) (by decide) (Or.inr rfl) rfl
    iterate 2 inspect_occupied_149 reached
    replace reached := Coalescence.Prefix.row (next_left := 3#usize) (next_right := 4#usize)
      reached (by decide) (by decide) rfl rfl
    iterate 2 inspect_occupied_149 reached
    exact Coalescence.Prefix.skip reached (by decide) (by decide) (Or.inr rfl) rfl
  · rw [U32.max_eq]
    decide +kernel

private def squaredAt (i j : Fin 9) : Nat :=
  match slot input i.val, slot input j.val with
  | some first, some second => squaredDistance first second
  | _, _ => 0

private theorem bound_of_original_endpoints (win : Window)
    (agreement : ∀ i j : Fin 9, i < j →
      (squaredAt i j ≤ win.start.val * win.start.val ↔
       squaredAt i j ≤ (win.stop - 1) * (win.stop - 1))) :
    ReplayBound input 2#u32 0#u32 0#u32 win := by
  apply (RadiusMap.replayBound_iff_lastAgreement input _ _ _ win).mpr
  apply RadiusReplay.reachedAgreement_of_originals _ _ _
  intro i j ordered inBounds first second hi hj
  change j < 9 at inBounds
  have same := agreement ⟨i, by omega⟩ ⟨j, inBounds⟩ ordered
  simpa only [squaredAt, hi, hj, touches, Window.last_val] using same

private theorem window_bound (sample : Sample) : ReplayBound input 2#u32 0#u32 0#u32 (window sample) := by
  cases sample <;>
    first
    | exact RadiusMap.replayBound_of_unit_width rfl
    | apply bound_of_original_endpoints
      decide +kernel

private def cell (sample : Sample) : Cell input 2#u32 0#u32 0#u32 :=
  ⟨window sample, outcome sample, evaluate_sample sample, window_bound sample⟩

private def prefixSamples : List Sample :=
  [.r0, .r86, .r88, .r89, .r146, .r147, .r148, .r149, .r150, .r151, .r152]

/-- Exact returns on the eleven cells before the matching cutoff. -/
def prefixCells : List (Cell input 2#u32 0#u32 0#u32) := prefixSamples.map cell

private theorem prefix_adjacent : RadiusMap.Adjacent 0 153 (prefixCells.map Cell.window) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem evaluate_prefix (r : U16) (before : r.val < 153) :
    ∃ c ∈ prefixCells, c.window.Contains r.val ∧
      film.coalescence.evaluate input r 2#u32 0#u32 0#u32 = ok c.outcome :=
  RadiusMap.evaluate_map (by decide) prefix_adjacent (Nat.zero_le _) before

private def matchingPairs : Finset (Fin 9 × Fin 9) := {(0, 3), (1, 6), (4, 8)}

private def cutoffMatching : RadiusTail.Matching input 153#u16 where
  pairs := matchingPairs
  touching := by
    intro e he
    change Fin 9 × Fin 9 at e
    have which : e = (0, 3) ∨ e = (1, 6) ∨ e = (4, 8) :=
      (Finset.mem_insert.mp
        (show e ∈ insert (0, 3) (insert (1, 6) {(4, 8)}) from he)).imp
        id (fun rest => (Finset.mem_insert.mp rest).imp id Finset.mem_singleton.mp)
    rcases which with rfl | rfl | rfl
    · exact ⟨by decide, site0, site3, rfl, rfl, by decide +kernel⟩
    · exact ⟨by decide, site1, site6, rfl, rfl, by decide +kernel⟩
    · exact ⟨by decide, site4, site8, rfl, rfl, by decide +kernel⟩
  disjoint := by decide +kernel

/-- Three disjoint original contacts rule out success for every radius from 153. -/
theorem evaluate_tail (r : U16) (after : 153 ≤ r.val) :
    ∃ refusal, film.coalescence.evaluate input r 2#u32 0#u32 0#u32 = ok (.Err refusal) :=
  RadiusTail.matching_refuses_tail (by decide) _ _ _ cutoffMatching (by decide +kernel) after

private theorem successful_in_window (sample : Sample) (r : U16) (inside : (window sample).Contains r.val) :
    (∃ value : Coalescence.Value 9#usize, ok (outcome sample) = ok (.Ok value)) ↔
      r.val < 86 ∨ r.val = 88 ∨ r.val = 146 ∨ r.val = 148 ∨ r.val = 150 ∨ r.val = 152 := by
  cases sample <;>
    (simp [window, Window.Contains, outcome, accepted, refused] at *; omega)

/-- The captured native evaluator has exactly six accepting integer-radius runs at two credits. -/
theorem evaluate_succeeds_iff (r : U16) :
    (∃ value, film.coalescence.evaluate input r 2#u32 0#u32 0#u32 = ok (.Ok value)) ↔
      r.val < 86 ∨ r.val = 88 ∨ r.val = 146 ∨ r.val = 148 ∨ r.val = 150 ∨ r.val = 152 := by
  by_cases before : r.val < 153
  · obtain ⟨c, listed, inside, returned⟩ := evaluate_prefix r before
    obtain ⟨sample, _, rfl⟩ := List.mem_map.mp (show c ∈ prefixSamples.map cell from listed)
    rw [returned]
    exact successful_in_window sample r inside
  · obtain ⟨refusal, returned⟩ := evaluate_tail r (Nat.le_of_not_gt before)
    refine iff_of_false ?_ (by omega)
    rintro ⟨value, acceptedAtRadius⟩
    rw [returned] at acceptedAtRadius
    cases acceptedAtRadius

end Navier.SourceProofs.Film.CheckedRadiusControl
