import Navier.Film.RadiusTail
import Navier.Film.Sort

/-! Exact source outcomes for four sorted unit drops and one merge credit. -/

open Aeneas Aeneas.Std Result WP NavierFilmSource

namespace Navier.SourceProofs.Film.RadiusControl

private def unitDrop (x y : U16) : film.Drop := ⟨x, y, 1#u32, 0#u64⟩

private def a := unitDrop 3#u16 0#u16
private def b := unitDrop 3#u16 5#u16
private def c := unitDrop 0#u16 6#u16
private def d := unitDrop 6#u16 6#u16

/-- The captured sort key puts A, B, C, D in this order, including the C/D tie in y. -/
def input : Coalescence.Drops 4#usize :=
  ⟨[some a, some b, some c, some d], by simp⟩

theorem input_sorted : input.val.Pairwise Sort.SlotLE := by decide +kernel

/-- The successful radius-five pass retains a double-volume A, then C and D. -/
def fiveOutput : Coalescence.Drops 4#usize :=
  ⟨[some {a with volume_nl := 2#u32}, none, some c, some d], by simp⟩

private def afterBC : Coalescence.Drops 4#usize :=
  ⟨[some a, some {b with volume_nl := 2#u32}, none, some d], by simp⟩

private def work (merges checks : U32) : film.Work := ⟨4#u32, merges, 0#u32, checks⟩

private abbrev State := Coalescence.Drops 4#usize × film.Work × Usize × Usize

private def cursor (drops : Coalescence.Drops 4#usize) (merges checks : U32)
    (left right : Usize) : State := (drops, work merges checks, left, right)

private def body (r : U16) : State → Result (ControlFlow State (Coalescence.Outcome 4#usize))
  | (drops, charged, left, right) =>
    film.coalescence.evaluate_loop.body r 1#u32 drops charged left right

/-- Each listed cursor must be the next complete state of the captured body.
The final call must return the prescribed outcome. -/
private def Checks (r : U16) (outcome : Coalescence.Outcome 4#usize) (path : List State) :
    State → Prop :=
  path.foldr (fun next rest here => body r here = ok (.cont next) ∧ rest next)
    (fun here => body r here = ok (.done outcome))

private theorem checked_loop (r : U16) (outcome : Coalescence.Outcome 4#usize)
    (path : List State) (here : State) (checked : Checks r outcome path here) :
    loop (body r) here = ok outcome := by
  induction path generalizing here with
  | nil =>
    rw [loop.eq_def, show body r here = ok (.done outcome) from checked]
  | cons next tail ih =>
    obtain ⟨step, rest⟩ := checked
    rw [loop.eq_def, step]
    exact ih next rest

private theorem usize_succ (n : Nat) (hn : n ≤ UScalar.cMax .Usize)
    (hn' : n + 1 ≤ UScalar.cMax .Usize) :
    Usize.ofNat n hn + 1#usize = ok (Usize.ofNat (n + 1) hn') := by
  obtain ⟨k, h, hk⟩ := spec_imp_exists (Usize.add_spec (x := Usize.ofNat n hn) (y := 1#usize)
    (by have bound : n + 1 ≤ Usize.max := Nat.le_trans hn' (by scalar_tac)
        simpa using bound))
  rw [h]
  exact congrArg ok (UScalar.eq_of_val_eq (by simpa using hk))

/-- All three pairs starting at A miss, then the pass advances to B. -/
private def missesA : List State := [
  cursor input 0#u32 1#u32 0#usize 2#usize, cursor input 0#u32 2#u32 0#usize 3#usize,
  cursor input 0#u32 3#u32 0#usize 4#usize, cursor input 0#u32 3#u32 1#usize 2#usize]

/-- A absorbs B, misses C and D, then B's empty slot skips both pairs. -/
private def absorbsB : List State := [
  cursor fiveOutput 1#u32 1#u32 0#usize 2#usize, cursor fiveOutput 1#u32 2#u32 0#usize 3#usize,
  cursor fiveOutput 1#u32 3#u32 0#usize 4#usize, cursor fiveOutput 1#u32 3#u32 1#usize 2#usize,
  cursor fiveOutput 1#u32 3#u32 1#usize 3#usize, cursor fiveOutput 1#u32 3#u32 1#usize 4#usize,
  cursor fiveOutput 1#u32 3#u32 2#usize 3#usize]

private def lastRows (drops : Coalescence.Drops 4#usize) (merges checks : U32) : List State := [
  cursor drops merges checks 2#usize 4#usize, cursor drops merges checks 3#usize 4#usize,
  cursor drops merges checks 4#usize 5#usize]

private inductive Sample | zero | four | five | six | seven

private structure Trace where
  radius : U16
  path : List State
  outcome : Coalescence.Outcome 4#usize

private def trace : Sample → Trace
  | .zero => ⟨0#u16, missesA ++ [
      cursor input 0#u32 4#u32 1#usize 3#usize, cursor input 0#u32 5#u32 1#usize 4#usize,
      cursor input 0#u32 5#u32 2#usize 3#usize] ++ lastRows input 0#u32 6#u32,
      .Ok (input, work 0#u32 6#u32)⟩
  | .four => ⟨4#u16, missesA ++ [cursor afterBC 1#u32 4#u32 1#usize 3#usize],
      .Err ⟨.Merges, work 1#u32 5#u32⟩⟩
  | .five => ⟨5#u16, absorbsB ++ lastRows fiveOutput 1#u32 4#u32,
      .Ok (fiveOutput, work 1#u32 4#u32)⟩
  | .six => ⟨6#u16, absorbsB, .Err ⟨.Merges, work 1#u32 4#u32⟩⟩
  | .seven => ⟨7#u16, [cursor fiveOutput 1#u32 1#u32 0#usize 2#usize],
      .Err ⟨.Merges, work 1#u32 2#u32⟩⟩

private theorem evaluate_sample (s : Sample) :
    film.coalescence.evaluate input (trace s).radius 1#u32 4#u32 0#u32 = ok (trace s).outcome := by
  apply checked_loop (trace s).radius (trace s).outcome (trace s).path
    (cursor input 0#u32 0#u32 0#usize 1#usize)
  cases s <;> simp (disch := decide) only [trace, missesA, absorbsB, lastRows, List.cons_append,
    List.nil_append, Checks, List.foldr_cons, List.foldr_nil, body, cursor,
    film.coalescence.evaluate_loop.body, usize_succ, bind_tc_ok] <;>
    repeat' first | apply And.intro | rfl

/-- At four, B absorbs C and the attempted B/D merge refuses on check five. -/
theorem evaluate_four : film.coalescence.evaluate input 4#u16 1#u32 4#u32 0#u32 =
    ok (.Err ⟨.Merges, ⟨4#u32, 1#u32, 0#u32, 5#u32⟩⟩) := evaluate_sample .four

/-- At five, A absorbs B and C/D misses, leaving three live slots. -/
theorem evaluate_five : film.coalescence.evaluate input 5#u16 1#u32 4#u32 0#u32 =
    ok (.Ok (fiveOutput, ⟨4#u32, 1#u32, 0#u32, 4#u32⟩)) := evaluate_sample .five

/-- At six, C/D lies at contact equality and refuses on check four. -/
theorem evaluate_six : film.coalescence.evaluate input 6#u16 1#u32 4#u32 0#u32 =
    ok (.Err ⟨.Merges, ⟨4#u32, 1#u32, 0#u32, 4#u32⟩⟩) := evaluate_sample .six

private theorem distance_bounds (i j : Nat) (order : i < j) (bound : j < 4)
    (first second : film.Drop) (hi : Coalescence.slot input i = some first)
    (hj : Coalescence.slot input j = some second) :
    10 ≤ Contact.squaredDistance first second ∧ Contact.squaredDistance first second ≤ 45 := by
  have distances : ∀ k l : Fin 4, k < l →
      let sq := match Coalescence.slot input k.val, Coalescence.slot input l.val with
        | some x, some y => Contact.squaredDistance x y
        | _, _ => 0
      10 ≤ sq ∧ sq ≤ 45 := by decide +kernel
  simpa only [hi, hj] using distances ⟨i, by omega⟩ ⟨j, bound⟩ order

/-- All six original pairs are strictly outside radii zero through three. -/
theorem evaluate_small (r : U16) (h : r.val ≤ 3) :
    film.coalescence.evaluate input r 1#u32 4#u32 0#u32 =
      ok (.Ok (input, ⟨4#u32, 0#u32, 0#u32, 6#u32⟩)) := by
  refine (RadiusReplay.evaluate_eq_of_originals input r 0#u16 _ _ _ (by decide) ?_).trans
    (evaluate_sample .zero)
  intro i j order bound first second hi hj
  have lo := (distance_bounds i j order bound first second hi hj).1
  have square := Nat.mul_self_le_mul_self h
  change Contact.squaredDistance first second ≤ r.val * r.val ↔ Contact.squaredDistance first second ≤ 0
  omega

/-- Every original pair touches at radii seven and higher. The second check refuses. -/
theorem evaluate_large (r : U16) (h : 7 ≤ r.val) :
    film.coalescence.evaluate input r 1#u32 4#u32 0#u32 =
      ok (.Err ⟨.Merges, ⟨4#u32, 1#u32, 0#u32, 2#u32⟩⟩) := by
  refine (RadiusReplay.evaluate_eq_of_originals input r 7#u16 _ _ _ (by decide) ?_).trans
    (evaluate_sample .seven)
  intro i j order bound first second hi hj
  have upper := (distance_bounds i j order bound first second hi hj).2
  have square := Nat.mul_self_le_mul_self h
  change Contact.squaredDistance first second ≤ r.val * r.val ↔ Contact.squaredDistance first second ≤ 49
  omega

/-- The captured evaluator admits a disconnected set of integer radii on this fixed sorted input. -/
theorem evaluate_succeeds_iff (r : U16) :
    (∃ value, film.coalescence.evaluate input r 1#u32 4#u32 0#u32 = ok (.Ok value)) ↔
      r.val ≤ 3 ∨ r.val = 5 := by
  by_cases small : r.val ≤ 3
  · exact iff_of_true ⟨_, evaluate_small r small⟩ (Or.inl small)
  by_cases large : 7 ≤ r.val
  · refine iff_of_false ?_ (by omega)
    rintro ⟨value, returned⟩
    rw [evaluate_large r large] at returned
    cases returned
  have middle : r = 4#u16 ∨ r = 5#u16 ∨ r = 6#u16 := by
    have : r.val = 4 ∨ r.val = 5 ∨ r.val = 6 := by omega
    rcases this with h | h | h
    · exact Or.inl (UScalar.eq_of_val_eq h)
    · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h))
    · exact Or.inr (Or.inr (UScalar.eq_of_val_eq h))
  rcases middle with rfl | rfl | rfl
  · simp [evaluate_four]
  · exact iff_of_true ⟨_, evaluate_five⟩ (Or.inr rfl)
  · simp [evaluate_six]

theorem evaluate_succeeds_iff_mem (r : U16) :
    (∃ value, film.coalescence.evaluate input r 1#u32 4#u32 0#u32 = ok (.Ok value)) ↔
      r.val ∈ ({0, 1, 2, 3, 5} : Finset Nat) := by
  rw [evaluate_succeeds_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

section ReplayControl

open Contact RadiusMap RadiusReplay

private def lowWindow : Window := ⟨0#u16, 4, by decide, by decide⟩

private def highWindow : Window := ⟨7#u16, 65536, by decide, by decide⟩

private theorem lowWindow_bound : ReplayBound input 1#u32 4#u32 0#u32 lowWindow := by
  apply (replayBound_iff_lastAgreement _ _ _ _ _).mpr
  apply reachedAgreement_of_originals
  intro i j order bound first second hi hj
  have minimum := (distance_bounds i j order bound first second hi hj).1
  change squaredDistance first second ≤ 0 ↔ squaredDistance first second ≤ 9
  omega

private theorem highWindow_bound : ReplayBound input 1#u32 4#u32 0#u32 highWindow := by
  apply (replayBound_iff_lastAgreement _ _ _ _ _).mpr
  apply reachedAgreement_of_originals
  intro i j order bound first second hi hj
  have maximum := (distance_bounds i j order bound first second hi hj).2
  change squaredDistance first second ≤ 49 ↔ squaredDistance first second ≤ 65535 * 65535
  omega

/-- Five exact return cells, including the split within the rejected tail. -/
def cells : List (Cell input 1#u32 4#u32 0#u32) :=
  [⟨lowWindow, .Ok (input, work 0#u32 6#u32), evaluate_sample .zero, lowWindow_bound⟩,
   ⟨⟨4#u16, 5, by decide, by decide⟩, .Err ⟨.Merges, work 1#u32 5#u32⟩,
      evaluate_four, replayBound_of_unit_width rfl⟩,
   ⟨⟨5#u16, 6, by decide, by decide⟩, .Ok (fiveOutput, work 1#u32 4#u32),
      evaluate_five, replayBound_of_unit_width rfl⟩,
   ⟨⟨6#u16, 7, by decide, by decide⟩, .Err ⟨.Merges, work 1#u32 4#u32⟩,
      evaluate_six, replayBound_of_unit_width rfl⟩,
   ⟨highWindow, .Err ⟨.Merges, work 1#u32 2#u32⟩,
      evaluate_sample .seven, highWindow_bound⟩]

theorem cells_cover (r : U16) : ∃ cell ∈ cells, cell.window.Contains r.val ∧
    film.coalescence.evaluate input r 1#u32 4#u32 0#u32 = ok cell.outcome :=
  evaluate_map (by decide) (show Adjacent 0 65536 (cells.map Cell.window) from
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (Nat.zero_le _) (by
      have word : r.val ≤ 65535 := by scalar_tac
      omega)

end ReplayControl

/-- One ordinary refusal is not a proof of a rejected tail. -/
theorem refusal_then_success : ∃ refusal value,
    film.coalescence.evaluate input 4#u16 1#u32 4#u32 0#u32 = ok (.Err refusal) ∧
    film.coalescence.evaluate input 5#u16 1#u32 4#u32 0#u32 = ok (.Ok value) :=
  ⟨_, _, evaluate_four, evaluate_five⟩

private def fourDropPairs : Finset (Fin 4 × Fin 4) := {(0, 1), (2, 3)}

private def fourDropMatching : RadiusTail.Matching input 6#u16 where
  pairs := fourDropPairs
  touching := by
    intro pair found
    have which : pair = ((0, 1) : Fin 4 × Fin 4) ∨ pair = ((2, 3) : Fin 4 × Fin 4) :=
      (Finset.mem_insert.mp
        (show pair ∈ insert ((0, 1) : Fin 4 × Fin 4) {((2, 3) : Fin 4 × Fin 4)} from found)).imp
        id Finset.mem_singleton.mp
    rcases which with first | second
    · rw [first]
      exact ⟨by decide, a, b, rfl, rfl, by decide +kernel⟩
    · rw [second]
      exact ⟨by decide, c, d, rfl, rfl, by decide +kernel⟩
  disjoint := by decide +kernel

/-- The A/B and C/D contacts certify the entire four-drop rejected tail. -/
theorem four_drop_rejected_tail {r : U16} (h : 6 ≤ r.val) :
    ∃ refusal, film.coalescence.evaluate input r 1#u32 4#u32 0#u32 = ok (.Err refusal) :=
  RadiusTail.matching_refuses_tail (by decide) _ _ _ fourDropMatching (by decide +kernel) h

/-- The same refusal reason and committed merge count can have distinct work. -/
theorem refused_work_changes_in_tail :
    ∃ a b : film.Refusal,
      film.coalescence.evaluate input 6#u16 1#u32 4#u32 0#u32 = ok (.Err a) ∧
      film.coalescence.evaluate input 7#u16 1#u32 4#u32 0#u32 = ok (.Err b) ∧
      a.reason = b.reason ∧ a.work.merges = b.work.merges ∧ a.work.pair_checks ≠ b.work.pair_checks := by
  exact ⟨_, _, evaluate_six, evaluate_large 7#u16 (by decide),
    rfl, rfl, by decide⟩

end Navier.SourceProofs.Film.RadiusControl
