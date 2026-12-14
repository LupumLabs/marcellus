import Navier.Film.Coalescence

/-! Replaying the captured coalescence pass with a second contact radius. -/

open Aeneas Aeneas.Std Result NavierFilmSource
open Navier.SourceProofs.Film.Contact
open Navier.SourceProofs.Film.Coalescence

namespace Navier.SourceProofs.Film.RadiusReplay

/-- The reference pass is poised to inspect two occupied slots. Prefixes only
extend through successful inspections, so this includes the inspection that
returns a refusal. An absent slot or a row transition yields no such query. -/
def Reached {N : Usize} (input : Drops N) (radius : U16) (allowance arrivals moves : U32)
    (left right : Usize) (first second : film.Drop) : Prop :=
  ∃ drops work, Prefix input radius allowance arrivals moves drops work left right ∧
    left.val < N.val ∧ right.val < N.val ∧
    slot drops left.val = some first ∧ slot drops right.val = some second

/-- Equality of the inclusive contact decisions on the occupied pairs reached
by the reference radius. The order of the two radius arguments matters here. -/
def ReachedAgreement {N : Usize} (input : Drops N) (radius other : U16)
    (allowance arrivals moves : U32) : Prop :=
  ∀ left right first second, Reached input radius allowance arrivals moves left right first second →
    (touches first second radius ↔ touches first second other)

/-- The captured footprint helper returns equal booleans exactly when its two
inclusive squared-distance tests agree. -/
theorem near_eq_iff (first second : film.Drop) (radius other : U16) :
    film.near first second radius = film.near first second other ↔
      (touches first second radius ↔ touches first second other) := by
  rw [near_eq, near_eq]
  simp only [Result.ok.injEq, decide_eq_decide]

private theorem successful_pair {first second : film.Drop} {radius other : U16} {allowance : U32}
    {work : film.Work} {value : Pair.Value} (same : touches first second radius ↔ touches first second other)
    (success : Pair.Successful first second radius allowance work value) :
    Pair.Successful first second other allowance work value := by
  simpa only [Pair.Successful, same] using success

private theorem refused_pair {first second : film.Drop} {radius other : U16} {allowance : U32}
    {work : film.Work} {failure : film.Refusal} (same : touches first second radius ↔ touches first second other)
    (refused : Pair.Refused first second radius allowance work failure) :
    Pair.Refused first second other allowance work failure := by
  simpa only [Pair.Refused, same] using refused

/-- Prior equality of the whole array and work record makes each newly inspected
pair a query in both histories. This form also runs the prefix induction in reverse. -/
private theorem transfer_prefix {N : Usize} {input drops : Drops N} {radius other : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (agree : ∀ i j a b, Reached input radius allowance arrivals moves i j a b →
      Reached input other allowance arrivals moves i j a b →
      (touches a b radius ↔ touches a b other))
    (history : Prefix input radius allowance arrivals moves drops work left right) :
    Prefix input other allowance arrivals moves drops work left right := by
  induction history with
  | initial => exact Prefix.initial
  | skip prior hi hj absent advance ih => exact Prefix.skip ih hi hj absent advance
  | pair value prior hi hj first_at second_at success advance ih =>
    have same := agree _ _ _ _ ⟨_, _, prior, hi, hj, first_at, second_at⟩
      ⟨_, _, ih, hi, hj, first_at, second_at⟩
    exact Prefix.pair value ih hi hj first_at second_at (successful_pair same success) advance
  | row prior hi end_row next_left next_right ih =>
    exact Prefix.row ih hi end_row next_left next_right

/-- The same source cursor, slots and all work fields are reachable at the other radius. -/
theorem prefix_replay {N : Usize} {input drops : Drops N} {radius other : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (agree : ReachedAgreement input radius other allowance arrivals moves)
    (history : Prefix input radius allowance arrivals moves drops work left right) :
    Prefix input other allowance arrivals moves drops work left right :=
  transfer_prefix (fun i j a b reached _ => agree i j a b reached) history

/-- One-sided admission also implies equality of the reached occupied queries,
including both indices and the exact drops seen after prior merges. -/
theorem reached_iff {N : Usize} {input : Drops N} {radius other : U16}
    {allowance arrivals moves : U32} {left right : Usize} {first second : film.Drop}
    (agree : ReachedAgreement input radius other allowance arrivals moves) :
    Reached input radius allowance arrivals moves left right first second ↔
      Reached input other allowance arrivals moves left right first second := by
  constructor
  · rintro ⟨drops, work, history, hi, hj, ha, hb⟩
    exact ⟨drops, work, prefix_replay agree history, hi, hj, ha, hb⟩
  · rintro ⟨drops, work, history, hi, hj, ha, hb⟩
    exact ⟨drops, work, transfer_prefix (fun i j a b _ reached => (agree i j a b reached).symm) history,
      hi, hj, ha, hb⟩

/-- A refusal ends at an occupied, touching query. At the work record of that
prefix, the captured pair helper returns the same complete refusal. -/
theorem refused_final_query {N : Usize} {input : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {failure : film.Refusal} (bounded : N.val ≤ 64)
    (refused : Refused input radius allowance arrivals moves failure) :
    ∃ drops work left right a b, Prefix input radius allowance arrivals moves drops work left right ∧
      left.val < N.val ∧ right.val < N.val ∧ slot drops left.val = some a ∧ slot drops right.val = some b ∧
      touches a b radius ∧ film.pair.inspect a b radius allowance work = ok (.Err failure) := by
  obtain ⟨drops, work, left, right, a, b, history, hi, hj, ha, hb, pair⟩ := refused
  have called := (Pair.inspect_return_iff a b radius allowance work
    (prefix_admitted bounded history hj) (.Err failure)).mpr pair
  exact ⟨drops, work, left, right, a, b, history, hi, hj, ha, hb, pair.elim And.left And.left, called⟩

/-- Replay a completed reference pass, preserving its full successful value or
its first refusal, including the faulting pair's work charges and refusal reason. -/
theorem returned_replay {N : Usize} {input : Drops N} {radius other : U16}
    {allowance arrivals moves : U32} {outcome : Outcome N}
    (agree : ReachedAgreement input radius other allowance arrivals moves)
    (returned : Returned input radius allowance arrivals moves outcome) :
    Returned input other allowance arrivals moves outcome := by
  cases outcome with
  | Ok value =>
    obtain ⟨left, right, history, finished⟩ := returned
    exact ⟨left, right, prefix_replay agree history, finished⟩
  | Err failure =>
    obtain ⟨drops, work, left, right, a, b, history, hi, hj, ha, hb, refused⟩ := returned
    have same := agree left right a b ⟨drops, work, history, hi, hj, ha, hb⟩
    exact ⟨drops, work, left, right, a, b, prefix_replay agree history, hi, hj, ha, hb,
      refused_pair same refused⟩

/-- Given a reference return, the second evaluation returns that very value. -/
theorem evaluate_replay {N : Usize} {input : Drops N} {radius other : U16}
    {allowance arrivals moves : U32} {outcome : Outcome N} (bounded : N.val ≤ 64)
    (actual : film.coalescence.evaluate input radius allowance arrivals moves = ok outcome)
    (agree : ReachedAgreement input radius other allowance arrivals moves) :
    film.coalescence.evaluate input other allowance arrivals moves = ok outcome :=
  (evaluate_return_iff input other allowance arrivals moves bounded outcome).mpr
    (returned_replay agree (evaluate_returns input radius allowance arrivals moves bounded outcome actual))

/-- The captured bounded evaluator returns the same complete Aeneas result
when the reference pass's reached contact decisions agree. -/
theorem evaluate_eq_of_reached {N : Usize} (input : Drops N) (radius other : U16)
    (allowance arrivals moves : U32) (bounded : N.val ≤ 64)
    (agree : ReachedAgreement input radius other allowance arrivals moves) :
    film.coalescence.evaluate input radius allowance arrivals moves =
      film.coalescence.evaluate input other allowance arrivals moves := by
  obtain ⟨outcome, actual, _⟩ := evaluate_spec input radius allowance arrivals moves bounded
  exact actual.trans (evaluate_replay bounded actual agree).symm

/-- Agreement on the centres of every ordered pair of occupied original slots. -/
def OriginalAgreement {N : Usize} (input : Drops N) (radius other : U16) : Prop :=
  ∀ i j : Nat, i < j → j < N.val → ∀ a b : film.Drop,
    slot input i = some a → slot input j = some b → (touches a b radius ↔ touches a b other)

theorem reachedAgreement_of_originals {N : Usize} {input : Drops N} {radius other : U16}
    (allowance arrivals moves : U32) (agree : OriginalAgreement input radius other) :
    ReachedAgreement input radius other allowance arrivals moves := by
  rintro left right a b ⟨drops, work, history, _, hj, ha, hb⟩
  obtain ⟨a₀, ha₀, ax, ay⟩ := prefix_refines history left.val a ha
  obtain ⟨b₀, hb₀, bx, byCoord⟩ := prefix_refines history right.val b hb
  have ordered := (prefix_bounds history).ordered
  have original := agree left.val right.val (by omega) hj a₀ b₀ ha₀ hb₀
  simpa only [touches, squaredDistance, ax, ay, bx, byCoord] using original

/-- A finite sufficient test uses the original occupied slots. Surviving drops
retain the centres of those slots after every successful inspection. -/
theorem evaluate_eq_of_originals {N : Usize} (input : Drops N) (radius other : U16)
    (allowance arrivals moves : U32) (bounded : N.val ≤ 64) (agree : OriginalAgreement input radius other) :
    film.coalescence.evaluate input radius allowance arrivals moves =
      film.coalescence.evaluate input other allowance arrivals moves :=
  evaluate_eq_of_reached input radius other allowance arrivals moves bounded
    (reachedAgreement_of_originals allowance arrivals moves agree)

end Navier.SourceProofs.Film.RadiusReplay

/-- info: 'Navier.SourceProofs.Film.RadiusReplay.reached_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.RadiusReplay.reached_iff

/-- info: 'Navier.SourceProofs.Film.RadiusReplay.refused_final_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.RadiusReplay.refused_final_query

/-- info: 'Navier.SourceProofs.Film.RadiusReplay.evaluate_eq_of_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.RadiusReplay.evaluate_eq_of_reached

/-- info: 'Navier.SourceProofs.Film.RadiusReplay.evaluate_eq_of_originals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.RadiusReplay.evaluate_eq_of_originals
