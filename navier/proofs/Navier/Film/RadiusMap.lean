import Navier.Film.RadiusReplay

/-! One-sided replay cells for the captured evaluator on the bounded radius domain. -/

open Aeneas Aeneas.Std Result NavierFilmSource
open Navier.SourceProofs.Film.Contact
open Navier.SourceProofs.Film.Coalescence
open Navier.SourceProofs.Film.RadiusReplay

namespace Navier.SourceProofs.Film.RadiusMap

/-- A nonempty integer interval `[start, stop)`. The stop can be one past the
largest radius word, so it is stored as a natural number. -/
structure Window where
  start : U16
  stop : Nat
  start_lt_stop : start.val < stop
  stop_le : stop ≤ 65536

namespace Window

def Contains (window : Window) (radius : Nat) : Prop :=
  window.start.val ≤ radius ∧ radius < window.stop

theorem contains_start (window : Window) : window.Contains window.start.val :=
  ⟨Nat.le_refl _, window.start_lt_stop⟩

/-- Only the greatest included radius is converted to a query word. -/
def last (window : Window) : U16 :=
  U16.ofNat (window.stop - 1) (by
    have upper := window.stop_le
    change window.stop - 1 ≤ 65535
    omega)

@[simp] theorem last_val (window : Window) : window.last.val = window.stop - 1 := rfl

theorem contains_last (window : Window) : window.Contains window.last.val := by
  have nonempty := window.start_lt_stop
  simp only [Contains, last_val]
  omega

theorem last_at_limit {window : Window} (terminal : window.stop = 65536) :
    window.last = 65535#u16 :=
  UScalar.eq_of_val_eq (by rw [last_val, terminal]; rfl)

theorem stop_excluded (window : Window) : ¬ window.Contains window.stop :=
  fun inside => Nat.lt_irrefl _ inside.2

end Window

/-- The right predecessor still misses every occupied comparison reached by
the left reference that missed there. `Reached` witnesses the captured scan's
prefix, including the exact slots being inspected. -/
def ReplayBound {N : Usize} (input : Drops N) (allowance arrivals moves : U32)
    (window : Window) : Prop :=
  ∀ left right first second,
    Reached input window.start allowance arrivals moves left right first second →
    ¬ touches first second window.start →
    (window.stop - 1) * (window.stop - 1) < squaredDistance first second

theorem reachedAgreement_of_bound {N : Usize} {input : Drops N} {allowance arrivals moves : U32}
    {window : Window} {radius : U16} (checked : ReplayBound input allowance arrivals moves window)
    (inside : window.Contains radius.val) :
    ReachedAgreement input window.start radius allowance arrivals moves := by
  intro left right first second reached
  have lower := Nat.mul_self_le_mul_self inside.1
  have upper := Nat.mul_self_le_mul_self (Nat.le_sub_one_of_lt inside.2)
  constructor
  · intro touching
    exact Nat.le_trans touching lower
  · intro touching
    by_contra missed
    exact (Nat.not_lt_of_ge (Nat.le_trans touching upper)) (checked left right first second reached missed)

/-- This endpoint test is exact for agreement of reached decisions on the
window. Equality of complete returns may hold on a larger set. -/
theorem replayBound_iff_lastAgreement {N : Usize} (input : Drops N) (allowance arrivals moves : U32)
    (window : Window) :
    ReplayBound input allowance arrivals moves window ↔
      ReachedAgreement input window.start window.last allowance arrivals moves := by
  constructor
  · exact fun checked => reachedAgreement_of_bound checked window.contains_last
  · intro agree left right first second reached missed
    have lastMiss : ¬ touches first second window.last :=
      fun touching => missed ((agree left right first second reached).mpr touching)
    simpa only [Window.last_val] using Nat.lt_of_not_ge lastMiss

/-- A unit-width window asks only for its reference radius. -/
theorem replayBound_of_unit_width {N : Usize} {input : Drops N} {allowance arrivals moves : U32}
    {window : Window} (width : window.stop = window.start.val + 1) :
    ReplayBound input allowance arrivals moves window := by
  intro _ _ first second _ missed
  rw [width, Nat.add_sub_cancel]
  exact Nat.lt_of_not_ge missed

/-- A zero- or one-slot scan has no occupied comparison to constrain its window. -/
theorem replayBound_of_subsingleton {N : Usize} (input : Drops N) (allowance arrivals moves : U32)
    (window : Window) (small : N.val ≤ 1) : ReplayBound input allowance arrivals moves window := by
  rintro left right _ _ ⟨_, _, history, _, right_lt, _, _⟩ _
  have ordered := (prefix_bounds history).ordered
  omega

/-- A reached miss meeting a representable right endpoint switches to contact
there. This obstructs continued replay of the trace, even at exact equality. -/
theorem right_threshold {N : Usize} {input : Drops N} {allowance arrivals moves : U32}
    {window : Window} {radius : U16} {left right : Usize} {first second : film.Drop}
    (atStop : radius.val = window.stop)
    (reached : Reached input window.start allowance arrivals moves left right first second)
    (missed : ¬ touches first second window.start)
    (active : squaredDistance first second ≤ window.stop * window.stop) :
    ¬ window.Contains radius.val ∧ film.near first second radius = ok true ∧
      ¬ ReachedAgreement input window.start radius allowance arrivals moves := by
  have touching : touches first second radius := by simpa only [touches, atStop] using active
  exact ⟨atStop ▸ window.stop_excluded, (near_true_iff _ _ _).mpr touching,
    fun agree => missed ((agree left right first second reached).mpr touching)⟩

/-- The reference run and its replay bound are tied to the same fixed input
slots, allowance and initial work fields. -/
structure Cell {N : Usize} (input : Drops N) (allowance arrivals moves : U32) where
  window : Window
  outcome : Outcome N
  reference : film.coalescence.evaluate input window.start allowance arrivals moves = ok outcome
  checked : ReplayBound input allowance arrivals moves window

/-- Every included query has the full captured return of the left reference. -/
theorem Cell.evaluate {N : Usize} {input : Drops N} {allowance arrivals moves : U32}
    (cell : Cell input allowance arrivals moves) (bounded : N.val ≤ 64)
    {radius : U16} (inside : cell.window.Contains radius.val) :
    film.coalescence.evaluate input radius allowance arrivals moves = ok cell.outcome :=
  evaluate_replay bounded cell.reference (reachedAgreement_of_bound cell.checked inside)

/-- Adjacent nonempty windows cover `[start, stop)`. The empty list represents
an empty interval, including a replay prefix whose tail starts at `start`. -/
def Adjacent (start stop : Nat) : List Window → Prop
  | [] => start = stop
  | window :: rest => window.start.val = start ∧ Adjacent window.stop stop rest

@[simp] theorem adjacent_nil {start stop : Nat} : Adjacent start stop [] ↔ start = stop := Iff.rfl

theorem Adjacent.ordered {start stop : Nat} {windows : List Window}
    (adjacent : Adjacent start stop windows) : start ≤ stop := by
  induction windows generalizing start with
  | nil => exact adjacent.le
  | cons head tail ih =>
    obtain ⟨beginning, rest⟩ := adjacent
    have nonempty := head.start_lt_stop
    have later := ih rest
    omega

theorem Adjacent.bounds {start stop radius : Nat} {windows : List Window} {window : Window}
    (adjacent : Adjacent start stop windows) (member : window ∈ windows)
    (inside : window.Contains radius) : start ≤ radius ∧ radius < stop := by
  induction windows generalizing start with
  | nil => simp at member
  | cons head tail ih =>
    obtain ⟨beginning, rest⟩ := adjacent
    rcases List.mem_cons.mp member with rfl | inTail
    · exact ⟨beginning ▸ inside.1, Nat.lt_of_lt_of_le inside.2 rest.ordered⟩
    · have bound := ih rest inTail
      have nonempty := head.start_lt_stop
      omega

/-- Every radius in the requested interval belongs to exactly one window. -/
theorem Adjacent.cover {start stop radius : Nat} {windows : List Window}
    (adjacent : Adjacent start stop windows) (lower : start ≤ radius) (upper : radius < stop) :
    ∃! window, window ∈ windows ∧ window.Contains radius := by
  induction windows generalizing start with
  | nil =>
    change start = stop at adjacent
    omega
  | cons head tail ih =>
    obtain ⟨beginning, rest⟩ := adjacent
    by_cases before : radius < head.stop
    · refine ⟨head, ⟨List.mem_cons_self, beginning.symm ▸ lower, before⟩, ?_⟩
      rintro window ⟨member, inside⟩
      rcases List.mem_cons.mp member with rfl | inTail
      · rfl
      · exact (Nat.not_le_of_gt before (rest.bounds inTail inside).1).elim
    · obtain ⟨window, ⟨inTail, inside⟩, unique⟩ := ih rest (Nat.le_of_not_gt before)
      refine ⟨window, ⟨List.mem_cons_of_mem _ inTail, inside⟩, ?_⟩
      rintro candidate ⟨member, contained⟩
      rcases List.mem_cons.mp member with rfl | alsoInTail
      · exact (before contained.2).elim
      · exact unique candidate ⟨alsoInTail, contained⟩

/-- An adjacent map of replay cells provides the captured result at each
representable radius in its requested domain. -/
theorem evaluate_map {N : Usize} {input : Drops N} {allowance arrivals moves : U32}
    {start stop : Nat} {cells : List (Cell input allowance arrivals moves)}
    (bounded : N.val ≤ 64) (adjacent : Adjacent start stop (cells.map Cell.window))
    {radius : U16} (lower : start ≤ radius.val) (upper : radius.val < stop) :
    ∃ cell ∈ cells, cell.window.Contains radius.val ∧
      film.coalescence.evaluate input radius allowance arrivals moves = ok cell.outcome := by
  obtain ⟨window, ⟨member, inside⟩, _⟩ := adjacent.cover lower upper
  obtain ⟨cell, inCells, rfl⟩ := List.mem_map.mp member
  exact ⟨cell, inCells, inside, cell.evaluate bounded inside⟩

end Navier.SourceProofs.Film.RadiusMap

/-- info: 'Navier.SourceProofs.Film.RadiusMap.replayBound_iff_lastAgreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.RadiusMap.replayBound_iff_lastAgreement

/-- info: 'Navier.SourceProofs.Film.RadiusMap.right_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.RadiusMap.right_threshold

/-- info: 'Navier.SourceProofs.Film.RadiusMap.Cell.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.RadiusMap.Cell.evaluate

/-- info: 'Navier.SourceProofs.Film.RadiusMap.Adjacent.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.RadiusMap.Adjacent.cover

/-- info: 'Navier.SourceProofs.Film.RadiusMap.evaluate_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.RadiusMap.evaluate_map
