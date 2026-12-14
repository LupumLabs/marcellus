import Navier.Film.Pair

/-! Exact bounded lexicographic coalescence of the retained Rust array. -/

open Aeneas Aeneas.Std Result WP NavierFilmSource
open Navier.SourceProofs.Film.Contact

namespace Navier.SourceProofs.Film.Coalescence

abbrev Drops (N : Usize) := Array (Option film.Drop) N
abbrev Value (N : Usize) := Drops N × film.Work
abbrev Outcome (N : Usize) := core.result.Result (Value N) film.Refusal

def initialWork (arrivals moves : U32) : film.Work :=
  ⟨arrivals, 0#u32, moves, 0#u32⟩

def slot {N : Usize} (drops : Drops N) (index : Nat) : Option film.Drop :=
  drops.val[index]!

def amount : Option film.Drop → Nat
  | none => 0
  | some drop => drop.volume_nl.val

def totalVolume {N : Usize} (drops : Drops N) : Nat :=
  (drops.val.map amount).sum

/-- Surviving slots keep their original centre; empty slots never revive. -/
def Refines {N : Usize} (before after : Drops N) : Prop :=
  ∀ index drop, slot after index = some drop →
    ∃ original, slot before index = some original ∧
      drop.x = original.x ∧ drop.y = original.y

def Before (left right a b : Nat) : Prop :=
  a < left ∨ (a = left ∧ b < right)

def PrefixSeparated {N : Usize} (drops : Drops N) (radius : U16)
    (left right : Nat) : Prop :=
  ∀ a b, a < b → b < N.val → Before left right a b →
    ∀ first second, slot drops a = some first → slot drops b = some second →
      ¬ touches first second radius

def Separated {N : Usize} (drops : Drops N) (radius : U16) : Prop :=
  ∀ a b, a < b → b < N.val →
    ∀ first second, slot drops a = some first → slot drops b = some second →
      ¬ touches first second radius

/-- Positions still to be visited, including the current pair. -/
def remaining (n left right : Nat) : Nat :=
  Navier.Film.pairBound (n - left - 1) + (n - right)

structure Bounds (N : Usize) (allowance arrivals moves : U32)
    (work : film.Work) (left right : Usize) : Prop where
  left_le : left.val ≤ N.val
  ordered : left.val + 1 ≤ right.val
  right_le : right.val ≤ N.val + 1
  active_right : left.val < N.val → right.val ≤ N.val
  arrivals_eq : work.arrivals = arrivals
  moves_eq : work.moves = moves
  merges_le : work.merges.val ≤ allowance.val
  pairs_le : work.pair_checks.val + remaining N.val left.val right.val ≤
    Navier.Film.pairBound N.val
  merges_pairs : work.merges.val ≤ work.pair_checks.val

/-- Only successful calls extend a history. The first refusal stops it. -/
inductive Prefix {N : Usize} (input : Drops N) (radius : U16)
    (allowance arrivals moves : U32) : Drops N → film.Work → Usize → Usize → Prop where
  | initial : Prefix input radius allowance arrivals moves input
      (initialWork arrivals moves) 0#usize 1#usize
  | skip {drops work left right next}
      (prior : Prefix input radius allowance arrivals moves drops work left right)
      (left_bound : left.val < N.val) (right_bound : right.val < N.val)
      (absent : slot drops left.val = none ∨ slot drops right.val = none)
      (advance : next.val = right.val + 1) :
      Prefix input radius allowance arrivals moves drops work left next
  | pair {drops work left right next first second} (returned : Pair.Value)
      (prior : Prefix input radius allowance arrivals moves drops work left right)
      (left_bound : left.val < N.val) (right_bound : right.val < N.val)
      (first_at : slot drops left.val = some first)
      (second_at : slot drops right.val = some second)
      (success : Pair.Successful first second radius allowance work returned)
      (advance : next.val = right.val + 1) :
      Prefix input radius allowance arrivals moves
        ((drops.set left (some returned.1)).set right returned.2.1)
        returned.2.2 left next
  | row {drops work left right next_left next_right}
      (prior : Prefix input radius allowance arrivals moves drops work left right)
      (left_bound : left.val < N.val) (right_end : N.val ≤ right.val)
      (advance_left : next_left.val = left.val + 1)
      (advance_right : next_right.val = next_left.val + 1) :
      Prefix input radius allowance arrivals moves drops work next_left next_right

def Successful {N : Usize} (input : Drops N) (radius : U16)
    (allowance arrivals moves : U32) (value : Value N) : Prop :=
  ∃ left right, Prefix input radius allowance arrivals moves value.1 value.2 left right ∧
    N.val ≤ left.val

def Refused {N : Usize} (input : Drops N) (radius : U16)
    (allowance arrivals moves : U32) (refusal : film.Refusal) : Prop :=
  ∃ drops work left right first second,
    Prefix input radius allowance arrivals moves drops work left right ∧
    left.val < N.val ∧ right.val < N.val ∧
    slot drops left.val = some first ∧ slot drops right.val = some second ∧
    Pair.Refused first second radius allowance work refusal

def Returned {N : Usize} (input : Drops N) (radius : U16)
    (allowance arrivals moves : U32) : Outcome N → Prop
  | .Ok value => Successful input radius allowance arrivals moves value
  | .Err refusal => Refused input radius allowance arrivals moves refusal

private theorem pairBound_mono {a b : Nat} (bound : a ≤ b) :
    Navier.Film.pairBound a ≤ Navier.Film.pairBound b := by
  induction bound with
  | refl => rfl
  | @step b _ ih => simp only [Navier.Film.pairBound]; omega

theorem pairBound_formula (n : Nat) :
    Navier.Film.pairBound n = n * (n - 1) / 2 := by
  have doubled : 2 * Navier.Film.pairBound n = n * (n - 1) := by
    induction n with
    | zero => simp [Navier.Film.pairBound]
    | succ n ih =>
      simp only [Navier.Film.pairBound]
      cases n with
      | zero => simp [Navier.Film.pairBound]
      | succ n => simp only [Nat.add_sub_cancel] at ih ⊢; nlinarith
  omega

theorem pairBound_le {N : Usize} (bounded : N.val ≤ 64) :
    Navier.Film.pairBound N.val ≤ 2016 := by
  exact (pairBound_mono bounded).trans_eq Navier.Film.sixty_four_pair_bound

private theorem remaining_initial (n : Nat) : remaining n 0 1 = Navier.Film.pairBound n := by
  cases n <;> simp [remaining, Navier.Film.pairBound, Nat.add_comm]

private theorem remaining_right {n left right : Nat} (active : right < n) :
    remaining n left (right + 1) + 1 = remaining n left right := by
  unfold remaining
  omega

private theorem remaining_row {n left : Nat} (active : left < n) :
    remaining n (left + 1) (left + 2) = remaining n left n := by
  by_cases last : left + 1 = n
  · have zero : n - left - 1 = 0 := by omega
    simp [remaining, last, zero, Nat.sub_eq_zero_of_le (by omega : n ≤ left + 2),
      Navier.Film.pairBound]
  · have split : n - left - 1 = (n - (left + 1) - 1) + 1 := by omega
    have same : n - (left + 2) = n - (left + 1) - 1 := by omega
    simp only [remaining, split, Navier.Film.pairBound, Nat.sub_self, Nat.add_zero, same]
    omega

private theorem remaining_positive {n left right : Nat} (active : right < n) :
    0 < remaining n left right := by
  unfold remaining
  omega

theorem initial_bounds (N : Usize) (allowance arrivals moves : U32) :
    Bounds N allowance arrivals moves (initialWork arrivals moves) 0#usize 1#usize := by
  constructor <;> simp [initialWork, remaining_initial]
  omega

/-- The changed slot is the only point observation affected by an array update. -/
theorem slot_set {N : Usize} (drops : Drops N) (index : Usize)
    (value : Option film.Drop) (bound : index.val < N.val) (position : Nat) :
    slot (drops.set index value) position = if position = index.val then value else slot drops position := by
  by_cases same : position = index.val
  · simp only [if_pos same]
    simpa only [slot, Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_eq drops index position value ⟨same.symm, by simpa [same] using bound⟩
  · simp only [if_neg same]
    simpa only [slot, Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_ne drops index position value (Ne.symm same)

private theorem refines_refl {N : Usize} (drops : Drops N) : Refines drops drops := by
  intro index drop live
  exact ⟨drop, live, rfl, rfl⟩

private theorem refines_trans {N : Usize} {first second third : Drops N}
    (a : Refines first second) (b : Refines second third) : Refines first third := by
  intro index drop live
  obtain ⟨middle, middle_at, x, y⟩ := b index drop live
  obtain ⟨original, original_at, ox, oy⟩ := a index middle middle_at
  exact ⟨original, original_at, x.trans ox, y.trans oy⟩

private theorem touches_centres {a b c d : film.Drop} {radius : U16}
    (ax : a.x = c.x) (ay : a.y = c.y) (bx : b.x = d.x) (byCoord : b.y = d.y) :
    touches a b radius ↔ touches c d radius := by
  simp only [touches, squaredDistance, ax, ay, bx, byCoord]

private theorem bounds_skip {N : Usize} {allowance arrivals moves : U32}
    {work : film.Work} {left right next : Usize}
    (prior : Bounds N allowance arrivals moves work left right)
    (active : right.val < N.val) (advance : next.val = right.val + 1) :
    Bounds N allowance arrivals moves work left next := by
  have decrease := remaining_right (left := left.val) active
  constructor
  · exact prior.left_le
  · have := prior.ordered; omega
  · omega
  · intro _; omega
  · exact prior.arrivals_eq
  · exact prior.moves_eq
  · exact prior.merges_le
  · rw [advance]
    have := prior.pairs_le
    omega
  · exact prior.merges_pairs

private theorem bounds_pair {N : Usize} {allowance arrivals moves : U32}
    {before after : film.Work} {left right next : Usize} {debit : Nat}
    (prior : Bounds N allowance arrivals moves before left right)
    (active : right.val < N.val) (advance : next.val = right.val + 1)
    (step : Pair.WorkStep before after debit) (small : debit ≤ 1)
    (available : after.merges.val ≤ allowance.val) :
    Bounds N allowance arrivals moves after left next := by
  have decrease := remaining_right (left := left.val) active
  constructor
  · exact prior.left_le
  · have := prior.ordered; omega
  · omega
  · intro _; omega
  · exact step.arrivals.trans prior.arrivals_eq
  · exact step.moves.trans prior.moves_eq
  · exact available
  · rw [advance, step.pairs]
    have := prior.pairs_le
    omega
  · have := prior.merges_pairs
    have := step.merges
    have := step.pairs
    omega

private theorem bounds_success {N : Usize} {allowance arrivals moves : U32}
    {work : film.Work} {left right next : Usize} {first second : film.Drop}
    {radius : U16} {returned : Pair.Value}
    (prior : Bounds N allowance arrivals moves work left right)
    (active : right.val < N.val) (advance : next.val = right.val + 1)
    (success : Pair.Successful first second radius allowance work returned) :
    Bounds N allowance arrivals moves returned.2.2 left next := by
  rcases success with success | success
  · apply bounds_pair prior active advance success.2.2.2 (by omega)
    have := prior.merges_le
    have := success.2.2.2.merges
    omega
  · obtain ⟨_, available, _, _, _, _, _, step⟩ := success
    apply bounds_pair prior active advance step (by omega)
    have := step.merges
    omega

private theorem bounds_row {N : Usize} {allowance arrivals moves : U32}
    {work : film.Work} {left right next_left next_right : Usize}
    (prior : Bounds N allowance arrivals moves work left right)
    (active : left.val < N.val) (row_end : N.val ≤ right.val)
    (advance_left : next_left.val = left.val + 1)
    (advance_right : next_right.val = next_left.val + 1) :
    Bounds N allowance arrivals moves work next_left next_right := by
  have right_eq : right.val = N.val := by have := prior.active_right active; omega
  have same := remaining_row active
  constructor
  · omega
  · omega
  · omega
  · intro inside; omega
  · exact prior.arrivals_eq
  · exact prior.moves_eq
  · exact prior.merges_le
  · have := prior.pairs_le
    rw [advance_left, advance_right, advance_left]
    have expression : left.val + 1 + 1 = left.val + 2 := by omega
    rw [expression, same]
    simpa only [right_eq] using prior.pairs_le
  · exact prior.merges_pairs

theorem prefix_bounds {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (history : Prefix input radius allowance arrivals moves drops work left right) :
    Bounds N allowance arrivals moves work left right := by
  induction history with
  | initial => exact initial_bounds N allowance arrivals moves
  | skip _ _ active _ advance ih => exact bounds_skip ih active advance
  | pair returned _ _ active _ _ success advance ih =>
    exact bounds_success ih active advance success
  | row _ active row_end advance_left advance_right ih =>
    exact bounds_row ih active row_end advance_left advance_right

theorem prefix_admitted {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (bounded : N.val ≤ 64)
    (history : Prefix input radius allowance arrivals moves drops work left right)
    (active : right.val < N.val) : Pair.Admitted work allowance := by
  have bounds := prefix_bounds history
  have positive := remaining_positive (left := left.val) active
  have maximum := pairBound_le bounded
  exact Pair.admitted_of_reachable work allowance (by have := bounds.pairs_le; omega)
    bounds.merges_le

structure WorkBounds (N : Usize) (allowance arrivals moves : U32)
    (work : film.Work) : Prop where
  arrivals_eq : work.arrivals = arrivals
  moves_eq : work.moves = moves
  merges_le : work.merges.val ≤ allowance.val
  pairs_le : work.pair_checks.val ≤ Navier.Film.pairBound N.val
  merges_pairs : work.merges.val ≤ work.pair_checks.val

theorem prefix_work_bounds {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (history : Prefix input radius allowance arrivals moves drops work left right) :
    WorkBounds N allowance arrivals moves work := by
  have bounds := prefix_bounds history
  exact ⟨bounds.arrivals_eq, bounds.moves_eq, bounds.merges_le,
    by have := bounds.pairs_le; omega, bounds.merges_pairs⟩

theorem refusal_work_bounds {N : Usize} {input : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {refusal : film.Refusal}
    (refused : Refused input radius allowance arrivals moves refusal) :
    WorkBounds N allowance arrivals moves refusal.work := by
  obtain ⟨drops, work, left, right, first, second, history, _, active, _, _, failure⟩ := refused
  have bounds := prefix_bounds history
  have positive := remaining_positive (left := left.val) active
  rcases failure with failure | failure
  · have step := failure.2.2.2
    have same := congrArg UScalar.val failure.2.1
    exact ⟨step.arrivals.trans bounds.arrivals_eq, step.moves.trans bounds.moves_eq,
      by have := step.merges; omega,
      by have := step.pairs; have := bounds.pairs_le; omega,
      by have := step.merges; have := step.pairs; have := bounds.merges_pairs; omega⟩
  · have step := failure.2.2.2.2
    have available := failure.2.1
    exact ⟨step.arrivals.trans bounds.arrivals_eq, step.moves.trans bounds.moves_eq,
      by have := step.merges; omega,
      by have := step.pairs; have := bounds.pairs_le; omega,
      by have := step.merges; have := step.pairs; have := bounds.merges_pairs; omega⟩

private theorem refines_set {N : Usize} (drops : Drops N) (index : Usize)
    (value : Option film.Drop) (bound : index.val < N.val)
    (local_change : ∀ drop, value = some drop → ∃ original,
      slot drops index.val = some original ∧ drop.x = original.x ∧ drop.y = original.y) :
    Refines drops (drops.set index value) := by
  intro position drop live
  rw [slot_set drops index value bound position] at live
  by_cases same : position = index.val
  · rw [if_pos same] at live
    simpa only [same] using local_change drop live
  · rw [if_neg same] at live
    exact ⟨drop, live, rfl, rfl⟩

private theorem pair_refines {N : Usize} {drops : Drops N} {left right : Usize}
    {first second : film.Drop} {radius : U16} {allowance : U32} {work : film.Work}
    {returned : Pair.Value} (left_bound : left.val < N.val) (right_bound : right.val < N.val)
    (ordered : left.val < right.val) (first_at : slot drops left.val = some first)
    (second_at : slot drops right.val = some second)
    (success : Pair.Successful first second radius allowance work returned) :
    Refines drops ((drops.set left (some returned.1)).set right returned.2.1) := by
  have first_change : ∀ drop, some returned.1 = some drop → ∃ original,
      slot drops left.val = some original ∧ drop.x = original.x ∧ drop.y = original.y := by
    intro drop equal
    have same : returned.1 = drop := Option.some.inj equal
    subst drop
    rcases success with plain | merged
    · exact ⟨first, first_at, congrArg film.Drop.x plain.2.1, congrArg film.Drop.y plain.2.1⟩
    · exact ⟨first, first_at, merged.2.2.2.1, merged.2.2.2.2.1⟩
  have first_refines := refines_set drops left (some returned.1) left_bound first_change
  apply refines_trans first_refines
  apply refines_set _ right returned.2.1 right_bound
  intro drop equal
  rcases success with plain | merged
  · rw [plain.2.2.1] at equal
    have same : second = drop := Option.some.inj equal
    subst drop
    refine ⟨second, ?_, rfl, rfl⟩
    rw [slot_set drops left (some returned.1) left_bound right.val,
      if_neg (by omega : right.val ≠ left.val)]
    exact second_at
  · rw [merged.2.2.1] at equal
    contradiction

theorem prefix_refines {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (history : Prefix input radius allowance arrivals moves drops work left right) :
    Refines input drops := by
  induction history with
  | initial => exact refines_refl input
  | skip _ _ _ _ _ ih => exact ih
  | pair returned prior left_bound right_bound first_at second_at success _ ih =>
    have order := (prefix_bounds prior).ordered
    exact refines_trans ih (pair_refines left_bound right_bound (by omega) first_at second_at success)
  | row _ _ _ _ _ ih => exact ih

theorem prefix_no_revival {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (history : Prefix input radius allowance arrivals moves drops work left right)
    (index : Nat) (empty : slot input index = none) : slot drops index = none := by
  cases live : slot drops index with
  | none => rfl
  | some drop =>
    obtain ⟨original, original_at, _, _⟩ := prefix_refines history index drop live
    rw [empty] at original_at
    contradiction

theorem prefix_centres {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (history : Prefix input radius allowance arrivals moves drops work left right)
    (index : Nat) (original drop : film.Drop) (before : slot input index = some original)
    (after : slot drops index = some drop) : drop.x = original.x ∧ drop.y = original.y := by
  obtain ⟨anchor, anchor_at, x, y⟩ := prefix_refines history index drop after
  have same : anchor = original := Option.some.inj (anchor_at.symm.trans before)
  exact ⟨x.trans (congrArg film.Drop.x same), y.trans (congrArg film.Drop.y same)⟩

private theorem sum_set_balance (drops : List (Option film.Drop)) (index : Nat)
    (value : Option film.Drop) (bound : index < drops.length) :
    ((drops.set index value).map amount).sum + amount drops[index]! =
      (drops.map amount).sum + amount value := by
  induction drops generalizing index with
  | nil => simp at bound
  | cons head tail ih =>
    cases index with
    | zero => simp; omega
    | succ index =>
      have equation := ih index (by simpa using bound)
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem!_cons_succ]
      omega

private theorem volume_set_balance {N : Usize} (drops : Drops N) (index : Usize)
    (value : Option film.Drop) (bound : index.val < N.val) :
    totalVolume (drops.set index value) + amount (slot drops index.val) =
      totalVolume drops + amount value := by
  exact sum_set_balance drops.val index.val value (by simpa using bound)

private theorem pair_volume {N : Usize} {drops : Drops N} {left right : Usize}
    {first second : film.Drop} {radius : U16} {allowance : U32} {work : film.Work}
    {returned : Pair.Value} (left_bound : left.val < N.val) (right_bound : right.val < N.val)
    (ordered : left.val < right.val) (first_at : slot drops left.val = some first)
    (second_at : slot drops right.val = some second)
    (success : Pair.Successful first second radius allowance work returned) :
    totalVolume ((drops.set left (some returned.1)).set right returned.2.1) = totalVolume drops := by
  have first_change := volume_set_balance drops left (some returned.1) left_bound
  have second_change := volume_set_balance (drops.set left (some returned.1)) right returned.2.1 right_bound
  rw [slot_set drops left (some returned.1) left_bound right.val,
    if_neg (by omega : right.val ≠ left.val), second_at] at second_change
  rw [first_at] at first_change
  have local_volume : amount (some returned.1) + amount returned.2.1 =
      amount (some first) + amount (some second) := by
    rcases success with plain | merged
    · rw [plain.2.1, plain.2.2.1]
    · simp only [amount, merged.2.2.1, merged.2.2.2.2.2.1, Nat.add_zero]
  omega

theorem prefix_volume {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (history : Prefix input radius allowance arrivals moves drops work left right) :
    totalVolume drops = totalVolume input := by
  induction history with
  | initial => rfl
  | skip _ _ _ _ _ ih => exact ih
  | pair returned prior left_bound right_bound first_at second_at success _ ih =>
    have order := (prefix_bounds prior).ordered
    exact (pair_volume left_bound right_bound (by omega) first_at second_at success).trans ih
  | row _ _ _ _ _ ih => exact ih

private theorem separated_transfer {N : Usize} {before after : Drops N}
    {radius : U16} {left right : Nat} (prior : PrefixSeparated before radius left right)
    (changed : Refines before after) : PrefixSeparated after radius left right := by
  intro a b ordered bound visited first second first_at second_at
  obtain ⟨old_first, old_first_at, ax, ay⟩ := changed a first first_at
  obtain ⟨old_second, old_second_at, bx, byCoord⟩ := changed b second second_at
  intro contact
  exact prior a b ordered bound visited old_first old_second old_first_at old_second_at
    ((touches_centres ax ay bx byCoord).mp contact)

private theorem separated_right {N : Usize} {drops : Drops N} {radius : U16}
    {left right : Nat} (prior : PrefixSeparated drops radius left right)
    (current : ∀ first second, slot drops left = some first → slot drops right = some second →
      ¬ touches first second radius) : PrefixSeparated drops radius left (right + 1) := by
  intro a b order bound visited first second first_at second_at
  by_cases earlier : Before left right a b
  · exact prior a b order bound earlier first second first_at second_at
  · have same_a : a = left := by unfold Before at visited earlier; omega
    have same_b : b = right := by unfold Before at visited earlier; omega
    subst a
    subst b
    exact current first second first_at second_at

private theorem pair_separated {N : Usize} {drops : Drops N} {left right : Usize}
    {first second : film.Drop} {radius : U16} {allowance : U32} {work : film.Work}
    {returned : Pair.Value} (left_bound : left.val < N.val) (right_bound : right.val < N.val)
    (ordered : left.val < right.val)
    (success : Pair.Successful first second radius allowance work returned) :
    ∀ a b, slot ((drops.set left (some returned.1)).set right returned.2.1) left.val = some a →
      slot ((drops.set left (some returned.1)).set right returned.2.1) right.val = some b →
      ¬ touches a b radius := by
  intro a b first_at second_at
  rw [slot_set _ right returned.2.1 right_bound right.val, if_pos rfl] at second_at
  rcases success with plain | merged
  · rw [plain.2.2.1] at second_at
    have same_b : second = b := Option.some.inj second_at
    subst b
    rw [slot_set _ right returned.2.1 right_bound left.val,
      if_neg (by omega : left.val ≠ right.val), slot_set drops left (some returned.1) left_bound left.val,
      if_pos rfl, plain.2.1] at first_at
    have same_a : first = a := Option.some.inj first_at
    subst a
    exact plain.1
  · rw [merged.2.2.1] at second_at
    contradiction

theorem prefix_separated {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (history : Prefix input radius allowance arrivals moves drops work left right) :
    PrefixSeparated drops radius left.val right.val := by
  induction history with
  | initial =>
    intro a b order _ visited
    simp [Before] at visited
    omega
  | skip _ _ _ absent advance ih =>
    rw [advance]
    apply separated_right ih
    intro first second first_at second_at
    rcases absent with absent | absent
    · rw [absent] at first_at; contradiction
    · rw [absent] at second_at; contradiction
  | pair returned prior left_bound right_bound first_at second_at success advance ih =>
    rw [advance]
    have order := (prefix_bounds prior).ordered
    apply separated_right (separated_transfer ih
      (pair_refines left_bound right_bound (by omega) first_at second_at success))
    exact pair_separated left_bound right_bound (by omega) success
  | row _ active row_end advance_left advance_right ih =>
    intro a b order bound visited first second first_at second_at
    apply ih a b order bound _ first second first_at second_at
    unfold Before at visited ⊢
    omega

theorem successful_properties {N : Usize} {input : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {value : Value N}
    (successful : Successful input radius allowance arrivals moves value) :
    WorkBounds N allowance arrivals moves value.2 ∧ totalVolume value.1 = totalVolume input ∧
      Refines input value.1 ∧ Separated value.1 radius := by
  obtain ⟨left, right, history, finished⟩ := successful
  refine ⟨prefix_work_bounds history, prefix_volume history, prefix_refines history, ?_⟩
  intro a b order bound first second first_at second_at
  apply prefix_separated history a b order bound _ first second first_at second_at
  exact Or.inl (by omega)

private theorem read_slot {N : Usize} (drops : Drops N) (index : Usize)
    (bound : index.val < N.val) : Array.index_usize drops index = ok (slot drops index.val) := by
  obtain ⟨found, called, equal⟩ := spec_imp_exists
    (Array.index_usize_spec drops index (by simpa using bound))
  have valid : index.val < drops.val.length := by simpa using bound
  rw [equal] at called
  simpa only [slot, getElem!_pos drops.val index.val valid] using called

private theorem update_eq {N : Usize} (drops : Drops N) (index : Usize)
    (value : Option film.Drop) (bound : index.val < N.val) :
    Array.update drops index value = ok (drops.set index value) := by
  obtain ⟨updated, called, equal⟩ := spec_imp_exists (Array.update_spec drops index value (by simpa using bound))
  simpa only [equal] using called

private theorem increment_usize (word : Usize) (bound : word.val ≤ 65) :
    ∃ next, word + 1#usize = ok next ∧ next.val = word.val + 1 := by
  obtain ⟨next, called, equal⟩ := spec_imp_exists
    (Usize.add_spec (x := word) (y := 1#usize) (by scalar_tac))
  exact ⟨next, called, by simpa using equal⟩

private theorem increment_eq {word next : Usize} (bound : word.val ≤ 65)
    (advance : next.val = word.val + 1) : word + 1#usize = ok next := by
  obtain ⟨actual, called, value⟩ := increment_usize word bound
  have same : actual = next := UScalar.eq_of_val_eq (value.trans advance.symm)
  simpa only [same] using called

private theorem body_skip {N : Usize} (drops : Drops N) (radius : U16)
    (allowance : U32) (work : film.Work) (left right next : Usize)
    (left_bound : left.val < N.val) (right_bound : right.val < N.val)
    (absent : slot drops left.val = none ∨ slot drops right.val = none)
    (advanced : right + 1#usize = ok next) :
    film.coalescence.evaluate_loop.body radius allowance drops work left right =
      ok (.cont (drops, work, left, next)) := by
  have left_active : left < N := left_bound
  have right_active : right < N := right_bound
  cases first_at : slot drops left.val with
  | none =>
    simp only [film.coalescence.evaluate_loop.body, if_pos left_active, if_pos right_active,
      read_slot drops left left_bound, read_slot drops right right_bound, first_at, bind_tc_ok, advanced]
  | some first =>
    have hole : slot drops right.val = none := by
      rcases absent with absent | absent
      · rw [first_at] at absent; contradiction
      · exact absent
    simp only [film.coalescence.evaluate_loop.body, if_pos left_active, if_pos right_active,
      read_slot drops left left_bound, read_slot drops right right_bound, first_at, hole, bind_tc_ok, advanced]

private theorem body_success {N : Usize} (drops : Drops N) (radius : U16)
    (allowance : U32) (work : film.Work) (left right next : Usize)
    (first second : film.Drop) (returned : Pair.Value)
    (left_bound : left.val < N.val) (right_bound : right.val < N.val)
    (first_at : slot drops left.val = some first) (second_at : slot drops right.val = some second)
    (called : film.pair.inspect first second radius allowance work = ok (.Ok returned))
    (advanced : right + 1#usize = ok next) :
    film.coalescence.evaluate_loop.body radius allowance drops work left right =
      ok (.cont (((drops.set left (some returned.1)).set right returned.2.1), returned.2.2, left, next)) := by
  rcases returned with ⟨result_left, result_right, charged⟩
  have left_active : left < N := left_bound
  have right_active : right < N := right_bound
  simp only [film.coalescence.evaluate_loop.body, if_pos left_active, if_pos right_active,
    read_slot drops left left_bound, read_slot drops right right_bound, first_at, second_at, bind_tc_ok,
    called, core.result.Result.Insts.CoreOpsTry.branch, advanced]
  change (do
    let first_updated ← Array.update drops left (some result_left)
    let final ← Array.update first_updated right result_right
    ok (ControlFlow.cont (final, charged, left, next))) = _
  simp only [
    update_eq drops left (some result_left) left_bound,
    update_eq (drops.set left (some result_left)) right result_right right_bound, bind_tc_ok]

private theorem body_refused {N : Usize} (drops : Drops N) (radius : U16)
    (allowance : U32) (work : film.Work) (left right : Usize)
    (first second : film.Drop) (refusal : film.Refusal)
    (left_bound : left.val < N.val) (right_bound : right.val < N.val)
    (first_at : slot drops left.val = some first) (second_at : slot drops right.val = some second)
    (called : film.pair.inspect first second radius allowance work = ok (.Err refusal)) :
    film.coalescence.evaluate_loop.body radius allowance drops work left right = ok (.done (.Err refusal)) := by
  have left_active : left < N := left_bound
  have right_active : right < N := right_bound
  simp only [film.coalescence.evaluate_loop.body, if_pos left_active, if_pos right_active,
    read_slot drops left left_bound, read_slot drops right right_bound, first_at, second_at, bind_tc_ok,
    called, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

private theorem body_row {N : Usize} (drops : Drops N) (radius : U16)
    (allowance : U32) (work : film.Work) (left right next_left next_right : Usize)
    (left_bound : left.val < N.val) (row_end : N.val ≤ right.val)
    (advance_left : left + 1#usize = ok next_left)
    (advance_right : next_left + 1#usize = ok next_right) :
    film.coalescence.evaluate_loop.body radius allowance drops work left right =
      ok (.cont (drops, work, next_left, next_right)) := by
  have left_active : left < N := left_bound
  have right_finished : ¬ right < N := by exact Nat.not_lt.mpr row_end
  simp only [film.coalescence.evaluate_loop.body, if_pos left_active, if_neg right_finished,
    advance_left, advance_right, bind_tc_ok]

private theorem body_finished {N : Usize} (drops : Drops N) (radius : U16)
    (allowance : U32) (work : film.Work) (left right : Usize) (finished : N.val ≤ left.val) :
    film.coalescence.evaluate_loop.body radius allowance drops work left right =
      ok (.done (.Ok (drops, work))) := by
  have left_finished : ¬ left < N := by exact Nat.not_lt.mpr finished
  simp only [film.coalescence.evaluate_loop.body, if_neg left_finished]

def measure (n left right : Nat) : Nat := (n - left) * (n + 1) + (n - right)

private theorem measure_right {n left right next : Nat}
    (active : right < n) (advance : next = right + 1) :
    measure n left next < measure n left right := by
  unfold measure
  omega

private theorem measure_row {n left right next_left next_right : Nat}
    (active : left < n) (row_end : n ≤ right)
    (advance_left : next_left = left + 1) :
    measure n next_left next_right < measure n left right := by
  have difference : n - left = (n - next_left) + 1 := by omega
  unfold measure
  rw [difference, Nat.add_mul, Nat.one_mul]
  omega

theorem loop_spec {N : Usize} (input : Drops N) (radius : U16)
    (allowance arrivals moves : U32) (bounded : N.val ≤ 64)
    (drops : Drops N) (work : film.Work) (left right : Usize)
    (history : Prefix input radius allowance arrivals moves drops work left right) :
    film.coalescence.evaluate_loop drops radius allowance work left right
      ⦃ returned => Returned input radius allowance arrivals moves returned ⦄ := by
  unfold film.coalescence.evaluate_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, left, right) => measure N.val left.val right.val)
    (inv := fun (drops, work, left, right) => Prefix input radius allowance arrivals moves drops work left right)
    (post := Returned input radius allowance arrivals moves)
    (body := fun (drops, work, left, right) => film.coalescence.evaluate_loop.body radius allowance drops work left right)
    (x := (drops, work, left, right))
  · rintro ⟨current, charged, i, j⟩ prior
    dsimp only
    have bounds := prefix_bounds prior
    by_cases left_active : i.val < N.val
    · by_cases right_active : j.val < N.val
      · obtain ⟨next, advanced, next_val⟩ := increment_usize j (by omega)
        cases first_at : slot current i.val with
        | none =>
          rw [body_skip current radius allowance charged i j next left_active right_active (Or.inl first_at) advanced]
          simp only [spec_ok]
          exact ⟨Prefix.skip prior left_active right_active (Or.inl first_at) next_val,
            measure_right right_active next_val⟩
        | some first =>
          cases second_at : slot current j.val with
          | none =>
            rw [body_skip current radius allowance charged i j next left_active right_active (Or.inr second_at) advanced]
            simp only [spec_ok]
            exact ⟨Prefix.skip prior left_active right_active (Or.inr second_at) next_val,
              measure_right right_active next_val⟩
          | some second =>
            have admitted := prefix_admitted bounded prior right_active
            obtain ⟨returned, called, specification⟩ := Pair.inspect_spec first second radius allowance charged admitted
            cases returned with
            | Ok value =>
              rw [body_success current radius allowance charged i j next first second value
                left_active right_active first_at second_at called advanced]
              simp only [spec_ok]
              exact ⟨Prefix.pair value prior left_active right_active first_at second_at specification next_val,
                measure_right right_active next_val⟩
            | Err refusal =>
              rw [body_refused current radius allowance charged i j first second refusal
                left_active right_active first_at second_at called]
              simp only [spec_ok]
              exact ⟨current, charged, i, j, first, second, prior, left_active, right_active,
                first_at, second_at, specification⟩
      · obtain ⟨next_left, advance_left, left_val⟩ := increment_usize i (by omega)
        obtain ⟨next_right, advance_right, right_val⟩ := increment_usize next_left (by omega)
        have row_end : N.val ≤ j.val := by omega
        rw [body_row current radius allowance charged i j next_left next_right left_active row_end advance_left advance_right]
        simp only [spec_ok]
        exact ⟨Prefix.row prior left_active row_end left_val right_val,
          measure_row left_active row_end left_val⟩
    · have finished : N.val ≤ i.val := by omega
      rw [body_finished current radius allowance charged i j finished]
      simp only [spec_ok]
      exact ⟨i, j, prior, finished⟩
  · exact history

theorem evaluate_spec {N : Usize} (input : Drops N) (radius : U16)
    (allowance arrivals moves : U32) (bounded : N.val ≤ 64) :
    ∃ returned, film.coalescence.evaluate input radius allowance arrivals moves = ok returned ∧
      Returned input radius allowance arrivals moves returned := by
  exact spec_imp_exists (loop_spec input radius allowance arrivals moves bounded input
    (initialWork arrivals moves) 0#usize 1#usize Prefix.initial)

private theorem loop_cont {N : Usize} {drops next_drops : Drops N} {radius : U16}
    {allowance : U32} {work next_work : film.Work} {left right next_left next_right : Usize}
    (body : film.coalescence.evaluate_loop.body radius allowance drops work left right =
      ok (.cont (next_drops, next_work, next_left, next_right))) :
    film.coalescence.evaluate_loop drops radius allowance work left right =
      film.coalescence.evaluate_loop next_drops radius allowance next_work next_left next_right := by
  unfold film.coalescence.evaluate_loop
  rw [loop.eq_def]
  simp only [body]

private theorem loop_done {N : Usize} {drops : Drops N} {radius : U16}
    {allowance : U32} {work : film.Work} {left right : Usize} {returned : Outcome N}
    (body : film.coalescence.evaluate_loop.body radius allowance drops work left right = ok (.done returned)) :
    film.coalescence.evaluate_loop drops radius allowance work left right = ok returned := by
  unfold film.coalescence.evaluate_loop
  rw [loop.eq_def]
  simp only [body]

theorem prefix_source {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (bounded : N.val ≤ 64)
    (history : Prefix input radius allowance arrivals moves drops work left right) :
    film.coalescence.evaluate input radius allowance arrivals moves =
      film.coalescence.evaluate_loop drops radius allowance work left right := by
  induction history with
  | initial => rfl
  | skip prior left_active right_active absent advance ih =>
    have added := increment_eq (by omega : _ ≤ 65) advance
    exact ih.trans (loop_cont (body_skip _ _ _ _ _ _ _ left_active right_active absent added))
  | pair value prior left_active right_active first_at second_at success advance ih =>
    have added := increment_eq (by omega : _ ≤ 65) advance
    have admitted := prefix_admitted bounded prior right_active
    have called := (Pair.inspect_return_iff _ _ _ _ _ admitted (.Ok value)).mpr success
    exact ih.trans (loop_cont (body_success _ _ _ _ _ _ _ _ _ value
      left_active right_active first_at second_at called added))
  | row prior left_active row_end advance_left advance_right ih =>
    have bounds := prefix_bounds prior
    have added_left := increment_eq (by omega : _ ≤ 65) advance_left
    have added_right := increment_eq (by omega : _ ≤ 65) advance_right
    exact ih.trans (loop_cont (body_row _ _ _ _ _ _ _ _ left_active row_end added_left added_right))

theorem returned_source {N : Usize} {input : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {returned : Outcome N}
    (bounded : N.val ≤ 64) (specification : Returned input radius allowance arrivals moves returned) :
    film.coalescence.evaluate input radius allowance arrivals moves = ok returned := by
  cases returned with
  | Ok value =>
    obtain ⟨left, right, history, finished⟩ := specification
    exact (prefix_source bounded history).trans (loop_done (body_finished _ _ _ _ _ _ finished))
  | Err refusal =>
    obtain ⟨drops, work, left, right, first, second, history, left_active, right_active, first_at, second_at, refused⟩ := specification
    have admitted := prefix_admitted bounded history right_active
    have called := (Pair.inspect_return_iff first second radius allowance work admitted (.Err refusal)).mpr refused
    exact (prefix_source bounded history).trans
      (loop_done (body_refused drops radius allowance work left right first second refusal
        left_active right_active first_at second_at called))

theorem returned_unique {N : Usize} {input : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {first second : Outcome N}
    (bounded : N.val ≤ 64) (a : Returned input radius allowance arrivals moves first)
    (b : Returned input radius allowance arrivals moves second) : first = second := by
  exact Result.ok.inj ((returned_source bounded a).symm.trans (returned_source bounded b))

theorem evaluate_returns {N : Usize} (input : Drops N) (radius : U16)
    (allowance arrivals moves : U32) (bounded : N.val ≤ 64) (returned : Outcome N)
    (actual : film.coalescence.evaluate input radius allowance arrivals moves = ok returned) :
    Returned input radius allowance arrivals moves returned := by
  obtain ⟨witness, called, specification⟩ := evaluate_spec input radius allowance arrivals moves bounded
  have same : witness = returned := Result.ok.inj (called.symm.trans actual)
  exact same ▸ specification

theorem evaluate_return_iff {N : Usize} (input : Drops N) (radius : U16)
    (allowance arrivals moves : U32) (bounded : N.val ≤ 64) (returned : Outcome N) :
    film.coalescence.evaluate input radius allowance arrivals moves = ok returned ↔
      Returned input radius allowance arrivals moves returned := by
  exact ⟨evaluate_returns input radius allowance arrivals moves bounded returned, returned_source bounded⟩

theorem evaluate_no_failure {N : Usize} (input : Drops N) (radius : U16)
    (allowance arrivals moves : U32) (bounded : N.val ≤ 64) (error : Error) :
    film.coalescence.evaluate input radius allowance arrivals moves ≠ fail error := by
  obtain ⟨returned, actual, _⟩ := evaluate_spec input radius allowance arrivals moves bounded
  rw [actual]
  simp

theorem evaluate_no_divergence {N : Usize} (input : Drops N) (radius : U16)
    (allowance arrivals moves : U32) (bounded : N.val ≤ 64) :
    film.coalescence.evaluate input radius allowance arrivals moves ≠ div := by
  obtain ⟨returned, actual, _⟩ := evaluate_spec input radius allowance arrivals moves bounded
  rw [actual]
  simp

def outcomeWork {N : Usize} : Outcome N → film.Work
  | .Ok value => value.2
  | .Err refusal => refusal.work

theorem returned_work_bounds {N : Usize} {input : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {returned : Outcome N}
    (specification : Returned input radius allowance arrivals moves returned) :
    WorkBounds N allowance arrivals moves (outcomeWork returned) := by
  cases returned with
  | Ok value => exact (successful_properties specification).1
  | Err refusal => exact refusal_work_bounds specification

theorem returned_pair_bounds {N : Usize} {input : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {returned : Outcome N} (bounded : N.val ≤ 64)
    (specification : Returned input radius allowance arrivals moves returned) :
    (outcomeWork returned).pair_checks.val ≤ N.val * (N.val - 1) / 2 ∧
      N.val * (N.val - 1) / 2 ≤ 2016 := by
  have bounds := returned_work_bounds specification
  exact ⟨by simpa only [pairBound_formula] using bounds.pairs_le,
    by simpa only [pairBound_formula] using pairBound_le bounded⟩

theorem refused_prefix_properties {N : Usize} {input : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {refusal : film.Refusal}
    (specification : Refused input radius allowance arrivals moves refusal) :
    ∃ drops work left right first second,
      Prefix input radius allowance arrivals moves drops work left right ∧
      WorkBounds N allowance arrivals moves work ∧ totalVolume drops = totalVolume input ∧
      Refines input drops ∧ PrefixSeparated drops radius left.val right.val ∧
      left.val < N.val ∧ right.val < N.val ∧ slot drops left.val = some first ∧
      slot drops right.val = some second ∧ Pair.Refused first second radius allowance work refusal := by
  obtain ⟨drops, work, left, right, first, second, history, left_active, right_active, first_at, second_at, refused⟩ := specification
  exact ⟨drops, work, left, right, first, second, history, prefix_work_bounds history,
    prefix_volume history, prefix_refines history, prefix_separated history,
    left_active, right_active, first_at, second_at, refused⟩

end Navier.SourceProofs.Film.Coalescence

/-- info: 'Navier.SourceProofs.Film.Coalescence.pairBound_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.pairBound_formula
/-- info: 'Navier.SourceProofs.Film.Coalescence.pairBound_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.pairBound_le
/-- info: 'Navier.SourceProofs.Film.Coalescence.initial_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.initial_bounds
/-- info: 'Navier.SourceProofs.Film.Coalescence.prefix_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.prefix_bounds
/-- info: 'Navier.SourceProofs.Film.Coalescence.prefix_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.prefix_admitted
/-- info: 'Navier.SourceProofs.Film.Coalescence.prefix_work_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.prefix_work_bounds
/-- info: 'Navier.SourceProofs.Film.Coalescence.refusal_work_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.refusal_work_bounds
/-- info: 'Navier.SourceProofs.Film.Coalescence.prefix_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.prefix_refines
/-- info: 'Navier.SourceProofs.Film.Coalescence.prefix_no_revival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.prefix_no_revival
/-- info: 'Navier.SourceProofs.Film.Coalescence.prefix_centres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.prefix_centres
/-- info: 'Navier.SourceProofs.Film.Coalescence.prefix_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.prefix_volume
/-- info: 'Navier.SourceProofs.Film.Coalescence.prefix_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.prefix_separated
/-- info: 'Navier.SourceProofs.Film.Coalescence.successful_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.successful_properties
/-- info: 'Navier.SourceProofs.Film.Coalescence.loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.loop_spec
/-- info: 'Navier.SourceProofs.Film.Coalescence.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.evaluate_spec
/-- info: 'Navier.SourceProofs.Film.Coalescence.prefix_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.prefix_source
/-- info: 'Navier.SourceProofs.Film.Coalescence.returned_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.returned_source
/-- info: 'Navier.SourceProofs.Film.Coalescence.returned_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.returned_unique
/-- info: 'Navier.SourceProofs.Film.Coalescence.evaluate_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.evaluate_returns
/-- info: 'Navier.SourceProofs.Film.Coalescence.evaluate_return_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.evaluate_return_iff
/-- info: 'Navier.SourceProofs.Film.Coalescence.evaluate_no_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.evaluate_no_failure
/-- info: 'Navier.SourceProofs.Film.Coalescence.evaluate_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.evaluate_no_divergence
/-- info: 'Navier.SourceProofs.Film.Coalescence.returned_work_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.returned_work_bounds
/-- info: 'Navier.SourceProofs.Film.Coalescence.returned_pair_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.returned_pair_bounds
/-- info: 'Navier.SourceProofs.Film.Coalescence.refused_prefix_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.Coalescence.refused_prefix_properties
