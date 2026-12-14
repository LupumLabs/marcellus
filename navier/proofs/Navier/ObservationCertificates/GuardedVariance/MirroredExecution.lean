import Navier.ObservationCertificates.GuardedVariance.TwoCounter
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.DeriveFintype

/-! A public mirror sign represents one validator's natural number by its
actual integer payoff. Each common letter selects a deterministic table whose
only unbounded input is observed through the old payoff's zero bit. -/

namespace Navier.ObservationCertificates.GuardedVariance.TwoCounter.Mirror

variable {n : ℕ} (P : Program n)

/-- The additional letter `none` is the first-marker stop. -/
abbrev Letter := Option (Edge P)

/-- The terminal phase is `none`. Otherwise the public phase is the validator's
finite position, including its distinguished rejecting and halting positions. -/
structure Public (n : ℕ) where
  side : Bool
  negative : Bool
  negativeShift : Bool
  phase : Option (Option (Location n))
  deriving Fintype, DecidableEq

/-- The integer component is the actual accumulated payoff. -/
abbrev Path (n : ℕ) := Public n × ℤ

def signed (negative : Bool) (v : ℤ) : ℤ := if negative then -v else v

def shift (negativeShift accepted : Bool) : ℤ := if accepted then signed negativeShift 1 else 0

def gain : Change → ℤ
  | .up => 1
  | .stay => 0
  | .down => -1

/-- The same letter is total on all public modes and both old guard values.
The returned integer is the weight in a unit-reward, gap-one singleton source. -/
def row (letter : Letter P) (c : Public n) (oldZero : Bool) : Public n × ℤ :=
  match c.phase with
  | none => (c, 0)
  | some position =>
    match letter with
    | none => ({ c with phase := none }, shift c.negativeShift (decide (position = some none)))
    | some e =>
      let nextRow := validatorRow P c.side e position oldZero
      ({ c with phase := some nextRow.1 }, signed c.negative (gain nextRow.2))

theorem row_gain_bounded (letter : Letter P) (c : Public n) (oldZero : Bool) :
    (row P letter c oldZero).2 = -1 ∨ (row P letter c oldZero).2 = 0 ∨
      (row P letter c oldZero).2 = 1 := by
  cases phase : c.phase with
  | none => simp [row, phase]
  | some position =>
    cases letter with
    | none =>
      cases pol : c.negativeShift <;> by_cases h : position = some none <;>
        simp [row, phase, shift, h, signed, pol]
    | some e =>
      cases d : (validatorRow P c.side e position oldZero).2 <;> cases neg : c.negative <;>
        simp [row, phase, d, neg, signed, gain]

/-- A step reads the old actual payoff, chooses the row, and adds its bounded
gain. There is no natural counter in the executing public control. -/
def step (x : Path n) (letter : Letter P) : Path n :=
  let chosen := row P letter x.1 (decide (x.2 = 0))
  (chosen.1, x.2 + chosen.2)

def run (word : List (Letter P)) (x : Path n) : Path n := word.foldl (step P) x

/-- An incoming simulation state, with arbitrary natural counter including a
nonzero counter retained at a rejected position. -/
def encode (side negative negativeShift : Bool) (s : Validator n) : Path n :=
  (⟨side, negative, negativeShift, some s.position⟩, signed negative s.counter)

def frozen (side negative negativeShift : Bool) (payoff : ℤ) : Path n :=
  (⟨side, negative, negativeShift, none⟩, payoff)

theorem signed_zero_bit (negative : Bool) (v : ℕ) :
    decide (signed negative v = 0) = decide (v = 0) := by
  cases negative <;> simp [signed]

private theorem signed_add (negative : Bool) (a b : ℤ) :
    signed negative a + signed negative b = signed negative (a + b) := by
  cases negative <;> simp [signed, add_comm]

private theorem gain_onNat (d : Change) (v : ℕ) (positive : d = .down → v ≠ 0) :
    (v : ℤ) + gain d = d.onNat v := by
  cases d with
  | up => simp [gain, Change.onNat]
  | stay => simp [gain, Change.onNat]
  | down =>
    cases v with
    | zero => exact (positive rfl rfl).elim
    | succ v => simp [gain, Change.onNat]

private theorem down_only_on_nonzero (side : Bool) (e : Edge P) (s : Validator n)
    (down : (validatorRow P side e s.position (decide (s.counter = 0))).2 = .down) : s.counter ≠ 0 := by
  intro hz
  by_cases pc : s.position = some (some e.1) <;> by_cases owns : side = e.side <;>
    cases op : e.operation <;> simp [validatorRow, hz, pc, owns, op, Operation.enabled, Operation.change] at down

theorem step_edge (side negative negativeShift : Bool) (s : Validator n) (e : Edge P) :
    step P (encode side negative negativeShift s) (some e) =
      encode side negative negativeShift (validate P side s e) := by
  have zero : decide ((encode side negative negativeShift s).2 = 0) = decide (s.counter = 0) :=
    signed_zero_bit negative s.counter
  unfold step
  rw [zero]
  apply Prod.ext
  · rfl
  · change signed negative s.counter + signed negative (gain (validatorRow P side e s.position _).2) =
      signed negative ((validatorRow P side e s.position _).2.onNat s.counter)
    rw [signed_add, gain_onNat _ _ (down_only_on_nonzero P side e s)]

/-- Before a marker the signed payoff is the validator's current natural
counter, with the declared mirror sign, on every well-formed or malformed word. -/
theorem run_edges (side negative negativeShift : Bool) (s : Validator n) (w : List (Edge P)) :
    run P (w.map some) (encode side negative negativeShift s) =
      encode side negative negativeShift (runValidator P side w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
    change run P (w.map some) (step P (encode side negative negativeShift s) (some e)) = _
    rw [step_edge]
    exact ih _

theorem step_marker (side negative negativeShift : Bool) (s : Validator n) :
    step P (encode side negative negativeShift s) none =
      frozen side negative negativeShift (signed negative s.counter + shift negativeShift (accepts s)) := rfl

theorem run_frozen (side negative negativeShift : Bool) (b : ℤ) (suffix : List (Letter P)) :
    run P suffix (frozen side negative negativeShift b) = frozen side negative negativeShift b := by
  induction suffix with
  | nil => rfl
  | cons l suffix ih =>
    change run P suffix (step P (frozen side negative negativeShift b) l) = _
    simpa only [step, frozen, row, add_zero] using ih

/-- The first marker pays its polarity shift precisely at the live halt.
Every later letter, including further markers, preserves the resulting payoff. -/
theorem run_marked (side negative negativeShift : Bool) (s : Validator n) (w : List (Edge P))
    (suffix : List (Letter P)) :
    run P (w.map some ++ none :: suffix) (encode side negative negativeShift s) =
      frozen side negative negativeShift
        (signed negative (runValidator P side w s).counter +
          shift negativeShift (accepts (runValidator P side w s))) := by
  rw [run, List.foldl_append]
  change run P suffix (step P (run P (w.map some) _) none) = _
  rw [run_edges, step_marker, run_frozen]

/-- Every total-alphabet word is instruction-only or has a first marker with an
arbitrary suffix. The prefix supplied in either case consists entirely of edges. -/
theorem first_marker_cases (word : List (Letter P)) :
    (∃ w : List (Edge P), word = w.map some) ∨
      ∃ (w : List (Edge P)) (suffix : List (Letter P)), word = w.map some ++ none :: suffix := by
  induction word with
  | nil => exact .inl ⟨[], rfl⟩
  | cons l word ih =>
    cases l with
    | none => exact .inr ⟨[], word, rfl⟩
    | some e =>
      rcases ih with ⟨w, rfl⟩ | ⟨w, suffix, rfl⟩
      · exact .inl ⟨e :: w, rfl⟩
      · exact .inr ⟨e :: w, suffix, rfl⟩

end Navier.ObservationCertificates.GuardedVariance.TwoCounter.Mirror
