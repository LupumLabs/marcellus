import Navier.FirstGateTransferSource.Generated
import Navier.Handoff.WordOrder
import Mathlib.Data.Real.Basic

/-! The captured comparison orders every pair of exact roots enclosed by its input
windows. A physical terminal can win a coincident exact singleton by priority. -/

namespace Navier.FirstGateTransferSource

open Aeneas.Std NavierFirstGateTransferSource
open Navier.SourceProofs Navier.SourceProofs.Handoff.Rounding

inductive GuardKind where
  | wall | solid | finish | openEnd | deadline | hold | face
  deriving DecidableEq

def GuardKind.priority : GuardKind → Nat
  | .wall => 0
  | .solid => 1
  | .finish => 2
  | .openEnd => 3
  | .deadline => 4
  | .hold | .face => 5

structure Root where
  time : ℝ
  kind : GuardKind

def Root.Precedes (selected other : Root) : Prop :=
  selected.time < other.time ∨
    selected.time = other.time ∧ selected.kind.priority < 4 ∧
      selected.kind.priority < other.kind.priority

theorem Root.Precedes.time_le {selected other : Root} (ordered : selected.Precedes other) :
    selected.time ≤ other.time := by
  rcases ordered with strict | ⟨tie, _, _⟩
  · exact strict.le
  · exact tie.le

/-- Decode a finite nonnegative binary64 word in units of seconds. -/
noncomputable def seconds (word : U64) : ℝ :=
  (Word.magnitude word : ℝ) / 2 ^ (1074 : Nat)

theorem seconds_strict {a b : U64} (ha : FiniteWord a) (hb : FiniteWord b)
    (lt : a < b) : seconds a < seconds b := by
  have mag := magnitude_strict_mono a b ha hb ((UScalar.lt_equiv a b).mp lt)
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr mag) (pow_pos zero_lt_two _)

/-- Positive-order words have finite lower endpoints. A competing prospective
root can have an unbounded upper endpoint, represented by positive infinity. -/
def WindowEncloses (window : GuardWindow) (t : ℝ) : Prop :=
  FiniteWord window.lower ∧
    (FiniteWord window.upper ∨ window.upper = 0x7ff0000000000000#u64) ∧
    window.lower ≤ window.upper ∧
    seconds window.lower ≤ t ∧
    (FiniteWord window.upper → t ≤ seconds window.upper)

private theorem equal_time_of_singleton {window : GuardWindow} {t : ℝ}
    (enclosed : WindowEncloses window t)
    (unit : window.lower = window.upper) : t = seconds window.lower := by
  have finite : FiniteWord window.upper := unit ▸ enclosed.1
  exact le_antisymm (unit.symm ▸ enclosed.2.2.2.2 finite) enclosed.2.2.2.1

private theorem checked_words {selected other : GuardWindow}
    (accept : check_guard_before selected other = .ok true) :
    selected.upper < other.lower ∨
      selected.lower = selected.upper ∧ other.lower = other.upper ∧
        selected.upper = other.lower ∧ selected.priority < 4#u8 ∧
        selected.priority < other.priority := by
  by_cases ordered : selected.upper < other.lower
  · exact Or.inl ordered
  simp only [check_guard_before, if_neg ordered] at accept
  split at accept
  next singleS =>
    split at accept
    next singleO =>
      split at accept
      next same =>
        split at accept
        next physical =>
          have priority : selected.priority < other.priority :=
            of_decide_eq_true (Result.ok.inj accept)
          exact Or.inr ⟨singleS, singleO, same, physical, priority⟩
        next => cases accept
      next => cases accept
    next => cases accept
  next => cases accept

/-- Both windows bound elapsed seconds from the same exact segment entrance.
The conclusion orders the corresponding absolute physical times. -/
theorem check_guard_before_sound {origin : ℝ} {selected other : Root}
    {a b : GuardWindow}
    (chosen : WindowEncloses a (selected.time - origin))
    (competing : WindowEncloses b (other.time - origin))
    (finite : FiniteWord a.upper)
    (chosen_priority : a.priority.val = selected.kind.priority)
    (competing_priority : b.priority.val = other.kind.priority)
    (accept : check_guard_before a b = .ok true) :
    selected.Precedes other := by
  rcases checked_words accept with separated | ⟨singleA, singleB, same, physical, priority⟩
  · have between := seconds_strict finite competing.1 separated
    have elapsed := (chosen.2.2.2.2 finite).trans_lt
      (between.trans_le competing.2.2.2.1)
    exact Or.inl (sub_lt_sub_iff_right _ |>.mp elapsed)
  · have sameWord := singleA.trans same
    have equal : selected.time - origin = other.time - origin := by
      rw [equal_time_of_singleton chosen singleA,
        equal_time_of_singleton competing singleB, sameWord]
    have terminal : selected.kind.priority < 4 := by
      rw [← chosen_priority]
      exact (UScalar.lt_equiv a.priority 4#u8).mp physical
    have wins : selected.kind.priority < other.kind.priority := by
      rw [← chosen_priority, ← competing_priority]
      exact (UScalar.lt_equiv a.priority b.priority).mp priority
    exact Or.inr ⟨sub_left_inj.mp equal, terminal, wins⟩

/-- One witnessed invocation on the common elapsed clock of a live segment. -/
structure CheckedBefore (origin : ℝ) (selected other : Root) : Prop where
  accept : ∃ a b : GuardWindow,
    WindowEncloses a (selected.time - origin) ∧
    WindowEncloses b (other.time - origin) ∧ FiniteWord a.upper ∧
    a.priority.val = selected.kind.priority ∧ b.priority.val = other.kind.priority ∧
    check_guard_before a b = .ok true

theorem CheckedBefore.precedes {origin : ℝ} {selected other : Root}
    (checked : CheckedBefore origin selected other) : selected.Precedes other := by
  obtain ⟨a, b, ha, hb, finite, pa, pb, accept⟩ := checked.accept
  exact check_guard_before_sound ha hb finite pa pb accept

end Navier.FirstGateTransferSource
