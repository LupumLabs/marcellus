import Navier.Channel3.NeighborGeometry

/-! Coordinate meaning of the emitted partial same-component neighbor update. -/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.NeighborGeometry

abbrev position (axis : Axis3) : Nat := (SourceBridge.position axis).val

def entryCount (grid : ChannelLayout3) (component : Axis3) (index : Nat) : Nat :=
  if index = 0 then nx grid else if index = 1 then rowCount grid component else nz grid

theorem component_range_iff (grid : ChannelLayout3) (axis : Axis3) (c : Triple) :
    ComponentRange grid axis c ↔ ∀ i < 3, (component c i).val < entryCount grid axis i := by
  constructor
  · intro range i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · simpa only [entryCount, ↓reduceIte] using range.1
    · simpa only [entryCount, one_ne_zero, ↓reduceIte] using range.2.1
    · simpa only [entryCount, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] using range.2.2
  · intro range
    exact ⟨by simpa only [entryCount, ↓reduceIte] using range 0 (by decide),
      by simpa only [entryCount, one_ne_zero, ↓reduceIte] using range 1 (by decide),
      by simpa only [entryCount, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] using range 2 (by decide)⟩

theorem component_set (c : Triple) (index : Usize) (word : Usize) (i : Nat) (hi : i < 3) :
    component (Std.Array.set c index word) i = if index.val = i then word else component c i := by
  have before : i < c.val.length := by simpa using hi
  have after : i < (Std.Array.set c index word).val.length := by simpa using hi
  unfold component
  rw [getElem!_pos _ i after, getElem!_pos _ i before]
  simp only [Std.Array.set_val_eq, List.getElem_set]

def Missing (grid : ChannelLayout3) (component : Axis3) (axis : Axis3) (forward : Bool) (before : Triple) : Prop :=
  isNormal axis = true ∧ if forward then (Channel3.component before 1).val + 1 = rowCount grid component
    else (Channel3.component before 1).val = 0

def digit (grid : ChannelLayout3) (axis : Axis3) (forward : Bool) (current : Nat) : Nat :=
  if isNormal axis then (if forward then current + 1 else current - 1)
  else periodicDigit (component grid.shape (position axis)).val current forward

def Changed (grid : ChannelLayout3) (axis : Axis3) (forward : Bool) (before after : Triple) : Prop :=
  ∀ i < 3, (component after i).val =
    if position axis = i then digit grid axis forward (component before (position axis)).val
    else (component before i).val

theorem updated_range (grid : ChannelLayout3) (axis : Axis3) (c : Triple)
    (range : ComponentRange grid axis c) (index next : Usize)
    (bounded : next.val < entryCount grid axis index.val) :
    ComponentRange grid axis (Std.Array.set c index next) := by
  apply (component_range_iff _ _ _).mpr
  intro i hi
  rw [component_set c index next i hi]
  split <;> rename_i same
  · simpa only [same] using bounded
  · exact (component_range_iff _ _ _).mp range i hi

theorem digit_reverse (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (componentAxis axis : Axis3) (forward : Bool) (before : Triple)
    (range : ComponentRange grid componentAxis before) (present : ¬Missing grid componentAxis axis forward before) :
    digit grid axis (!forward) (digit grid axis forward (component before (position axis)).val) =
      (component before (position axis)).val := by
  have cRange := coordinates_range grid componentAxis before range
  cases axis with
  | X =>
    exact periodic_digit_reverse _ _ (by have := admitted.nx_min; change 0 < nx grid; omega) cRange.1 forward
  | Z =>
    exact periodic_digit_reverse _ _ (by have := admitted.nz_min; change 0 < nz grid; omega) cRange.2.2 forward
  | Y =>
    cases forward <;> simp only [digit, isNormal, position, SourceBridge.position, Fin.val_one,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · have not_zero : (component before 1).val ≠ 0 := by
        simpa only [Missing, isNormal, Bool.false_eq_true, ↓reduceIte, true_and] using present
      omega
    · omega

theorem reverse_not_missing (grid : ChannelLayout3) (componentAxis axis : Axis3) (forward : Bool)
    (before after : Triple) (range : ComponentRange grid componentAxis before)
    (present : ¬Missing grid componentAxis axis forward before) (changed : Changed grid axis forward before after) :
    ¬Missing grid componentAxis axis (!forward) after := by
  cases axis with
  | X => simp only [Missing, isNormal, Bool.false_eq_true, false_and, not_false_eq_true]
  | Z => simp only [Missing, isNormal, Bool.false_eq_true, false_and, not_false_eq_true]
  | Y =>
    have step := changed 1 (by decide)
    simp only [position, SourceBridge.position, Fin.val_one, ↓reduceIte, digit, isNormal] at step
    cases forward <;> simp only [Missing, isNormal, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, true_and] at present ⊢ <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
    · have bound := range.2.1
      omega
    · omega

theorem changed_reverse (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (componentAxis axis : Axis3) (forward : Bool) (before after returned : Triple)
    (range : ComponentRange grid componentAxis before) (present : ¬Missing grid componentAxis axis forward before)
    (first : Changed grid axis forward before after) (second : Changed grid axis (!forward) after returned) :
    returned = before := by
  apply triple_ext
  intro i hi
  have second_at := second i hi
  by_cases selected : position axis = i
  · have bound := (SourceBridge.position axis).isLt
    have first_at : (component after (position axis)).val = digit grid axis forward (component before (position axis)).val := by
      simpa only [↓reduceIte] using first (position axis) bound
    rw [if_pos selected, first_at, digit_reverse grid admitted componentAxis axis forward before range present] at second_at
    simpa only [selected] using second_at
  · have first_at := first i hi
    simp only [if_neg selected] at first_at second_at
    exact second_at.trans first_at

end Navier.Channel3.NeighborGeometry
