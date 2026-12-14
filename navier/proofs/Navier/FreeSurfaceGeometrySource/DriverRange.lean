import Navier.FreeSurfaceGeometrySource.SqrtLoop

/-! The exact inclusive unsigned iterator in the search driver has 129 yielded
positions followed by a done test. Its state and natural decreasing measure
are fixed by the emitted 0..=128 range, not by query-sized storage. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.DriverRange

abbrev Iterator := core.ops.range.RangeInclusive U16

def Bounded (iterator : Iterator) : Prop :=
  iterator.«end» = 128#u16 ∧ iterator.start.val ≤ 128

def remaining (iterator : Iterator) : Nat :=
  if iterator.exhausted then 0 else 129-iterator.start.val

def NextFacts (iterator : Iterator) (item : Option U16) (next : Iterator) : Prop :=
  match item with
  | none => remaining iterator = 0
  | some _ => Bounded next ∧ remaining next+1 = remaining iterator

theorem next_total (iterator : Iterator) (bounded : Bounded iterator) :
    ∃ item next,
      core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
        core.iter.range.StepU16 iterator = ok (item, next) ∧ NextFacts iterator item next := by
  obtain ⟨pair, called, specification⟩ := spec_imp_exists
    (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_U16_spec iterator)
  rcases pair with ⟨item, next⟩
  simp only [uncurry'_pair] at specification
  have finish := bounded.1
  have beforeUpper := bounded.2
  by_cases exhausted : iterator.exhausted = true
  · simp only [exhausted, true_or, if_true] at specification
    rcases specification with ⟨sameItem, _⟩
    cases sameItem
    exact ⟨_, _, called, by simp [NextFacts, remaining, exhausted]⟩
  · have within : ¬iterator.«end».val < iterator.start.val := by scalar_tac
    simp only [exhausted, Bool.false_eq_true, within, false_or, if_false] at specification
    by_cases before : iterator.start.val < iterator.«end».val
    · rw [if_pos before] at specification
      rcases specification with ⟨sameItem, advanced, sameEnd, notExhausted⟩
      cases sameItem
      refine ⟨_, _, called, ⟨?_, ?_⟩, ?_⟩
      · rw [sameEnd]
        exact finish
      · scalar_tac
      · simp only [remaining, notExhausted, Bool.false_eq_true, if_false, exhausted]
        scalar_tac
    · rw [if_neg before] at specification
      rcases specification with ⟨sameItem, sameStart, sameEnd, nowExhausted⟩
      cases sameItem
      refine ⟨_, _, called, ⟨?_, ?_⟩, ?_⟩
      · rw [sameEnd]
        exact finish
      · rw [sameStart]
        exact beforeUpper
      · have last : iterator.start.val = 128 := by scalar_tac
        simp [remaining, nowExhausted, exhausted, last]

theorem maximum_remaining (iterator : Iterator) : remaining iterator ≤ 129 := by
  unfold remaining
  split <;> omega

#print axioms next_total
#print axioms maximum_remaining

end Navier.FreeSurfaceGeometrySource.DriverRange
