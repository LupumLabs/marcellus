import Navier.FreeSurfaceGeometrySource.Initial
import Navier.FreeSurfaceGeometrySource.Signs

/-! Search authority belongs to explicit root witnesses and exclusions. A
pending right sibling's inherited bit is conditional on the earlier prefix:
its witness may initially be in the still-unresolved left subtree. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.State

open free_surface.geometry Arithmetic SearchMeaning

def stackAt (state : search.Search) (index : Fin 25) : search.Node :=
  state.stack.val[index.val]'(by rw [state.stack.property]; exact index.isLt)

def SpanBounds (query : Query) (interval : Interval) : Prop :=
  0 ≤ interval.lower.val ∧ interval.lower.val ≤ interval.upper.val ∧ interval.upper.val ≤ query.ray.cutoff.val

structure Bracket (query : Query) (interval : Interval) : Prop where
  bounds : SpanBounds query interval
  existence : Exists query interval

def Saved (query : Query) (saved : Option Interval) : Prop :=
  match saved with
  | none => True
  | some interval => Bracket query interval

structure Certificate (query : Query) (state : search.Search) : Prop where
  prefix_nonnegative : 0 ≤ state.«prefix».val
  prefix_within : state.«prefix».val ≤ query.ray.cutoff.val
  prefix_free : PrefixFree query state.«prefix»
  saved : Saved query state.existence

structure Invariant (query : Query) (state : search.Search) : Prop where
  certificate : Certificate query state
  current_bounds : SpanBounds query state.current.interval
  current_depth : state.current.depth.val ≤ 24
  current_prefix : state.current.interval.lower = state.«prefix»
  current_existence : state.current.existence = true → Exists query state.current.interval
  pending_bound : state.pending.val ≤ 25
  pending_bounds : ∀ index, index.val < state.pending.val → SpanBounds query (stackAt state index).interval
  pending_depth : ∀ index, index.val < state.pending.val → (stackAt state index).depth.val ≤ 24
  pending_existence : ∀ index, index.val < state.pending.val → (stackAt state index).existence = true →
    ∃ parameter, Domain query parameter ∧ Root query parameter ∧ parameter ≤ real (stackAt state index).interval.upper
  roots_covered : ∀ parameter, Domain query parameter → Root query parameter →
    In state.current.interval parameter ∨
      ∃ index, index.val < state.pending.val ∧ In (stackAt state index).interval parameter
  inspected_bound : state.inspected.val ≤ 128

theorem interval_in_domain {query : Query} {interval : Interval} {parameter : ℝ}
    (bounds : SpanBounds query interval) (within : In interval parameter) : Domain query parameter := by
  constructor
  · exact (div_nonneg (by exact_mod_cast bounds.1) scale_pos.le).trans within.1
  · exact within.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast bounds.2.2) scale_pos.le)

theorem prefix_before_root {query : Query} {endpoint : I128} {parameter : ℝ}
    (free : PrefixFree query endpoint) (domain : Domain query parameter) (root : Root query parameter) :
    real endpoint ≤ parameter := by
  by_contra earlier
  exact free parameter domain.1 (lt_of_not_ge earlier) root

theorem seed {query : Query} {node : search.Node} (initial : Initial.WindowSound query node)
    (stack : Array search.Node 25#usize) :
    Invariant query {
      current := node
      «prefix» := node.interval.lower
      existence := if node.existence then some node.interval else none
      stack
      pending := 0#usize
      inspected := 0#u16 } := by
  constructor
  · constructor
    · exact initial.shape.1
    · exact initial.shape.2.1.trans initial.shape.2.2
    · exact initial.prefix_free
    · by_cases existsBit : node.existence = true
      · simp only [existsBit, if_true, Saved]
        exact ⟨initial.shape, initial.existence existsBit⟩
      · simp only [existsBit, Saved]
        trivial
  · exact initial.shape
  · rw [initial.depth]
    decide
  · rfl
  · exact initial.existence
  · change (0 : ℕ) ≤ 25
    decide
  · intro index impossible
    simp at impossible
  · intro index impossible
    simp at impossible
  · intro index impossible
    simp at impossible
  · intro parameter domain root
    exact Or.inl (initial.captures parameter domain root)
  · change (0 : ℕ) ≤ 128
    decide

#print axioms interval_in_domain
#print axioms prefix_before_root
#print axioms seed

end Navier.FreeSurfaceGeometrySource.State
