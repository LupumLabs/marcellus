import Navier.FreeSurfaceGeometrySource.SqrtTotal
import Navier.FreeSurfaceGeometrySource.Root
import Aeneas.Std.RangeIter

/-! The actual signed iterator for the fixed 65 proposal rounds. The invariant
uses the concrete emitted range and excludes its extracted panic branch. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.SqrtLoop

open free_surface.geometry WP

abbrev Iterator := core.ops.range.Range I32

def Bounded (iterator : Iterator) : Prop :=
  iterator.«end» = 65#i32 ∧ 0 ≤ iterator.start.val ∧ iterator.start.val ≤ 65

def NextFacts (iterator : Iterator) (item : Option I32) (next : Iterator) : Prop :=
  match item with
  | none => next = iterator ∧ iterator.start.val = 65
  | some _ => Bounded next ∧ next.start.val = iterator.start.val+1

theorem next_total (iterator : Iterator) (bounded : Bounded iterator) :
    ∃ item next,
      core.iter.range.IteratorRange.next core.iter.range.StepI32 iterator = ok (item, next) ∧
      NextFacts iterator item next := by
  have cloneCall : ∀ word : I32, core.clone.CloneI32.clone word = ok word := by intro word; rfl
  have lessCall : ∀ first second : I32,
      core.cmp.PartialOrdI32.lt first second = ok (decide (first.val < second.val)) := by intro first second; rfl
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
    core.iter.range.IScalarStep.forward_checked, lessCall, cloneCall, bind_tc_ok]
  by_cases before : iterator.start.val < iterator.«end».val
  · simp only [before, decide_true, ↓reduceIte]
    have room : iterator.start.val+(1#usize).val ≤ IScalar.max .I32 := by
      have finish := bounded.1
      have upper := bounded.2.2
      scalar_tac
    simp only [room, ↓reduceDIte, bind_tc_ok]
    refine ⟨_, _, rfl, ?_⟩
    constructor
    · constructor
      · exact bounded.1
      · simp only [IScalar.ofInt_val_eq]
        constructor <;> have finish := bounded.1 <;> have lower := bounded.2.1 <;> scalar_tac
    · simp only [IScalar.ofInt_val_eq]
      rfl
  · simp only [before, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, iterator, rfl, rfl, ?_⟩
    have finish := bounded.1
    have upper := bounded.2.2
    scalar_tac

abbrev Frame := Iterator × core.result.Result (U128 × U128) fixed.Capacity

def measure (frame : Frame) : Nat := (65-frame.1.start.val).toNat

theorem body_spec (value : U128) (frame : Frame) (bounded : Bounded frame.1) :
    fixed.sqrt_bounds_loop.body value frame.1 frame.2 ⦃ returned =>
      match returned with
      | .done _ => True
      | .cont next => Bounded next.1 ∧ measure next < measure frame ⦄ := by
  obtain ⟨item, next, nextCall, facts⟩ := next_total frame.1 bounded
  cases item with
  | none =>
    simp only [fixed.sqrt_bounds_loop.body, nextCall, bind_tc_ok]
    trivial
  | some item =>
    obtain ⟨state, roundCall⟩ := SqrtTotal.round_total frame.2 value
    simp only [fixed.sqrt_bounds_loop.body, nextCall, bind_tc_ok, roundCall]
    change Bounded next ∧ next.start.val = frame.1.start.val+1 at facts
    refine ⟨facts.1, ?_⟩
    have beforeLower := bounded.2.1
    have beforeUpper := bounded.2.2
    have afterLower := facts.1.2.1
    have afterUpper := facts.1.2.2
    have advanced := facts.2
    simp only [measure]
    omega

theorem loop_total (iterator : Iterator) (value : U128)
    (state : core.result.Result (U128 × U128) fixed.Capacity) (bounded : Bounded iterator) :
    ∃ returned, fixed.sqrt_bounds_loop iterator value state = ok returned := by
  have termination : fixed.sqrt_bounds_loop iterator value state ⦃ _ => True ⦄ := by
    unfold fixed.sqrt_bounds_loop
    apply loop.spec_decr_nat measure (fun frame : Frame => Bounded frame.1) (fun _ => True)
    · intro frame admitted
      rcases frame with ⟨position, proposal⟩
      dsimp only [Frame, Iterator]
      have exactBody := body_spec value (position, proposal) admitted
      dsimp only [Frame, Iterator] at exactBody
      apply spec_mono exactBody
      intro returned accepted
      cases returned <;> exact accepted
    · exact bounded
  obtain ⟨returned, called, _⟩ := spec_imp_exists termination
  exact ⟨returned, called⟩

theorem sqrt_bounds_total (value : U128) :
    ∃ returned, fixed.sqrt_bounds value = ok returned := by
  obtain ⟨proposal, proposalCall⟩ := loop_total { start := 0#i32, «end» := 65#i32 }
    value (.Ok (0#u128, 18446744073709551616#u128)) (by constructor; rfl; constructor <;> decide)
  cases proposal with
  | Err failure =>
    simp [fixed.sqrt_bounds, Root.initial_upper, proposalCall,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok endpoints =>
    rcases endpoints with ⟨lower, upper⟩
    obtain ⟨returned, admitted⟩ := SqrtTotal.admit_total value lower upper
    refine ⟨returned, ?_⟩
    simp only [fixed.sqrt_bounds, Root.initial_upper, bind_tc_ok, proposalCall,
      core.result.Result.Insts.CoreOpsTry.branch]
    change fixed.admit_root value lower upper = ok returned
    exact admitted

#print axioms next_total
#print axioms body_spec
#print axioms loop_total
#print axioms sqrt_bounds_total

end Navier.FreeSurfaceGeometrySource.SqrtLoop
