import Max.Fracture.CollectiveFractureNativeTrace

/-! The captured child scan visits exactly the current springs pointing at the vertex. -/

namespace Max.CollectiveFracture.NativeJoins

open Aeneas.Std Result ControlFlow
open MaxCollectiveFractureSource MaxCollectiveFractureSource.collective_fracture
open NativeTrace ReplayLogic

set_option autoImplicit false

def parentAt (vertices : Slice Vertex) (j : Nat) : Option Usize :=
  (vertexAt vertices j).parent.map ParentSpring.vertex

/-- The accepted joins of the prefix of physical vertex rows. -/
inductive Joined (vertices : Slice Vertex) (trace : Trace) (parent : Usize) :
    Nat → collective_fracture.Envelope → Prop where
  | zero : Joined vertices trace parent 0 .Zero
  | skip {j aggregate} (prior : Joined vertices trace parent j aggregate)
      (different : parentAt vertices j ≠ some parent) :
      Joined vertices trace parent (j + 1) aggregate
  | add {j aggregate join message fuel next remaining}
      (prior : Joined vertices trace parent j aggregate)
      (points : parentAt vertices j = some parent)
      (outgoing : (nodeAt trace j).output = .ToParent message)
      (checked : check_join trace join aggregate (.Stage message) fuel = ok (.Ok (next, remaining))) :
      Joined vertices trace parent (j + 1) next

theorem check_children_sound {vertices : Slice Vertex} {trace : Trace} {parent : Usize}
    {joins : Span} {fuel remaining : Usize} {aggregate : collective_fracture.Envelope}
    (run : check_children vertices trace parent joins fuel = ok (.Ok (aggregate, remaining))) :
    Joined vertices trace parent parent.val aggregate := by
  unfold check_children at run
  obtain ⟨fits, _, run⟩ := bind_accept run
  cases fits
  · simp at run
  let body (state : Usize × collective_fracture.Envelope × Usize × Usize) :=
    check_children_loop.body vertices trace.nodes trace.joins trace.polynomials trace.kept trace.cells
      parent joins state.1 state.2.1 state.2.2.1 state.2.2.2
  let post (out : collective_fracture.Envelope × Usize) := Joined vertices trace parent parent.val out.1
  change okPost post (.Ok (aggregate, remaining) :
    core.result.Result (collective_fracture.Envelope × Usize) Fault)
  refine loop_accept body
    (fun state => state.2.2.2.val ≤ parent.val ∧ Joined vertices trace parent state.2.2.2.val state.2.1)
    _ ?_ (fuel, .Zero, 0#usize, 0#usize) ⟨Nat.zero_le _, .zero⟩ (.Ok (aggregate, remaining)) run
  rintro ⟨reserve, current, used, child⟩ ⟨bounded, prior⟩ flow step
  change Joined vertices trace parent child.val current at prior
  unfold body check_children_loop.body at step
  split at step
  next complete =>
    split at step
    next =>
      obtain rfl : flow = done (.Ok (current, reserve)) := (Result.ok.inj step).symm
      have eq : child.val = parent.val := le_antisymm bounded complete
      change Joined vertices trace parent parent.val current
      rw [← eq]
      exact prior
    next =>
      obtain rfl : flow = done (.Err .Shape) := (Result.ok.inj step).symm
      trivial
  next notComplete =>
    have inside : child.val < parent.val := Nat.lt_of_not_ge notComplete
    obtain ⟨vertex, lookedUp, step⟩ := bind_accept step
    have decoded := vertex_sound lookedUp
    have keep (next : Usize) (inc : child + 1#usize = ok next)
        (different : parentAt vertices child.val ≠ some parent) :
        next.val ≤ parent.val ∧ Joined vertices trace parent next.val current := by
      rw [show next.val = child.val + 1 by simpa using add_value inc]
      exact ⟨by omega, prior.skip different⟩
    cases anchor : vertex.parent with
    | none =>
      simp only [anchor] at step
      obtain ⟨next, inc, step⟩ := bind_accept step
      obtain rfl : flow = cont (reserve, current, used, next) := (Result.ok.inj step).symm
      exact keep next inc (by simp [parentAt, decoded, anchor])
    | some edge =>
      simp only [anchor] at step
      split at step
      next points =>
        split at step
        next =>
          obtain rfl : flow = done (.Err .Shape) := (Result.ok.inj step).symm
          trivial
        next =>
          obtain ⟨node, rowRun, step⟩ := bind_accept step
          cases output : node.output with
          | Root value =>
            simp only [output] at step
            obtain rfl : flow = done (.Err .Shape) := (Result.ok.inj step).symm
            trivial
          | ToParent message =>
            simp only [output] at step
            obtain ⟨slot, _, step⟩ := bind_accept step
            obtain ⟨join, _, step⟩ := bind_accept step
            obtain ⟨added, addRun, step⟩ := bind_accept step
            cases added with
            | Err fault =>
              obtain rfl : flow = done (.Err fault) := (Result.ok.inj step).symm
              trivial
            | Ok checked =>
              obtain ⟨nextAggregate, newFuel⟩ := checked
              obtain ⟨nextUsed, _, step⟩ := bind_accept step
              obtain ⟨next, inc, step⟩ := bind_accept step
              obtain rfl : flow = cont (newFuel, nextAggregate, nextUsed, next) :=
                (Result.ok.inj step).symm
              change next.val ≤ parent.val ∧ Joined vertices trace parent next.val nextAggregate
              rw [show next.val = child.val + 1 by simpa using add_value inc]
              exact ⟨by omega, prior.add (by simp [parentAt, decoded, anchor, points])
                ((congrArg NodeTrace.output (node_sound rowRun)).trans output) addRun⟩
      next different =>
        obtain ⟨next, inc, step⟩ := bind_accept step
        obtain rfl : flow = cont (reserve, current, used, next) := (Result.ok.inj step).symm
        exact keep next inc (by simp [parentAt, decoded, anchor, different])

end Max.CollectiveFracture.NativeJoins
