import Max.Arithmetic.BoxTransferConstructorSuccess

/-! Public box-transfer action forwarding, including shape and allocation refusal. -/

namespace Max.BoxTransferActions

open Aeneas Aeneas.Std Result ControlFlow WP MaxBoxTransferSource
open MaxBoxTransferSource.transfer
open Max.RegisteredBoxTransfer
open core.result.Result.Insts.CoreOpsTry (branch)
open core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible (from_residual)

set_option autoImplicit false

private theorem action_loop (self : BoxTransfer) (input : Slice I32) (transpose : Bool)
    (length index : Usize) (output : alloc.vec.Vec I128) (expected : Nat → Int)
    (lengthMatch : output.length = length.val)
    (contracted : ∀ k : Usize, k.val < length.val →
      ∃ value, contract self.measures (alloc.vec.Vec.deref self.faces) (alloc.vec.Vec.deref self.edges)
        input k transpose = ok value ∧ value.val = expected k.val)
    (filled : ∀ k : Nat, ∀ bound : k < output.val.length, k < index.val →
      output.val[k].val = expected k) :
    ∃ out, BoxTransfer.apply_loop self.faces self.edges self.measures input transpose length output index =
      ok out ∧ out.length = length.val ∧
      ∀ k : Nat, ∀ bound : k < out.val.length, out.val[k].val = expected k := by
  by_cases active : index.val < length.val
  · obtain ⟨value, valueRun, valueVal⟩ := contracted index active
    have within : index.val < output.length := by rwa [lengthMatch]
    obtain ⟨previous, read, _⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec output index within)
    have updated :
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice I128) output index =
          ok (previous, output.set index) := by
      rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, read]
    have fits : index.val + (1#usize : Usize).val ≤ Usize.max := by
      have lengthBits : length.val ≤ Usize.max := by scalar_tac
      change index.val + 1 ≤ Usize.max
      omega
    obtain ⟨next, nextRun, nextVal⟩ := spec_imp_exists (Usize.add_spec fits)
    let written := output.set index value
    have sameLength : written.length = output.length := by simp [written, alloc.vec.Vec.set]
    have atPrior (k : Nat) (bound : k < written.val.length) (before : k < next.val) :
        written.val[k].val = expected k := by
      have oldBound : k < output.val.length := by
        change k < output.length
        rw [← sameLength]
        exact bound
      by_cases atNow : k = index.val
      · subst k
        simpa [written, alloc.vec.Vec.set, List.getElem_set] using valueVal
      · have earlier : k < index.val := by
          change next.val = index.val + 1 at nextVal
          omega
        simpa [written, alloc.vec.Vec.set, List.getElem_set, atNow, Ne.symm atNow] using
          filled k oldBound earlier
    obtain ⟨out, loopRun, size, report⟩ := action_loop self input transpose length next written expected
      (sameLength.trans lengthMatch) contracted atPrior
    refine ⟨out, ?_, size, report⟩
    have step : BoxTransfer.apply_loop.body self.faces self.edges self.measures input transpose length output index =
        ok (cont (written, next)) := by
      simp [BoxTransfer.apply_loop.body, UScalar.lt_equiv, active, valueRun,
        - alloc.vec.Vec.index_mut_slice_index, updated, nextRun, written]
    change loop _ (output, index) = _
    rw [loop.eq_1]
    dsimp only
    rw [step]
    exact loopRun
  · refine ⟨output, ?_, lengthMatch, ?_⟩
    · change loop _ (output, index) = _
      rw [loop.eq_1]
      simp [BoxTransfer.apply_loop.body, UScalar.lt_equiv, active]
    · intro k bound
      exact filled k bound (by change k < output.length at bound; omega)
termination_by length.val - index.val
decreasing_by
  change next.val = index.val + 1 at nextVal
  omega

private def sizeOfInput (self : BoxTransfer) (transpose : Bool) : Usize :=
  if transpose then alloc.vec.Vec.len self.faces else alloc.vec.Vec.len self.edges

private def sizeOfOutput (self : BoxTransfer) (transpose : Bool) : Usize :=
  if transpose then alloc.vec.Vec.len self.edges else alloc.vec.Vec.len self.faces

private theorem actions_run (self : BoxTransfer) (input : Slice I32) (transpose : Bool)
    (expected : Nat → Int) (shape : input.length = (sizeOfInput self transpose).val)
    (contracted : ∀ k : Usize, k.val < (sizeOfOutput self transpose).val →
      ∃ value, contract self.measures (alloc.vec.Vec.deref self.faces) (alloc.vec.Vec.deref self.edges)
        input k transpose = ok value ∧ value.val = expected k.val) :
    ∃ out, BoxTransfer.apply true self input transpose = ok (.Ok out) ∧
      out.length = (sizeOfOutput self transpose).val ∧
      ∀ k : Nat, ∀ bound : k < out.val.length, out.val[k].val = expected k := by
  let length := sizeOfOutput self transpose
  let initial := buffer length (0#i128)
  have size : initial.length = length.val := by simp [initial, buffer, alloc.vec.Vec.length, alloc.slice.Slice.into_vec]
  obtain ⟨out, ran, sizeOut, expectedOut⟩ := action_loop self input transpose length 0#usize initial expected
    size contracted (by intro k _ impossible; cases impossible)
  refine ⟨out, ?_, sizeOut, expectedOut⟩
  simp only [initial, length, sizeOfOutput] at ran
  cases transpose
  · have correct : input.length = self.edges.length := shape
    simp [BoxTransfer.apply, correct, zeroed, branch]
    change (do
      let result ← BoxTransfer.apply_loop self.faces self.edges self.measures input false
        self.faces.len (buffer self.faces.len 0#i128) 0#usize
      ok (core.result.Result.Ok result)) = _
    simp only [Bool.false_eq_true, if_false] at ran
    simp only [ran, bind_tc_ok]
  · have correct : input.length = self.faces.length := shape
    simp [BoxTransfer.apply, correct, zeroed, branch]
    change (do
      let result ← BoxTransfer.apply_loop self.faces self.edges self.measures input true
        self.edges.len (buffer self.edges.len 0#i128) 0#usize
      ok (core.result.Result.Ok result)) = _
    simp only [if_true] at ran
    simp only [ran, bind_tc_ok]

private theorem actions_wrong_shape (self : BoxTransfer) (input : Slice I32) (transpose reserve : Bool)
    (invalid : input.length ≠ (sizeOfInput self transpose).val) :
    BoxTransfer.apply reserve self input transpose =
      ok (.Err (.Shape (sizeOfInput self transpose) (Slice.len input))) := by
  cases transpose
  · have wrong : input.length ≠ self.edges.length := invalid
    simp [BoxTransfer.apply, sizeOfInput, wrong]
  · have wrong : input.length ≠ self.faces.length := invalid
    simp [BoxTransfer.apply, sizeOfInput, wrong]

private theorem actions_allocation (self : BoxTransfer) (input : Slice I32) (transpose : Bool)
    (valid : input.length = (sizeOfInput self transpose).val) :
    BoxTransfer.apply false self input transpose = ok (.Err .Allocation) := by
  cases transpose
  · have correct : input.length = self.edges.length := valid
    simp [BoxTransfer.apply, correct, zeroed, branch, from_residual]
  · have correct : input.length = self.faces.length := valid
    simp [BoxTransfer.apply, correct, zeroed, branch, from_residual]

/-- A successful voltage action computes one signed contraction per face. -/
def VoltageRows (self : BoxTransfer) (input : Slice I32) : Prop :=
  ∃ out, BoxTransfer.voltage true self input = ok (.Ok out) ∧ out.length = self.faces.length ∧
    ∀ row : Nat, ∀ bound : row < out.val.length,
      out.val[row].val = ∑ column : Fin input.length,
        (numerator self.measures (atBox (alloc.vec.Vec.deref self.faces) row)
          (atBox (alloc.vec.Vec.deref self.edges) column.val) : Int) * input.val[column.val].val

theorem voltage_execution (self : BoxTransfer) (input : Slice I32)
    (registered : Registered self.measures (alloc.vec.Vec.deref self.faces) (alloc.vec.Vec.deref self.edges))
    (shape : input.length = self.edges.length) (capacity : input.length ≤ 2 ^ 18) :
    VoltageRows self input := by
  exact actions_run self input false _ shape (fun k within =>
    Max.RegisteredBoxTransfer.voltage_execution self.measures (alloc.vec.Vec.deref self.faces)
      (alloc.vec.Vec.deref self.edges) registered input shape capacity k within)

/-- A successful weak-load action computes the transpose contraction per field edge. -/
def WeakLoadColumns (self : BoxTransfer) (input : Slice I32) : Prop :=
  ∃ out, BoxTransfer.weak_load true self input = ok (.Ok out) ∧ out.length = self.edges.length ∧
    ∀ column : Nat, ∀ bound : column < out.val.length,
      out.val[column].val = ∑ row : Fin input.length,
        (numerator self.measures (atBox (alloc.vec.Vec.deref self.faces) row.val)
          (atBox (alloc.vec.Vec.deref self.edges) column) : Int) * input.val[row.val].val

theorem weak_load_execution (self : BoxTransfer) (input : Slice I32)
    (registered : Registered self.measures (alloc.vec.Vec.deref self.faces) (alloc.vec.Vec.deref self.edges))
    (shape : input.length = self.faces.length) (capacity : input.length ≤ 2 ^ 18) :
    WeakLoadColumns self input := by
  exact actions_run self input true _ shape (fun k within =>
    Max.RegisteredBoxTransfer.load_execution self.measures (alloc.vec.Vec.deref self.faces)
      (alloc.vec.Vec.deref self.edges) registered input shape capacity k within)

open Max.BoxTransferConstructor

/-- A returned transfer supplies the table bounds and both contraction capacities. -/
theorem actions_of_new (allocation : ConstructorAllocations) (x y z : AxisInput) (self : BoxTransfer)
    (built : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self)) :
    (∀ input : Slice I32, input.length = self.edges.length → VoltageRows self input) ∧
    (∀ input : Slice I32, input.length = self.faces.length → WeakLoadColumns self input) := by
  obtain ⟨registered, faceCapacity, edgeCapacity⟩ := new_success allocation x y z self built
  constructor
  · intro input shape
    exact voltage_execution self input registered shape (shape ▸ edgeCapacity)
  · intro input shape
    exact weak_load_execution self input registered shape (shape ▸ faceCapacity)

theorem voltage_refusals (self : BoxTransfer) (input : Slice I32) (reserve : Bool) :
    (input.length ≠ self.edges.length →
      BoxTransfer.voltage reserve self input = ok (.Err (.Shape (alloc.vec.Vec.len self.edges) (Slice.len input)))) ∧
    (input.length = self.edges.length → BoxTransfer.voltage false self input = ok (.Err .Allocation)) :=
  ⟨actions_wrong_shape self input false reserve, actions_allocation self input false⟩

theorem weak_load_refusals (self : BoxTransfer) (input : Slice I32) (reserve : Bool) :
    (input.length ≠ self.faces.length →
      BoxTransfer.weak_load reserve self input = ok (.Err (.Shape (alloc.vec.Vec.len self.faces) (Slice.len input)))) ∧
    (input.length = self.faces.length → BoxTransfer.weak_load false self input = ok (.Err .Allocation)) :=
  ⟨actions_wrong_shape self input true reserve, actions_allocation self input true⟩

end Max.BoxTransferActions

/-- info: 'Max.BoxTransferActions.actions_of_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferActions.actions_of_new
