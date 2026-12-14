import Max.BackwardEuler.BackwardEulerWordCaptureDecode

/-! # Packed numerator buffers and the captured range reads -/

namespace Max.BackwardEulerWordCapture

open Aeneas Aeneas.Std Result
open MaxBackwardEulerWordSource.euler_word
open Max.SwitchedQuadraticReadCapture (bind_ok_iff index_of_ok usize_add_of_ok usize_mul_of_ok)
open scoped NNReal

set_option autoImplicit false

abbrev dimension (w : Word) : ℕ := w.initial.numerators.val.length

/-- The consecutive block of `width` signed numerators at step `k`. -/
def packedBlock (a : Slice I64) (width k : ℕ) : Slice I64 :=
  ⟨(a.val.drop (k*width)).take width, by
    have bound := a.property
    have short := List.length_take_le' width (a.val.drop (k*width))
    rw [List.length_drop] at short
    omega⟩

theorem packedBlock_length {a : Slice I64} {width k count : ℕ}
    (shape : a.val.length = count*width) (index : k < count) :
    (packedBlock a width k).val.length = width := by
  apply List.length_take_of_le
  rw [List.length_drop, shape]
  have fits := Nat.mul_le_mul_right width index
  rw [Nat.succ_mul] at fits
  omega

theorem packedBlock_numerator (a : Slice I64) (width k j : ℕ) (hj : j < width) :
    numerator (packedBlock a width k) j = numerator a (k*width+j) := by
  simp [packedBlock, numerator, List.getElem?_take_of_lt hj, List.getElem?_drop]

def endpointAt (w : Word) (k : ℕ) (denominator : U32) : State :=
  ⟨packedBlock w.endpoints (dimension w) k, denominator⟩

/-- A step takes both rational denominators and its duration from the same
header. Its two numerator blocks have widths `n*n` and `n`. -/
def stepAt (w : Word) (k : Fin w.steps.val.length) : Step :=
  let h := w.steps.val[k.val]
  let n := dimension w
  ⟨⟨packedBlock w.generators (n*n) k.val, h.generator_denominator⟩, h.duration,
    endpointAt w k.val h.next_denominator⟩

def stateAt (w : Word) : ℕ → State
  | 0 => w.initial
  | k+1 => (w.steps.val[k]?).elim w.initial (fun h => endpointAt w k h.next_denominator)

theorem stateAt_succ (w : Word) (k : Fin w.steps.val.length) :
    stateAt w (k.val+1) = (stepAt w k).next := by
  simp [stateAt, stepAt]

def submittedSteps (w : Word) : List Step := List.ofFn (stepAt w)

noncomputable def decodeWord (w : Word) : List (LossMatrix (dimension w) × ℝ≥0) :=
  (submittedSteps w).map (decodeStep (dimension w))

/-- The certified matrix at a step uses the submitted flat row-major address
and that step's generator denominator. -/
theorem stepAt_generator_entry (w : Word) (k : Fin w.steps.val.length) (i j : Fin (dimension w)) :
    decodeGenerator (dimension w) (stepAt w k).generator i j =
      (numerator w.generators (k.val*(dimension w*dimension w) + (i.val*dimension w+j.val)) : ℝ) /
        w.steps.val[k.val].generator_denominator.val := by
  change (numerator (packedBlock w.generators _ k.val) (i.val*dimension w+j.val) : ℝ) / _ = _
  have bound := Nat.mul_le_mul_right (dimension w) i.isLt
  rw [Nat.succ_mul] at bound
  have hj := j.isLt
  rw [packedBlock_numerator _ _ _ _ (by omega)]
  rfl

theorem stepAt_state_entry (w : Word) (k : Fin w.steps.val.length) (i : Fin (dimension w)) :
    (decodeState (dimension w) (stepAt w k).next).ofLp i =
      (numerator w.endpoints (k.val*dimension w+i.val) : ℝ) / w.steps.val[k.val].next_denominator.val := by
  change (numerator (packedBlock w.endpoints _ k.val) i.val : ℝ) / _ = _
  rw [packedBlock_numerator _ _ _ _ i.isLt]
  rfl

private theorem block_of_range {a result : Slice I64} {start stop : Usize} {width k : ℕ}
    (hs : start.val = k*width) (he : stop.val = start.val+width)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice I64) a
      {start, «end» := stop} = ok result) : result = packedBlock a width k := by
  rw [Slice.index_SliceIndexRangeUsizeSliceInst, core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · cases h
    apply Subtype.ext
    simp [packedBlock, List.slice, he, hs]
  · cases h

theorem endpoint_of_ok {w : Word} {n k : Usize} {d : U32} {result : State}
    (hn : n.val = dimension w) (h : endpoint w n k d = ok result) :
    result = endpointAt w k.val d := by
  simp only [endpoint, bind_ok_iff] at h
  obtain ⟨start, hs, stop, he, a, ha, h⟩ := h
  cases h
  have data := block_of_range (width := dimension w) (k := k.val) (by simpa [hn] using usize_mul_of_ok hs)
    (by simpa [hn] using usize_add_of_ok he) ha
  rw [data]
  rfl

theorem state_after_of_ok {w : Word} {n count : Usize} {result : State}
    (hn : n.val = dimension w) (h : state_after w n count = ok result) :
    result = stateAt w count.val := by
  unfold state_after at h
  split at h
  · rename_i zero
    cases h
    rw [zero]
    rfl
  · simp only [bind_ok_iff] at h
    obtain ⟨k, hk, header, hh, h⟩ := h
    have spec := UScalar.sub_equiv count 1#usize
    rw [hk] at spec
    have count_eq : count.val = k.val + 1 := spec.2.1
    rw [count_eq, stateAt, index_of_ok hh]
    exact endpoint_of_ok hn h

/-- A passing index check used the exact packed step and the preceding state. -/
theorem check_step_of_check_at {w : Word} {n width k : Usize} (hn : n.val = dimension w)
    (hw : width.val = dimension w * dimension w) (hk : k.val < w.steps.val.length)
    (h : check_at w n width k = ok (.Ok ())) :
    check_step (stateAt w k.val) (stepAt w ⟨k.val, hk⟩) k = ok (.Ok ()) := by
  simp only [check_at, bind_ok_iff] at h
  obtain ⟨x, hx, header, hh, start, hs, stop, he, a, ha, y, hy, h⟩ := h
  have header_eq : header = w.steps.val[k.val] := by
    simpa only [List.getElem?_eq_getElem hk, Option.some.injEq, eq_comm] using index_of_ok hh
  have data := block_of_range (width := dimension w * dimension w) (k := k.val)
    (by simpa [hw] using usize_mul_of_ok hs)
    (by simpa [hw] using usize_add_of_ok he) ha
  rw [state_after_of_ok hn hx, data, endpoint_of_ok hn hy, header_eq] at h
  exact h

end Max.BackwardEulerWordCapture
