import Navier.Stokes3MixedAppendCapture.Words
import Navier.Stokes3MixedAppendCapture.Prefix

/-! Exact append order and first refusal for one selected mode. -/

open Aeneas Aeneas.Std WP Result ControlFlow
open NavierStokes3MixedAppendCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3MixedAppendCapture

open NavierStokes3MixedScanCapture (word mode)

set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev Inputs := alloc.vec.Vec mixed.Input
abbrev Outputs := alloc.vec.Vec mixed.Output
abbrev OutputRecord := (Fin 3 → Int) × Option (I128 × U8)

def outputRecord (out : mixed.Output) : OutputRecord := (mode out.physical, out.word)

private instance (half : Frequency) (j : Fin 3 → Int) : Decidable (inBox half j) := by
  unfold inBox
  infer_instance

/-- Commit each nonzero shifted output until the first one falls outside the checked box. -/
noncomputable def applyShifts (half : Frequency) (rest : List (Fin 3 → Int)) :
    Bool × List OutputRecord :=
  match rest with
  | [] => (true, [])
  | l :: rest =>
      if l = 0 then applyShifts half rest
      else if inBox half l then
        let suffix := applyShifts half rest
        (suffix.1, (l, none) :: suffix.2)
      else (false, [])

def shiftList (j : Frequency) (shifts : Shifts) : List (Fin 3 → Int) :=
  (List.finRange 6).map fun i => shiftedMode j shifts i.val i.isLt

private theorem shiftList_drop {j : Frequency} {shifts : Shifts} {i : Nat} (hi : i < 6) :
    (shiftList j shifts).drop i =
      shiftedMode j shifts i hi :: (shiftList j shifts).drop (i + 1) := by
  have bound : i < (shiftList j shifts).length := by simpa [shiftList] using hi
  have element : (shiftList j shifts)[i] = shiftedMode j shifts i hi := by
    unfold shiftList
    rw [List.getElem_map]
    exact congrArg (fun f : Fin 6 => shiftedMode j shifts f.val f.isLt) (List.getElem_finRange _)
  rw [List.drop_eq_getElem_cons bound, element]

private theorem step_index (i : Usize) (hi : i.val < 6) :
    ∃ next, i + 1#usize = ok next ∧ next.val = i.val + 1 :=
  spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))

theorem append_outputs_returns (half : Frequency) (shifts : Shifts) (j : Frequency)
    (outputs : Outputs) (room : outputs.val.length + 6 ≤ Usize.max)
    (half0 : ∀ i, 0 ≤ mode half i) (inputCap : ∀ i, |mode j i| ≤ 2 ^ 12)
    (shiftCap : ∀ k i, |mode (word shifts k) i| ≤ 2^31) :
    mixed.append_input_loop half shifts j outputs 0#usize true ⦃ out =>
      let expected := applyShifts half (shiftList j shifts)
      out.2 = expected.1 ∧ out.1.val.map outputRecord = outputs.val.map outputRecord ++ expected.2 ⦄ := by
  let State := Outputs × Usize × Bool
  let all := shiftList j shifts
  let expected := applyShifts half all
  let unreached (s : State) := if s.2.2 then applyShifts half (all.drop s.2.1.val) else (false, [])
  unfold mixed.append_input_loop
  apply loop.spec_decr_nat (measure := fun s : State => 6 - s.2.1.val)
    (inv := fun s : State => s.2.1.val ≤ 6 ∧
      s.1.val.length ≤ outputs.val.length + s.2.1.val ∧
      expected.1 = (unreached s).1 ∧
      outputs.val.map outputRecord ++ expected.2 =
        s.1.val.map outputRecord ++ (unreached s).2)
  · rintro ⟨current, i, fits⟩ h
    obtain ⟨indexBound, lenBound, success, list⟩ := h
    change i.val ≤ 6 at indexBound
    change current.val.length ≤ outputs.val.length + i.val at lenBound
    change expected.1 = (unreached (current, i, fits)).1 at success
    change outputs.val.map outputRecord ++ expected.2 =
      current.val.map outputRecord ++ (unreached (current, i, fits)).2 at list
    by_cases more : i < 6#usize
    · have hi : i.val < 6 := more
      cases fits with
      | false =>
        simp only [mixed.append_input_loop.body, if_pos more, Bool.false_eq_true, if_false, spec_ok]
        exact ⟨success.symm, by simpa only [unreached, if_false, Bool.false_eq_true, List.append_nil] using list.symm⟩
      | true =>
        obtain ⟨l, shiftedCall, shiftedVal⟩ := spec_imp_exists (shifted_returns j shifts i hi inputCap shiftCap)
        have lEq : mode l = shiftedMode j shifts i.val hi := funext shiftedVal
        have tailEq : all.drop i.val = mode l :: all.drop (i.val + 1) := by
          rw [lEq]
          exact shiftList_drop hi
        obtain ⟨next, nextCall, nextVal⟩ := step_index i hi
        have decreasing : 6 - next.val < 6 - i.val := by omega
        simp only [mixed.append_input_loop.body, if_pos more, if_true, shiftedCall, bind_tc_ok, nonzero_returns]
        by_cases zero : mode l = 0
        · have isZero : ¬ decide (mode l ≠ 0) = true := by simp [zero]
          rw [if_neg isZero]
          simp only [bind_tc_ok, nextCall]
          change (next.val ≤ 6 ∧ current.val.length ≤ outputs.val.length + next.val ∧
            expected.1 = (unreached (current, next, true)).1 ∧
            outputs.val.map outputRecord ++ expected.2 =
              current.val.map outputRecord ++ (unreached (current, next, true)).2) ∧ _
          refine ⟨⟨by omega, by omega, ?_, ?_⟩, decreasing⟩
          · simpa only [unreached, if_true, tailEq, applyShifts, if_pos zero, nextVal] using success
          · simpa only [unreached, if_true, tailEq, applyShifts, if_pos zero, nextVal] using list
        · obtain ⟨fitsBox, boxCall, fitsIff⟩ := spec_imp_exists (in_box_returns l half half0)
          rw [if_pos (decide_eq_true zero)]
          simp only [boxCall, bind_tc_ok]
          cases fitsBox with
          | false =>
            have outside : ¬ inBox half (mode l) := fun box => Bool.noConfusion (fitsIff.mpr box)
            simp only [Bool.false_eq_true, if_false, bind_tc_ok, nextCall]
            change (next.val ≤ 6 ∧ current.val.length ≤ outputs.val.length + next.val ∧
              expected.1 = (unreached (current, next, false)).1 ∧
              outputs.val.map outputRecord ++ expected.2 =
                current.val.map outputRecord ++ (unreached (current, next, false)).2) ∧ _
            refine ⟨⟨by omega, by omega, ?_, ?_⟩, decreasing⟩
            · simpa only [unreached, if_true, tailEq, applyShifts, if_neg zero, if_neg outside,
                Bool.false_eq_true, if_false] using success
            · simpa only [unreached, if_true, tailEq, applyShifts, if_neg zero, if_neg outside,
                Bool.false_eq_true, if_false] using list
          | true =>
            have box := fitsIff.mp rfl
            let record : mixed.Output := ⟨l, none⟩
            have pushRoom : current.val.length < Usize.max := by omega
            obtain ⟨grown, pushCall, grownVal⟩ := spec_imp_exists (alloc.vec.Vec.push_spec current record pushRoom)
            have grownCount : grown.val.length = current.val.length + 1 := by simp [grownVal]
            simp only [if_true, show current.push {physical := l, word := none} = ok grown from pushCall,
              bind_tc_ok, nextCall]
            change (next.val ≤ 6 ∧ grown.val.length ≤ outputs.val.length + next.val ∧
              expected.1 = (unreached (grown, next, true)).1 ∧
              outputs.val.map outputRecord ++ expected.2 =
                grown.val.map outputRecord ++ (unreached (grown, next, true)).2) ∧ _
            refine ⟨⟨by omega, by omega, ?_, ?_⟩, decreasing⟩
            · simpa only [unreached, if_true, tailEq, applyShifts, if_neg zero, if_pos box, nextVal] using success
            · simpa only [unreached, if_true, tailEq, applyShifts, if_neg zero, if_pos box, nextVal,
                grownVal, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append,
                record, outputRecord] using list
    · have boundary : i.val = 6 := by change ¬ i.val < 6 at more; omega
      have empty : all.drop i.val = [] := by simp [boundary, all, shiftList]
      simp only [mixed.append_input_loop.body, if_neg more, spec_ok]
      cases fits <;> simp [unreached, empty, applyShifts] at success list
      · exact ⟨success.symm, list.symm⟩
      · exact ⟨success.symm, list.symm⟩
  · simp [unreached, expected]


private theorem usize_room : (12294 : Nat) < Usize.max := by scalar_tac

def inputRecord (input : mixed.Input) : (Fin 3 → Int) × Int :=
  (mode input.physical, input.inverse_weight.val)

/-- A missing prefix root skips. A full input buffer refuses before any change. Otherwise
the true weighted input is appended along with the signed output prefix up to the first refusal. -/
theorem append_input_returns (frame : kernel.Frame) (piLo : I128) (shifts : Shifts) (j : Frequency)
    (inputs : Inputs) (outputs : Outputs)
    (inputCount : inputs.val.length ≤ 2048) (outputCount : outputs.val.length ≤ 12288)
    (half0 : ∀ i, 0 ≤ mode frame.half i) (shiftCap : ∀ k i, |mode (word shifts k) i| ≤ 2^31)
    (inputCap : ∀ i, |mode j i| ≤ 2^12) (root : Option I128)
    (prefixCall : mixed.mixed_input_root frame piLo j = ok root)
    (rootRange : ∀ r, root = some r → 0 ≤ r.val ∧ r.val < 2^53)
    (p0 : 0 < frame.period.val) (decay0 : 0 ≤ frame.decay.val) :
    mixed.append_input frame piLo shifts j inputs outputs ⦃ out =>
      match root with
      | none => out = (true, inputs, outputs)
      | some r =>
        if inputs.val.length = 2048 then out = (false, inputs, outputs)
        else
          let expected := applyShifts frame.half (shiftList j shifts)
          out.1 = expected.1 ∧
          out.2.1.val.map inputRecord = inputs.val.map inputRecord ++
            [(mode j, NavierStokes3RowWeightProof.weightWord frame.period.val frame.decay.val r.val)] ∧
          out.2.2.val.map outputRecord = outputs.val.map outputRecord ++ expected.2 ⦄ := by
  simp only [mixed.append_input, prefixCall, bind_tc_ok]
  cases root with
  | none => rw [spec_ok]
  | some r =>
    have count_eq : alloc.vec.Vec.len inputs = mixed.MAX_INPUTS ↔ inputs.val.length = 2048 := by
      unfold mixed.MAX_INPUTS
      exact ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
    by_cases full : inputs.val.length = 2048
    · simp only [if_pos full, if_pos (count_eq.mpr full), spec_ok]
    · have pushRoom : inputs.val.length < Usize.max := by have := usize_room; omega
      have room : outputs.val.length + 6 ≤ Usize.max := by have := usize_room; omega
      obtain ⟨weight, weightCall, weightVal, _, _⟩ := spec_imp_exists
        (NavierStokes3RowWeightProof.weight_from_root_exact r frame.period frame.decay p0 decay0
          (rootRange r rfl).1 (rootRange r rfl).2)
      have nativeWeight : kernel.weight_from_root r frame.period frame.decay = ok weight :=
        weight_same ▸ weightCall
      let entry : mixed.Input := ⟨j, weight⟩
      obtain ⟨grown, grownCall, grownVal⟩ := spec_imp_exists (alloc.vec.Vec.push_spec inputs entry pushRoom)
      obtain ⟨out, outCall, outFits, outVal⟩ := spec_imp_exists
        (append_outputs_returns frame.half shifts j outputs room half0 inputCap shiftCap)
      rcases out with ⟨after, fits⟩
      simp only [if_neg full, if_neg (mt count_eq.mp full), nativeWeight, bind_tc_ok,
        show inputs.push {physical := j, inverse_weight := weight} = ok grown from grownCall,
        outCall]
      exact ⟨outFits, by rw [grownVal, List.map_append]; simp [entry, inputRecord, weightVal], outVal⟩

end NavierStokes3MixedAppendCapture

/-- info: 'NavierStokes3MixedAppendCapture.append_outputs_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedAppendCapture.append_outputs_returns

/-- info: 'NavierStokes3MixedAppendCapture.append_input_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedAppendCapture.append_input_returns
