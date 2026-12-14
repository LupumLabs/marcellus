import Navier.Stokes3ProblemIdNaturalCapture.Funs
import Navier.Stokes3ProblemIdNaturalCapture.Bytes
import Navier.Stokes3ProblemIdSliceCapture.Source

/-! The actual high-zero trim and borrowed ordered magnitude writes. -/

namespace Navier.Stokes3ProblemIdNaturalCapture

open Aeneas Aeneas.Std Result WP
open NavierStokes3ProblemIdNaturalCapture.cartesian.stokes3.certificate.identity (Encoder)
open Navier.Stokes3ProblemIdSliceCapture (SliceResult Written)
open Navier.Stokes3ProblemIdByteCapture (byte_refused byte_returns)

set_option autoImplicit false
set_option maxHeartbeats 2600000

private theorem byte_shared {N : Usize} (current : Encoder N) (word : U8) :
    Encoder.byte current word =
      NavierStokes3ProblemIdByteCapture.cartesian.stokes3.certificate.identity.Encoder.byte current word := rfl

private theorem read_byte (limbs : Slice U64) (offset : Usize) (inside : offset.val < 8 * limbs.val.length) :
    ∃ (index : Usize) (word : U64) (rest shift : Usize) (shifted : U64),
      offset / 8#usize = ok index ∧ Slice.index_usize limbs index = ok word ∧
      offset % 8#usize = ok rest ∧ 8#usize * rest = ok shift ∧ word >>> shift = ok shifted ∧
      UScalar.cast .U8 shifted = selectedByte limbs offset.val ∧
      (shifted &&& 255#u64).val = (selectedByte limbs offset.val).val := by
  obtain ⟨index, indexed, indexValue⟩ := spec_imp_exists (Usize.div_spec offset (y := 8#usize) (by decide))
  obtain ⟨rest, modulo, restValue⟩ := spec_imp_exists (Usize.rem_spec offset (y := 8#usize) (by decide))
  change index.val = offset.val / 8 at indexValue
  change rest.val = offset.val % 8 at restValue
  have inLimbs : index.val < limbs.val.length := by omega
  obtain ⟨word, read, wordValue⟩ := spec_imp_exists (Slice.index_usize_spec limbs index inLimbs)
  have chosen : word = limbs.val[offset.val / 8]! := by
    rw [← indexValue, getElem!_pos limbs.val index.val inLimbs]
    exact wordValue
  have mulFits : (8#usize).val * rest.val ≤ Usize.max := by scalar_tac
  obtain ⟨shift, scaled, shiftValue⟩ := spec_imp_exists (Usize.mul_spec (x := 8#usize) (y := rest) mulFits)
  change shift.val = 8 * rest.val at shiftValue
  have safeShift : shift.val < 64 := by omega
  obtain ⟨shifted, shiftedCall, shiftedWord, _⟩ := spec_imp_exists (U64.ShiftRight_spec word shift safeShift)
  have shiftValue' : shifted.val = (limbs.val[offset.val / 8]!).val / 256 ^ (offset.val % 8) := by
    rw [shiftedWord, chosen, shiftValue, restValue, Nat.shiftRight_eq_div_pow, pow_mul]
    rfl
  refine ⟨index, word, rest, shift, shifted, indexed, read, modulo, scaled, shiftedCall, ?_, ?_⟩
  · apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, shiftValue', selected_byte_val]
    rfl
  · have mask : (shifted &&& 255#u64).val = shifted.val % 256 := by
      exact Nat.and_two_pow_sub_one_eq_mod shifted.val 8
    rw [mask, shiftValue', selected_byte_val]

private theorem prev_count (count : Usize) (nonzero : count ≠ 0#usize) :
    ∃ previous, count - 1#usize = ok previous ∧ count.val = previous.val + 1 := by
  have positive : 0 < count.val := by scalar_tac
  obtain ⟨previous, called, exactLength⟩ := spec_imp_exists (Usize.sub_spec (x := count) (y := 1#usize) (by scalar_tac))
  exact ⟨previous, called, by scalar_tac⟩

theorem trim_loop_spec (limbs : Slice U64) (initial : Usize) (inside : initial.val ≤ 8 * limbs.val.length) :
    Encoder.natural_loop0 limbs initial ⦃ count => count.val ≤ initial.val ∧
      descending limbs count.val = (descending limbs initial.val).dropWhile (· == 0#u8) ⦄ := by
  unfold Encoder.natural_loop0
  apply loop.spec_decr_nat
    (measure := fun count => count.val)
    (inv := fun count => count.val ≤ initial.val ∧
      (descending limbs count.val).dropWhile (· == 0#u8) = (descending limbs initial.val).dropWhile (· == 0#u8))
    (post := fun count => count.val ≤ initial.val ∧
      descending limbs count.val = (descending limbs initial.val).dropWhile (· == 0#u8))
    (body := Encoder.natural_loop0.body limbs) (x := initial)
  · intro count invariant
    obtain ⟨bound, same⟩ := invariant
    by_cases empty : count = 0#usize
    · have body : Encoder.natural_loop0.body limbs count = ok (.done count) := by
        simp only [Encoder.natural_loop0.body, empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      simp only [body, spec_ok]
      refine ⟨bound, ?_⟩
      rw [empty] at same ⊢
      exact same
    · have nonempty : (count != 0#usize) = true := by simp [empty]
      obtain ⟨previous, decremented, nextLength⟩ := prev_count count empty
      obtain ⟨index, word, rest, shift, shifted, indexed, read, modulo, scaled, shiftedCall, _, mask⟩ :=
        read_byte limbs previous (by omega)
      by_cases zero : selectedByte limbs previous.val = 0#u8
      · have isZero : (shifted &&& 255#u64) = 0#u64 := by
          apply UScalar.eq_of_val_eq
          rw [mask, zero]
          rfl
        have body : Encoder.natural_loop0.body limbs count = ok (.cont previous) := by
          simp! only [Encoder.natural_loop0.body, nonempty, ↓reduceIte, decremented, indexed, read,
            modulo, scaled, shiftedCall, bind_tc_ok, lift, isZero]
        simp only [body, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [nextLength, descending, List.dropWhile_cons_of_pos (by simp [zero])] at same
        exact same
      · have nonzero : (shifted &&& 255#u64) ≠ 0#u64 := by
          intro equal
          apply zero
          apply UScalar.eq_of_val_eq
          rw [← mask, equal]
          rfl
        have body : Encoder.natural_loop0.body limbs count = ok (.done count) := by
          simp! only [Encoder.natural_loop0.body, nonempty, ↓reduceIte, decremented, indexed, read,
            modulo, scaled, shiftedCall, bind_tc_ok, lift, if_neg nonzero]
        simp only [body, spec_ok]
        refine ⟨bound, ?_⟩
        have retained : (descending limbs count.val).dropWhile (· == 0#u8) = descending limbs count.val := by
          rw [nextLength, descending, List.dropWhile_cons_of_neg (by simp [zero])]
        exact retained.symm.trans same
  · exact ⟨le_rfl, rfl⟩

theorem write_loop_spec {N : Usize} (initial : Encoder N) (limbs : Slice U64) (start : Usize)
    (payload : Slice U8) (bytes : payload.val = descending limbs start.val) (inside : start.val ≤ 8 * limbs.val.length) :
    Encoder.natural_loop1 initial limbs start ⦃ output => SliceResult initial payload output ⦄ := by
  have payloadLength : payload.val.length = start.val := by rw [bytes, descending_length]
  unfold Encoder.natural_loop1
  apply loop.spec_decr_nat
    (measure := fun (_, remaining) => remaining.val)
    (inv := fun (current, remaining) => remaining.val ≤ start.val ∧
      start.val - remaining.val ≤ N.val - initial.len.val ∧ Written initial payload (start.val - remaining.val) current)
    (post := SliceResult initial payload)
    (body := fun (current, remaining) => Encoder.natural_loop1.body limbs current remaining) (x := (initial, start))
  · rintro ⟨current, remaining⟩ ⟨bound, fits, written⟩
    change remaining.val ≤ start.val at bound
    change start.val - remaining.val ≤ N.val - initial.len.val at fits
    change Written initial payload (start.val - remaining.val) current at written
    by_cases empty : remaining = 0#usize
    · have body : Encoder.natural_loop1.body limbs current remaining = ok (.done (.Ok (), current)) := by
        simp only [Encoder.natural_loop1.body, empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      simp only [body, spec_ok]
      have finished : start.val - remaining.val = payload.val.length := by
        rw [payloadLength, empty, show (0#usize).val = 0 from rfl, Nat.sub_zero]
      rw [finished] at fits written
      change Written initial payload (min payload.val.length (N.val - initial.len.val)) current ∧ _
      rw [Nat.min_eq_left fits]
      exact ⟨written, fits⟩
    · have nonempty : (remaining != 0#usize) = true := by simp [empty]
      obtain ⟨previous, decremented, nextLength⟩ := prev_count remaining empty
      obtain ⟨index, word, rest, shift, shifted, indexed, read, modulo, scaled, shiftedCall, castByte, _⟩ :=
        read_byte limbs previous (by omega)
      have active : start.val - remaining.val < payload.val.length := by omega
      have nextByte : payload.val[start.val - remaining.val] = selectedByte limbs previous.val := by
        have drop : payload.val.drop (start.val - remaining.val) = descending limbs remaining.val := by
          rw [bytes, descending_drop, show start.val - (start.val - remaining.val) = remaining.val by omega]
        have head : descending limbs remaining.val = selectedByte limbs previous.val :: descending limbs previous.val := by
          rw [nextLength, descending]
        rw [head, List.drop_eq_getElem_cons active] at drop
        exact (List.cons.inj drop).1
      by_cases room : current.len.val < N.val
      · obtain ⟨after, call, nextLen, nextFits, _, _⟩ := byte_returns current payload.val[start.val - remaining.val] room
        have called : Encoder.byte current (UScalar.cast .U8 shifted) = ok (.Ok (), after) := by
          rw [byte_shared, castByte, ← nextByte, call]
        have body : Encoder.natural_loop1.body limbs current remaining = ok (.cont (after, previous)) := by
          simp! only [Encoder.natural_loop1.body, nonempty, ↓reduceIte, decremented, indexed, read, modulo,
            scaled, shiftedCall, bind_tc_ok, lift, called, core.result.Result.Insts.CoreOpsTry.branch]
        simp only [body, spec_ok]
        have exactLength := written.length
        have next : start.val - previous.val = (start.val - remaining.val) + 1 := by omega
        have advanced := written.advance active call
        rw [← next] at advanced
        exact ⟨⟨by omega, by omega, advanced⟩, by omega⟩
      · have called : Encoder.byte current (UScalar.cast .U8 shifted) = ok (.Err (), current) := by
          rw [byte_shared, byte_refused current _ (by omega)]
        have body : Encoder.natural_loop1.body limbs current remaining = ok (.done (.Err (), current)) := by
          simp! only [Encoder.natural_loop1.body, nonempty, ↓reduceIte, decremented, indexed, read, modulo,
            scaled, shiftedCall, bind_tc_ok, lift, called, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame, core.convert.FromSame.from]
        simp only [body, spec_ok]
        have exactLength := written.length
        have full : start.val - remaining.val = N.val - initial.len.val := by omega
        have excess : N.val - initial.len.val < payload.val.length := by omega
        change Written initial payload (min payload.val.length (N.val - initial.len.val)) current ∧ _
        rw [Nat.min_eq_right excess.le, ← full]
        exact ⟨written, active⟩
  · refine ⟨le_rfl, ?_, ?_⟩
    · simp only [Nat.sub_self, Nat.zero_le]
    · simpa only [Nat.sub_self] using Written.start initial payload

end Navier.Stokes3ProblemIdNaturalCapture

/-- info: 'Navier.Stokes3ProblemIdNaturalCapture.trim_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdNaturalCapture.trim_loop_spec

/-- info: 'Navier.Stokes3ProblemIdNaturalCapture.write_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdNaturalCapture.write_loop_spec
