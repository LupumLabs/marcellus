import Navier.FreeSurfaceResponseResidualSource.OwnerAdmission

/-! The source input builder retains the first seven actual owner words and
constructs its common scale. Capacity is permitted; no precomputed magnitude,
inventory, or successful-if-fit assumption replaces the emitted calls. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Square Navier.SourceProofs.Accumulation

namespace Navier.FreeSurfaceResponseResidualSource.OwnerInputs

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual
abbrev Receipt := free_surface.response.Receipt
abbrev Register := NavierArithmeticSource.reference.Register

def slot (values : Array (Register 4#usize) 8#usize) (index : Fin 8) : Register 4#usize :=
  OwnerWords.arrayAt values ⟨index.val, index.isLt⟩

def Stored (receipt : Receipt) (bits : U32) (values : Array (Register 4#usize) 8#usize)
    (count : Nat) : Prop :=
  ∀ index : Fin 7, index.val < count → ∃ integer,
    scaled_small (OriginalWords.originalWord receipt ⟨index.val, by have := index.isLt; omega⟩) bits =
      ok (.Ok integer) ∧ slot values ⟨index.val, by have := index.isLt; omega⟩ = integer.magnitude

def Meaning (receipt : Receipt) (bits : U32)
    (returned : core.result.Result assembly.Inputs arithmetic.Capacity) : Prop :=
  match returned with
  | .Err _ => True
  | .Ok output => output.fractional_bits = bits ∧ Stored receipt bits output.values 7 ∧
      denote (slot output.values 7) = 2^bits.val

private theorem slot_set (values : Array (Register 4#usize) 8#usize) (updated : Usize)
    (value : Register 4#usize) (index : Fin 8) :
    slot (values.set updated value) index =
      if updated.val = index.val then value else slot values index := by
  by_cases same : updated.val = index.val
  · rw [if_pos same]
    exact Array.getElem_Nat_set_eq values updated index.val value (by simp) same
  · rw [if_neg same]
    exact Array.getElem_Nat_set_ne values updated index.val value (by simp) same

private def scale (bits : U32) : Result (Register 4#usize) := do
  let offset ← bits % 64#u32
  let converted ← lift (UScalar.cast .Usize bits)
  let index ← converted / 64#usize
  let word ← 1#u64 <<< offset
  let words ← Array.update (Array.repeat 4#usize 0#u64) index word
  reference.Register.from_limbs words

private theorem one_limb_value (index : Usize) (word : U64) (inside : index.val < 4) :
    value ((Array.repeat 4#usize 0#u64).set index word).val 4 = word.val * radix^index.val := by
  have updated := value_set_weight (Array.repeat 4#usize 0#u64) index word 4 inside (by decide)
  have zero : (Array.repeat 4#usize 0#u64).val[index.val]! = 0#u64 := by
    simp only [Array.repeat_val, show (4#usize : Usize).val = 4 from rfl,
      List.getElem!_replicate _ inside]
  have initial := Navier.SourceProofs.Tolerance.value_repeat_zero (N := 4#usize) 4 (by decide)
  simpa only [zero, show (0#u64 : U64).val = 0 from rfl, zero_mul, add_zero,
    initial, zero_add] using updated

theorem scale_spec (bits : U32) (bound : bits.val < 256) :
    scale bits ⦃ output => denote output = 2^bits.val ⦄ := by
  obtain ⟨offset, remainder, offset_value⟩ := spec_imp_exists
    (U32.rem_spec bits (y := 64#u32) (by decide))
  have converted : (UScalar.cast .Usize bits).val = bits.val := by
    have conversion := UScalar.cast_inBounds_spec .Usize bits (by scalar_tac)
    simpa only [lift, spec_ok] using conversion
  obtain ⟨index, divided, index_value⟩ := spec_imp_exists
    (Usize.div_spec (UScalar.cast .Usize bits) (y := 64#usize) (by decide))
  have offset_eq : offset.val = bits.val % 64 := by scalar_tac
  have index_eq : index.val = bits.val / 64 := by scalar_tac
  have offset_small : offset.val < 64 := by omega
  have index_small : index.val < 4 := by omega
  obtain ⟨word, shifted, word_value, _⟩ := spec_imp_exists
    (U64.ShiftLeft_spec 1#u64 offset offset_small)
  have power_small : (2 : Nat)^offset.val < 2^64 := Nat.pow_lt_pow_right (by decide) offset_small
  have word_eq : word.val = 2^offset.val := by
    have equation : word.val = 2^offset.val % 2^64 := by
      simpa [Nat.shiftLeft_eq, U64.size, U64.numBits] using word_value
    simpa only [Nat.mod_eq_of_lt power_small] using equation
  obtain ⟨updated, update_call, same⟩ := spec_imp_exists
    (Array.update_spec (Array.repeat 4#usize 0#u64) index word (by exact index_small))
  subst updated
  unfold scale
  simp only [remainder, bind_tc_ok, lift, divided, shifted, update_call,
    reference.Register.from_limbs, spec_ok]
  change value ((Array.repeat 4#usize 0#u64).set index word).val 4 = _
  rw [one_limb_value index word index_small, word_eq, radix, ← pow_mul, ← pow_add]
  congr 1
  omega

private def finish (bits : U32) (values : Array (Register 4#usize) 8#usize) :
    Result (core.result.Result assembly.Inputs arithmetic.Capacity) := do
  let scale ← scale bits
  let values ← Array.update values 7#usize scale
  ok (.Ok ⟨values, bits⟩)

private theorem finish_spec (receipt : Receipt) (bits : U32)
    (values : Array (Register 4#usize) 8#usize) (bound : bits.val < 256)
    (stored : Stored receipt bits values 7) :
    finish bits values ⦃ returned => Meaning receipt bits returned ⦄ := by
  obtain ⟨scale, scale_call, scale_value⟩ := spec_imp_exists (scale_spec bits bound)
  obtain ⟨updated, update_call, same⟩ := spec_imp_exists
    (Array.update_spec values 7#usize scale (by scalar_tac))
  subst updated
  rw [finish, scale_call, bind_tc_ok, update_call, bind_tc_ok, spec_ok]
  refine ⟨rfl, ?_, ?_⟩
  · intro index before
    obtain ⟨integer, called, retained⟩ := stored index before
    refine ⟨integer, called, ?_⟩
    rw [slot_set, if_neg (by have := index.isLt; change ¬7 = index.val; omega)]
    exact retained
  · rw [slot_set, if_pos (by decide : (7#usize : Usize).val = (7 : Fin 8).val)]
    exact scale_value

theorem inputs_loop_spec (receipt : Receipt) (bits : U32)
    (values : Array (Register 4#usize) 8#usize) (start : Usize)
    (bound : bits.val < 256) (inside : start.val ≤ 7)
    (stored : Stored receipt bits values start.val) :
    inputs_loop receipt bits values start ⦃ returned => Meaning receipt bits returned ⦄ := by
  unfold inputs_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 7-index.val)
    (inv := fun (words, index) => index.val ≤ 7 ∧ Stored receipt bits words index.val)
    (post := fun returned => Meaning receipt bits returned)
    (body := fun (words, index) => inputs_loop.body receipt bits words index)
    (x := (values, start))
  · rintro ⟨words, index⟩ ⟨within, retainedPrefix⟩
    dsimp only
    by_cases active : index.val < 7
    · have guard : index < 7#usize := by scalar_tac
      have owner_inside : index.val < 352 := by omega
      have selected := OriginalWords.owner_successful receipt index owner_inside
      obtain ⟨returned, scaled_call, _⟩ := spec_imp_exists
        (WordAdmission.scaled_small_spec
          (OriginalWords.originalWord receipt ⟨index.val, owner_inside⟩) bits bound)
      simp only [inputs_loop.body, if_pos guard, selected, bind_tc_ok]
      rw [scaled_call, bind_tc_ok]
      cases returned with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          spec_ok, Meaning]
      | Ok integer =>
        obtain ⟨updated, update_call, same⟩ := spec_imp_exists
          (Array.update_spec words index integer.magnitude (by scalar_tac))
        subst updated
        obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have next_eq : next.val = index.val+1 := by scalar_tac
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          update_call, advanced, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro requested before
        by_cases same_index : index.val = requested.val
        · refine ⟨integer, ?_, ?_⟩
          · have equal : (⟨requested.val, by have := requested.isLt; omega⟩ : Fin 352) =
                ⟨index.val, owner_inside⟩ := Fin.ext same_index.symm
            simpa only [equal] using scaled_call
          · simp only [slot_set, if_pos same_index]
        · obtain ⟨prior, prior_call, retained⟩ := retainedPrefix requested (by omega)
          exact ⟨prior, prior_call, by simpa only [slot_set, if_neg same_index] using retained⟩
    · have guard : ¬index < 7#usize := by scalar_tac
      have last : index.val = 7 := by omega
      have body : inputs_loop.body receipt bits words index = (do
          let returned ← finish bits words
          ok (ControlFlow.done returned)) := by
        simp only [inputs_loop.body, if_neg guard, finish, scale, bind_assoc, bind_tc_ok]
      obtain ⟨returned, finished, correct⟩ := spec_imp_exists
        (finish_spec receipt bits words bound (by simpa only [last] using retainedPrefix))
      rw [body, finished, bind_tc_ok, spec_ok]
      exact correct
  · exact ⟨inside, stored⟩

theorem inputs_spec (receipt : Receipt) (bits : U32) (bound : bits.val < 256) :
    inputs receipt bits ⦃ returned => Meaning receipt bits returned ⦄ := by
  unfold inputs
  apply inputs_loop_spec receipt bits _ 0#usize bound (by decide)
  intro index before
  change index.val < 0 at before
  omega

theorem inputs_successful (receipt : Receipt) (bits : U32) (bound : bits.val < 256)
    (output : assembly.Inputs) (called : inputs receipt bits = ok (.Ok output)) :
    output.fractional_bits = bits ∧ Stored receipt bits output.values 7 ∧
      denote (slot output.values 7) = 2^bits.val := by
  have correct := inputs_spec receipt bits bound
  simpa only [called, spec_ok, Meaning] using correct

theorem stored_word (receipt : Receipt) (bits : U32) (bound : bits.val < 256)
    (values : Array (Register 4#usize) 8#usize) (stored : Stored receipt bits values 7)
    (index : Fin 7) :
    ∃ integer, slot values ⟨index.val, by have := index.isLt; omega⟩ = integer.magnitude ∧
      Navier.SourceProofs.Word.exponent
        (OriginalWords.originalWord receipt ⟨index.val, by have := index.isLt; omega⟩) < 2047 ∧
      (SignedArithmetic.denote integer : ℚ) / (2 : ℚ)^bits.val =
        Navier.FreeSurfaceResponse.ResidualWords.rationalWord
          (OriginalWords.originalWord receipt ⟨index.val, by have := index.isLt; omega⟩).val ∧
      WordAdmission.Normalized integer := by
  obtain ⟨integer, called, retained⟩ := stored index index.isLt
  have exact_value := WordAdmission.scaled_small_successful _ bits bound integer called
  exact ⟨integer, retained, exact_value⟩

end
end Navier.FreeSurfaceResponseResidualSource.OwnerInputs
