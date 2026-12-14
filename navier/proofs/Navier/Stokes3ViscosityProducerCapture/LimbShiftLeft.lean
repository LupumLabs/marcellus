import Navier.Stokes3ViscosityProducerCapture.LimbShift
import Navier.Stokes3ViscosityProducerCapture.LimbBits
import Navier.Stokes3ViscosityProducerCapture.Successful

/-! Every output digit of the actual register shift is retained. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

private theorem limb_set (words : Words) (index : Usize) (x : U64) (j : Fin 160) :
    limb (words.set index x) j = if index.val = j.val then x else limb words j := by
  simp only [limb, Array.set_val_eq, List.getElem_set]

/-- The emitted output loop represents the full shifted integer modulo capacity. -/
theorem shift_left_loop_spec (a : Words) (shift : U32) :
    shift_left_loop shift ⟨a⟩ (Array.repeat 160#usize 0#u64) 0#usize
      ⦃ out => wordsValue out = wordsValue a * 2 ^ shift.val % radix ^ 160 ⦄ := by
  let meaning : Nat := wordsValue a * 2 ^ shift.val
  let result : Words → Prop := fun out =>
    ∀ j : Fin 160, (limb out j).val = meaning / radix ^ j.val % radix
  have loopProof : shift_left_loop shift ⟨a⟩ (Array.repeat 160#usize 0#u64) 0#usize
      ⦃ out => result out ⦄ := by
    unfold shift_left_loop
    apply loop.spec_decr_nat
      (measure := fun (s : Words × Usize) => 160 - s.2.val)
      (inv := fun (s : Words × Usize) => s.2.val ≤ 160 ∧
        ∀ j : Fin 160, j.val < s.2.val →
          (limb s.1 j).val = meaning / radix ^ j.val % radix)
      (post := result)
      (body := fun (s : Words × Usize) => shift_left_loop.body shift ⟨a⟩ s.1 s.2)
      (x := (Array.repeat 160#usize 0#u64, 0#usize))
    · rintro ⟨out, index⟩ ⟨bounded, previous⟩
      unfold shift_left_loop.body
      rw [LIMBS, CERTIFICATE_LIMBS]
      by_cases active : index < 160#usize
      · have inside : index.val < 160 := by scalar_tac
        let displacement := UScalar.cast .Usize shift
        have displacementValue : displacement.val = shift.val := U32.cast_Usize_val_eq shift
        obtain ⟨word, wordCall, wordValue⟩ := spec_imp_exists
          (LimbShift.shifted_limb_spec (N := 160#usize) ⟨a⟩ displacement index)
        dsimp only [displacement] at wordCall
        have exactDigit : word.val = meaning / radix ^ index.val % radix := by
          simpa only [LimbShift.registerValue, wordsValue, displacementValue, meaning] using wordValue
        have update : Array.update out index word = ok (out.set index word) := by
          obtain ⟨next, call, same⟩ := spec_imp_exists
            (Array.update_spec out index word (by
              change index.val < out.val.length
              rw [out.length_eq]
              exact inside))
          simpa only [same] using call
        obtain ⟨nextIndex, nextCall, nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        simp only [if_pos active, lift, bind_tc_ok, wordCall, update, nextCall, spec_ok]
        refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
        intro j processed
        rw [limb_set]
        by_cases same : index.val = j.val
        · rw [if_pos same]
          simpa only [same] using exactDigit
        · rw [if_neg same]
          exact previous j (by scalar_tac)
      · simp only [if_neg active, spec_ok, result]
        intro j
        exact previous j (by scalar_tac)
    · refine ⟨by decide, ?_⟩
      intro j impossible
      change j.val < 0 at impossible
      omega
  obtain ⟨out, call, digits⟩ := spec_imp_exists loopProof
  rw [call, spec_ok]
  unfold wordsValue
  apply LimbShift.value_reconstruct
  intro j inside
  have read : out.val[j]! = limb out ⟨j, inside⟩ := by
    simp only [limb, getElem!_pos out.val j (by rw [out.length_eq]; exact inside)]
  rw [read]
  exact digits ⟨j, inside⟩

/-- Capacity refusal is retained; every successful shift has its full integer value. -/
theorem shift_left_successful (a out : Words) (shift : U32)
    (called : shift_left a shift = ok (.Ok out)) :
    wordsValue out = wordsValue a * 2 ^ shift.val := by
  obtain ⟨zero, zeroCall, zeroMeaning⟩ := spec_imp_exists (is_zero_spec a)
  unfold shift_left at called
  rw [zeroCall, bind_tc_ok] at called
  cases zero with
  | true =>
      simp only [reduceIte] at called
      have same : a = out := by simpa only [Result.ok.injEq, core.result.Result.Ok.injEq] using called
      have magnitude : wordsValue a = 0 := of_decide_eq_true zeroMeaning.symm
      rw [← same, magnitude, zero_mul]
  | false =>
      simp only [Bool.false_eq_true, reduceIte] at called
      obtain ⟨count, countCall, countMeaning⟩ := spec_imp_exists (bits_spec a)
      rw [countCall, bind_tc_ok] at called
      obtain ⟨total, totalCall, rest⟩ := bind_successful _ _ _ called
      have totalMeaning := UScalar.add_equiv count shift
      rw [totalCall] at totalMeaning
      have totalValue : total.val = count.val + shift.val := totalMeaning.2.1
      simp only [LIMBS, CERTIFICATE_LIMBS, lift, bind_tc_ok] at rest
      have cast : UScalar.cast .U32 160#usize = 160#u32 := by scalar_tac
      have cap : (UScalar.cast .U32 160#usize) * 64#u32 = ok 10240#u32 := by
        rw [cast]
        rfl
      rw [cap, bind_tc_ok] at rest
      by_cases overflow : total > 10240#u32
      · simp only [if_pos overflow] at rest
        cases rest
      · simp only [if_neg overflow, reference.Register.from_limbs, bind_tc_ok] at rest
        obtain ⟨shifted, shiftedCall, shiftedMeaning⟩ := spec_imp_exists (shift_left_loop_spec a shift)
        rw [shiftedCall, bind_tc_ok] at rest
        have same : shifted = out := by simpa only [Result.ok.injEq, core.result.Result.Ok.injEq] using rest
        have totalBound : total.val ≤ 10240 := by scalar_tac
        have fits : wordsValue a * 2 ^ shift.val < radix ^ 160 :=
          LimbShift.bounded_shift (wordsValue a) count.val shift.val 160 countMeaning.2 (by omega)
        rw [← same, shiftedMeaning, Nat.mod_eq_of_lt fits]

/-- The existing Capacity test succeeds whenever the exact shifted magnitude fits. -/
theorem shift_left_fits (a : Words) (shift : U32)
    (fits : wordsValue a * 2 ^ shift.val < radix ^ 160) :
    ∃ out, shift_left a shift = ok (.Ok out) ∧ wordsValue out = wordsValue a * 2 ^ shift.val := by
  obtain ⟨zero, zeroCall, zeroMeaning⟩ := spec_imp_exists (is_zero_spec a)
  unfold shift_left
  rw [zeroCall, bind_tc_ok]
  cases zero with
  | true =>
      simp only [reduceIte]
      have magnitude : wordsValue a = 0 := of_decide_eq_true zeroMeaning.symm
      exact ⟨a, rfl, by rw [magnitude, zero_mul]⟩
  | false =>
      simp only [Bool.false_eq_true, reduceIte]
      have nonzero : wordsValue a ≠ 0 := by
        intro zeroValue
        rw [zeroValue] at zeroMeaning
        contradiction
      obtain ⟨count, countCall, countBound, countUpper, countPositive, countLower⟩ :=
        spec_imp_exists (bits_positive_spec a nonzero)
      have room : count.val + shift.val ≤ 10240 :=
        LimbShift.count_shift_bound (wordsValue a) count.val shift.val 160 countPositive countLower fits
      obtain ⟨total, totalCall, totalValue⟩ := spec_imp_exists
        (U32.add_spec (x := count) (y := shift) (by scalar_tac))
      have overflow : ¬ total > 10240#u32 := by scalar_tac
      have cast : UScalar.cast .U32 160#usize = 160#u32 := by scalar_tac
      have cap : (UScalar.cast .U32 160#usize) * 64#u32 = ok 10240#u32 := by rw [cast]; rfl
      obtain ⟨out, outCall, outMeaning⟩ := spec_imp_exists (shift_left_loop_spec a shift)
      simp only [countCall, bind_tc_ok, totalCall, LIMBS, CERTIFICATE_LIMBS,
        lift, cap, if_neg overflow, reference.Register.from_limbs, outCall]
      exact ⟨out, rfl, outMeaning.trans (Nat.mod_eq_of_lt fits)⟩

end Navier.Stokes3ViscosityProducerCapture
