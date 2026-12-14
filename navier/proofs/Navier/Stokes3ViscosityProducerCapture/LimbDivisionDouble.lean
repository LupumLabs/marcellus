import Navier.Stokes3ViscosityProducerCapture.LimbProduct
import Navier.Stokes3ViscosityProducerCapture.LimbShift

/-! The source long-division inner loop retains its carry beyond the register. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

private theorem double_word (word carry : U64) (carryBound : carry.val ≤ 1) :
    ∃ low high, (word <<< 1#i32) = ok low ∧ (word >>> 63#i32) = ok high ∧
      high.val ≤ 1 ∧ (low ||| carry).val + high.val * radix = 2 * word.val + carry.val := by
  obtain ⟨low, lowCall, lowValue, _⟩ := spec_imp_exists
    (U64.ShiftLeft_IScalar_spec word 1#i32 (by decide) (by decide))
  obtain ⟨high, highCall, highValue, _⟩ := spec_imp_exists
    (U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide))
  change low.val = (word.val <<< 1) % U64.size at lowValue
  change high.val = word.val >>> 63 at highValue
  have lowVal : low.val = word.val * 2 % radix := by
    simpa only [Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.numBits, radix, pow_one] using lowValue
  have highVal : high.val = word.val / 2 ^ 63 := by
    simpa only [Nat.shiftRight_eq_div_pow] using highValue
  have highBound : high.val ≤ 1 := by
    rw [highVal]
    have small := word.hmax
    change word.val < 2 ^ 64 at small
    omega
  have evenLow : low.val = 2 * (word.val % 2 ^ 63) := by
    rw [lowVal]
    have base : radix = 2 * 2 ^ 63 := by decide
    rw [base, Nat.mul_comm word.val 2, Nat.mul_mod_mul_left]
  have joined : (low ||| carry).val = low.val + carry.val := by
    rw [UScalar.val_or, evenLow]
    have h := Nat.two_pow_add_eq_or_of_lt (show carry.val < 2 ^ 1 by omega) (word.val % 2 ^ 63)
    simpa only [pow_one, Nat.add_comm] using h.symm
  refine ⟨low, high, lowCall, highCall, highBound, ?_⟩
  rw [joined, evenLow, highVal]
  have split := Nat.mod_add_div word.val (2 ^ 63)
  have base : radix = 2 * 2 ^ 63 := by decide
  rw [base]
  nlinarith

private def Untouched (original current : Words) (start : Nat) : Prop :=
  ∀ j : Fin 160, start ≤ j.val → limb current j = limb original j

/-- The overflow carry is part of the exact doubled remainder. -/
theorem divide_double_spec (original : Words) (window : Usize) (input : U64)
    (windowBound : window.val ≤ 160) (suffix : ZeroSuffix original window.val) (inputBound : input.val ≤ 1) :
    divide_loop0_loop0 window original input 0#usize ⦃ out carry =>
      carry.val ≤ 1 ∧ ZeroSuffix out window.val ∧
        wordsValue out + carry.val * radix ^ window.val = 2 * wordsValue original + input.val ⦄ := by
  unfold divide_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : Words × U64 × Usize) => window.val - s.2.2.val)
    (inv := fun (s : Words × U64 × Usize) => s.2.2.val ≤ window.val ∧ s.2.1.val ≤ 1 ∧
      ZeroSuffix s.1 window.val ∧ Untouched original s.1 s.2.2.val ∧
      value s.1.val s.2.2.val + s.2.1.val * radix ^ s.2.2.val =
        2 * value original.val s.2.2.val + input.val)
    (post := fun (out : Words × U64) => out.2.val ≤ 1 ∧ ZeroSuffix out.1 window.val ∧
      wordsValue out.1 + out.2.val * radix ^ window.val = 2 * wordsValue original + input.val)
    (body := fun (s : Words × U64 × Usize) => divide_loop0_loop0.body window s.1 s.2.1 s.2.2)
    (x := (original, input, 0#usize))
  · rintro ⟨current, carry, index⟩ ⟨indexBound, carryBound, currentSuffix, untouched, invariant⟩
    dsimp only at indexBound carryBound currentSuffix untouched invariant
    unfold divide_loop0_loop0.body
    dsimp only
    by_cases active : index < window
    · have inside : index.val < (160#usize).val := by scalar_tac
      let j : Fin (160#usize).val := ⟨index.val, inside⟩
      let word := limb current j
      have read : Array.index_usize current index = ok word := limb_read current index inside
      have oldWord : word = limb original j := untouched j le_rfl
      obtain ⟨low, high, lowCall, highCall, highBound, wordBalance⟩ := double_word word carry carryBound
      let merged := low ||| carry
      have update : Array.update current index merged = ok (current.set index merged) := by
        obtain ⟨next, call, same⟩ := spec_imp_exists
          (Array.update_spec current index merged (by
            change index.val < current.val.length
            rw [current.length_eq]
            exact inside))
        simpa only [same] using call
      dsimp only [merged] at update
      obtain ⟨nextIndex, nextCall, nextValue⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      simp only [if_pos active, read, bind_tc_ok, lowCall, lift, update, highCall, nextCall, spec_ok]
      refine ⟨⟨by scalar_tac, highBound, ?_, ?_, ?_⟩, by scalar_tac⟩
      · exact LimbProduct.zeroSuffix_set_below current index merged currentSuffix (by scalar_tac)
      · intro k after
        rw [LimbProduct.limb_set_ne current index merged k (by scalar_tac)]
        exact untouched k (by scalar_tac)
      · have retained : value (current.set index merged).val index.val = value current.val index.val := by
          apply LimbProduct.value_agree
          intro k before
          have kInside : k < current.val.length := by rw [current.length_eq]; scalar_tac
          rw [Array.set_val_eq, getElem!_pos _ k (by simpa using kInside), getElem!_pos _ k kInside]
          exact List.getElem_set_ne (by omega) (by simpa using kInside)
        have nextVal : nextIndex.val = index.val + 1 := by scalar_tac
        have nextSplit := value_array_succ (current.set index merged) j
        have nextWord : limb (current.set index merged) j = merged := by
          simp only [limb, Array.set_val_eq]
          change (current.val.set index.val merged)[index.val]'(by
            rw [List.length_set, current.length_eq]
            exact inside) = merged
          exact List.getElem_set_self _
        have originalSplit := value_array_succ original j
        rw [nextVal, nextSplit, nextWord, retained, originalSplit, pow_succ]
        rw [oldWord] at wordBalance
        dsimp only [merged]
        dsimp only [j] at wordBalance ⊢
        have weighted := congrArg (fun n : Nat => n * radix ^ index.val) wordBalance
        nlinarith
    · simp only [if_neg active, spec_ok]
      have same : index.val = window.val := by scalar_tac
      refine ⟨carryBound, currentSuffix, ?_⟩
      rw [LimbProduct.value_of_zeroSuffix current window.val windowBound currentSuffix,
        LimbProduct.value_of_zeroSuffix original window.val windowBound suffix]
      simpa only [same] using invariant
  · refine ⟨by scalar_tac, inputBound, suffix, ?_, ?_⟩
    · intro j _; rfl
    · change 0 + input.val * radix ^ 0 = 2 * 0 + input.val
      rw [pow_zero, mul_one, zero_add, mul_zero, zero_add]

end Navier.Stokes3ViscosityProducerCapture
