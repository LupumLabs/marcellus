import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
import Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues

/-! Successful packing and rescaling of original binary64 transverse words. -/

open Aeneas Aeneas.Std Result WP NavierVerticalEnstrophySource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Source

open Navier.SourceProofs.Inventory
open Navier.FreeSurfaceResponse (wordValue)
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues (real_parts)
open SharedArithmetic
open free_surface.response.vertical_enstrophy
open free_surface.response.residual.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev singleRegister (word : U64) : reference.Register 1#usize :=
  ⟨Array.make 1#usize [word]⟩

@[simp] theorem singleRegister_value (word : U64) : natDenote (singleRegister word) = word.val := by
  change value [word] 1 = word.val
  simp only [value_succ, value_zero, List.getElem!_cons_zero, pow_zero, mul_one, zero_add]

private theorem shifted_word_loop_spec {N : Usize} (source : reference.Register 1#usize)
    (shift index : Usize) (limbs : Array U64 N) (bounded : index.val ≤ N.val)
    (initialValue : value limbs.val index.val = natDenote source * 2 ^ shift.val % radix ^ index.val) :
    kernel.shifted_word_loop shift source limbs index ⦃ returned =>
      value returned.val N.val = natDenote source * 2 ^ shift.val % radix ^ N.val ⦄ := by
  unfold kernel.shifted_word_loop
  apply loop.spec_decr_nat
    (measure := fun (_, next) => N.val - next.val)
    (inv := fun (words, next) => next.val ≤ N.val ∧
      value words.val next.val = natDenote source * 2 ^ shift.val % radix ^ next.val)
    (post := fun returned =>
      value returned.val N.val = natDenote source * 2 ^ shift.val % radix ^ N.val)
    (body := fun (words, next) => kernel.shifted_word_loop.body shift source words next)
    (x := (limbs, index))
  · rintro ⟨words, next⟩ ⟨bound, arithmetic⟩
    dsimp only
    by_cases inside : next.val < N.val
    · have admitted : next < N := by scalar_tac
      obtain ⟨limb, read, digit⟩ := spec_imp_exists (shifted_limb_spec source shift next)
      obtain ⟨updated, update, same⟩ := spec_imp_exists
        (Array.update_spec words next limb (by simpa using inside))
      subst updated
      obtain ⟨following, advance, advanceValue⟩ := spec_imp_exists
        (Usize.add_spec (x := next) (y := 1#usize) (by scalar_tac))
      have nextCount : following.val = next.val + 1 := by scalar_tac
      simp only [kernel.shifted_word_loop.body, if_pos admitted, read, update, advance,
        bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [nextCount, value_set_next _ _ _ inside, arithmetic, digit, pow_succ]
      simpa only [Nat.mul_comm, Nat.add_comm] using
        (Nat.mod_mul (a := radix ^ next.val) (b := radix)
          (x := natDenote source * 2 ^ shift.val)).symm
    · have finished : ¬next < N := by scalar_tac
      have last : next.val = N.val := by omega
      simpa only [kernel.shifted_word_loop.body, if_neg finished, spec_ok, last] using arithmetic
  · exact ⟨bounded, initialValue⟩

theorem shifted_word_successful (N : Usize) (word : U64) (shift : Usize)
    (returned : reference.Register N)
    (actual : kernel.shifted_word N word shift = ok (.Ok returned)) :
    natDenote returned = word.val * 2 ^ shift.val := by
  unfold kernel.shifted_word at actual
  obtain ⟨width, widthCall, actual⟩ :=
    bind_success (free_surface.response.residual.bit_length word) _ _ actual
  have widthMeaning := bit_length_successful word width widthCall
  simp only [lift, bind_tc_ok] at actual
  let significant := IScalar.hcast .Usize width
  have significantCast : (significant.val : ℤ) = width.val := by
    have cast := IScalar.hcast_inBounds_spec .Usize width (by scalar_tac)
    simpa only [significant, lift, spec_ok] using cast
  obtain ⟨size, sizeCall, actual⟩ := bind_success (shift + significant) _ _ actual
  have sizeValue : size.val = shift.val + significant.val := by
    have spec := UScalar.add_equiv shift significant
    rw [sizeCall] at spec
    exact spec.2.1
  obtain ⟨capacity, capacityCall, actual⟩ := bind_success (64#usize * N) _ _ actual
  have capacityValue : capacity.val = 64 * N.val := by
    have spec := UScalar.mul_equiv 64#usize N
    change UScalar.mul 64#usize N = ok capacity at capacityCall
    rw [capacityCall] at spec
    exact spec.2.1
  by_cases exceeds : size > capacity
  · simp only [if_pos exceeds] at actual
    cases actual
  rw [if_neg exceeds] at actual
  have fit : shift.val + significant.val ≤ 64 * N.val := by scalar_tac
  have wordBound : word.val < 2 ^ significant.val := by
    by_cases zero : word.val = 0
    · rw [zero]
      exact Nat.two_pow_pos _
    · have description : significant.val = word.val.log2 + 1 := by
        rw [widthMeaning.1, if_neg zero] at significantCast
        exact_mod_cast significantCast
      rw [description]
      exact (Nat.log2_lt zero).mp (Nat.lt_succ_self _)
  have productFits : word.val * 2 ^ shift.val < radix ^ N.val := by
    calc
      _ < 2 ^ significant.val * 2 ^ shift.val :=
        Nat.mul_lt_mul_of_pos_right wordBound (Nat.two_pow_pos _)
      _ = 2 ^ (shift.val + significant.val) := by rw [← pow_add, Nat.add_comm]
      _ ≤ radix ^ N.val := by
        change _ ≤ (2 ^ 64) ^ N.val
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) fit
  obtain ⟨first, firstCall, firstValue⟩ := spec_imp_exists
    (Usize.div_spec shift (y := 64#usize) (by decide))
  have firstIndex : first.val = shift.val / 64 := by scalar_tac
  have firstBound : first.val ≤ N.val := by omega
  have initial : value (Array.repeat N 0#u64).val first.val =
      natDenote (singleRegister word) * 2 ^ shift.val % radix ^ first.val := by
    have divisor : radix ^ first.val ∣ (2 : ℕ) ^ shift.val := by
      change (2 ^ 64) ^ first.val ∣ _
      rw [← pow_mul]
      exact pow_dvd_pow 2 (by omega)
    have zero := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right divisor word.val)
    rw [singleRegister_value, zero]
    exact Navier.SourceProofs.Tolerance.value_repeat_zero first.val firstBound
  obtain ⟨limbs, loopCall, loopValue⟩ := spec_imp_exists
    (shifted_word_loop_spec (singleRegister word) shift first
      (Array.repeat N 0#u64) firstBound initial)
  simp only [reference.Register.from_limbs, bind_tc_ok, firstCall, loopCall] at actual
  cases actual
  rw [singleRegister_value, Nat.mod_eq_of_lt productFits] at loopValue
  exact loopValue

theorem scaled_coefficient_successful (word : U64) (exponent : I32) (returned : Integer 33#usize)
    (actual : kernel.scaled_coefficient word exponent = ok (.Ok returned)) :
    (intDenote returned : ℝ) * (2 : ℝ) ^ exponent.val = wordValue word.val := by
  unfold kernel.scaled_coefficient at actual
  obtain ⟨decoded, decodedCall, actual⟩ :=
    bind_success (free_surface.response.residual.parts word) _ _ actual
  cases decoded with
  | none =>
    simp [core.option.Option.ok_or, NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
  | some part =>
    have meaning := real_parts word part (parts_successful word part decodedCall)
    simp only [core.option.Option.ok_or, NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok] at actual
    by_cases zero : part.mantissa = 0#u64
    · rw [if_pos zero] at actual
      cases actual
      have zeroValue : part.mantissa.val = 0 := by scalar_tac
      simpa only [zero_value, Int.cast_zero, zero_mul, zeroValue, Nat.cast_zero, neg_zero,
        ite_self] using meaning
    rw [if_neg zero] at actual
    by_cases tooLarge : part.exponent < exponent
    · simp [tooLarge] at actual
    rw [if_neg tooLarge] at actual
    obtain ⟨delta, deltaCall, actual⟩ := bind_success (part.exponent - exponent) _ _ actual
    have deltaValue : delta.val = part.exponent.val - exponent.val := by
      have spec := IScalar.sub_equiv part.exponent exponent
      rw [deltaCall] at spec
      exact spec.2.1
    simp only [lift, bind_tc_ok] at actual
    let shift := IScalar.hcast .Usize delta
    have shiftValue : (shift.val : ℤ) = delta.val := by
      have cast := IScalar.hcast_inBounds_spec .Usize delta (by scalar_tac)
      simpa only [shift, lift, spec_ok] using cast
    obtain ⟨raw, shifted, actual⟩ := bind_success
      (kernel.shifted_word 33#usize part.mantissa shift) _ _ actual
    have success : ∃ magnitude, raw = .Ok magnitude := by
      cases raw with
      | Ok magnitude => exact ⟨magnitude, rfl⟩
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from] at actual
    obtain ⟨magnitude, exactRaw⟩ := success
    rw [exactRaw] at shifted actual
    simp only [bind_tc_ok] at actual
    obtain ⟨signed, signedCall, actual⟩ := bind_success
      (Integer.signed magnitude part.negative) _ _ actual
    have signedValue := (signed_successful magnitude part.negative signed signedCall).1
    have magnitudeValue := shifted_word_successful 33#usize part.mantissa shift magnitude shifted
    have signedReal : (intDenote signed : ℝ) =
        if part.negative then -(natDenote magnitude : ℝ) else (natDenote magnitude : ℝ) := by
      cases sign : part.negative <;> simp [sign] at signedValue ⊢ <;> exact_mod_cast signedValue
    have magnitudeReal : (natDenote magnitude : ℝ) =
        (part.mantissa.val : ℝ) * (2 : ℝ) ^ shift.val := by
      exact_mod_cast magnitudeValue
    have powers : (2 : ℝ) ^ shift.val * (2 : ℝ) ^ exponent.val =
        (2 : ℝ) ^ part.exponent.val := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        shiftValue, deltaValue, sub_add_cancel]
    cases actual
    rw [signedReal, magnitudeReal]
    cases sign : part.negative
    all_goals
      simp only [sign, Bool.false_eq_true, ↓reduceIte] at meaning ⊢
      simpa only [mul_assoc, neg_mul, powers] using meaning

end Navier.FreeSurfaceResponseVerticalEnstrophy.Source
