import Navier.FreeSurfaceResponseSource.Capture
import Navier.FreeSurfaceResponse.WordValues

/-! The actual six-word constructor preserves the original positive finite
words. The postcondition is about integer bit patterns, without a rounded
parameter adapter or a floating arithmetic assumption. -/

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceResponseSource.Admission

open NavierFreeSurfaceResponseSource free_surface.response
open Navier.FreeSurfaceResponse (PositiveWord ParameterWords)
open Capture

def AdmittedPrefix (bits : Array U64 6#usize) (count : ℕ) : Prop :=
  ∀ i, (inside : i < count) → (bound : i < 6) →
    PositiveWord (arrayAt bits ⟨i, bound⟩).val

def ConstructorPost (bits : Array U64 6#usize) :
    core.result.Result Parameters free_surface.response.Error → Prop
  | .Ok returned => returned.bits = bits ∧ AdmittedPrefix bits 6
  | .Err _ => True

theorem constructor_spec (bits : Array U64 6#usize) :
    Parameters.from_bits bits ⦃ ConstructorPost bits ⦄ := by
  unfold Parameters.from_bits Parameters.from_bits_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => 6-i.val)
    (inv := fun i : Usize => i.val ≤ 6 ∧ AdmittedPrefix bits i.val)
    (post := ConstructorPost bits)
    (body := Parameters.from_bits_loop.body bits)
    (x := 0#usize)
  · intro i invariant
    obtain ⟨bounded, prior⟩ := invariant
    by_cases inside : i.val < 6
    · have condition : i < 6#usize := by scalar_tac
      let word := arrayAt bits ⟨i.val, inside⟩
      have read : Array.index_usize bits i = ok word := read_array bits i inside
      obtain ⟨sign, signCall, signValue, _⟩ := spec_imp_exists
        (U64.ShiftRight_IScalar_spec word 63#i32 (by decide) (by decide))
      have signDiv : sign.val = word.val / 2^63 := by
        simpa only [Nat.shiftRight_eq_div_pow, show (63#i32).toNat = 63 from rfl] using signValue
      by_cases signZero : sign = 0#u64
      · have signFlag : (sign != 0#u64) = false := by simp [signZero]
        by_cases wordZero : word = 0#u64
        · simp! only [Parameters.from_bits_loop.body, if_pos condition, read, signCall,
            bind_tc_ok, signFlag, Bool.false_eq_true, reduceIte, if_pos wordZero, spec_ok,
            ConstructorPost]
        · obtain ⟨exponent, exponentCall, exponentValue, _⟩ := spec_imp_exists
            (U64.ShiftRight_IScalar_spec word 52#i32 (by decide) (by decide))
          have exponentDiv : exponent.val = word.val / 2^52 := by
            simpa only [Nat.shiftRight_eq_div_pow, show (52#i32).toNat = 52 from rfl] using exponentValue
          let masked := exponent &&& 2047#u64
          have maskedMod : masked.val = word.val / 2^52 % 2048 := by
            simp only [masked, UScalar.val_and, exponentDiv]
            exact Nat.and_two_pow_sub_one_eq_mod _ 11
          by_cases nonfinite : masked = 2047#u64
          all_goals dsimp only [masked] at nonfinite
          · simp! only [Parameters.from_bits_loop.body, if_pos condition, read, signCall,
              bind_tc_ok, signFlag, Bool.false_eq_true, reduceIte, if_neg wordZero,
              exponentCall, lift, nonfinite, spec_ok, ConstructorPost]
          · have good : PositiveWord word.val := by
              refine ⟨?_, ?_, ?_⟩
              · have zeroDiv : word.val / 2^63 = 0 := by scalar_tac
                have bound := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2^63)).1
                  (show word.val / 2^63 < 1 by omega)
                simpa only [one_mul] using bound
              · scalar_tac
              · intro bad
                have same : masked = 2047#u64 := by scalar_tac
                exact nonfinite same
            obtain ⟨next, nextCall, nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
            have nextVal : next.val = i.val+1 := by scalar_tac
            simp! only [Parameters.from_bits_loop.body, if_pos condition, read, signCall,
              bind_tc_ok, signFlag, Bool.false_eq_true, reduceIte, if_neg wordZero,
              exponentCall, lift, if_neg nonfinite, nextCall, spec_ok]
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro j visited bound
            by_cases earlier : j < i.val
            · exact prior j earlier bound
            · have same : j = i.val := by omega
              subst j
              exact good
      · have signFlag : (sign != 0#u64) = true := by simp [signZero]
        simp! only [Parameters.from_bits_loop.body, if_pos condition, read, signCall,
          bind_tc_ok, signFlag, reduceIte, spec_ok, ConstructorPost]
    · have condition : ¬ i < 6#usize := by scalar_tac
      have last : i.val = 6 := by omega
      simp! only [Parameters.from_bits_loop.body, if_neg condition, spec_ok, ConstructorPost]
      exact ⟨trivial, last ▸ prior⟩
  · change (0 : ℕ) ≤ 6 ∧ AdmittedPrefix bits 0
    exact ⟨by decide, fun _ impossible _ => by omega⟩

theorem successful (bits : Array U64 6#usize) (returned : Parameters)
    (actual : Parameters.from_bits bits = ok (.Ok returned)) :
    returned.bits = bits ∧ AdmittedPrefix bits 6 := by
  have specification := constructor_spec bits
  simpa only [actual, spec_ok, ConstructorPost] using specification

def originalWords (bits : Array U64 6#usize) (admitted : AdmittedPrefix bits 6) : ParameterWords where
  bits := fun i => (arrayAt bits i).val
  admitted := fun i => admitted i.val i.isLt i.isLt

end Navier.FreeSurfaceResponseSource.Admission
