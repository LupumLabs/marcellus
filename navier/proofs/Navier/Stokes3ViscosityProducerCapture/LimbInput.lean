import Navier.Stokes3ViscosityProducerCapture.LimbOrder

/-! The emitted conversion stores the exact two-word unsigned input. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

theorem from_u128_spec (x : U128) :
    from_u128 x ⦃ out => wordsValue out = x.val ∧ ZeroSuffix out 2 ⦄ := by
  let lo := UScalar.cast .U64 x
  obtain ⟨shifted, shiftCall, shiftVal, _⟩ := spec_imp_exists
    (U128.ShiftRight_IScalar_spec x 64#i32 (by decide) (by decide))
  let hi := UScalar.cast .U64 shifted
  have lowVal : lo.val = x.val % radix := UScalar.cast_val_eq .U64 x
  have shiftedVal : shifted.val = x.val / radix := by
    change shifted.val = x.val >>> 64 at shiftVal
    simpa only [Nat.shiftRight_eq_div_pow] using shiftVal
  have highSmall : shifted.val < radix := by
    rw [shiftedVal]
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < radix)).mpr
    have bound := x.hmax
    change x.val < 2 ^ 128 at bound
    norm_num [radix] at bound ⊢
    exact bound
  have highVal : hi.val = x.val / radix := by
    rw [show hi.val = shifted.val % radix from UScalar.cast_val_eq .U64 shifted,
      Nat.mod_eq_of_lt highSmall, shiftedVal]
  let empty := Array.repeat 160#usize 0#u64
  let one := empty.set 0#usize lo
  let out := one.set 1#usize hi
  have lowWrite : Array.update empty 0#usize lo = ok one := by
    obtain ⟨next, call, same⟩ := spec_imp_exists (Array.update_spec empty 0#usize lo (by decide))
    simpa only [same] using call
  have highWrite : Array.update one 1#usize hi = ok out := by
    obtain ⟨next, call, same⟩ := spec_imp_exists
      (Array.update_spec one 1#usize hi (by change (1 : Nat) < 160; decide))
    simpa only [same] using call
  have digit (j : Fin 160) :
      limb out j = if j.val = 1 then hi else if j.val = 0 then lo else 0#u64 := by
    simp only [out, one, empty, limb, Array.set_val_eq, Array.repeat_val, List.getElem_set,
      List.getElem_replicate]
    change (if 1 = j.val then hi else if 0 = j.val then lo else 0#u64) = _
    simp only [eq_comm]
  have suffix : ZeroSuffix out 2 := by
    intro j after
    rw [digit]
    simp only [if_neg (by omega : j.val ≠ 1), if_neg (by omega : j.val ≠ 0)]
  have first := value_array_succ out (0 : Fin 160)
  have second := value_array_succ out (1 : Fin 160)
  have total : wordsValue out = lo.val + hi.val * radix := by
    change value out.val 160 = _
    rw [prefix_suffix out 2 160 (by decide) le_rfl suffix]
    change value out.val 1 = value out.val 0 + (limb out (0 : Fin 160)).val * radix ^ 0 at first
    change value out.val 2 = value out.val 1 + (limb out (1 : Fin 160)).val * radix ^ 1 at second
    rw [second, first, digit (0 : Fin 160), digit (1 : Fin 160)]
    simp only [Fin.val_zero, zero_ne_one, reduceIte, Fin.val_one, value_zero,
      pow_zero, pow_one, mul_one, zero_add]
  unfold from_u128
  change (do
    let a ← Array.update empty 0#usize lo
    let s ← x >>> 64#i32
    Array.update a 1#usize (UScalar.cast .U64 s)) ⦃ result =>
      wordsValue result = x.val ∧ ZeroSuffix result 2 ⦄
  rw [lowWrite, bind_tc_ok, shiftCall, bind_tc_ok, highWrite, spec_ok]
  refine ⟨?_, suffix⟩
  rw [total, lowVal, highVal]
  simpa only [Nat.mul_comm] using Nat.mod_add_div x.val radix

theorem from_u128_successful (x : U128) (out : Words) (called : from_u128 x = ok out) :
    wordsValue out = x.val := by
  have meaning := from_u128_spec x
  rw [called, spec_ok] at meaning
  exact meaning.1

end Navier.Stokes3ViscosityProducerCapture

/-- info: 'Navier.Stokes3ViscosityProducerCapture.from_u128_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.from_u128_spec
