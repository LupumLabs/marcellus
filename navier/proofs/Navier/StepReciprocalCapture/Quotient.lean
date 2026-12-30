import Navier.StepReciprocalCapture.Funs
import Navier.Word

/-! Exact execution of the final integer conversion in `Scaled::recip_to_f64`. -/

namespace Navier.StepReciprocalCapture

open Aeneas Aeneas.Std Result WP NavierStepReciprocalCapture

set_option autoImplicit false
set_option exponentiation.threshold 4096

abbrev bit : ℕ := 2 ^ 52
abbrev infinity : ℕ := 2047 * bit

/-- A positive rate has the value `m * 2^(e-52)`. The significand is
stored as an ordinary binary64 in [1, 2). -/
structure Normal (s : U64) (m : ℕ) : Prop where
  low : bit ≤ m
  high : m < 2 * bit
  encoded : s.val = 1022 * bit + m

def code (m : ℕ) (e : ℤ) : ℕ :=
  if 1074 < e then 0
  else if e < -1024 then infinity
  else if 1022 ≤ e then 2 ^ (1126 - e).toNat / m
  else (1021 - e).toNat * bit + 2 ^ 105 / m

theorem quotient_le (m k : ℕ) (lo : bit ≤ m) (n : k ≤ 105) :
    2 ^ k / m ≤ 2 * bit := by
  have pos : 0 < m := lt_of_lt_of_le (by decide : 0 < bit) lo
  rw [Nat.div_le_iff_le_mul pos]
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) n
  unfold bit at *
  omega

private theorem divide (m : U64) (x : U128) (k : ℕ)
    (low : bit ≤ m.val) (pow : x.val = 2 ^ k) (small : k ≤ 105) :
    ∃ q, x / core.convert.num.FromU128U64.from m = ok q ∧
      (UScalar.cast .U64 q).val = 2 ^ k / m.val := by
  have pos : m.val ≠ 0 := by unfold bit at low; omega
  obtain ⟨q, call, val⟩ := spec_imp_exists
    (U128.div_spec x (y := core.convert.num.FromU128U64.from m)
      (by rwa [core.convert.num.FromU128U64.from_val_eq]))
  rw [core.convert.num.FromU128U64.from_val_eq, pow] at val
  have fits : q.val ≤ UScalar.max .U64 := by
    rw [val]
    exact le_trans (quotient_le _ _ low small) (by unfold bit; scalar_tac)
  have cast := UScalar.cast_inBounds_spec .U64 q fits
  exact ⟨q, call, by simpa only [lift, spec_ok, val] using cast⟩

private theorem shift_one (i : I32) (lo : 0 ≤ i.val) (hi : i.val ≤ 105) :
    ∃ x, (1#u128 <<< i : Result U128) = ok x ∧ x.val = 2 ^ i.val.toNat := by
  obtain ⟨x, call, hx, _⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec 1#u128 i lo (by omega))
  have fits : 2 ^ i.val.toNat < U128.size :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show i.val.toNat ≤ 105 by omega)) (by scalar_tac)
  refine ⟨x, call, ?_⟩
  change x.val = (1 : ℕ) <<< i.val.toNat % U128.size at hx
  rwa [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt fits] at hx

private theorem field (i : I32) (lo : 0 ≤ i.val) (hi : i.val ≤ 2045) :
    ∃ x, (IScalar.hcast .U64 i <<< 52#i32 : Result U64) = ok x ∧
      x.val = i.val.toNat * bit := by
  have cast : ((IScalar.hcast .U64 i).val : ℤ) = i.val := by
    have h := IScalar.hcast_inBounds_spec .U64 i ⟨lo, by scalar_tac⟩
    simpa only [lift, spec_ok] using h
  obtain ⟨x, call, val, _⟩ := spec_imp_exists
    (U64.ShiftLeft_IScalar_spec (IScalar.hcast .U64 i) 52#i32 (by decide) (by decide))
  refine ⟨x, call, ?_⟩
  change x.val = (IScalar.hcast .U64 i).val <<< 52 % U64.size at val
  have fits : (IScalar.hcast .U64 i).val * 2 ^ 52 < U64.size := by scalar_tac
  rwa [Nat.shiftLeft_eq, Nat.mod_eq_of_lt fits,
    show (IScalar.hcast .U64 i).val = i.val.toNat by omega] at val

theorem bits_spec (s : U64) (e : I32) (m : ℕ) (norm : Normal s m) :
    reciprocal.bits s e ⦃ w => w.val = code m e.val ⦄ := by
  unfold reciprocal.bits code
  by_cases high : 1074 < e.val
  · rw [if_pos (show e > 1074#i32 by scalar_tac), if_pos high]
    rfl
  by_cases low : e.val < -1024
  · rw [if_neg (show ¬e > 1074#i32 by scalar_tac), if_pos (show e < (-1024)#i32 by scalar_tac),
      if_neg high, if_pos low]
    rfl
  have bias : (1022#u64 <<< 52#i32 : Result U64) = ok 4602678819172646912#u64 := by rfl
  obtain ⟨mant, sub, eq, _⟩ := spec_imp_exists
    (U64.sub_spec (x := s) (y := 4602678819172646912#u64) (by rw [norm.encoded]; exact Nat.le_add_right _ _))
  have hm : mant.val = m := by rw [eq, norm.encoded]; exact Nat.add_sub_cancel_left _ _
  simp only [if_neg (show ¬e > 1074#i32 by scalar_tac),
    if_neg (show ¬e < (-1024)#i32 by scalar_tac), if_neg high, if_neg low,
    bias, sub, lift, bind_tc_ok]
  have lo : bit ≤ mant.val := hm.symm ▸ norm.low
  by_cases subnormal : 1022 ≤ e.val
  · obtain ⟨i, diff, hv⟩ := spec_imp_exists (I32.sub_spec (x := 1126#i32) (y := e)
      (by scalar_tac) (by scalar_tac))
    change i.val = 1126 - e.val at hv
    obtain ⟨x, call, hx⟩ := shift_one i (by omega) (by omega)
    obtain ⟨q, quot, val⟩ := divide mant x _ lo hx (by omega)
    simp only [if_pos (show e ≥ 1022#i32 by scalar_tac), if_pos subnormal,
      diff, call, quot, bind_tc_ok, spec_ok, val, hm, hv]
  · obtain ⟨x, call, hx⟩ := shift_one 105#i32 (by decide) (by decide)
    obtain ⟨q, quot, val⟩ := divide mant x 105 lo hx le_rfl
    obtain ⟨i, diff, hv⟩ := spec_imp_exists (I32.sub_spec (x := 1021#i32) (y := e)
      (by scalar_tac) (by scalar_tac))
    change i.val = 1021 - e.val at hv
    obtain ⟨offset, shift, he⟩ := field i (by omega) (by omega)
    have bound := quotient_le _ 105 lo le_rfl
    have fit : offset.val + (UScalar.cast .U64 q).val ≤ U64.max := by
      rw [he, val]
      unfold bit at *
      scalar_tac
    obtain ⟨word, add, out⟩ := spec_imp_exists (U64.add_spec (x := offset) (y := UScalar.cast .U64 q) fit)
    simp only [if_neg (show ¬e ≥ 1022#i32 by scalar_tac), if_neg subnormal,
      call, quot, diff, shift, add, bind_tc_ok, spec_ok, out, he, val, hm, hv]

end Navier.StepReciprocalCapture
