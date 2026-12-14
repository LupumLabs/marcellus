import Navier.FreeSurfaceObservationSource.Funs
import Navier.FreeSurface.Word

/-! Exact meanings of the emitted observation arithmetic. No floating operations. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceObservationSource

namespace Navier.FreeSurface.ObservationArithmetic

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

abbrev Error := free_surface.observation.OutsideContract

def AddMeaning (x y : Std.U128) : core.result.Result Std.U128 Error → Prop
  | .Ok z => z.val = x.val + y.val
  | .Err e => e = .Arithmetic ∧ 2 ^ 128 ≤ x.val + y.val

theorem add_exact (x y : Std.U128) :
    ∃ reply, free_surface.observation.add x y = ok reply ∧ AddMeaning x y reply := by
  have spec := Std.U128.checked_add_bv_spec x y
  cases h : Std.U128.checked_add x y with
  | none =>
    simp only [h, Std.U128.max_eq] at spec
    exact ⟨.Err .Arithmetic, by simp [free_surface.observation.add, h, lift], rfl, by omega⟩
  | some z =>
    simp only [h] at spec
    exact ⟨.Ok z, by simp [free_surface.observation.add, h, lift], spec.2.1⟩

theorem add_success (x y z : Std.U128)
    (actual : free_surface.observation.add x y = ok (.Ok z)) : z.val = x.val + y.val := by
  obtain ⟨reply, called, meaning⟩ := add_exact x y
  rw [actual] at called
  cases called
  exact meaning

theorem add_total (x y : Std.U128) (fits : x.val + y.val < 2 ^ 128) :
    ∃ z, free_surface.observation.add x y = ok (.Ok z) ∧ z.val = x.val + y.val := by
  obtain ⟨reply, called, meaning⟩ := add_exact x y
  cases reply with
  | Ok z => exact ⟨z, called, meaning⟩
  | Err e => exact False.elim (by have := meaning.2; omega)

def MultiplyMeaning (x y : Std.U128) : core.result.Result Std.U128 Error → Prop
  | .Ok z => z.val = x.val * y.val
  | .Err e => e = .Arithmetic ∧ 2 ^ 128 ≤ x.val * y.val

theorem multiply_exact (x y : Std.U128) :
    ∃ reply, free_surface.observation.multiply x y = ok reply ∧ MultiplyMeaning x y reply := by
  have spec := Std.U128.checked_mul_bv_spec x y
  cases h : Std.U128.checked_mul x y with
  | none =>
    simp only [h, Std.U128.max_eq] at spec
    exact ⟨.Err .Arithmetic, by simp [free_surface.observation.multiply, h, lift], rfl, by omega⟩
  | some z =>
    simp only [h] at spec
    exact ⟨.Ok z, by simp [free_surface.observation.multiply, h, lift], spec.2.1⟩

theorem multiply_success (x y z : Std.U128)
    (actual : free_surface.observation.multiply x y = ok (.Ok z)) : z.val = x.val * y.val := by
  obtain ⟨reply, called, meaning⟩ := multiply_exact x y
  rw [actual] at called
  cases called
  exact meaning

theorem multiply_total (x y : Std.U128) (fits : x.val * y.val < 2 ^ 128) :
    ∃ z, free_surface.observation.multiply x y = ok (.Ok z) ∧ z.val = x.val * y.val := by
  obtain ⟨reply, called, meaning⟩ := multiply_exact x y
  cases reply with
  | Ok z => exact ⟨z, called, meaning⟩
  | Err e => exact False.elim (by have := meaning.2; omega)

def ceilQuotient (n d : ℕ) : ℕ := n / d + if n % d = 0 then 0 else 1

theorem ceilQuotient_bounds (n d : ℕ) (positive : 0 < d) :
    n ≤ ceilQuotient n d * d ∧ (ceilQuotient n d = 0 ∨ (ceilQuotient n d - 1) * d < n) := by
  have decomposition := Nat.mod_add_div n d
  have remainder := Nat.mod_lt n positive
  by_cases divides : n % d = 0
  · simp only [ceilQuotient, if_pos divides, Nat.add_zero]
    constructor
    · nlinarith
    · by_cases zero : n / d = 0
      · exact Or.inl zero
      · right
        have successor : n / d - 1 + 1 = n / d := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr zero)
        nlinarith
  · simp only [ceilQuotient, if_neg divides]
    constructor
    · nlinarith
    · right
      have positiveRemainder : 0 < n % d := by omega
      simp only [Nat.add_sub_cancel]
      nlinarith

theorem ceilQuotient_le (n d : ℕ) (positive : 0 < d) : ceilQuotient n d ≤ n := by
  have divided := Nat.div_le_self n d
  by_cases divides : n % d = 0
  · simpa [ceilQuotient, divides] using divided
  · have positiveN : 0 < n := by
      by_contra h
      have zero : n = 0 := by omega
      apply divides
      simp [zero]
    have largerD : 1 < d := by
      by_contra h
      have one : d = 1 := by omega
      apply divides
      rw [one]
      exact Nat.mod_one n
    have smaller := Nat.div_lt_self positiveN largerD
    simp only [ceilQuotient, if_neg divides]
    omega

theorem ceil_div_zero (n : Std.U128) :
    free_surface.observation.ceil_div n 0#u128 = ok (.Err .Arithmetic) := by
  simp [free_surface.observation.ceil_div]

theorem ceil_div_total (n d : Std.U128) (positive : 0 < d.val) :
    ∃ z, free_surface.observation.ceil_div n d = ok (.Ok z) ∧ z.val = ceilQuotient n.val d.val := by
  have nonzero : d ≠ 0#u128 := by intro h; simp [h] at positive
  obtain ⟨q, quotient, qval⟩ := spec_imp_exists (Std.U128.div_spec n (by omega : d.val ≠ 0))
  obtain ⟨r, remainder, rval⟩ := spec_imp_exists (Std.U128.rem_spec n (by omega : d.val ≠ 0))
  change q.val = n.val / d.val at qval
  change r.val = n.val % d.val at rval
  by_cases exact : r = 0#u128
  · have zero : n.val % d.val = 0 := by simpa [exact] using rval.symm
    exact ⟨q, by simp [free_surface.observation.ceil_div, nonzero, quotient, remainder, exact, bind_tc_ok],
      by simp [ceilQuotient, zero, qval]⟩
  · have residual : n.val % d.val ≠ 0 := by
      intro h
      have : r = 0#u128 := by scalar_tac
      exact exact this
    have fits : q.val + (1#u128).val < 2 ^ 128 := by
      have bounded : n.val < 2 ^ 128 := n.bv.isLt
      have upper := ceilQuotient_le n.val d.val positive
      simp only [ceilQuotient, if_neg residual] at upper
      change q.val + 1 < 2 ^ 128
      omega
    obtain ⟨z, added, value⟩ := add_total q 1#u128 fits
    exact ⟨z, by simp [free_surface.observation.ceil_div, nonzero, quotient, remainder, exact,
      bind_tc_ok, added], by simpa [ceilQuotient, residual, qval] using value⟩

theorem ceil_div_success (n d z : Std.U128)
    (positive : 0 < d.val) (actual : free_surface.observation.ceil_div n d = ok (.Ok z)) :
    n.val ≤ z.val * d.val ∧ (z.val = 0 ∨ (z.val - 1) * d.val < n.val) := by
  obtain ⟨expected, called, value⟩ := ceil_div_total n d positive
  rw [actual] at called
  cases called
  simpa only [value] using ceilQuotient_bounds n.val d.val positive

theorem ceil_div_value (n d z : Std.U128)
    (positive : 0 < d.val) (actual : free_surface.observation.ceil_div n d = ok (.Ok z)) :
    z.val = ceilQuotient n.val d.val := by
  obtain ⟨expected, called, value⟩ := ceil_div_total n d positive
  rw [actual] at called
  cases called
  exact value

@[local step] theorem multiply_spec (x y : Std.U128) :
    free_surface.observation.multiply x y ⦃ reply => MultiplyMeaning x y reply ⦄ :=
  exists_imp_spec (multiply_exact x y)

@[local step] theorem decode_spec (word : Std.U64) :
    reference.free_surface.decode word ⦃ decoded =>
      Word.signedValue decoded = Word.wordValue word ∧ Word.Canonical decoded ∧
        decoded.magnitude.val ≤ 2 ^ 63 ⦄ := by
  exact exists_imp_spec (Word.decode_exact word)

@[local step] theorem signed_add_spec (x y : reference.free_surface.Signed) :
    reference.free_surface.add x y ⦃ reply => Word.AddMeaning x y reply ⦄ :=
  exists_imp_spec (Word.add_exact x y)

def AddWordMeaning (sum : reference.free_surface.Signed) (word : Std.U64) (weight : Std.U32) :
    core.result.Result reference.free_surface.Signed Error → Prop
  | .Ok returned => Word.signedValue returned = Word.signedValue sum + Word.wordValue word * weight.val ∧
      Word.Canonical returned
  | .Err error => error = .Arithmetic

theorem cast32_128 (word : Std.U32) :
    (core.convert.num.FromU128U32.from word).val = word.val := by
  simp only [core.convert.num.FromU128U32.from]
  change (BitVec.setWidth 128 word.bv).toNat = word.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := word.bv.isLt; omega)

theorem cast64_128 (word : Std.U64) :
    (core.convert.num.FromU128U64.from word).val = word.val := by
  simp only [core.convert.num.FromU128U64.from]
  change (BitVec.setWidth 128 word.bv).toNat = word.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := word.bv.isLt; omega)

theorem narrow_success (value : Std.U128) (result : Std.U64)
    (actual : free_surface.observation.narrow value = ok (.Ok result)) :
    result.val = value.val := by
  unfold free_surface.observation.narrow at actual
  simp only [lift, bind_tc_ok] at actual
  split at actual
  · cases actual
  · cases actual
    change (BitVec.setWidth 64 value.bv).toNat = value.bv.toNat
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have maxValue : (core.convert.num.FromU128U64.from core.num.U64.MAX).val = 2 ^ 64 - 1 := by
      rw [cast64_128]
      rfl
    scalar_tac

attribute [local simp] AddWordMeaning MultiplyMeaning Word.AddMeaning Word.signedValue cast32_128

theorem add_word_spec (sum : reference.free_surface.Signed) (word : Std.U64) (weight : Std.U32) :
    free_surface.observation.add_word sum word weight ⦃ reply => AddWordMeaning sum word weight reply ⦄ := by
  unfold free_surface.observation.add_word
  simp only [lift, bind_tc_ok]
  step*
  all_goals cases r <;> simp_all
  all_goals split_ifs at * <;> nlinarith

theorem add_word_success (sum returned : reference.free_surface.Signed)
    (word : Std.U64) (weight : Std.U32)
    (actual : free_surface.observation.add_word sum word weight = ok (.Ok returned)) :
    Word.signedValue returned = Word.signedValue sum + Word.wordValue word * weight.val ∧
      Word.Canonical returned := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (add_word_spec sum word weight)
  rw [actual] at called
  cases called
  exact meaning

end Navier.FreeSurface.ObservationArithmetic
