import Mhd.Generated.WordSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exact radix updates for the fixed binary64 accumulator. -/

namespace Mhd.WordSum

open Aeneas Aeneas.Std Result WP ControlFlow
open Mhd.Generated.WordSum
open Finset

set_option autoImplicit false

abbrev Words := Array U64 36#usize

def base : ℤ := 2^64

def limb (a : Words) (i : ℕ) : U64 := a.val[i]?.getD 0#u64

def packed (a : Words) : ℤ := ∑ i ∈ range 36, base^i * (limb a i).val

/-- Two's-complement interpretation, before export to the big integer library. -/
def value (a : Words) : ℤ := (packed a).bmod (2^(36*64))

private theorem read (a : Words) (i : Usize) (h : i.val < 36) :
    a.index_usize i = ok (limb a i.val) := by
  have len : a.val.length = 36 := a.property
  have hi : i.val < a.val.length := by omega
  obtain ⟨v, hv, eq⟩ := spec_imp_exists (Array.index_usize_spec a i hi)
  rw [hv]
  congr 1
  simpa [limb, List.getElem?_eq_getElem hi, Array.getElem!_Nat_eq,
    List.getElem!_eq_getElem?_getD] using eq

private theorem write (a : Words) (i : Usize) (v : U64) (h : i.val < 36) :
    ∃ b, a.update i v = ok b ∧
      packed b - packed a = base^i.val * ((v.val : ℤ) - (limb a i.val).val) := by
  have len : a.val.length = 36 := a.property
  have hi : i.val < a.val.length := by omega
  obtain ⟨b, run, atIndex⟩ := spec_imp_exists (Array.update_spec a i v hi)
  refine ⟨b, run, ?_⟩
  rw [packed, packed, ← sum_sub_distrib, sum_eq_single_of_mem i.val (mem_range.mpr h)]
  · rw [← mul_sub, atIndex]
    simp [limb, List.getElem?_set_self hi]
  · intro j _ ne
    rw [atIndex]
    simp [limb, List.getElem?_set_ne ne.symm]

def polarity (neg : Bool) : ℤ := if neg then -1 else 1

theorem combine_spec (x y : U64) (neg : Bool) :
    ∃ (z : U64) (r : Bool), combine x y neg = ok (z,r) ∧
      (z.val : ℤ) + polarity neg * base * (if r then 1 else 0) =
      x.val + polarity neg * (y.val : ℤ) := by
  cases neg with
  | false =>
    let p := core.num.U64.overflowing_add x y
    refine ⟨p.1, p.2, rfl, ?_⟩
    have h := core.num.U64.overflowing_add_eq x y
    dsimp only at h
    rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq, UScalar.size_UScalarTyU64, U64.size, U64.numBits] at h
    change if x.val + y.val > 2^64 - 1 then p.1.val + 2^64 = x.val + y.val ∧ p.2 = true
      else p.1.val = x.val + y.val ∧ p.2 = false at h
    split at h <;> simp only [h.2, polarity, base, Bool.false_eq_true,
      ↓reduceIte, one_mul, mul_one, mul_zero] <;> omega
  | true =>
    let p := core.num.U64.overflowing_sub x y
    refine ⟨p.1, p.2, rfl, ?_⟩
    have h := core.num.U64.overflowing_sub_eq x y
    dsimp only at h
    rw [UScalar.size_UScalarTyU64, U64.size, U64.numBits] at h
    change if x.val < y.val then p.1.val + y.val = x.val + 2^64 ∧ p.2 = true
      else p.1.val = x.val - y.val ∧ p.2 = false at h
    split at h <;> simp only [h.2, polarity, base, Bool.false_eq_true,
      ↓reduceIte, neg_one_mul, mul_one, mul_zero] <;> omega

private theorem finish (a : Words) (k : ℤ) :
    (packed a + base^36*k).bmod (2^(36*64)) = value a := by
  have scale : base^36 = (↑(2^(36*64) : ℕ) : ℤ) := by
    rw [base, ← pow_mul, Int.natCast_pow, show (↑(2:ℕ) : ℤ) = 2 from rfl, Nat.mul_comm]
  rw [value, scale, Int.bmod_eq_emod, Int.bmod_eq_emod (packed a), Int.add_mul_emod_self_left]

/-- A carry or borrow beyond the sign limb wraps modulo 2^2304. -/
theorem loop_spec (a : Words) (neg c : Bool) (i : Usize) (hi : i.val ≤ 36) :
    deposit_loop a neg c i ⦃ fun out =>
      value out = (packed a + base^i.val * (polarity neg * (if c then 1 else 0))).bmod
        (2^(36*64)) ⦄ := by
  let target := packed a + base^i.val * (polarity neg * (if c then 1 else 0))
  let inv : Words × Bool × Usize → Prop := fun (b,r,j) =>
    j.val ≤ 36 ∧ packed b + base^j.val * (polarity neg * (if r then 1 else 0)) = target
  change loop (fun (b,r,j) => deposit_loop.body neg b r j) (a,c,i)
    ⦃ fun b => value b = target.bmod (2^(36*64)) ⦄
  apply loop.spec_decr_nat (fun st => 36 - st.2.2.val) inv
  · rintro ⟨b,r,j⟩ ⟨hj, eq⟩
    unfold deposit_loop.body
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at eq
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, value, eq]
    simp only [↓reduceIte, mul_one] at eq
    by_cases h : j < 36#usize
    · have lt : j.val < 36 := h
      obtain ⟨z, next, run, step⟩ := combine_spec (limb b j.val) 1#u64 neg
      obtain ⟨b', put, delta⟩ := write b j z lt
      have mx : 4294967295 ≤ Usize.max := Usize.cMax_bound.1
      obtain ⟨k, inc, vk⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize)
        (by change j.val + 1 ≤ Usize.max; omega))
      have succ : k.val = j.val + 1 := vk
      have good : inv (b', next, k) ∧ 36 - k.val < 36 - j.val := by
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [succ, pow_succ, ← eq]
        rw [show (1#u64).val = 1 from rfl, Nat.cast_one, mul_one] at step
        linear_combination delta + base^j.val * step
      simp only [if_pos h, ↓reduceIte, read b j lt, bind_tc_ok, run, inc]
      change (do let out ← b.update j z; ok (cont (out, next, k))) ⦃ _ ⦄
      simpa only [put, bind_tc_ok, spec_ok] using good
    · have endpos : j.val = 36 := by change ¬j.val < 36 at h; omega
      rw [endpos] at eq
      simp only [if_neg h, ↓reduceIte, spec_ok, ← eq, finish]
  · exact ⟨hi, rfl⟩

private theorem low (x : U128) : (UScalar.cast .U64 x).val = x.val % 2^64 := by
  simp only [UScalar.cast, UScalar.val, UScalarTy.numBits]
  simp [BitVec.toNat_setWidth]

/-- The high digit of a shifted significand has room for the low carry. -/
private theorem upper (p : U128) (r : Bool) (bound : p.val < 2^116) :
    ∃ (a : U128) (h : U64), p >>> 64#i32 = ok a ∧
      UScalar.cast .U64 a + UScalar.cast_fromBool .U64 r = ok h ∧
      ((UScalar.cast .U64 p).val : ℤ) + base * h.val =
        p.val + base * (if r then 1 else 0) := by
  obtain ⟨a, shift, va, _⟩ := spec_imp_exists
    (UScalar.ShiftRight_IScalar_spec (x := p) (y := 64#i32) (by decide) (by decide))
  have high : a.val = p.val / 2^64 := by simpa [Nat.shiftRight_eq_div_pow] using va
  have narrow : (UScalar.cast .U64 a).val = a.val := by
    rw [low, Nat.mod_eq_of_lt (by omega)]
  have flag : (UScalar.cast_fromBool .U64 r).val = (if r then 1 else 0) := by
    cases r <;> rfl
  obtain ⟨h, plus, vh⟩ := spec_imp_exists (U64.add_spec (x := UScalar.cast .U64 a)
    (y := UScalar.cast_fromBool .U64 r) (by rw [U64.max_eq, narrow, flag]; split <;> omega))
  refine ⟨a,h,shift,plus,?_⟩
  rw [vh, narrow, high, flag, low, base]
  split <;> omega

theorem deposit_spec (a : Words) (i : Usize) (p : U128) (neg : Bool)
    (hi : i.val < 32) (hp : p.val < 2^116) :
    ∃ b, deposit a i p neg = ok b ∧
      value b = (packed a + base^i.val * (polarity neg * p.val)).bmod (2^(36*64)) := by
  have mx : 4294967295 ≤ Usize.max := Usize.cMax_bound.1
  obtain ⟨j, ej, sj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
    (by change i.val + 1 ≤ Usize.max; omega))
  obtain ⟨k, ek, sk⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 2#usize)
    (by change i.val + 2 ≤ Usize.max; omega))
  have vj : j.val = i.val + 1 := sj
  have vk : k.val = i.val + 2 := sk
  have ri := read a i (by omega)
  have rj := read a j (by omega)
  obtain ⟨z, r, first, f⟩ := combine_spec (limb a i.val) (UScalar.cast .U64 p) neg
  obtain ⟨q, h, div, plus, parts⟩ := upper p r hp
  obtain ⟨v, c, second, s⟩ := combine_spec (limb a j.val) h neg
  obtain ⟨x, left, l⟩ := write a i z (by omega)
  obtain ⟨y, right, u⟩ := write x j v (by omega)
  have same : limb x j.val = limb a j.val := by
    have len : a.val.length = 36 := a.property
    have idx : i.val < a.val.length := by omega
    obtain ⟨b, ex, bx⟩ := spec_imp_exists (Array.update_spec a i z idx)
    rw [left] at ex
    cases ex
    rw [bx]
    simp [limb, List.getElem?_set_ne (show i.val ≠ j.val by omega)]
  obtain ⟨out, run, eq⟩ := spec_imp_exists (loop_spec y neg c k (by omega))
  refine ⟨out, ?_, ?_⟩
  · simp only [deposit, ri, rj, lift, bind_tc_ok, first, div, ej, ek]
    change (do
      let w ← UScalar.cast .U64 q + UScalar.cast_fromBool .U64 r
      let (t,b) ← combine (limb a j.val) w neg
      let d ← a.update i z
      let e ← d.update j t
      deposit_loop e neg b k) = _
    simp only [plus, bind_tc_ok, second, left]
    rw [right]
    exact run
  · rw [eq]
    apply congrArg (fun n : ℤ => n.bmod (2^(36*64)))
    rw [same, vj, pow_succ] at u
    rw [vj] at s
    rw [vk, pow_succ, pow_succ]
    linear_combination l + u + base^i.val * f + base^i.val * base * s +
      base^i.val * polarity neg * parts

end Mhd.WordSum
