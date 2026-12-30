import Navier.ExactSumCapture.Products
import Navier.ExactRoundCapture.Scan

/-! The two-carry multiplication loop, including the two low padding words and the final high digits. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.UnitSignCapture (radix value digit_lt value_succ value_set_next)
open Navier.ExactRoundCapture (magnitude read)

namespace Report

theorem mul_add_spec (x a carry : U64) :
    ∃ lo hi, kulisch.mul_add_digit x a carry = ok (lo, hi) ∧
      lo.val + hi.val * radix = x.val * a.val + carry.val := by
  obtain ⟨p, mul, equal, bound⟩ := multiply x a
  obtain ⟨w, add, sum⟩ := spec_imp_exists (U128.add_spec (x := p)
    (y := core.convert.num.FromU128U64.from carry) (by
      rw [core.convert.num.FromU128U64.from_val_eq]
      have := digit_lt carry
      unfold radix at *
      scalar_tac))
  rw [core.convert.num.FromU128U64.from_val_eq, equal] at sum
  obtain ⟨high, shift, _, cast, eq⟩ := halves w
  refine ⟨UScalar.cast .U64 w, UScalar.cast .U64 high, ?_, by rw [cast, eq, sum]⟩
  simp only [kulisch.mul_add_digit, lift, mul, add, shift, bind_tc_ok]

private theorem write (xs : Words) (i : Usize) (x : U64) (inside : i.val < xs.val.length) :
    ∃ ys, Slice.update xs i x = ok ys ∧ ys.val.length = xs.val.length ∧
      value ys.val (i.val+1) = value xs.val i.val + x.val * radix^i.val := by
  obtain ⟨_, call, rfl⟩ := spec_imp_exists (Slice.update_spec xs i x inside)
  exact ⟨_, call, by simp [Slice.set_val_eq],
    by rw [Slice.set_val_eq, value_set_next xs.val _ _ inside]⟩

/-- The unresolved part of the product consists of both carries,
with the first still awaiting multiplication by the second factor. -/
def Partial (xs : Words) (a b : U64) (ys : Words) (ca cb : U64) (i : ℕ) : Prop :=
  value ys.val (i + 2) + (ca.val * b.val + cb.val) * radix^(i+2) =
    value xs.val i * a.val * b.val * radix^2

private theorem advance (xs ys out : Words) (a b ca cb lo ha d hb : U64) (i : ℕ)
    (before : Partial xs a b ys ca cb i)
    (left : lo.val + ha.val * radix = xs.val[i]!.val * a.val + ca.val)
    (right : d.val + hb.val * radix = lo.val * b.val + cb.val)
    (stored : value out.val (i+2+1) = value ys.val (i+2) + d.val * radix^(i+2)) :
    Partial xs a b out ha hb (i+1) := by
  unfold Partial at *
  rw [show i+1+2 = i+2+1 by omega, stored, value_succ xs.val]
  zify at before left right ⊢
  simp only [pow_add, pow_one] at before ⊢
  linear_combination before + (radix : ℤ)^i * (radix : ℤ)^2 * ((b.val : ℤ) * left + right)

private theorem loop_spec (xs : Words) (a b : U64) (out : Words)
    (room : out.val.length = xs.val.length + 4) (pad : value out.val 2 = 0) :
    kulisch.padded_product_loop xs a b out 0#u64 0#u64 0#usize ⦃ r =>
      r.1.val.length = out.val.length ∧ r.2.2.2.val = xs.val.length ∧
        Partial xs a b r.1 r.2.1 r.2.2.1 r.2.2.2.val ⦄ := by
  unfold kulisch.padded_product_loop
  apply loop.spec_decr_nat
    (measure := fun s : Words × U64 × U64 × Usize => xs.val.length - s.2.2.2.val)
    (inv := fun s => s.1.val.length = out.val.length ∧ s.2.2.2.val ≤ xs.val.length ∧
      Partial xs a b s.1 s.2.1 s.2.2.1 s.2.2.2.val)
  · rintro ⟨ys, ca, cb, i⟩ ⟨width, bound, eq⟩
    dsimp only at width bound eq ⊢
    rw [kulisch.padded_product_loop.body]
    by_cases run : i < xs.len
    · have inside : i.val < xs.val.length := run
      obtain ⟨low, ha, mulA, left⟩ := mul_add_spec xs.val[i.val]! a ca
      obtain ⟨digit, hb, mulB, right⟩ := mul_add_spec low b cb
      obtain ⟨k, index, hk⟩ := spec_imp_exists (Usize.add_spec
        (x := i) (y := 2#usize) (by scalar_tac))
      change k.val = i.val + 2 at hk
      obtain ⟨ts, put, size, more⟩ := write ys k digit (by omega)
      obtain ⟨j, add, hj⟩ := spec_imp_exists (Usize.add_spec
        (x := i) (y := 1#usize) (by scalar_tac))
      change j.val = i.val + 1 at hj
      simp! only [if_pos run, read xs i inside, bind_tc_ok, mulA, mulB, index, put, add, spec_ok]
      rw [hk] at more
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rw [hj]
      exact advance _ _ _ _ _ _ _ _ _ _ _ _ eq left right more
    · simp only [if_neg run, spec_ok]
      exact ⟨width, by scalar_tac, eq⟩
  · refine ⟨rfl, Nat.zero_le _, ?_⟩
    simp [Partial, pad, Navier.UnitSignCapture.value_zero]

private theorem flush (out : Words) (b ca cb : U64) (i : Usize)
    (room : out.val.length = i.val + 4) :
    ∃ result, (do let (low, high) ← kulisch.mul_add_digit ca b cb
                  let k ← i + 2#usize
                  let first ← Slice.update out k low
                  let j ← i + 3#usize
                  Slice.update first j high) = ok result ∧
      result.val.length = out.val.length ∧
      magnitude result = value out.val (i.val+2) + (ca.val * b.val + cb.val) * radix^(i.val+2) := by
  obtain ⟨low, high, mul, eq⟩ := mul_add_spec ca b cb
  obtain ⟨k, index, hk⟩ := spec_imp_exists (Usize.add_spec
    (x := i) (y := 2#usize) (by scalar_tac))
  obtain ⟨j, last, hj⟩ := spec_imp_exists (Usize.add_spec
    (x := i) (y := 3#usize) (by scalar_tac))
  change k.val = i.val + 2 at hk
  change j.val = i.val + 3 at hj
  obtain ⟨first, put, size, left⟩ := write out k low (by omega)
  obtain ⟨result, save, len, right⟩ := write first j high (by omega)
  refine ⟨result, by simp! only [mul, index, put, last, save, bind_tc_ok], len.trans size, ?_⟩
  rw [magnitude, show result.val.length = j.val + 1 by omega, right,
    show j.val = k.val + 1 by omega, left, hk, pow_succ, ← eq]
  ring

/-- The entire output slice is initialized, even for an empty input.
A full product is shifted by 128 before any division. -/
theorem product_spec (xs : Words) (a b : U64) (out : Words)
    (room : out.val.length = xs.val.length + 4) :
    kulisch.padded_product xs a b out ⦃ ys =>
      ys.val.length = xs.val.length + 4 ∧
        magnitude ys = magnitude xs * a.val * b.val * radix^2 ⦄ := by
  obtain ⟨first, clear, size, low⟩ := write out 0#usize 0#u64 (by scalar_tac)
  obtain ⟨initial, pad, width, next⟩ := write first 1#usize 0#u64 (by scalar_tac)
  have zero : value initial.val 2 = 0 := by
    simp [Navier.UnitSignCapture.value_zero] at low next
    exact next.trans low
  obtain ⟨⟨ys, ca, cb, i⟩, run, len, stop, partialEq⟩ :=
    spec_imp_exists (loop_spec xs a b initial (by omega) zero)
  dsimp only at len stop partialEq
  obtain ⟨result, done, final, eq⟩ := flush ys b ca cb i (by omega)
  simp! only [kulisch.padded_product, clear, pad, run, bind_tc_ok]
  rw [done, spec_ok]
  refine ⟨by omega, ?_⟩
  rw [eq, partialEq, stop]
  rfl

end Report

/-- info: 'Navier.ExactSumCapture.Report.mul_add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.mul_add_spec

/-- info: 'Navier.ExactSumCapture.Report.product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.product_spec

end
end Navier.ExactSumCapture
