import Max.Generated.WorkCurlSource
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs

/-! Exact arithmetic of the extracted work and curl replay. -/

namespace Max.WorkCurlArithmetic

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxWorkCurlSource.work_curl.kernel

set_option autoImplicit false

private theorem index_usize {α : Type} (xs : Slice α) (index : Usize) (fallback : α)
    (bound : index.val < xs.length) :
    xs.index_usize index = ok ((xs.val[index.val]?).getD fallback) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

private theorem i32_bound (x : I32) : x.val.natAbs ≤ 2 ^ 31 := by
  have low : -(2 : Int) ^ 31 ≤ x.val := x.hmin
  have high : x.val < (2 : Int) ^ 31 := x.hmax
  have absolute : (x.val.natAbs : Int) ≤ (2 : Int) ^ 31 := by
    rw [Int.natCast_natAbs, abs_le]
    omega
  exact_mod_cast absolute

private theorem i64_bound (x : I64) : x.val.natAbs ≤ 2 ^ 63 := by
  have low : -(2 : Int) ^ 63 ≤ x.val := x.hmin
  have high : x.val < (2 : Int) ^ 63 := x.hmax
  have absolute : (x.val.natAbs : Int) ≤ (2 : Int) ^ 63 := by
    rw [Int.natCast_natAbs, abs_le]
    omega
  exact_mod_cast absolute

private theorem range128 (x : Int) (bound : x.natAbs ≤ 2 ^ 101) :
    I128.min ≤ x ∧ x ≤ I128.max := by
  have absolute : (x.natAbs : Int) ≤ (2 : Int) ^ 101 := by exact_mod_cast bound
  rw [Int.natCast_natAbs, abs_le] at absolute
  rw [I128.min_eq, I128.max_eq]
  omega

private def termBound : Nat := 2 ^ 94

private theorem product_bound (x : I32) (y : I64) :
    (x.val * y.val).natAbs ≤ termBound := by
  rw [Int.natAbs_mul]
  exact (Nat.mul_le_mul (i32_bound x) (i64_bound y)).trans_eq (by decide)

private theorem multiply (x : I32) (y : I64) :
    ∃ p : I128, IScalar.cast .I128 x * IScalar.cast .I128 y = ok p ∧
      p.val = x.val * y.val := by
  have hx : (IScalar.cast .I128 x).val = x.val :=
    IScalar.val_mod_pow_greater_numBits .I128 x (by decide)
  have hy : (IScalar.cast .I128 y).val = y.val :=
    IScalar.val_mod_pow_greater_numBits .I128 y (by decide)
  have fits : I128.min ≤ (IScalar.cast .I128 x).val * (IScalar.cast .I128 y).val ∧
      (IScalar.cast .I128 x).val * (IScalar.cast .I128 y).val ≤ I128.max := by
    rw [hx, hy]
    exact range128 _ ((product_bound x y).trans (by decide))
  obtain ⟨p, ran, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  exact ⟨p, ran, by rw [value, hx, hy]⟩

/-- Multiplying a right-hand side by the positive witness scale fits in i128
for every signed 32-bit right-hand side and unsigned 64-bit scale. -/
theorem scale_rhs (x : I32) (d : U64) :
    ∃ p : I128, IScalar.cast .I128 x * UScalar.hcast .I128 d = ok p ∧
      p.val = x.val * (d.val : Int) := by
  have hx : (IScalar.cast .I128 x).val = x.val :=
    IScalar.val_mod_pow_greater_numBits .I128 x (by decide)
  have limit : d.val ≤ (2 : Nat) ^ 64 := d.bv.isLt.le
  have max128 : IScalar.max .I128 = I128.max := by
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
  have fitScale : d.val ≤ IScalar.max .I128 := by
    rw [max128, I128.max_eq]
    exact_mod_cast (limit.trans
      (by decide : (2 : Nat) ^ 64 ≤ 170141183460469231731687303715884105727))
  obtain ⟨w, wRun, wVal⟩ := spec_imp_exists (UScalar.hcast_inBounds_spec .I128 d fitScale)
  have hw : UScalar.hcast .I128 d = w := by
    simpa [lift] using wRun
  have abs : (x.val * (d.val : Int)).natAbs ≤ (2 : Nat) ^ 101 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul (i32_bound x) limit).trans (by decide)
  have fits : I128.min ≤ (IScalar.cast .I128 x).val * w.val ∧
      (IScalar.cast .I128 x).val * w.val ≤ I128.max := by
    rw [hx, wVal]
    exact range128 _ abs
  obtain ⟨p, ran, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  exact ⟨p, by rwa [hw], by rw [value, hx, wVal]⟩

private theorem add_budget (x y : I128) {a b : Nat} (hx : x.val.natAbs ≤ a)
    (hy : y.val.natAbs ≤ b) (budget : a + b ≤ 2 ^ 101) :
    ∃ out : I128, x + y = ok out ∧ out.val = x.val + y.val ∧ out.val.natAbs ≤ a + b := by
  have bound := (Int.natAbs_add_le x.val y.val).trans (Nat.add_le_add hx hy)
  have fits := range128 _ (bound.trans budget)
  obtain ⟨out, ran, value⟩ := spec_imp_exists (I128.add_spec fits.1 fits.2)
  exact ⟨out, ran, value, value ▸ bound⟩

/-- The combined work and curl dot products fit in the signed accumulator. -/
theorem add_small (x y : I128) (hx : x.val.natAbs ≤ 2 ^ 100) (hy : y.val.natAbs ≤ 2 ^ 100) :
    ∃ out : I128, x + y = ok out ∧ out.val = x.val + y.val := by
  obtain ⟨out, ran, value, _⟩ := add_budget x y hx hy (by decide)
  exact ⟨out, ran, value⟩

private def term (coefficients : Slice I32) (start stride : Usize) (weights : Slice I64)
    (i : Nat) : Int :=
  (coefficients.val[start.val + i * stride.val]?.getD 0#i32).val *
    (weights.val[i]?.getD 0#i64).val

private theorem execute_loop (coefficients : Slice I32) (start stride : Usize) (weights : Slice I64)
    (width : weights.length ≤ 64)
    (valid : ∀ i < weights.length, start.val + i * stride.val < coefficients.length)
    (index : Usize) (total : I128) (past : index.val ≤ weights.length)
    (prefixValue : total.val = ∑ i ∈ Finset.range index.val, term coefficients start stride weights i)
    (subtotal : total.val.natAbs ≤ index.val * termBound) :
    ∃ out : I128, dot_loop coefficients start stride weights total index = ok out ∧
      out.val = (∑ i ∈ Finset.range weights.length, term coefficients start stride weights i) ∧
      out.val.natAbs ≤ 2 ^ 100 := by
  by_cases within : index.val < weights.length
  · have cell : start.val + index.val * stride.val < coefficients.length := valid index.val within
    have coeffFits : coefficients.length ≤ Usize.max := coefficients.length_ineq
    obtain ⟨offset, ranMul, offsetVal⟩ := spec_imp_exists (Usize.mul_spec (x := index)
      (y := stride) (by omega))
    obtain ⟨position, ranAdd, positionVal⟩ := spec_imp_exists (Usize.add_spec (x := start)
      (y := offset) (by omega))
    have atPosition : position.val = start.val + index.val * stride.val := by omega
    have positionBound : position.val < coefficients.length := by omega
    let x := coefficients.val[position.val]?.getD 0#i32
    let y := weights.val[index.val]?.getD 0#i64
    have readX : coefficients.index_usize position = ok x :=
      index_usize coefficients position 0#i32 positionBound
    have readY : weights.index_usize index = ok y :=
      index_usize weights index 0#i64 within
    obtain ⟨product, ranProduct, productVal⟩ := multiply x y
    have productBound : product.val.natAbs ≤ termBound := by rw [productVal]; exact product_bound x y
    have budget : index.val * termBound + termBound ≤ 2 ^ 100 := by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right termBound ((Nat.succ_le_of_lt within).trans width)).trans_eq
        (by decide)
    obtain ⟨next, ranSum, nextVal, nextBound⟩ :=
      add_budget total product subtotal productBound (budget.trans (by decide))
    have weightFits : weights.length ≤ Usize.max := weights.length_ineq
    have indexFits : index.val + (1#usize : Usize).val ≤ Usize.max := by
      change index.val + 1 ≤ Usize.max
      omega
    obtain ⟨following, ranIncrease, followingVal⟩ := spec_imp_exists (Usize.add_spec indexFits)
    have inc : following.val = index.val + 1 := followingVal
    have productTerm : product.val = term coefficients start stride weights index.val := by
      rw [productVal]
      simp only [term, x, y, atPosition]
    have nextPrefix : next.val =
        ∑ i ∈ Finset.range following.val, term coefficients start stride weights i := by
      rw [inc, Finset.sum_range_succ, nextVal, prefixValue, productTerm]
    have tailBudget : next.val.natAbs ≤ following.val * termBound := by
      rwa [inc, Nat.add_mul, Nat.one_mul]
    have body : dot_loop.body coefficients start stride weights total index =
        ok (cont (next, following)) := by
      simp only [dot_loop.body, UScalar.lt_equiv, Slice.len_val, within, if_true, ranMul, ranAdd,
        bind_tc_ok, readX, readY, lift, ranProduct, ranSum, ranIncrease]
    obtain ⟨out, ran, exactValue, bound⟩ := execute_loop coefficients start stride weights width
      valid following next (by omega) nextPrefix tailBudget
    refine ⟨out, ?_, exactValue, bound⟩
    change loop _ (total, index) = _
    rw [loop.eq_1]
    dsimp only
    rw [body]
    exact ran
  · have stop : index.val = weights.length := by omega
    refine ⟨total, ?_, by rwa [stop] at prefixValue, ?_⟩
    · change loop _ (total, index) = _
      rw [loop.eq_1]
      simp [dot_loop.body, within, UScalar.lt_equiv]
    · apply subtotal.trans
      exact (Nat.mul_le_mul_right termBound (past.trans width)).trans_eq (by decide)
termination_by weights.length - index.val
decreasing_by omega

private theorem execution (coefficients : Slice I32) (start stride : Usize) (weights : Slice I64)
    (width : weights.length ≤ 64)
    (valid : ∀ i < weights.length, start.val + i * stride.val < coefficients.length) :
    ∃ out : I128, dot coefficients start stride weights = ok out ∧
      out.val = (∑ i ∈ Finset.range weights.length, term coefficients start stride weights i) ∧
      out.val.natAbs ≤ 2 ^ 100 := by
  unfold dot
  exact execute_loop coefficients start stride weights width valid 0#usize 0#i128
    (by simp) (by simp) (by simp)

/-- The captured strided dot product reads exactly the selected coefficients
and sums their signed products in exact integer arithmetic. -/
theorem dot_spec (coefficients : Slice I32) (start stride : Usize) (weights : Slice I64)
    (width : weights.length ≤ 64)
    (valid : ∀ i < weights.length, start.val + i * stride.val < coefficients.length) :
    ∃ out : I128, dot coefficients start stride weights = ok out ∧
      out.val = ∑ i ∈ Finset.range weights.length,
        (coefficients.val[start.val + i * stride.val]?.getD 0#i32).val *
          (weights.val[i]?.getD 0#i64).val := by
  obtain ⟨out, ran, value, _⟩ := execution coefficients start stride weights width valid
  exact ⟨out, ran, value⟩

theorem dot_bound (coefficients : Slice I32) (start stride : Usize) (weights : Slice I64)
    (width : weights.length ≤ 64)
    (valid : ∀ i < weights.length, start.val + i * stride.val < coefficients.length)
    {out : I128} (ran : dot coefficients start stride weights = ok out) :
    out.val.natAbs ≤ 2 ^ 100 := by
  obtain ⟨p, hp, _, bound⟩ := execution coefficients start stride weights width valid
  rw [ran] at hp
  cases hp
  exact bound

end Max.WorkCurlArithmetic
