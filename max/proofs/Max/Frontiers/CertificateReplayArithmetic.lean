import Max.Generated.CertificateReplaySource
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs

/-! Exact signed arithmetic for the captured strided certificate dot product. -/

namespace Max.CertificateReplayArithmetic

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxCertificateReplaySource.certificate_replay

set_option autoImplicit false

/-- Every address visited by the traversal lies in its backing slice. -/
def SpanInBounds (span : Span) (width : Nat) : Prop :=
  ∀ i < width, span.start.val + i * span.stride.val < span.words.length

/-- The integer coefficient selected from a strided span. -/
def spanValue (span : Span) (i : Nat) : Int :=
  (span.words.val[span.start.val + i * span.stride.val]?.getD 0#i32).val

/-- A traversal with no weights uses a unit weight in each term. -/
def weightAt (weights : Option (Slice U32)) (i : Nat) : Int :=
  match weights with
  | none => 1
  | some w => (w.val[i]?.getD 0#u32).val

def WeightsInBounds (weights : Option (Slice U32)) (width : Nat) : Prop :=
  match weights with
  | none => True
  | some w => width ≤ w.length

/-- A pair of signed words contributes at most 2^62, or 2^94 with an unsigned weight. -/
def termBound (weights : Option (Slice U32)) : Nat :=
  match weights with
  | none => 2 ^ 62
  | some _ => 2 ^ 94

/-- The absolute output bound distinguishes the bare and diagonally weighted sums. -/
def dotBound (weights : Option (Slice U32)) : Nat :=
  match weights with
  | none => 2 ^ 68
  | some _ => 2 ^ 100

def dotTerm (left right : Span) (weights : Option (Slice U32)) (i : Nat) : Int :=
  spanValue left i * spanValue right i * weightAt weights i

theorem i32_abs (x : I32) : x.val.natAbs ≤ 2 ^ 31 := by
  have low : -(2 : Int) ^ 31 ≤ x.val := x.hmin
  have high : x.val < (2 : Int) ^ 31 := x.hmax
  have bound : (x.val.natAbs : Int) ≤ (2 : Int) ^ 31 := by
    rw [Int.natCast_natAbs, abs_le]
    omega
  exact_mod_cast bound

theorem u32_abs (x : U32) : x.val ≤ 2 ^ 32 := x.bv.isLt.le

theorem fits_i128 (z : Int) (bound : z.natAbs ≤ 2 ^ 102) : I128.min ≤ z ∧ z ≤ I128.max := by
  have abs : (z.natAbs : Int) ≤ (2 : Int) ^ 102 := by exact_mod_cast bound
  rw [Int.natCast_natAbs, abs_le] at abs
  rw [I128.min_eq, I128.max_eq]
  omega

theorem widen_i32 (x : I32) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

theorem widen_u32 (x : U32) : (UScalar.hcast .I128 x).val = (x.val : Int) := by
  have bound : (x.val : Int) ≤ IScalar.max .I128 := by
    have small := u32_abs x
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
    omega
  simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I128 x bound

private theorem word_product_abs (x y : I32) : (x.val * y.val).natAbs ≤ 2 ^ 62 := by
  rw [Int.natAbs_mul]
  exact (Nat.mul_le_mul (i32_abs x) (i32_abs y)).trans_eq (by decide)

private theorem weighted_product_abs {p : Int} (hp : p.natAbs ≤ 2 ^ 62) (w : U32) :
    (p * (w.val : Int)).natAbs ≤ 2 ^ 94 := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul hp (u32_abs w)).trans_eq (by decide)

private theorem multiply_words (x y : I32) :
    ∃ p : I128, IScalar.cast .I128 x * IScalar.cast .I128 y = ok p ∧
      p.val = x.val * y.val ∧ p.val.natAbs ≤ 2 ^ 62 := by
  have small := word_product_abs x y
  have fits := fits_i128 _ (small.trans (by decide))
  rw [← widen_i32 x, ← widen_i32 y] at fits
  obtain ⟨p, run, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  rw [widen_i32, widen_i32] at value
  exact ⟨p, run, value, value ▸ small⟩

private theorem multiply_weight (p : I128) (w : U32) (hp : p.val.natAbs ≤ 2 ^ 62) :
    ∃ t : I128, p * UScalar.hcast .I128 w = ok t ∧
      t.val = p.val * (w.val : Int) ∧ t.val.natAbs ≤ 2 ^ 94 := by
  have small := weighted_product_abs hp w
  have fits := fits_i128 _ (small.trans (by decide))
  rw [← widen_u32 w] at fits
  obtain ⟨t, run, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  rw [widen_u32] at value
  exact ⟨t, run, value, value ▸ small⟩

private theorem read_word {α : Type} (words : Slice α) (index : Usize) (fallback : α)
    (bound : index.val < words.length) :
    words.index_usize index = ok (words.val[index.val]?.getD fallback) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

private theorem read_position (words : Slice I32) (start stride i : Usize)
    (valid : start.val + i.val * stride.val < words.length) :
    ∃ offset pos : Usize, i * stride = ok offset ∧ start + offset = ok pos ∧
      words.index_usize pos = ok (words.val[start.val + i.val * stride.val]?.getD 0#i32) := by
  have limit : words.length ≤ Usize.max := words.length_ineq
  obtain ⟨offset, mulRun, mulValue⟩ := spec_imp_exists (Usize.mul_spec (x := i) (y := stride) (by omega))
  obtain ⟨pos, addRun, addValue⟩ := spec_imp_exists (Usize.add_spec (x := start) (y := offset) (by omega))
  have hp : pos.val = start.val + i.val * stride.val := by omega
  refine ⟨offset, pos, mulRun, addRun, ?_⟩
  simpa only [hp] using read_word words pos 0#i32 (by omega)

private theorem full_budget (weights : Option (Slice U32)) : 64 * termBound weights = dotBound weights := by
  cases weights <;> norm_num [termBound, dotBound]

private theorem add_term (weights : Option (Slice U32)) (i : Nat) (total t : I128) (small : i < 64)
    (subtotal : total.val.natAbs ≤ i * termBound weights) (term : t.val.natAbs ≤ termBound weights) :
    ∃ out : I128, total + t = ok out ∧ out.val = total.val + t.val ∧
      out.val.natAbs ≤ (i + 1) * termBound weights := by
  have next : (total.val + t.val).natAbs ≤ (i + 1) * termBound weights := by
    rw [Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add subtotal term)
  have budget : 64 * termBound weights ≤ 2 ^ 102 := by cases weights <;> norm_num [termBound]
  have fits := fits_i128 _ (next.trans ((Nat.mul_le_mul_right _ small).trans budget))
  obtain ⟨out, run, value⟩ := spec_imp_exists (I128.add_spec fits.1 fits.2)
  exact ⟨out, run, value, value ▸ next⟩

theorem dotTerm_abs (left right : Span) (weights : Option (Slice U32)) (i : Nat) :
    (dotTerm left right weights i).natAbs ≤ termBound weights := by
  have product : (spanValue left i * spanValue right i).natAbs ≤ 2 ^ 62 := word_product_abs _ _
  cases weights with
  | none => simpa only [dotTerm, weightAt, mul_one, termBound] using product
  | some w => exact weighted_product_abs product (w.val[i]?.getD 0#u32)

private def applyWeight (weights : Option (Slice U32)) (i : Usize) (p : I128) : Result I128 :=
  match weights with
  | none => ok p
  | some w => do
    let word ← w.index_usize i
    p * UScalar.hcast .I128 word

private theorem applyWeight_spec (weights : Option (Slice U32)) (i : Usize) (p : I128)
    (valid : WeightsInBounds weights (i.val + 1)) (small : p.val.natAbs ≤ 2 ^ 62) :
    ∃ t, applyWeight weights i p = ok t ∧ t.val = p.val * weightAt weights i.val ∧
      t.val.natAbs ≤ termBound weights := by
  cases weights with
  | none => exact ⟨p, rfl, (mul_one _).symm, small⟩
  | some w =>
    have read := read_word w i 0#u32 valid
    obtain ⟨t, scaled, value, bound⟩ := multiply_weight p (w.val[i.val]?.getD 0#u32) small
    exact ⟨t, by simp only [applyWeight, read, bind_tc_ok, scaled], value, bound⟩

private theorem execute_loop (left right : Span) (weights : Option (Slice U32)) (width : Usize)
    (small : width.val ≤ 64) (hl : SpanInBounds left width.val) (hr : SpanInBounds right width.val)
    (hw : WeightsInBounds weights width.val) (i : Usize) (total : I128) (past : i.val ≤ width.val)
    (prefixValue : total.val = ∑ j ∈ Finset.range i.val, dotTerm left right weights j)
    (subtotal : total.val.natAbs ≤ i.val * termBound weights) :
    ∃ out, dot_loop left.words left.start left.stride right.words right.start right.stride
      weights width total i = ok out ∧
      out.val = (∑ j ∈ Finset.range width.val, dotTerm left right weights j) ∧
      out.val.natAbs ≤ dotBound weights := by
  by_cases more : i.val < width.val
  · let x := left.words.val[left.start.val + i.val * left.stride.val]?.getD 0#i32
    let y := right.words.val[right.start.val + i.val * right.stride.val]?.getD 0#i32
    obtain ⟨lo, lp, lmul, ladd, lread⟩ := read_position left.words left.start left.stride i (hl i.val more)
    obtain ⟨ro, rp, rmul, radd, rread⟩ := read_position right.words right.start right.stride i (hr i.val more)
    obtain ⟨p, prun, pval, pbound⟩ := multiply_words x y
    have validWeight : WeightsInBounds weights (i.val + 1) := by
      cases weights with
      | none => trivial
      | some w => exact (Nat.succ_le_of_lt more).trans hw
    obtain ⟨t, trun, tval, tbound⟩ := applyWeight_spec weights i p validWeight pbound
    obtain ⟨next, nrun, nval, nbound⟩ := add_term weights i.val total t (more.trans_le small) subtotal tbound
    have widthFits : width.val ≤ Usize.max := by scalar_tac
    have incFits : i.val + (1#usize : Usize).val ≤ Usize.max := by
      change i.val + 1 ≤ Usize.max
      omega
    obtain ⟨succ, irun, ival⟩ := spec_imp_exists (Usize.add_spec incFits)
    have inc : succ.val = i.val + 1 := ival
    have term : t.val = dotTerm left right weights i.val := by rw [tval, pval]; rfl
    have nextPrefix : next.val = ∑ j ∈ Finset.range succ.val, dotTerm left right weights j := by
      rw [inc, Finset.sum_range_succ, nval, prefixValue, term]
    have body : dot_loop.body left.words left.start left.stride right.words right.start right.stride
        weights width total i = ok (cont (next, succ)) := by
      simp only [dot_loop.body, UScalar.lt_equiv, more, if_true, lmul, ladd, rmul, radd, lread,
        rread, bind_tc_ok, lift]
      change (do
        let prod ← IScalar.cast .I128 x * IScalar.cast .I128 y
        let weighted ← applyWeight weights i prod
        let acc ← total + weighted
        let j ← i + 1#usize
        ok (cont (acc, j))) = _
      simp only [prun, bind_tc_ok, trun, nrun, irun]
    obtain ⟨out, run, value, bound⟩ := execute_loop left right weights width small hl hr hw succ next
      (by omega) nextPrefix (inc ▸ nbound)
    refine ⟨out, ?_, value, bound⟩
    change loop _ (total, i) = _
    rw [loop.eq_1]
    dsimp only
    rw [body]
    exact run
  · have finish : i.val = width.val := by omega
    refine ⟨total, ?_, by rwa [finish] at prefixValue, ?_⟩
    · change loop _ (total, i) = _
      rw [loop.eq_1]
      simp [dot_loop.body, UScalar.lt_equiv, more]
    · exact subtotal.trans ((Nat.mul_le_mul_right _ (past.trans small)).trans_eq (full_budget weights))
termination_by width.val - i.val
decreasing_by omega

/-- At width at most 64 the captured loop returns the exact strided dot product.
The absolute bound is 2^68 for bare products and 2^100 for weighted products. -/
theorem dot_spec (left right : Span) (weights : Option (Slice U32)) (width : Usize)
    (small : width.val ≤ 64) (hl : SpanInBounds left width.val) (hr : SpanInBounds right width.val)
    (hw : WeightsInBounds weights width.val) :
    ∃ out, dot left right weights width = ok out ∧
      out.val = (∑ i ∈ Finset.range width.val, dotTerm left right weights i) ∧
      out.val.natAbs ≤ dotBound weights := by
  exact execute_loop left right weights width small hl hr hw 0#usize 0#i128 (by simp)
    (by simp) (by simp)

/-- info: 'Max.CertificateReplayArithmetic.fits_i128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fits_i128

/-- info: 'Max.CertificateReplayArithmetic.widen_u32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms widen_u32

/-- info: 'Max.CertificateReplayArithmetic.dotTerm_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dotTerm_abs

/-- info: 'Max.CertificateReplayArithmetic.dot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dot_spec

end Max.CertificateReplayArithmetic
