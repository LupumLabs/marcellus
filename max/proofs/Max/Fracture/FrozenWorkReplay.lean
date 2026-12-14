import Max.Generated.FrozenWorkSource
import Max.Whitney.CurlBudgetScans
import Max.Fracture.FrozenWorkReceipt
import Mathlib.Algebra.BigOperators.Field

/-! Exact admission and signed evaluation for the extracted frozen-work replay. -/

namespace Max.FrozenWorkReplay

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxFrozenWorkSource
open CurlBudgetScans Matrix

set_option autoImplicit false

private theorem scale_spec (x y : U32) :
    ∃ d : U64, UScalar.cast .U64 x * UScalar.cast .U64 y = ok d ∧ d.val = x.val * y.val := by
  have widen (u : U32) : (UScalar.cast .U64 u).val = u.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U64 u (by decide)
  have bound (u : U32) : u.val ≤ 2 ^ 32 - 1 := by
    have h : u.val < 2 ^ 32 := u.bv.isLt
    omega
  obtain ⟨d, run, value⟩ := spec_imp_exists (U64.mul_spec
    (x := UScalar.cast .U64 x) (y := UScalar.cast .U64 y) (by
      rw [widen, widen]
      exact (Nat.mul_le_mul (bound x) (bound y)).trans (by rw [U64.max_eq]; decide)))
  exact ⟨d, run, by rw [value, widen, widen]⟩

private theorem widen128 {ty : UScalarTy} (d : UScalar ty) (small : d.val < 2 ^ 64) :
    (UScalar.hcast .I128 d).val = (d.val : ℤ) := by
  have fits : (d.val : ℤ) ≤ IScalar.max .I128 := by
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
    omega
  simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I128 d fits

private theorem scale_moment (x : I64) (d : U64) :
    ∃ p : I128, IScalar.cast .I128 x * UScalar.hcast .I128 d = ok p ∧
      p.val = x.val * (d.val : ℤ) := by
  have widen : (IScalar.cast .I128 x).val = x.val :=
    IScalar.val_mod_pow_greater_numBits .I128 x (by decide)
  have small : d.val < 2 ^ 64 := d.bv.isLt
  have boundX : x.val.natAbs ≤ 2 ^ 63 := by
    have low : -(2 : ℤ) ^ 63 ≤ x.val := x.hmin
    have high : x.val < (2 : ℤ) ^ 63 := x.hmax
    have abs : (x.val.natAbs : ℤ) ≤ (2 : ℤ) ^ 63 := by
      rw [Int.natCast_natAbs, abs_le]
      omega
    exact_mod_cast abs
  have boundD : d.val ≤ 2 ^ 64 - 1 := by omega
  have product : (x.val * (d.val : ℤ)).natAbs < (2 : Nat) ^ 127 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul boundX boundD).trans_lt (by decide)
  have abs : ((x.val * (d.val : ℤ)).natAbs : ℤ) < (2 : ℤ) ^ 127 := by
    exact_mod_cast product
  rw [Int.natCast_natAbs, abs_lt] at abs
  have fits :
      I128.min ≤ (IScalar.cast .I128 x).val * (UScalar.hcast .I128 d).val ∧
      (IScalar.cast .I128 x).val * (UScalar.hcast .I128 d).val ≤ I128.max := by
    rw [widen, widen128 d small, I128.min_eq, I128.max_eq]
    omega
  obtain ⟨p, run, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  exact ⟨p, run, by rw [value, widen, widen128 d small]⟩

private theorem checked_mul_matches (left factor claimed : I128) :
    I128.checked_mul left factor = some claimed ↔ left.val * factor.val = claimed.val := by
  have spec := I128.checked_mul_bv_spec left factor
  change core.num.checked_mul_IScalar left factor = some claimed ↔ _
  cases h : core.num.checked_mul_IScalar left factor with
  | none =>
    rw [h] at spec
    constructor
    · intro impossible
      cases impossible
    · intro equality
      exfalso
      apply spec
      rw [equality, I128.min_eq, I128.max_eq]
      have low : -(2 : ℤ) ^ 127 ≤ claimed.val := claimed.hmin
      have high : claimed.val < (2 : ℤ) ^ 127 := claimed.hmax
      omega
  | some value =>
    rw [h] at spec
    rw [Option.some.injEq, IScalar.eq_equiv, spec.2.2.1]

/-- The extracted scan gives the first violated integer row equation, including a
row whose computed scaled product overflows. -/
theorem first_mismatch_spec (columns : Usize) (gram : Slice I32) (gramDenominator : U32)
    (source : Slice I64) (sourceDenominator : U32) (moments : Slice I64) (momentDenominator : U32)
    (width : columns.val ≤ 64) (layout : gram.length = moments.length * columns.val)
    (sourceShape : source.length = columns.val) :
    ∃ out, frozen_work.kernel.first_mismatch columns gram gramDenominator source sourceDenominator
      moments momentDenominator = ok out ∧ FirstMismatch moments.length (fun i =>
        rowPairing columns gram source i * (momentDenominator.val : ℤ) =
          entry64 moments i * (gramDenominator.val : ℤ) * (sourceDenominator.val : ℤ)) out := by
  obtain ⟨scale, scaleRun, scaleVal⟩ := scale_spec gramDenominator sourceDenominator
  let pass (i : Nat) := rowPairing columns gram source i * (momentDenominator.val : ℤ) =
    entry64 moments i * (gramDenominator.val : ℤ) * (sourceDenominator.val : ℤ)
  let body := frozen_work.kernel.first_mismatch_loop.body columns gram source moments
    momentDenominator scale
  have denominatorSmall : momentDenominator.val < 2 ^ 32 := momentDenominator.bv.isLt
  have denominatorValue := widen128 momentDenominator (denominatorSmall.trans (by decide))
  have step (i : Usize) (hi : i.val < moments.length) :
      ∃ next : Usize, next.val = i.val + 1 ∧
        body i = ok (if pass i.val then cont next else done (some i)) := by
    have offsetBound := Nat.mul_le_mul_right columns.val hi.le
    rw [← layout] at offsetBound
    obtain ⟨start, offsetRun, startVal⟩ :=
      spec_imp_exists (Usize.mul_spec (x := i) (y := columns) (offsetBound.trans gram.length_ineq))
    have addresses (j : Nat) (hj : j < source.length) :
        start.val + j * (1#usize : Usize).val < gram.length := by
      have nextRow := Nat.mul_le_mul_right columns.val (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul, ← layout] at nextRow
      rw [startVal, show (1#usize : Usize).val = 1 by rfl, Nat.mul_one]
      omega
    obtain ⟨expected, dotRun, expectedVal⟩ :=
      WorkCurlArithmetic.dot_spec gram start 1#usize source (sourceShape ▸ width) addresses
    have dotCaptured : work_curl.kernel.dot gram start 1#usize source = ok expected := dotRun
    have expectedPairing : expected.val = rowPairing columns gram source i.val := by
      simpa only [rowPairing, entry32, entry64, startVal, sourceShape,
        show (1#usize : Usize).val = 1 by rfl, Nat.mul_one] using expectedVal
    let numerator := moments.val[i.val]?.getD 0#i64
    have read : moments.index_usize i = ok numerator := by
      simp [numerator, Slice.index_usize, List.getElem?_eq_getElem hi]
    obtain ⟨claimed, momentRun, momentVal⟩ := scale_moment numerator scale
    obtain ⟨next, nextRun, nextVal⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by
      have capacity : moments.length ≤ Usize.max := moments.length_ineq
      change i.val + 1 ≤ Usize.max
      omega))
    have comparison :
        I128.checked_mul expected (UScalar.hcast .I128 momentDenominator) = some claimed ↔
          pass i.val := by
      rw [checked_mul_matches, expectedPairing, denominatorValue, momentVal, scaleVal, Nat.cast_mul,
        ← mul_assoc]
      rfl
    refine ⟨next, nextVal, ?_⟩
    simp only [body, frozen_work.kernel.first_mismatch_loop.body, UScalar.lt_equiv,
      Slice.len_val, hi, if_true, offsetRun, bind_tc_ok, dotCaptured, read, lift, momentRun]
    cases checked : I128.checked_mul expected (UScalar.hcast .I128 momentDenominator) with
    | none =>
      have bad : ¬ pass i.val := by
        intro good
        have impossible : none = some claimed := checked.symm.trans (comparison.mpr good)
        cases impossible
      rw [if_neg bad]
    | some product =>
      have equal : product = claimed ↔ pass i.val := by
        simpa only [checked, Option.some.injEq] using comparison
      simp only [equal, nextRun, bind_tc_ok]
      split <;> rfl
  have stop (i : Usize) (hi : moments.length ≤ i.val) : body i = ok (done none) := by
    simp [body, frozen_work.kernel.first_mismatch_loop.body, UScalar.lt_equiv, Nat.not_lt.mpr hi]
  obtain ⟨out, scanned, verdict⟩ :=
    first_mismatch_scan body moments.length pass step stop 0#usize (by simp)
  refine ⟨out, ?_, verdict⟩
  simpa only [frozen_work.kernel.first_mismatch, lift, bind_tc_ok, scaleRun,
    frozen_work.kernel.first_mismatch_loop, body] using scanned

/-- The extracted evaluator returns the exact signed dot numerator and product denominator. -/
theorem evaluate_spec (tests : Slice I32) (testDenominator : U32) (moments : Slice I64)
    (momentDenominator : U32) (height : moments.length ≤ 64) (testShape : tests.length = moments.length) :
    ∃ (n : I128) (d : U64), frozen_work.kernel.evaluate tests testDenominator moments momentDenominator =
      ok (n, d) ∧ n.val = ∑ i ∈ Finset.range moments.length, entry32 tests i * entry64 moments i ∧
        d.val = testDenominator.val * momentDenominator.val := by
  have addresses (i : Nat) (hi : i < moments.length) :
      (0#usize : Usize).val + i * (1#usize : Usize).val < tests.length := by
    simpa only [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl,
      Nat.zero_add, Nat.mul_one, testShape] using hi
  obtain ⟨n, dotRun, value⟩ := WorkCurlArithmetic.dot_spec tests 0#usize 1#usize moments height addresses
  have dotCaptured : work_curl.kernel.dot tests 0#usize 1#usize moments = ok n := dotRun
  obtain ⟨d, scaleRun, scaleVal⟩ := scale_spec testDenominator momentDenominator
  refine ⟨n, d, ?_, ?_, scaleVal⟩
  · simp only [frozen_work.kernel.evaluate, dotCaptured, bind_tc_ok, lift, scaleRun]
  · simpa only [entry32, entry64, show (0#usize : Usize).val = 0 by rfl,
      show (1#usize : Usize).val = 1 by rfl, Nat.zero_add, Nat.mul_one] using value

/-- Decode a row-major cross Gram in its common denominator. -/
def gramRat (columns : Usize) (gram : Slice I32) (denominator : U32) (rows : Nat) :
    Matrix (Fin rows) (Fin columns.val) ℚ :=
  Matrix.of fun i j => (entry32 gram (i.val * columns.val + j.val) : ℚ) / denominator.val

/-- Decode the signed test coefficients. -/
def vector32 (numerators : Slice I32) (denominator : U32) (size : Nat) : Fin size → ℚ :=
  fun i => (entry32 numerators i.val : ℚ) / denominator.val

/-- Decode the signed source coefficients or retained moments. -/
def vector64 (numerators : Slice I64) (denominator : U32) (size : Nat) : Fin size → ℚ :=
  fun i => (entry64 numerators i.val : ℚ) / denominator.val

private theorem row_matches_iff (columns : Usize) (gram : Slice I32) (gramDenominator : U32)
    (source : Slice I64) (sourceDenominator : U32) (moments : Slice I64) (momentDenominator : U32)
    (gramPos : 0 < gramDenominator.val) (sourcePos : 0 < sourceDenominator.val)
    (momentPos : 0 < momentDenominator.val) (i : Fin moments.length) :
    rowPairing columns gram source i.val * (momentDenominator.val : ℤ) =
        entry64 moments i.val * (gramDenominator.val : ℤ) * (sourceDenominator.val : ℤ) ↔
      vector64 moments momentDenominator moments.length i =
        (gramRat columns gram gramDenominator moments.length *ᵥ
          vector64 source sourceDenominator columns.val) i := by
  have hg : (gramDenominator.val : ℚ) ≠ 0 := by exact_mod_cast gramPos.ne'
  have hs : (sourceDenominator.val : ℚ) ≠ 0 := by exact_mod_cast sourcePos.ne'
  have hm : (momentDenominator.val : ℚ) ≠ 0 := by exact_mod_cast momentPos.ne'
  have matrixValue :
      (gramRat columns gram gramDenominator moments.length *ᵥ
        vector64 source sourceDenominator columns.val) i = (rowPairing columns gram source i.val : ℚ) /
        ((gramDenominator.val : ℚ) * sourceDenominator.val) := by
    simp only [Matrix.mulVec, dotProduct, gramRat, Matrix.of_apply, vector64, div_mul_div_comm,
      ← Finset.sum_div, rowPairing, Int.cast_sum, Int.cast_mul, ← Fin.sum_univ_eq_sum_range]
  rw [matrixValue]
  simp only [vector64, div_eq_div_iff hm (mul_ne_zero hg hs), ← mul_assoc]
  constructor <;> intro h <;> exact_mod_cast h.symm

/-- With positive denominators, the extracted scan accepts exactly the retained moments
of the designated source in the decoded test frame. -/
theorem first_mismatch_eq_none_iff (columns : Usize) (gram : Slice I32) (gramDenominator : U32)
    (source : Slice I64) (sourceDenominator : U32) (moments : Slice I64) (momentDenominator : U32)
    (width : columns.val ≤ 64) (layout : gram.length = moments.length * columns.val)
    (sourceShape : source.length = columns.val) (gramPos : 0 < gramDenominator.val)
    (sourcePos : 0 < sourceDenominator.val) (momentPos : 0 < momentDenominator.val) :
    frozen_work.kernel.first_mismatch columns gram gramDenominator source sourceDenominator
      moments momentDenominator = ok none ↔
      FrozenWorkReceipt.MomentsBound (gramRat columns gram gramDenominator moments.length)
        (vector64 source sourceDenominator columns.val) (vector64 moments momentDenominator moments.length) := by
  obtain ⟨out, replay, verdict⟩ := first_mismatch_spec columns gram gramDenominator source
    sourceDenominator moments momentDenominator width layout sourceShape
  have rows := row_matches_iff columns gram gramDenominator source sourceDenominator moments
    momentDenominator gramPos sourcePos momentPos
  constructor
  · intro accepted i
    have result : out = none := Result.ok.inj (replay.symm.trans accepted)
    subst out
    exact (rows i).mp (verdict i.val i.isLt)
  · intro bound
    cases out with
    | none => exact replay
    | some i =>
      obtain ⟨hi, bad, _⟩ := verdict
      exact (bad ((rows ⟨i.val, hi⟩).mpr (bound ⟨i.val, hi⟩))).elim

/-- Decoding the evaluator's output yields the rational signed work on the given test. -/
theorem evaluate_rat_spec (tests : Slice I32) (testDenominator : U32) (moments : Slice I64)
    (momentDenominator : U32) (height : moments.length ≤ 64) (testShape : tests.length = moments.length)
    (testPos : 0 < testDenominator.val) (momentPos : 0 < momentDenominator.val) :
    ∃ (n : I128) (d : U64), frozen_work.kernel.evaluate tests testDenominator moments momentDenominator =
      ok (n, d) ∧ (n.val : ℚ) / (d.val : ℚ) =
        vector32 tests testDenominator moments.length ⬝ᵥ vector64 moments momentDenominator moments.length := by
  obtain ⟨n, d, run, numerator, denominator⟩ :=
    evaluate_spec tests testDenominator moments momentDenominator height testShape
  refine ⟨n, d, run, ?_⟩
  have positive : 0 < (testDenominator.val : ℚ) * momentDenominator.val := by
    exact_mod_cast Nat.mul_pos testPos momentPos
  rw [numerator, denominator, Nat.cast_mul]
  apply (div_eq_iff positive.ne').mpr
  simp only [dotProduct, vector32, vector64, div_mul_div_comm, ← Finset.sum_div, Int.cast_sum,
    Int.cast_mul, ← Fin.sum_univ_eq_sum_range, div_mul_cancel₀ _ positive.ne']

end Max.FrozenWorkReplay

/-- info: 'Max.FrozenWorkReplay.first_mismatch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.FrozenWorkReplay.first_mismatch_spec

/-- info: 'Max.FrozenWorkReplay.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.FrozenWorkReplay.evaluate_spec

/-- info: 'Max.FrozenWorkReplay.first_mismatch_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.FrozenWorkReplay.first_mismatch_eq_none_iff

/-- info: 'Max.FrozenWorkReplay.evaluate_rat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.FrozenWorkReplay.evaluate_rat_spec
