import Max.Generated.ReciprocalGradientSource
import Max.Whitney.WorkCurlArithmetic

/-! Exact residual and normal-equation scans over the extracted gradient kernel. -/

namespace Max.ReciprocalGradientScans

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxReciprocalGradientSource.reciprocal_gradient

set_option autoImplicit false

/-- A bounded scan reaches a mismatch or the end of its range. -/
theorem scan (body : Usize → Result (ControlFlow Usize (Option Usize)))
    (limit : Nat) (pass : Nat → Prop) [DecidablePred pass]
    (step : ∀ i : Usize, i.val < limit → ∃ next : Usize, next.val = i.val + 1 ∧
      body i = ok (if pass i.val then cont next else done (some i)))
    (stop : ∀ i : Usize, limit ≤ i.val → body i = ok (done none)) (i : Usize) :
    ∃ b, loop body i = ok b ∧ (b = none ↔ ∀ j, i.val ≤ j → j < limit → pass j) := by
  by_cases within : i.val < limit
  · obtain ⟨next, val, run⟩ := step i within
    by_cases hi : pass i.val
    · obtain ⟨b, ran, eqv⟩ := scan body limit pass step stop next
      refine ⟨b, ?_, ?_⟩
      · rw [loop.eq_1, run, if_pos hi]
        exact ran
      · rw [eqv]
        constructor
        · intro rest j hj endj
          rcases hj.eq_or_lt with h | h
          · rwa [← h]
          · exact rest j (by omega) endj
        · intro all j hj
          exact all j (by omega)
    · refine ⟨some i, ?_, ?_⟩
      · rw [loop.eq_1, run, if_neg hi]
      · exact iff_of_false (by simp) (fun h => hi (h i.val (by omega) within))
  · refine ⟨none, ?_, ?_⟩
    · rw [loop.eq_1, stop i (by omega)]
    · simp only [true_iff]
      intro j _ _
      omega
termination_by limit - i.val
decreasing_by omega

/-- Signed value of an in-range coefficient or residual entry. -/
def entry32 (s : Slice I32) (i : Nat) : ℤ := (s.val[i]?.getD 0#i32).val

/-- Signed value of an in-range edge or weighted residual entry. -/
def entry64 (s : Slice I64) (i : Nat) : ℤ := (s.val[i]?.getD 0#i64).val

/-- Coefficient of a row and column in a denominator-cleared block. -/
def coefficient (columns : Usize) (coefficients : Slice I32) (row col : Nat) : ℤ :=
  entry32 coefficients (row * columns.val + col)

private def rowPairing (columns : Usize) (coefficients : Slice I32) (x : Slice I64)
    (i : Nat) : ℤ :=
  ∑ j ∈ Finset.range columns.val, coefficient columns coefficients i j * entry64 x j

/-- Pairing of one column with its block's weighted residual numerators. -/
def columnPairing (columns : Usize) (coefficients : Slice I32) (z : Slice I64) (j : Nat) : ℤ :=
  ∑ i ∈ Finset.range z.length, coefficient columns coefficients i j * entry64 z i

private theorem row_address (columns : Usize) (coefficients : Slice I32) {rows : Nat}
    (layout : coefficients.length = rows * columns.val) {i j : Nat}
    (hi : i < rows) (hj : j < columns.val) : i * columns.val + j < coefficients.length := by
  have next := Nat.mul_le_mul_right columns.val (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul, ← layout] at next
  omega

private theorem row_offset (columns : Usize) (coefficients : Slice I32) {rows : Nat}
    (layout : coefficients.length = rows * columns.val) (i : Usize) (hi : i.val < rows) :
    ∃ start : Usize, i * columns = ok start ∧ start.val = i.val * columns.val := by
  have bound := Nat.mul_le_mul_right columns.val hi.le
  rw [← layout] at bound
  exact spec_imp_exists (Usize.mul_spec (bound.trans coefficients.length_ineq))

private theorem advance (i : Usize) {limit : Nat} (hi : i.val < limit) (fits : limit ≤ Usize.max) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  apply spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

private theorem read_i32 (s : Slice I32) (i : Usize) (hi : i.val < s.length) :
    s.index_usize i = ok (s.val[i.val]?.getD 0#i32) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem hi]

private theorem scale_rhs (rhs : I32) (d : U32) :
    ∃ scaled : I128, IScalar.cast .I128 rhs * UScalar.hcast .I128 d = ok scaled ∧
      scaled.val = rhs.val * (d.val : ℤ) ∧ scaled.val.natAbs ≤ 2 ^ 63 := by
  let wide := UScalar.cast .U64 d
  have wideVal : wide.val = d.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U64 d (by decide)
  have castEq : UScalar.hcast .I128 wide = UScalar.hcast .I128 d := by
    rw [IScalar.eq_equiv, UScalar.hcast_val_eq, UScalar.hcast_val_eq, wideVal]
  obtain ⟨scaled, run, value⟩ := WorkCurlArithmetic.scale_rhs rhs wide
  rw [castEq] at run
  rw [wideVal] at value
  refine ⟨scaled, run, value, ?_⟩
  have rhsLo : -(2 : ℤ) ^ 31 ≤ rhs.val := rhs.hmin
  have rhsHi : rhs.val < (2 : ℤ) ^ 31 := rhs.hmax
  have rhsAbs : (rhs.val.natAbs : ℤ) ≤ (2 : ℤ) ^ 31 := by
    rw [Int.natCast_natAbs, abs_le]
    omega
  have rhsBound : rhs.val.natAbs ≤ (2 : Nat) ^ 31 := by exact_mod_cast rhsAbs
  have dBound : d.val ≤ (2 : Nat) ^ 32 := d.bv.isLt.le
  rw [value, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul rhsBound dBound).trans_eq (by decide)

private theorem subtract_scaled (lhs rhs : I128) (lhsBound : lhs.val.natAbs ≤ 2 ^ 100)
    (rhsBound : rhs.val.natAbs ≤ 2 ^ 63) :
    ∃ residual : I128, lhs - rhs = ok residual ∧ residual.val = lhs.val - rhs.val := by
  have lhsAbs : (lhs.val.natAbs : ℤ) ≤ (2 : ℤ) ^ 100 := by exact_mod_cast lhsBound
  have rhsAbs : (rhs.val.natAbs : ℤ) ≤ (2 : ℤ) ^ 63 := by exact_mod_cast rhsBound
  rw [Int.natCast_natAbs, abs_le] at lhsAbs rhsAbs
  apply spec_imp_exists
  apply I128.sub_spec
  · rw [I128.min_eq]
    omega
  · rw [I128.max_eq]
    omega

/-- On validated shapes the extracted residual scan accepts exactly the affine residuals. -/
theorem residual_scan_iff (columns : Usize) (coefficients rhs : Slice I32) (x : Slice I64)
    (d : U32) (r : Slice I32) (width : columns.val ≤ 64)
    (layout : coefficients.length = rhs.length * columns.val) (edgeShape : x.length = columns.val)
    (residualShape : r.length = rhs.length) :
    kernel.first_residual_mismatch columns coefficients rhs x d r = ok none ↔
      ∀ i < rhs.length, entry32 r i =
        (∑ j ∈ Finset.range columns.val, coefficient columns coefficients i j * entry64 x j) -
          (d.val : ℤ) * entry32 rhs i := by
  let pass (i : Nat) := entry32 r i = rowPairing columns coefficients x i - (d.val : ℤ) * entry32 rhs i
  let body := kernel.first_residual_mismatch_loop.body columns coefficients rhs x d r
  have step (i : Usize) (hi : i.val < rhs.length) : ∃ next : Usize, next.val = i.val + 1 ∧
      body i = ok (if pass i.val then cont next else done (some i)) := by
    obtain ⟨start, offsetRun, startVal⟩ := row_offset columns coefficients layout i hi
    have addresses (j : Nat) (hj : j < x.length) :
        start.val + j * (1#usize : Usize).val < coefficients.length := by
      simpa only [startVal, show (1#usize : Usize).val = 1 by rfl, Nat.mul_one] using
        row_address columns coefficients layout hi (edgeShape ▸ hj)
    obtain ⟨lhs, lhsRun, lhsVal⟩ :=
      WorkCurlArithmetic.dot_spec coefficients start 1#usize x (edgeShape ▸ width) addresses
    have lhsBound :=
      WorkCurlArithmetic.dot_bound coefficients start 1#usize x (edgeShape ▸ width) addresses lhsRun
    have dotRun : kernel.dot coefficients start 1#usize x = ok lhs := lhsRun
    have lhsExact : lhs.val = rowPairing columns coefficients x i.val := by
      simpa only [rowPairing, coefficient, entry32, entry64, startVal, edgeShape,
        show (1#usize : Usize).val = 1 by rfl, Nat.mul_one] using lhsVal
    obtain ⟨scaled, scaledRun, scaledVal, scaledBound⟩ := scale_rhs (rhs.val[i.val]?.getD 0#i32) d
    obtain ⟨value, valueRun, valueExact⟩ := subtract_scaled lhs scaled lhsBound scaledBound
    obtain ⟨next, advanceRun, nextVal⟩ := advance i hi rhs.length_ineq
    have castVal := IScalar.val_mod_pow_greater_numBits .I128 (r.val[i.val]?.getD 0#i32) (by decide)
    have cmp : value = IScalar.cast .I128 (r.val[i.val]?.getD 0#i32) ↔ pass i.val := by
      rw [IScalar.eq_equiv, valueExact, lhsExact, scaledVal, castVal]
      change rowPairing columns coefficients x i.val - entry32 rhs i.val * (d.val : ℤ) =
        entry32 r i.val ↔ _
      rw [mul_comm (entry32 rhs i.val) (d.val : ℤ), eq_comm]
    refine ⟨next, nextVal, ?_⟩
    simp only [body, kernel.first_residual_mismatch_loop.body, UScalar.lt_equiv, Slice.len_val,
      hi, if_true, offsetRun, bind_tc_ok, dotRun, read_i32 rhs i hi, lift, scaledRun, valueRun,
      read_i32 r i (residualShape ▸ hi), bne_iff_ne, ne_eq, cmp, advanceRun, ite_not]
    split <;> rfl
  have stop (i : Usize) (hi : rhs.length ≤ i.val) : body i = ok (done none) := by
    simp [body, kernel.first_residual_mismatch_loop.body, UScalar.lt_equiv, Nat.not_lt.mpr hi]
  obtain ⟨b, ran, eqv⟩ := scan body rhs.length pass step stop 0#usize
  have run : kernel.first_residual_mismatch columns coefficients rhs x d r = ok b := ran
  simpa only [run, Result.ok.injEq, show (0#usize : Usize).val = 0 by rfl, Nat.zero_le,
    true_implies, pass, rowPairing] using eqv

private theorem column_dot (columns : Usize) (coefficients : Slice I32) (z : Slice I64)
    (j : Usize) (bound : z.length ≤ 64) (layout : coefficients.length = z.length * columns.val)
    (hj : j.val < columns.val) : ∃ value, kernel.dot coefficients j columns z = ok value ∧
      value.val = columnPairing columns coefficients z j.val ∧ value.val.natAbs ≤ 2 ^ 100 := by
  have addresses (i : Nat) (hi : i < z.length) : j.val + i * columns.val < coefficients.length := by
    rw [Nat.add_comm]
    exact row_address columns coefficients layout hi hj
  obtain ⟨value, ran, exactValue⟩ :=
    WorkCurlArithmetic.dot_spec coefficients j columns z bound addresses
  refine ⟨value, ran, ?_, WorkCurlArithmetic.dot_bound coefficients j columns z bound addresses ran⟩
  simpa only [columnPairing, coefficient, entry32, entry64, Nat.add_comm j.val] using exactValue

/-- The extracted normal scan accepts exactly the joint column cancellation. -/
theorem normal_scan_iff (columns : Usize) (forwardCoefficients reverseCoefficients : Slice I32)
    (zF zR : Slice I64) (forwardBound : zF.length ≤ 64) (reverseBound : zR.length ≤ 64)
    (forwardLayout : forwardCoefficients.length = zF.length * columns.val)
    (reverseLayout : reverseCoefficients.length = zR.length * columns.val) :
    kernel.first_nonzero_normal_column columns forwardCoefficients reverseCoefficients zF zR =
      ok none ↔
      ∀ j < columns.val,
        columnPairing columns forwardCoefficients zF j +
          columnPairing columns reverseCoefficients zR j = 0 := by
  let pass (j : Nat) :=
    columnPairing columns forwardCoefficients zF j + columnPairing columns reverseCoefficients zR j = 0
  let body :=
    kernel.first_nonzero_normal_column_loop.body columns forwardCoefficients reverseCoefficients zF zR
  have step (j : Usize) (hj : j.val < columns.val) : ∃ next : Usize, next.val = j.val + 1 ∧
      body j = ok (if pass j.val then cont next else done (some j)) := by
    obtain ⟨f, fRun, fVal, fBound⟩ :=
      column_dot columns forwardCoefficients zF j forwardBound forwardLayout hj
    obtain ⟨r, rRun, rVal, rBound⟩ :=
      column_dot columns reverseCoefficients zR j reverseBound reverseLayout hj
    obtain ⟨sum, sumRun, sumVal⟩ := WorkCurlArithmetic.add_small f r fBound rBound
    obtain ⟨next, nextRun, nextVal⟩ := advance j hj (by scalar_tac)
    refine ⟨next, nextVal, ?_⟩
    have cmp : sum = 0#i128 ↔ pass j.val := by
      rw [IScalar.eq_equiv, sumVal, fVal, rVal]
      rfl
    simp only [body, kernel.first_nonzero_normal_column_loop.body, UScalar.lt_equiv, hj, if_true,
      fRun, rRun, sumRun, bind_tc_ok, bne_iff_ne, ne_eq, cmp, nextRun, ite_not]
    split <;> rfl
  have stop (j : Usize) (hj : columns.val ≤ j.val) : body j = ok (done none) := by
    simp [body, kernel.first_nonzero_normal_column_loop.body, UScalar.lt_equiv, Nat.not_lt.mpr hj]
  obtain ⟨b, ran, eqv⟩ := scan body columns.val pass step stop 0#usize
  have run : kernel.first_nonzero_normal_column columns forwardCoefficients reverseCoefficients zF zR =
      ok b := ran
  simpa only [run, Result.ok.injEq, show (0#usize : Usize).val = 0 by rfl, Nat.zero_le,
    true_implies, pass] using eqv

end Max.ReciprocalGradientScans
