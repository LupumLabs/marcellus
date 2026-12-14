import Max.Generated.CurlBudgetSource
import Max.Whitney.WorkCurlArithmetic

/-! Exact integer dot products and first-mismatch scans for the extracted curl-budget kernel. -/

namespace Max.CurlBudgetScans

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxCurlBudgetSource

set_option autoImplicit false

/-- The scan reports the first failing index, or reports no index when every check passes. -/
def FirstMismatch (limit : Nat) (pass : Nat → Prop) : Option Usize → Prop
  | none => ∀ i < limit, pass i
  | some i => i.val < limit ∧ ¬ pass i.val ∧ ∀ j < i.val, pass j

/-- A bounded sequential scan returns the first failed check. -/
theorem first_mismatch_scan (body : Usize → Result (ControlFlow Usize (Option Usize)))
    (limit : Nat) (pass : Nat → Prop) [DecidablePred pass]
    (step : ∀ i : Usize, i.val < limit → ∃ next : Usize, next.val = i.val + 1 ∧
      body i = ok (if pass i.val then cont next else done (some i)))
    (stop : ∀ i : Usize, limit ≤ i.val → body i = ok (done none))
    (i : Usize) (earlier : ∀ j < i.val, pass j) :
    ∃ out, loop body i = ok out ∧ FirstMismatch limit pass out := by
  by_cases within : i.val < limit
  · obtain ⟨next, nextVal, run⟩ := step i within
    by_cases good : pass i.val
    · have nextPrefix : ∀ j < next.val, pass j := by
        intro j hj
        by_cases atIndex : j = i.val
        · rwa [atIndex]
        · exact earlier j (by omega)
      obtain ⟨out, tailRun, verdict⟩ := first_mismatch_scan body limit pass step stop next nextPrefix
      refine ⟨out, ?_, verdict⟩
      rw [loop.eq_1, run, if_pos good]
      exact tailRun
    · refine ⟨some i, ?_, within, good, earlier⟩
      rw [loop.eq_1, run, if_neg good]
  · refine ⟨none, ?_, ?_⟩
    · rw [loop.eq_1, stop i (by omega)]
    · exact fun j hj => earlier j (by omega)
termination_by limit - i.val
decreasing_by omega

/-- Signed value at an original coefficient, right-hand side or image index. -/
def entry32 (s : Slice I32) (i : Nat) : ℤ := (s.val[i]?.getD 0#i32).val

/-- Signed value at a target numerator or multiplier index. -/
def entry64 (s : Slice I64) (i : Nat) : ℤ := (s.val[i]?.getD 0#i64).val

/-- Unsigned diagonal metric weight, read as an integer. -/
def weightValue (s : Slice U32) (i : Nat) : ℤ := (s.val[i]?.getD 0#u32).val

/-- Pairing of an original matrix row with the signed target numerators. -/
def rowPairing (columns : Usize) (coefficients : Slice I32) (numerators : Slice I64)
    (row : Nat) : ℤ :=
  ∑ j ∈ Finset.range columns.val, entry32 coefficients (row * columns.val + j) *
    entry64 numerators j

/-- Pairing of an original matrix column with the signed work multipliers. -/
def columnPairing (columns : Usize) (coefficients : Slice I32) (multipliers : Slice I64)
    (column : Nat) : ℤ :=
  ∑ i ∈ Finset.range multipliers.length, entry32 coefficients (i * columns.val + column) *
    entry64 multipliers i

private def metricTerm (coefficients : Slice I32) (start stride : Nat) (weights : Slice U32)
    (image : Slice I32) (i : Nat) : ℤ :=
  entry32 coefficients (start + i * stride) * weightValue weights i * entry32 image i

/-- Pairing of a strided coefficient vector with the image in the diagonal metric. -/
def metricPairing (coefficients : Slice I32) (start stride : Nat) (weights : Slice U32)
    (image : Slice I32) : ℤ :=
  ∑ i ∈ Finset.range weights.length, metricTerm coefficients start stride weights image i

/-- Pairing of an original curl column with the image in the diagonal metric. -/
def metricColumnPairing (columns : Usize) (coefficients : Slice I32) (weights : Slice U32)
    (image : Slice I32) (column : Nat) : ℤ :=
  ∑ i ∈ Finset.range weights.length, entry32 coefficients (i * columns.val + column) *
    weightValue weights i * entry32 image i

/-- Weighted squared norm of the integer image. -/
def energy (weights : Slice U32) (image : Slice I32) : ℤ :=
  ∑ i ∈ Finset.range weights.length, weightValue weights i * entry32 image i ^ 2

theorem energy_nonneg (weights : Slice U32) (image : Slice I32) : 0 ≤ energy weights image := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _)

private theorem index_usize {α : Type} (s : Slice α) (fallback : α) (i : Usize)
    (hi : i.val < s.length) : s.index_usize i = ok (s.val[i.val]?.getD fallback) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem hi]

private theorem row_address (columns : Usize) (coefficients : Slice I32) {rows : Nat}
    (layout : coefficients.length = rows * columns.val) {i j : Nat}
    (hi : i < rows) (hj : j < columns.val) : i * columns.val + j < coefficients.length := by
  have next := Nat.mul_le_mul_right columns.val (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul, ← layout] at next
  omega

private theorem advance (i : Usize) {limit : Nat} (hi : i.val < limit)
    (fits : limit ≤ Usize.max) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  apply spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

/-- The extracted work scan returns the first unsatisfied denominator-cleared equation. -/
theorem first_primal_mismatch_spec (columns : Usize) (coefficients rhs : Slice I32)
    (numerators : Slice I64) (denominator : U64) (width : columns.val ≤ 64)
    (layout : coefficients.length = rhs.length * columns.val)
    (targetShape : numerators.length = columns.val) :
    ∃ out, work_curl.kernel.first_primal_mismatch columns coefficients rhs numerators denominator =
      ok out ∧ FirstMismatch rhs.length (fun i =>
        rowPairing columns coefficients numerators i = entry32 rhs i * (denominator.val : ℤ)) out := by
  let pass (i : Nat) :=
    rowPairing columns coefficients numerators i = entry32 rhs i * (denominator.val : ℤ)
  let body :=
    work_curl.kernel.first_primal_mismatch_loop.body columns coefficients rhs numerators denominator
  have step (i : Usize) (hi : i.val < rhs.length) :
      ∃ next : Usize, next.val = i.val + 1 ∧
        body i = ok (if pass i.val then cont next else done (some i)) := by
    have offsetBound := Nat.mul_le_mul_right columns.val hi.le
    rw [← layout] at offsetBound
    obtain ⟨start, offsetRun, startVal⟩ :=
      spec_imp_exists (Usize.mul_spec (x := i) (y := columns)
        (offsetBound.trans coefficients.length_ineq))
    have addresses (j : Nat) (hj : j < numerators.length) :
        start.val + j * (1#usize : Usize).val < coefficients.length := by
      simpa only [startVal, show (1#usize : Usize).val = 1 by rfl, Nat.mul_one] using
        row_address columns coefficients layout hi (targetShape ▸ hj)
    obtain ⟨lhs, lhsRun, lhsVal⟩ :=
      WorkCurlArithmetic.dot_spec coefficients start 1#usize numerators (targetShape ▸ width) addresses
    have dotRun : work_curl.kernel.dot coefficients start 1#usize numerators = ok lhs := lhsRun
    have lhsExact : lhs.val = rowPairing columns coefficients numerators i.val := by
      simpa only [rowPairing, entry32, entry64, startVal, targetShape,
        show (1#usize : Usize).val = 1 by rfl, Nat.mul_one] using lhsVal
    obtain ⟨rhsWord, scaledRun, rhsVal⟩ :=
      WorkCurlArithmetic.scale_rhs (rhs.val[i.val]?.getD 0#i32) denominator
    obtain ⟨next, nextRun, nextVal⟩ := advance i hi rhs.length_ineq
    have cmp : lhs = rhsWord ↔ pass i.val := by
      rw [IScalar.eq_equiv, lhsExact, rhsVal]
      rfl
    refine ⟨next, nextVal, ?_⟩
    simp only [body, work_curl.kernel.first_primal_mismatch_loop.body, UScalar.lt_equiv,
      Slice.len_val, hi, if_true, offsetRun, bind_tc_ok, dotRun, index_usize rhs 0#i32 i hi, lift,
      scaledRun, bne_iff_ne, ne_eq, cmp, nextRun, ite_not]
    split <;> rfl
  have stop (i : Usize) (hi : rhs.length ≤ i.val) : body i = ok (done none) := by
    simp [body, work_curl.kernel.first_primal_mismatch_loop.body, UScalar.lt_equiv, Nat.not_lt.mpr hi]
  exact first_mismatch_scan body rhs.length pass step stop 0#usize (by simp)

/-- The extracted image scan returns the first row where the claimed image differs from Cx. -/
theorem first_image_mismatch_spec (columns : Usize) (coefficients : Slice I32)
    (numerators : Slice I64) (image : Slice I32) (width : columns.val ≤ 64)
    (layout : coefficients.length = image.length * columns.val)
    (targetShape : numerators.length = columns.val) :
    ∃ out, curl_budget.kernel.first_image_mismatch columns coefficients numerators image =
      ok out ∧ FirstMismatch image.length
        (fun i => rowPairing columns coefficients numerators i = entry32 image i) out := by
  simpa only [curl_budget.kernel.first_image_mismatch, show (1#u64 : U64).val = 1 by rfl,
    Nat.cast_one, mul_one] using
    first_primal_mismatch_spec columns coefficients image numerators 1#u64 width layout targetShape

private def termBound : Nat := 2 ^ 94

private theorem i32_bound (x : I32) : x.val.natAbs ≤ 2 ^ 31 := by
  have low : -(2 : ℤ) ^ 31 ≤ x.val := x.hmin
  have high : x.val < (2 : ℤ) ^ 31 := x.hmax
  have bound : (x.val.natAbs : ℤ) ≤ (2 : ℤ) ^ 31 := by
    rw [Int.natCast_natAbs, abs_le]
    omega
  exact_mod_cast bound

private theorem range128 (x : ℤ) (bound : x.natAbs ≤ 2 ^ 100) :
    I128.min ≤ x ∧ x ≤ I128.max := by
  have absolute : (x.natAbs : ℤ) ≤ (2 : ℤ) ^ 100 := by exact_mod_cast bound
  rw [Int.natCast_natAbs, abs_le] at absolute
  rw [I128.min_eq, I128.max_eq]
  omega

private theorem weight_cast (w : U32) : (UScalar.hcast .I128 w).val = (w.val : ℤ) := by
  have max128 : IScalar.max .I128 = I128.max := by
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
  have fits : (w.val : ℤ) ≤ IScalar.max .I128 := by
    rw [max128, I128.max_eq]
    have := w.le_max
    omega
  simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I128 w fits

private theorem weighted_product (x : I32) (w : U32) (y : I32) :
    ∃ scaled product : I128,
      IScalar.cast .I128 x * UScalar.hcast .I128 w = ok scaled ∧
      scaled * IScalar.cast .I128 y = ok product ∧
      product.val = x.val * (w.val : ℤ) * y.val ∧ product.val.natAbs ≤ termBound := by
  have hx := IScalar.val_mod_pow_greater_numBits .I128 x (by decide)
  have hy := IScalar.val_mod_pow_greater_numBits .I128 y (by decide)
  have hw := weight_cast w
  have wBound : w.val ≤ (2 : Nat) ^ 32 := w.bv.isLt.le
  have scaledBound : (x.val * (w.val : ℤ)).natAbs ≤ 2 ^ 63 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul (i32_bound x) wBound).trans_eq (by decide)
  have scaledFits := range128 _ (scaledBound.trans (by decide))
  rw [← hx, ← hw] at scaledFits
  obtain ⟨scaled, scaledRun, scaledVal⟩ := spec_imp_exists (I128.mul_spec scaledFits.1 scaledFits.2)
  have scaledExact : scaled.val = x.val * (w.val : ℤ) := by rwa [hx, hw] at scaledVal
  have productBound : (scaled.val * (IScalar.cast .I128 y).val).natAbs ≤ termBound := by
    rw [Int.natAbs_mul, scaledExact, hy]
    exact (Nat.mul_le_mul scaledBound (i32_bound y)).trans_eq (by decide)
  have productFits := range128 _ (productBound.trans (by decide))
  obtain ⟨product, productRun, productVal⟩ :=
    spec_imp_exists (I128.mul_spec productFits.1 productFits.2)
  exact ⟨scaled, product, scaledRun, productRun, by rw [productVal, scaledExact, hy],
    productVal ▸ productBound⟩

private theorem metric_loop (coefficients : Slice I32) (start stride : Usize)
    (weights : Slice U32) (image : Slice I32) (width : weights.length ≤ 64)
    (metricShape : weights.length = image.length)
    (valid : ∀ i < weights.length, start.val + i * stride.val < coefficients.length)
    (i : Usize) (total : I128) (past : i.val ≤ weights.length)
    (prefixValue : total.val =
      ∑ j ∈ Finset.range i.val, metricTerm coefficients start.val stride.val weights image j)
    (subtotal : total.val.natAbs ≤ i.val * termBound) :
    ∃ out : I128, curl_budget.kernel.metric_dot_loop coefficients start stride weights image total i =
      ok out ∧ out.val = metricPairing coefficients start.val stride.val weights image ∧
      out.val.natAbs ≤ 2 ^ 100 := by
  by_cases within : i.val < weights.length
  · have withinImage : i.val < image.length := metricShape ▸ within
    have cell := valid i.val within
    have coeffFits : coefficients.length ≤ Usize.max := coefficients.length_ineq
    obtain ⟨offset, offsetRun, offsetVal⟩ := spec_imp_exists (Usize.mul_spec (x := i)
      (y := stride) (by omega))
    obtain ⟨position, positionRun, positionVal⟩ := spec_imp_exists (Usize.add_spec (x := start)
      (y := offset) (by omega))
    have address : position.val = start.val + i.val * stride.val := by omega
    let x := coefficients.val[position.val]?.getD 0#i32
    let w := weights.val[i.val]?.getD 0#u32
    let y := image.val[i.val]?.getD 0#i32
    have readX : coefficients.index_usize position = ok x :=
      index_usize coefficients 0#i32 position (by omega)
    have readW : weights.index_usize i = ok w := index_usize weights 0#u32 i within
    have readY : image.index_usize i = ok y := index_usize image 0#i32 i withinImage
    obtain ⟨scaled, term, scaledRun, termRun, termVal, termRange⟩ := weighted_product x w y
    have sumBound : (total.val + term.val).natAbs ≤ (i.val + 1) * termBound := by
      rw [Nat.add_mul, Nat.one_mul]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add subtotal termRange)
    have sumLimit : (i.val + 1) * termBound ≤ 2 ^ 100 :=
      (Nat.mul_le_mul_right termBound ((Nat.succ_le_of_lt within).trans width)).trans_eq (by decide)
    have sumFits := range128 _ (sumBound.trans sumLimit)
    obtain ⟨next, sumRun, sumVal⟩ := spec_imp_exists (I128.add_spec sumFits.1 sumFits.2)
    obtain ⟨following, advanceRun, followingVal⟩ := advance i within weights.length_ineq
    have termExact : term.val = metricTerm coefficients start.val stride.val weights image i.val := by
      rw [termVal]
      simp only [metricTerm, entry32, weightValue, x, w, y, address]
    have nextPrefix : next.val =
        ∑ j ∈ Finset.range following.val, metricTerm coefficients start.val stride.val weights image j := by
      rw [followingVal, Finset.sum_range_succ, sumVal, prefixValue, termExact]
    have nextBound : next.val.natAbs ≤ following.val * termBound := by
      simpa only [sumVal, followingVal] using sumBound
    have body :
        curl_budget.kernel.metric_dot_loop.body coefficients start stride weights image total i =
          ok (cont (next, following)) := by
      simp only [curl_budget.kernel.metric_dot_loop.body, UScalar.lt_equiv, Slice.len_val,
        withinImage, if_true, offsetRun, positionRun, bind_tc_ok, readX, readW, readY, lift, scaledRun, termRun,
        sumRun, advanceRun]
    obtain ⟨out, tailRun, exactValue, bound⟩ := metric_loop coefficients start stride weights image
      width metricShape valid following next (by omega) nextPrefix nextBound
    refine ⟨out, ?_, exactValue, bound⟩
    change loop _ (total, i) = _
    rw [loop.eq_1]
    dsimp only
    rw [body]
    exact tailRun
  · have stop : i.val = weights.length := by omega
    refine ⟨total, ?_, ?_, ?_⟩
    · change loop _ (total, i) = _
      rw [loop.eq_1]
      have outOfImage : ¬ i.val < image.length := metricShape ▸ within
      simp [curl_budget.kernel.metric_dot_loop.body, UScalar.lt_equiv, outOfImage]
    · simpa only [stop, metricPairing] using prefixValue
    · exact subtotal.trans
        ((Nat.mul_le_mul_right termBound (past.trans width)).trans_eq (by decide))
termination_by weights.length - i.val
decreasing_by omega

/-- The extracted diagonal-metric dot product terminates with the exact integer pairing. -/
theorem metric_dot_spec (coefficients : Slice I32) (start stride : Usize) (weights : Slice U32)
    (image : Slice I32) (width : weights.length ≤ 64) (metricShape : weights.length = image.length)
    (valid : ∀ i < weights.length, start.val + i * stride.val < coefficients.length) :
    ∃ out : I128, curl_budget.kernel.metric_dot coefficients start stride weights image = ok out ∧
      out.val = metricPairing coefficients start.val stride.val weights image ∧
      out.val.natAbs ≤ 2 ^ 100 := by
  exact metric_loop coefficients start stride weights image width metricShape valid 0#usize 0#i128
    (by simp) (by simp) (by simp)

/-- The metric dot product of the image with itself computes its exact weighted energy. -/
theorem energy_spec (weights : Slice U32) (image : Slice I32) (width : weights.length ≤ 64)
    (metricShape : weights.length = image.length) :
    ∃ out : I128, curl_budget.kernel.metric_dot image 0#usize 1#usize weights image = ok out ∧
      out.val = energy weights image ∧ out.val.natAbs ≤ 2 ^ 100 := by
  have valid (i : Nat) (hi : i < weights.length) :
      (0#usize : Usize).val + i * (1#usize : Usize).val < image.length := by
    simpa only [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl,
      Nat.zero_add, Nat.mul_one, ← metricShape] using hi
  obtain ⟨out, run, value, bound⟩ :=
    metric_dot_spec image 0#usize 1#usize weights image width metricShape valid
  refine ⟨out, run, value.trans ?_, bound⟩
  unfold metricPairing energy
  apply Finset.sum_congr rfl
  intro i _
  simp only [metricTerm, show (0#usize : Usize).val = 0 by rfl,
    show (1#usize : Usize).val = 1 by rfl, Nat.zero_add, Nat.mul_one, pow_two]
  ac_rfl

/-- The extracted column scan returns the first failure of Cᵀ D image = Aᵀ multipliers. -/
theorem first_unbalanced_column_spec (columns : Usize)
    (workCoefficients curlCoefficients : Slice I32) (weights : Slice U32) (image : Slice I32)
    (multipliers : Slice I64) (workBound : multipliers.length ≤ 64) (curlBound : image.length ≤ 64)
    (workLayout : workCoefficients.length = multipliers.length * columns.val)
    (curlLayout : curlCoefficients.length = image.length * columns.val)
    (metricShape : weights.length = image.length) :
    ∃ out, curl_budget.kernel.first_unbalanced_column columns workCoefficients curlCoefficients
      weights image multipliers = ok out ∧ FirstMismatch columns.val (fun j =>
        metricColumnPairing columns curlCoefficients weights image j =
          columnPairing columns workCoefficients multipliers j) out := by
  let pass (j : Nat) := metricColumnPairing columns curlCoefficients weights image j =
    columnPairing columns workCoefficients multipliers j
  let body := curl_budget.kernel.first_unbalanced_column_loop.body
    columns workCoefficients curlCoefficients weights image multipliers
  have step (j : Usize) (hj : j.val < columns.val) :
      ∃ next : Usize, next.val = j.val + 1 ∧
        body j = ok (if pass j.val then cont next else done (some j)) := by
    have workAddresses (i : Nat) (hi : i < multipliers.length) :
        j.val + i * columns.val < workCoefficients.length := by
      rw [Nat.add_comm]
      exact row_address columns workCoefficients workLayout hi hj
    obtain ⟨work, workRun, workVal⟩ := WorkCurlArithmetic.dot_spec workCoefficients j columns
      multipliers workBound workAddresses
    have dotRun : work_curl.kernel.dot workCoefficients j columns multipliers = ok work := workRun
    have workExact : work.val = columnPairing columns workCoefficients multipliers j.val := by
      simpa only [columnPairing, entry32, entry64, Nat.add_comm j.val] using workVal
    have curlAddresses (i : Nat) (hi : i < weights.length) :
        j.val + i * columns.val < curlCoefficients.length := by
      rw [Nat.add_comm]
      exact row_address columns curlCoefficients curlLayout (metricShape ▸ hi) hj
    obtain ⟨curl, curlRun, curlVal, _⟩ := metric_dot_spec curlCoefficients j columns weights image
      (metricShape ▸ curlBound) metricShape curlAddresses
    have curlExact : curl.val = metricColumnPairing columns curlCoefficients weights image j.val := by
      simpa only [metricPairing, metricColumnPairing, metricTerm, Nat.add_comm j.val] using curlVal
    obtain ⟨next, nextRun, nextVal⟩ := advance j hj (by scalar_tac)
    have cmp : curl = work ↔ pass j.val := by
      rw [IScalar.eq_equiv, curlExact, workExact]
    refine ⟨next, nextVal, ?_⟩
    simp only [body, curl_budget.kernel.first_unbalanced_column_loop.body, UScalar.lt_equiv, hj,
      if_true, dotRun, curlRun, bind_tc_ok, bne_iff_ne, ne_eq, cmp, nextRun, ite_not]
    split <;> rfl
  have stop (j : Usize) (hj : columns.val ≤ j.val) : body j = ok (done none) := by
    simp [body, curl_budget.kernel.first_unbalanced_column_loop.body, UScalar.lt_equiv, Nat.not_lt.mpr hj]
  exact first_mismatch_scan body columns.val pass step stop 0#usize (by simp)

end Max.CurlBudgetScans
