import Max.Whitney.CurlBudgetCertificate
import Max.Whitney.CurlBudgetScans

/-! Successful extracted verdicts imply the corresponding real-field certificate
on the registered shapes and positive denominator domain. -/

namespace Max.CurlBudgetReplay

open Aeneas Aeneas.Std Result WP
open MaxCurlBudgetSource
open MaxCurlBudgetSource.curl_budget.kernel (Adjoint Metric Primal Threshold)
open MaxCurlBudgetSource.work_curl (WorkCurlRows)
open CurlBudgetScans

set_option autoImplicit false

/-- Shapes and bounds supplied by the Rust registration boundary. -/
structure Registered (cols : Usize) (work : WorkCurlRows) (metric : Metric) : Prop where
  width : cols.val ≤ 64
  workBound : work.rhs.length ≤ 64
  curlBound : metric.weights.length ≤ 64
  workLayout : work.coefficients.length = work.rhs.length * cols.val
  curlLayout : metric.coefficients.length = metric.weights.length * cols.val
  metricPos : 0 < metric.denominator.val

def entries (cols : Usize) (coefficients : Slice I32) {rows : Nat}
    (i : Fin rows) (k : Fin cols.val) : ℤ :=
  entry32 coefficients (i.val * cols.val + k.val)

abbrev workMatrix (cols : Usize) (work : WorkCurlRows) :=
  entries cols work.coefficients (rows := work.rhs.length)

abbrev workRhs (work : WorkCurlRows) (i : Fin work.rhs.length) : ℤ :=
  entry32 work.rhs i.val

abbrev curlMatrix (cols : Usize) (metric : Metric) :=
  entries cols metric.coefficients (rows := metric.weights.length)

def metricWeights (metric : Metric) (i : Fin metric.weights.length) : ℕ :=
  (metric.weights.val[i.val]?.getD 0#u32).val

abbrev edgeVector (cols : Usize) (v : Slice I64) (k : Fin cols.val) : ℤ :=
  entry64 v k.val

abbrev imageVector (metric : Metric) (p : Slice I32) (i : Fin metric.weights.length) : ℤ :=
  entry32 p i.val

abbrev workVector (work : WorkCurlRows) (y : Slice I64) (i : Fin work.rhs.length) : ℤ :=
  entry64 y i.val

private theorem rows_eq (cols : Usize) {rows : Nat} (coefficients : Slice I32) (x : Slice I64)
    (i : Fin rows) :
    CurlBudgetCertificate.intRows (entries cols coefficients) (edgeVector cols x) i =
      rowPairing cols coefficients x i.val := by
  simp only [CurlBudgetCertificate.intRows, entries, rowPairing, edgeVector,
    ← Fin.sum_univ_eq_sum_range]

private theorem energy_eq (metric : Metric) (p : Slice I32) :
    CurlBudgetCertificate.intEnergy (metricWeights metric) (imageVector metric p) =
      energy metric.weights p := by
  simp only [CurlBudgetCertificate.intEnergy, energy, metricWeights, weightValue,
    imageVector, ← Fin.sum_univ_eq_sum_range]

private theorem pairing_spec (work : WorkCurlRows) (y : Slice I64)
    (bound : work.rhs.length ≤ 64) (shape : y.length = work.rhs.length) :
    ∃ out : I128, work_curl.kernel.dot work.rhs 0#usize 1#usize y = ok out ∧
      out.val = CurlBudgetCertificate.intPairing (workVector work y) (workRhs work) := by
  have valid (i : Nat) (hi : i < y.length) :
      (0#usize : Usize).val + i * (1#usize : Usize).val < work.rhs.length := by
    simpa [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl,
      shape] using hi
  obtain ⟨out, run, value⟩ := WorkCurlArithmetic.dot_spec work.rhs 0#usize 1#usize y
    (shape ▸ bound) valid
  refine ⟨out, run, ?_⟩
  simpa [CurlBudgetCertificate.intPairing, ← Fin.sum_univ_eq_sum_range, workVector, workRhs, entry32, entry64,
    show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl,
    shape, mul_comm] using value

private theorem u32_value_bound (x : U32) : x.val < 2 ^ 32 := x.bv.isLt

private theorem widen_u32 (x : U32) :
    (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have bound := u32_value_bound x
  have fits : (x.val : ℤ) ≤ IScalar.max .I128 := by
    norm_num [IScalar.max, I128.max_eq, IScalarTy.numBits]
    omega
  simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I128 x fits

private theorem widen_u64 (x : U32) : (UScalar.cast .U64 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U64 x (by decide)

private theorem square_u32 (x : U32) :
    ∃ square : I128, (UScalar.hcast .I128 x : I128) * UScalar.hcast .I128 x = ok square ∧
      square.val = (x.val : ℤ) ^ 2 := by
  have small : (x.val : ℤ) ≤ 2 ^ 32 := by
    exact_mod_cast (u32_value_bound x).le
  have nonneg : (0 : ℤ) ≤ (x.val : ℤ) := Int.natCast_nonneg _
  have low : I128.min ≤ (x.val : ℤ) * (x.val : ℤ) :=
    le_trans (by norm_num [I128.min_eq]) (mul_nonneg nonneg nonneg)
  have high : (x.val : ℤ) * (x.val : ℤ) ≤ I128.max :=
    le_trans (mul_le_mul small small nonneg (by norm_num)) (by norm_num [I128.max_eq])
  obtain ⟨square, run, value⟩ := spec_imp_exists (I128.mul_spec
    (by rw [widen_u32]; exact low) (by rw [widen_u32]; exact high))
  exact ⟨square, run, by rw [value, widen_u32, pow_two]⟩

private theorem checked_product_value (x y z : I128) (run : I128.checked_mul x y = some z) :
    z.val = x.val * y.val := by
  have spec := I128.checked_mul_bv_spec x y
  change core.num.checked_mul_IScalar x y = some z at run
  rw [run] at spec
  exact spec.2.2.1

private theorem scaled_product_spec (left right : I128) (scale : U32) :
    ∃ out, curl_budget.kernel.scaled_product left right scale = ok out ∧
      ∀ v : I128, out = some v → v.val = left.val * (scale.val : ℤ) * right.val := by
  let factor : I128 := UScalar.hcast .I128 scale
  change ∃ out, (match I128.checked_mul left factor with
    | none => ok none
    | some p => ok (I128.checked_mul p right)) = ok out ∧ _
  cases first : I128.checked_mul left factor with
  | none =>
    exact ⟨none, rfl, by simp⟩
  | some intermediate =>
    refine ⟨I128.checked_mul intermediate right, rfl, ?_⟩
    intro v last
    rw [checked_product_value _ _ _ last, checked_product_value _ _ _ first, widen_u32]

theorem primal_certificate (cols : Usize) (work : WorkCurlRows) (metric : Metric)
    (witness : Primal) (budget : Threshold) (model : Registered cols work metric)
    (targetShape : witness.edge_numerators.length = cols.val)
    (imageShape : witness.curl_numerators.length = metric.weights.length)
    (targetPos : 0 < witness.denominator.val) (budgetPos : 0 < budget.denominator.val)
    (accepted : curl_budget.kernel.primal_failure cols work metric witness budget = ok none) :
    CurlBudgetCertificate.Primal (workMatrix cols work) (workRhs work) (curlMatrix cols metric)
      (metricWeights metric) metric.denominator.val budget.numerator.val budget.denominator.val
      (edgeVector cols witness.edge_numerators) witness.denominator.val
      (imageVector metric witness.curl_numerators) := by
  let d64 : U64 := UScalar.cast .U64 witness.denominator
  obtain ⟨workFailure, workRun, workFacts⟩ :=
    first_primal_mismatch_spec cols work.coefficients work.rhs witness.edge_numerators d64
      model.width model.workLayout targetShape
  have workOk : workFailure = none := by
    cases workFailure with
    | none => rfl
    | some row =>
      simp [curl_budget.kernel.primal_failure, lift, ← show
        d64 = UScalar.cast .U64 witness.denominator by rfl, workRun] at accepted
  obtain ⟨imageFailure, imageRun, imageFacts⟩ :=
    first_image_mismatch_spec cols metric.coefficients witness.edge_numerators witness.curl_numerators
      model.width (by rw [imageShape]; exact model.curlLayout) targetShape
  have imageOk : imageFailure = none := by
    cases imageFailure with
    | none => rfl
    | some row =>
      simp [curl_budget.kernel.primal_failure, lift, ← show
        d64 = UScalar.cast .U64 witness.denominator by rfl, workRun, workOk, imageRun]
        at accepted
  obtain ⟨score, scoreRun, scoreValue, _⟩ :=
    energy_spec metric.weights witness.curl_numerators model.curlBound imageShape.symm
  obtain ⟨square, squareRun, squareValue⟩ := square_u32 witness.denominator
  obtain ⟨lhs, lhsRun, lhsValue⟩ := scaled_product_spec score 1#i128 budget.denominator
  obtain ⟨rhs, rhsRun, rhsValue⟩ := scaled_product_spec square
    (UScalar.hcast .I128 metric.denominator) budget.numerator
  rw [workOk] at workFacts
  rw [imageOk] at imageFacts
  change ∀ i < work.rhs.length, _ at workFacts
  change ∀ i < witness.curl_numerators.length, _ at imageFacts
  refine ⟨model.metricPos, budgetPos, targetPos, ?_, ?_, ?_⟩
  · intro j
    rw [rows_eq, workFacts j.val j.isLt, show d64.val = witness.denominator.val by
      exact widen_u64 _, mul_comm]
  · intro i
    rw [rows_eq, imageFacts i.val (by rw [imageShape]; exact i.isLt)]
  · simp [curl_budget.kernel.primal_failure, lift, ← show
      d64 = UScalar.cast .U64 witness.denominator by rfl, workRun, workOk, imageRun, imageOk,
      scoreRun, squareRun, lhsRun, rhsRun] at accepted
    cases lhs with
    | none => simp at accepted
    | some l =>
      cases rhs with
      | none => simp at accepted
      | some r =>
        have order : l.val ≤ r.val := by
          by_contra! reversed
          simp [not_le_of_gt reversed] at accepted
        rw [lhsValue l rfl, rhsValue r rfl, scoreValue, squareValue, widen_u32] at order
        rw [energy_eq]
        simpa [show (1#i128 : I128).val = 1 by rfl, mul_comm, mul_left_comm, mul_assoc] using order

theorem adjoint_certificate (cols : Usize) (work : WorkCurlRows) (metric : Metric)
    (witness : Adjoint) (budget : Threshold) (model : Registered cols work metric)
    (liftShape : witness.lift.length = cols.val)
    (imageShape : witness.curl_image.length = metric.weights.length)
    (multiplierShape : witness.work_multipliers.length = work.rhs.length)
    (budgetPos : 0 < budget.denominator.val)
    (accepted : curl_budget.kernel.adjoint_failure cols work metric witness budget = ok none) :
    CurlBudgetCertificate.Adjoint (workMatrix cols work) (workRhs work) (curlMatrix cols metric)
      (metricWeights metric) metric.denominator.val budget.numerator.val budget.denominator.val
      (edgeVector cols witness.lift) (imageVector metric witness.curl_image)
      (workVector work witness.work_multipliers) := by
  obtain ⟨imageFailure, imageRun, imageFacts⟩ :=
    first_image_mismatch_spec cols metric.coefficients witness.lift witness.curl_image
      model.width (by rw [imageShape]; exact model.curlLayout) liftShape
  have imageOk : imageFailure = none := by
    cases imageFailure with
    | none => rfl
    | some row => simp [curl_budget.kernel.adjoint_failure, imageRun] at accepted
  obtain ⟨columnFailure, columnRun, columnFacts⟩ :=
    first_unbalanced_column_spec cols work.coefficients metric.coefficients metric.weights
      witness.curl_image witness.work_multipliers (multiplierShape ▸ model.workBound)
      (imageShape ▸ model.curlBound) (multiplierShape.symm ▸ model.workLayout)
      (imageShape.symm ▸ model.curlLayout) imageShape.symm
  have columnOk : columnFailure = none := by
    cases columnFailure with
    | none => rfl
    | some col => simp [curl_budget.kernel.adjoint_failure, imageRun, imageOk, columnRun] at accepted
  obtain ⟨score, scoreRun, scoreValue, _⟩ :=
    energy_spec metric.weights witness.curl_image model.curlBound imageShape.symm
  have scoreNz : score ≠ 0#i128 := by
    intro zero
    simp [curl_budget.kernel.adjoint_failure, imageRun, imageOk, columnRun, columnOk, scoreRun, zero]
      at accepted
  have positive : 0 < energy metric.weights witness.curl_image := by
    refine lt_of_le_of_ne (energy_nonneg _ _) ?_
    intro eq
    apply scoreNz
    rw [IScalar.eq_equiv, scoreValue, ← eq]
    rfl
  obtain ⟨pairing, pairingRun, pairingValue⟩ :=
    pairing_spec work witness.work_multipliers model.workBound multiplierShape
  obtain ⟨lhs, lhsRun, lhsValue⟩ := scaled_product_spec pairing pairing budget.denominator
  obtain ⟨rhs, rhsRun, rhsValue⟩ := scaled_product_spec score
    (UScalar.hcast .I128 metric.denominator) budget.numerator
  rw [imageOk] at imageFacts
  rw [columnOk] at columnFacts
  change ∀ i < witness.curl_image.length, _ at imageFacts
  change ∀ k < cols.val, _ at columnFacts
  refine ⟨model.metricPos, budgetPos, ?_, ?_, by rwa [energy_eq], ?_⟩
  · intro i
    rw [rows_eq, imageFacts i.val (by rw [imageShape]; exact i.isLt)]
  · intro k
    simpa only [metricColumnPairing, columnPairing, multiplierShape, ← Fin.sum_univ_eq_sum_range,
      entries, metricWeights, imageVector, workVector, weightValue, ← mul_assoc] using
      columnFacts k.val k.isLt
  · simp [curl_budget.kernel.adjoint_failure, lift, imageRun, imageOk, columnRun, columnOk,
      scoreRun, scoreNz, pairingRun, lhsRun, rhsRun] at accepted
    cases lhs with
    | none => simp at accepted
    | some l =>
      cases rhs with
      | none => simp at accepted
      | some r =>
        have order : r.val < l.val := by
          by_contra! reversed
          simp [not_lt_of_ge reversed] at accepted
        rw [lhsValue l rfl, rhsValue r rfl, scoreValue, pairingValue, widen_u32] at order
        rw [energy_eq, pow_two]
        simpa [mul_comm, mul_left_comm, mul_assoc] using order

end Max.CurlBudgetReplay
