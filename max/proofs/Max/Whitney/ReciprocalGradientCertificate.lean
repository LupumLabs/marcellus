import Max.Whitney.ReciprocalGradientNormal
import Max.Whitney.ReciprocalGradientScans
import Max.Whitney.ReciprocalGradientWeights
import Max.Whitney.WorkCurlArithmetic

/-! Connect the extracted verdict to rational normal equations and sharpness. -/

namespace Max.ReciprocalGradientCertificate

open Aeneas Aeneas.Std Result WP
open MaxReciprocalGradientSource.reciprocal_gradient
open Max.ReciprocalGradientNormal Max.ReciprocalGradientScans Max.ReciprocalGradientWeights

set_option autoImplicit false

structure BlockValid (columns : Usize) (rows : GradientDefectRows)
    (residual : GradientDefectResidual) : Prop where
  rowLimit : rows.rhs.length ≤ 64
  coefficients : rows.coefficients.length = rows.rhs.length * columns.val
  weights : rows.weights.length = rows.rhs.length
  numerators : residual.numerators.length = rows.rhs.length
  weighted : residual.weighted_numerators.length = rows.rhs.length
  positive : ∀ i < rows.rhs.length,
    0 < (weightAt rows.weights i).numerator.val ∧ 0 < (weightAt rows.weights i).denominator.val

structure InputsValid (columns : Usize) (forward reverse : GradientDefectRows)
    (candidate : kernel.Candidate) : Prop where
  columnLimit : columns.val ≤ 64
  edge : candidate.edge_numerators.length = columns.val
  edgeDenominator : 0 < candidate.edge_denominator.val
  weightDenominator : 0 < candidate.weight_denominator.val
  forward : BlockValid columns forward candidate.forward
  reverse : BlockValid columns reverse candidate.reverse

def weightValue (weights : Slice GradientDefectWeight) (i : ℕ) : ℚ :=
  ((weightAt weights i).numerator.val : ℚ) / ((weightAt weights i).denominator.val : ℚ)

def representedRows (columns : Usize) (rows : GradientDefectRows) :
    Rows (Fin rows.rhs.length) (Fin columns.val) where
  coeff i j := coefficient columns rows.coefficients i.val j.val
  rhs i := entry32 rows.rhs i.val
  weight i := weightValue rows.weights i.val

def x (columns : Usize) (candidate : kernel.Candidate) (j : Fin columns.val) : ℤ :=
  entry64 candidate.edge_numerators j.val

def r (rows : GradientDefectRows) (residual : GradientDefectResidual) (i : Fin rows.rhs.length) : ℤ :=
  entry32 residual.numerators i.val

def z (rows : GradientDefectRows) (residual : GradientDefectResidual) (i : Fin rows.rhs.length) : ℤ :=
  entry64 residual.weighted_numerators i.val

structure NormalCertificate (columns : Usize) (forward reverse : GradientDefectRows)
    (candidate : kernel.Candidate) : Prop where
  forwardPrimal : (representedRows columns forward).primal (x columns candidate)
    candidate.edge_denominator.val (r forward candidate.forward)
  reversePrimal : (representedRows columns reverse).primal (x columns candidate)
    candidate.edge_denominator.val (r reverse candidate.reverse)
  forwardWeight : (representedRows columns forward).weighted candidate.weight_denominator.val
    (r forward candidate.forward) (z forward candidate.forward)
  reverseWeight : (representedRows columns reverse).weighted candidate.weight_denominator.val
    (r reverse candidate.reverse) (z reverse candidate.reverse)
  stationary : ∀ j,
    (representedRows columns forward).transpose (z forward candidate.forward) j +
      (representedRows columns reverse).transpose (z reverse candidate.reverse) j = 0

def minimumValue (forward reverse : GradientDefectRows) (candidate : kernel.Candidate) : ℚ :=
  value (r forward candidate.forward) (z forward candidate.forward)
    (r reverse candidate.reverse) (z reverse candidate.reverse)
    candidate.edge_denominator.val candidate.weight_denominator.val

private theorem primal_iff (columns : Usize) (rows : GradientDefectRows)
    (residual : GradientDefectResidual) (edge : Slice I64) (d : U32)
    (valid : BlockValid columns rows residual) (width : columns.val ≤ 64)
    (edgeShape : edge.length = columns.val) :
    kernel.first_residual_mismatch columns rows.coefficients rows.rhs edge d residual.numerators =
      ok none ↔ (representedRows columns rows).primal (fun j => entry64 edge j.val) d.val
        (r rows residual) := by
  rw [residual_scan_iff _ _ _ _ _ _ width valid.coefficients edgeShape valid.numerators]
  constructor
  · intro checks i
    simpa only [representedRows, r, ← Fin.sum_univ_eq_sum_range] using checks i.val i.isLt
  · intro checks i hi
    simpa only [representedRows, r, ← Fin.sum_univ_eq_sum_range] using checks ⟨i, hi⟩

private theorem weight_iff (columns : Usize) (rows : GradientDefectRows)
    (residual : GradientDefectResidual) (s : U32) (valid : BlockValid columns rows residual) :
    kernel.first_weight_mismatch rows.weights residual.numerators residual.weighted_numerators s =
      ok none ↔ (representedRows columns rows).weighted s.val (r rows residual) (z rows residual) := by
  rw [weight_scan_iff _ _ _ _ (valid.numerators.trans valid.weights.symm)
    (valid.weighted.trans valid.weights.symm)]
  have row_equation (i : ℕ) (hi : i < rows.rhs.length) :
      WeightEquation rows.weights residual.numerators residual.weighted_numerators s i ↔
        (s.val : ℚ) * weightValue rows.weights i * (entry32 residual.numerators i : ℚ) =
          (entry64 residual.weighted_numerators i : ℚ) := by
    have denominator : ((weightAt rows.weights i).denominator.val : ℚ) ≠ 0 := by
      exact_mod_cast (valid.positive i hi).2.ne'
    unfold weightValue
    field_simp [denominator]
    simp only [WeightEquation, entry32, entry64]
    norm_cast
    push_cast
    constructor <;> intro h <;> nlinarith [h]
  constructor
  · intro h i
    exact (row_equation i.val i.isLt).mp (h i.val (by simpa only [valid.weights] using i.isLt))
  · intro h i hi
    rw [valid.weights] at hi
    exact (row_equation i hi).mpr (h ⟨i, hi⟩)

private theorem normal_iff (columns : Usize) (forward reverse : GradientDefectRows)
    (residualF residualR : GradientDefectResidual)
    (validF : BlockValid columns forward residualF) (validR : BlockValid columns reverse residualR) :
    kernel.first_nonzero_normal_column columns forward.coefficients reverse.coefficients
      residualF.weighted_numerators residualR.weighted_numerators = ok none ↔
      ∀ j, (representedRows columns forward).transpose (z forward residualF) j +
        (representedRows columns reverse).transpose (z reverse residualR) j = 0 := by
  rw [normal_scan_iff _ _ _ _ _
    (validF.weighted.trans_le validF.rowLimit) (validR.weighted.trans_le validR.rowLimit)
    (by rw [validF.coefficients, validF.weighted])
    (by rw [validR.coefficients, validR.weighted])]
  constructor
  · intro h j
    simpa only [columnPairing, validF.weighted, validR.weighted, ← Fin.sum_univ_eq_sum_range,
      Rows.transpose, representedRows, z] using h j.val j.isLt
  · intro h j hj
    simpa only [columnPairing, validF.weighted, validR.weighted, ← Fin.sum_univ_eq_sum_range,
      Rows.transpose, representedRows, z] using h ⟨j, hj⟩

private theorem weight_positive {columns : Usize} {rows : GradientDefectRows}
    {residual : GradientDefectResidual} (valid : BlockValid columns rows residual)
    (i : Fin rows.rhs.length) : 0 < (representedRows columns rows).weight i := by
  obtain ⟨hn, hd⟩ := valid.positive i.val i.isLt
  change 0 < (_ : ℚ) / _
  exact div_pos (by exact_mod_cast hn) (by exact_mod_cast hd)

/-- A fully checked rational witness attains the minimum over all real maps. -/
theorem certificate_sharp {columns : Usize} {forward reverse : GradientDefectRows}
    {candidate : kernel.Candidate} (valid : InputsValid columns forward reverse candidate)
    (cert : NormalCertificate columns forward reverse candidate) :
    0 ≤ minimumValue forward reverse candidate ∧
      (representedRows columns forward).loss (point (x columns candidate) candidate.edge_denominator.val) +
        (representedRows columns reverse).loss (point (x columns candidate) candidate.edge_denominator.val) =
        (minimumValue forward reverse candidate : ℝ) ∧
      ∀ v : Fin columns.val → ℝ, (minimumValue forward reverse candidate : ℝ) ≤
        (representedRows columns forward).loss v + (representedRows columns reverse).loss v :=
  ReciprocalGradientNormal.certificate_sharp _ _ _ _ _ _ _ _ _
    (by exact_mod_cast valid.edgeDenominator) (by exact_mod_cast valid.weightDenominator)
    (weight_positive valid.forward) (weight_positive valid.reverse)
    cert.forwardPrimal cert.reversePrimal cert.forwardWeight cert.reverseWeight cert.stationary

def numeratorValue (forward reverse : GradientDefectRows) (candidate : kernel.Candidate) : ℤ :=
  (∑ i, r forward candidate.forward i * z forward candidate.forward i) +
    ∑ i, r reverse candidate.reverse i * z reverse candidate.reverse i

def denominatorValue (candidate : kernel.Candidate) : ℕ :=
  candidate.edge_denominator.val * candidate.edge_denominator.val * candidate.weight_denominator.val

private theorem numerator_nonneg {columns : Usize} {forward reverse : GradientDefectRows}
    {candidate : kernel.Candidate} (h : InputsValid columns forward reverse candidate)
    (cert : NormalCertificate columns forward reverse candidate) :
    0 ≤ numeratorValue forward reverse candidate := by
  have hd : (0 : ℚ) < candidate.edge_denominator.val := by exact_mod_cast h.edgeDenominator
  have hs : (0 : ℚ) < candidate.weight_denominator.val := by exact_mod_cast h.weightDenominator
  have nonneg := (certificate_sharp h cert).1
  change 0 ≤ (numeratorValue forward reverse candidate : ℚ) /
    ((candidate.edge_denominator.val : ℚ) ^ 2 * (candidate.weight_denominator.val : ℚ)) at nonneg
  rw [le_div_iff₀ (mul_pos (pow_pos hd 2) hs), zero_mul] at nonneg
  exact_mod_cast nonneg

private theorem score_dot {columns : Usize} {rows : GradientDefectRows}
    {residual : GradientDefectResidual} (valid : BlockValid columns rows residual) :
    ∃ out : I128, kernel.dot residual.numerators 0#usize 1#usize residual.weighted_numerators =
      ok out ∧ out.val = (∑ i, r rows residual i * z rows residual i) ∧
      out.val.natAbs ≤ 2^100 := by
  have width := valid.weighted.trans_le valid.rowLimit
  have fits : ∀ i < residual.weighted_numerators.length,
      (0#usize).val + i * (1#usize).val < residual.numerators.length := by
    intro i hi
    change 0 + i * 1 < residual.numerators.length
    simpa only [zero_add, mul_one, valid.numerators, valid.weighted] using hi
  obtain ⟨out, run, value⟩ := WorkCurlArithmetic.dot_spec _ _ _ _ width fits
  have bound := WorkCurlArithmetic.dot_bound _ _ _ _ width fits run
  refine ⟨out, run, ?_, bound⟩
  change out.val = ∑ i : Fin rows.rhs.length,
    entry32 residual.numerators i.val * entry64 residual.weighted_numerators i.val
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    entry32 residual.numerators i * entry64 residual.weighted_numerators i)]
  change out.val = ∑ i ∈ Finset.range residual.weighted_numerators.length,
    entry32 residual.numerators (0 + i * 1) * entry64 residual.weighted_numerators i at value
  simpa only [zero_add, mul_one, valid.weighted, entry32, entry64] using value

private theorem widened (d : U32) :
    ∃ out : U128, lift (UScalar.cast .U128 d) = ok out ∧ out.val = d.val :=
  spec_imp_exists (UScalar.cast_inBounds_spec .U128 d
    (by
      have h : d.val < 2^32 := d.hmax
      rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
      omega))

private theorem denominator_arithmetic (d s : U32) :
    ∃ (edge weight square den : U128),
      lift (UScalar.cast .U128 d) = ok edge ∧ lift (UScalar.cast .U128 s) = ok weight ∧
      edge * edge = ok square ∧ square * weight = ok den ∧ den.val = d.val * d.val * s.val := by
  obtain ⟨edge, redge, vedge⟩ := widened d
  obtain ⟨weight, rweight, vweight⟩ := widened s
  have hD : d.val < 2^32 := d.hmax
  have hS : s.val < 2^32 := s.hmax
  have hsq : d.val * d.val ≤ 2^64 := (Nat.mul_le_mul hD.le hD.le).trans_eq (by decide)
  obtain ⟨square, rsquare, vsquare⟩ := spec_imp_exists (U128.mul_spec (x := edge) (y := edge)
    (by rw [vedge, U128.max_eq]; omega))
  obtain ⟨den, rden, vden⟩ := spec_imp_exists (U128.mul_spec (x := square) (y := weight)
    (by
      rw [vsquare, vedge, vweight, U128.max_eq]
      exact (Nat.mul_le_mul hsq hS.le).trans (by decide)))
  exact ⟨edge, weight, square, den, redge, rweight, rsquare, rden,
    by rw [vden, vsquare, vedge, vweight]⟩

/-- All arithmetic in the success path preserves the exact unreduced fraction. -/
theorem replay_minimum {columns : Usize} {forward reverse : GradientDefectRows}
    {candidate : kernel.Candidate} (valid : InputsValid columns forward reverse candidate)
    (cert : NormalCertificate columns forward reverse candidate) :
    ∃ num den : U128, kernel.verify columns forward reverse candidate = ok (.Minimum num den) ∧
      (num.val : ℤ) = numeratorValue forward reverse candidate ∧ den.val = denominatorValue candidate := by
  have fPrimal := (primal_iff _ _ _ _ _ valid.forward valid.columnLimit valid.edge).mpr cert.forwardPrimal
  have rPrimal := (primal_iff _ _ _ _ _ valid.reverse valid.columnLimit valid.edge).mpr cert.reversePrimal
  have fWeight := (weight_iff _ _ _ _ valid.forward).mpr cert.forwardWeight
  have rWeight := (weight_iff _ _ _ _ valid.reverse).mpr cert.reverseWeight
  have normal := (normal_iff _ _ _ _ _ valid.forward valid.reverse).mpr cert.stationary
  obtain ⟨f, fRun, fVal, fBound⟩ := score_dot valid.forward
  obtain ⟨r, rRun, rVal, rBound⟩ := score_dot valid.reverse
  obtain ⟨total, totalRun, totalVal⟩ := WorkCurlArithmetic.add_small f r fBound rBound
  have totalExact : total.val = numeratorValue forward reverse candidate := by
    rw [totalVal, fVal, rVal, numeratorValue]
  have fits : 0 ≤ total.val ∧ total.val ≤ UScalar.max .U128 := by
    refine ⟨totalExact.symm ▸ numerator_nonneg valid cert, ?_⟩
    have hi := total.hmax
    change total.val < 2^127 at hi
    rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    omega
  obtain ⟨num, numRun, numVal⟩ := spec_imp_exists (IScalar.hcast_inBounds_spec .U128 total fits)
  obtain ⟨edge, weight, square, den, edRun, wRun, sqRun, denRun, denVal⟩ :=
    denominator_arithmetic candidate.edge_denominator candidate.weight_denominator
  exact ⟨num, den, by
    simp only [kernel.verify, fPrimal, rPrimal, fWeight, rWeight, normal, fRun, rRun,
      totalRun, numRun, edRun, wRun, sqRun, denRun, bind_tc_ok],
    numVal.trans totalExact, denVal⟩

private theorem scan_passed {scan : Result (Option Usize)}
    {next : Result kernel.Verdict} {mismatch : Usize → kernel.Verdict} {num den : U128}
    (raw : (do
      let result ← scan
      match result with
      | none => next
      | some i => ok (mismatch i)) = ok (.Minimum num den))
    (reject : ∀ i, mismatch i ≠ .Minimum num den) :
    scan = ok none ∧ next = ok (.Minimum num den) := by
  cases scan with
  | fail e => simp at raw
  | div => simp at raw
  | ok result =>
    cases result with
    | none => exact ⟨rfl, by simpa only [bind_tc_ok] using raw⟩
    | some i =>
      simp only [bind_tc_ok, Result.ok.injEq] at raw
      exact (reject i raw).elim

/-- Every extracted minimum verdict implies all rational certificate conditions
and returns their exact numerator and denominator. -/
theorem accepted_minimum {columns : Usize} {forward reverse : GradientDefectRows}
    {candidate : kernel.Candidate} {num den : U128}
    (valid : InputsValid columns forward reverse candidate)
    (accepted : kernel.verify columns forward reverse candidate = ok (.Minimum num den)) :
    NormalCertificate columns forward reverse candidate ∧
      (num.val : ℤ) = numeratorValue forward reverse candidate ∧
      den.val = denominatorValue candidate := by
  have opened := accepted
  unfold kernel.verify at opened
  obtain ⟨pF, next⟩ := scan_passed opened (by intro _ h; cases h)
  obtain ⟨pR, next⟩ := scan_passed next (by intro _ h; cases h)
  obtain ⟨wF, next⟩ := scan_passed next (by intro _ h; cases h)
  obtain ⟨wR, next⟩ := scan_passed next (by intro _ h; cases h)
  obtain ⟨normal, _⟩ := scan_passed next (by intro _ h; cases h)
  have cert : NormalCertificate columns forward reverse candidate := {
    forwardPrimal := (primal_iff _ _ _ _ _ valid.forward valid.columnLimit valid.edge).mp pF
    reversePrimal := (primal_iff _ _ _ _ _ valid.reverse valid.columnLimit valid.edge).mp pR
    forwardWeight := (weight_iff _ _ _ _ valid.forward).mp wF
    reverseWeight := (weight_iff _ _ _ _ valid.reverse).mp wR
    stationary := (normal_iff _ _ _ _ _ valid.forward valid.reverse).mp normal }
  obtain ⟨n, d, replay, exactNum, exactDen⟩ := replay_minimum valid cert
  rw [accepted, Result.ok.injEq, kernel.Verdict.Minimum.injEq] at replay
  rcases replay with ⟨rfl, rfl⟩
  exact ⟨cert, exactNum, exactDen⟩

end Max.ReciprocalGradientCertificate
