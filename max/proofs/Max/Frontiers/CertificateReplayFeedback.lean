import Max.Frontiers.CertificateReplayAdmission
import Max.Contact.ResidualTarget
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Exact feedback compatibility, factor replay, and reported target tolerance. -/

namespace Max.CertificateReplayFeedback

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxCertificateReplaySource.certificate_replay
open Max.CertificateReplayAdmission Max.CertificateReplayArithmetic

set_option autoImplicit false

private def word (words : Slice I32) (i : Nat) : Int :=
  (words.val[i]?.getD 0#i32).val

private def product (width : Nat) (left right : Nat → Int) : Int :=
  ∑ j ∈ Finset.range width, left j * right j

/-- The particular vector solves the original residual load in every row. -/
def CompatibleRow (width : Nat) (scale : Int) (feedback load : Slice I32)
    (witness : FeedbackWitness) (i : Nat) : Prop :=
  product width (fun j => word feedback (i * width + j)) (word witness.particular) =
    scale * word load i

/-- The submitted factor acts on the original residual and reproduces the target. -/
def FactorColumn (width : Nat) (scale : Int) (feedback target : Slice I32)
    (witness : FeedbackWitness) (i : Nat) : Prop :=
  product width (word witness.factor) (fun j => word feedback (j * width + i)) =
    scale * word target i

/-- The two integer identities checked by replay, interpreted in the common frame. -/
def FeedbackIdentities (width : Nat) (scale : Int) (feedback target load : Slice I32)
    (witness : FeedbackWitness) : Prop :=
  ∀ i < width, CompatibleRow width scale feedback load witness i ∧
    FactorColumn width scale feedback target witness i

/-- Slice dimensions required by the checked Rust replay. -/
structure FeedbackShape (width : Nat) (feedback target load : Slice I32)
    (witness : FeedbackWitness) : Prop where
  feedback_length : feedback.length = width * width
  target_length : target.length = width
  load_length : load.length = width
  particular_length : witness.particular.length = width
  factor_length : witness.factor.length = width

/-- Signed discrepancy in units of the square of the common denominator. -/
def discrepancy (width : Nat) (scale : Int) (load : Slice I32)
    (direct : I32) (witness : FeedbackWitness) : Int :=
  scale * (witness.reported.val - direct.val) - product width (word witness.factor) (word load)

/-- Both tolerance endpoints are included. -/
def WithinTolerance (width : Nat) (scale : Int) (load : Slice I32)
    (direct : I32) (witness : FeedbackWitness) : Prop :=
  let limit := scale * (witness.tolerance.val : Int)
  (-limit ≤ discrepancy width scale load direct witness) ∧
    discrepancy width scale load direct witness ≤ limit

private theorem flat_lt {width i j : Nat} (hi : i < width) (hj : j < width) :
    i * width + j < width * width := by
  have bound := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at bound
  omega

private theorem read_word (xs : Slice I32) (i : Usize) (bound : i.val < xs.length) :
    xs.index_usize i = ok (xs.val[i.val]?.getD 0#i32) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

private theorem mul_checked (x y : I128) {a b : Nat} (hx : x.val.natAbs ≤ a)
    (hy : y.val.natAbs ≤ b) (bound : a * b ≤ 2 ^ 102) :
    ∃ p : I128, x * y = ok p ∧ p.val = x.val * y.val ∧ p.val.natAbs ≤ a * b := by
  have small : (x.val * y.val).natAbs ≤ a * b := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hx hy
  have fits := fits_i128 _ (small.trans bound)
  obtain ⟨p, run, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  exact ⟨p, run, value, value ▸ small⟩

private theorem sub_checked (x y : I128) {a b : Nat} (hx : x.val.natAbs ≤ a)
    (hy : y.val.natAbs ≤ b) (bound : a + b ≤ 2 ^ 102) :
    ∃ p : I128, x - y = ok p ∧ p.val = x.val - y.val ∧ p.val.natAbs ≤ a + b := by
  have small : (x.val - y.val).natAbs ≤ a + b := by
    rw [sub_eq_add_neg]
    exact (Int.natAbs_add_le _ _).trans (by simpa only [Int.natAbs_neg] using Nat.add_le_add hx hy)
  have fits := fits_i128 _ (small.trans bound)
  obtain ⟨p, run, value⟩ := spec_imp_exists (I128.sub_spec fits.1 fits.2)
  exact ⟨p, run, value, value ▸ small⟩

private theorem cast_signed_bound (x : I32) : (IScalar.cast .I128 x).val.natAbs ≤ 2 ^ 31 := by
  rw [widen_i32]
  exact i32_abs x

private theorem cast_unsigned_bound (x : U32) : (UScalar.hcast .I128 x).val.natAbs ≤ 2 ^ 32 := by
  rw [widen_u32, Int.natAbs_natCast]
  exact u32_abs x

private theorem scale_checked (s : I128) (x : I32) (small : s.val.natAbs ≤ 2 ^ 32) :
    ∃ p : I128, s * IScalar.cast .I128 x = ok p ∧ p.val = s.val * x.val := by
  obtain ⟨p, run, value, _⟩ := mul_checked s (IScalar.cast .I128 x) small
    (cast_signed_bound x) (by decide)
  exact ⟨p, run, by rw [value, widen_i32]⟩

private theorem neg_checked (x : I128) (small : x.val.natAbs ≤ 2 ^ 102) :
    ∃ n : I128, -.x = ok n ∧ n.val = -x.val := by
  have fits := fits_i128 _ (show (-x.val).natAbs ≤ 2 ^ 102 by simpa using small)
  have notMin : (x : Int) ≠ IScalar.min .I128 := by
    intro h
    norm_num [IScalar.min, IScalarTy.numBits] at h
    rw [I128.min_eq] at h
    rw [I128.max_eq] at fits
    omega
  exact spec_imp_exists (HNeg.hNeg.step x notMin)

private theorem row_checked (words : Slice I32) (width i : Usize)
    (small : i.val * width.val ≤ Usize.max) :
    ∃ offset : Usize, row words width i = ok ⟨words, offset, 1#usize⟩ ∧
      offset.val = i.val * width.val := by
  obtain ⟨offset, ran, value⟩ := spec_imp_exists (Usize.mul_spec (x := i) (y := width) small)
  exact ⟨offset, by simp [row, ran], value⟩

private theorem vector_span_bound (xs : Slice I32) {width : Nat} (shape : xs.length = width)
    {offset : Usize} (start : offset.val = 0) : SpanInBounds ⟨xs, offset, 1#usize⟩ width := by
  intro i hi
  simpa only [shape, start, show (1#usize : Usize).val = 1 by rfl, Nat.mul_one, Nat.zero_add]
    using hi

private theorem row_span_bound (xs : Slice I32) {width i : Nat} (shape : xs.length = width * width)
    (inRange : i < width) {offset : Usize} (start : offset.val = i * width) :
    SpanInBounds ⟨xs, offset, 1#usize⟩ width := by
  intro j hj
  simpa only [shape, start, show (1#usize : Usize).val = 1 by rfl, Nat.mul_one] using
    flat_lt inRange hj

private theorem column_span_bound (xs : Slice I32) (width i : Usize)
    (shape : xs.length = width.val * width.val) (inRange : i.val < width.val) :
    SpanInBounds ⟨xs, i, width⟩ width.val := by
  intro j hj
  simpa only [shape, Nat.add_comm] using flat_lt hj inRange

private theorem row_span_value (xs : Slice I32) (offset : Usize) :
    spanValue ⟨xs, offset, 1#usize⟩ = fun j => word xs (offset.val + j) := by
  funext j
  simp [spanValue, word]

private theorem zero_span_value (xs : Slice I32) :
    spanValue ⟨xs, 0#usize, 1#usize⟩ = word xs := by
  simpa using row_span_value xs 0#usize

private theorem column_span_value (xs : Slice I32) (width i : Usize) :
    spanValue ⟨xs, i, width⟩ = fun j => word xs (j * width.val + i.val) := by
  funext j
  simp [spanValue, word, Nat.add_comm]

private theorem dot_unweighted (l r : Span) (width : Usize) (small : width.val ≤ 64)
    (hl : SpanInBounds l width.val) (hr : SpanInBounds r width.val) :
    ∃ out, dot l r none width = ok out ∧
      out.val = product width.val (spanValue l) (spanValue r) ∧ out.val.natAbs ≤ 2 ^ 68 := by
  simpa only [dotTerm, weightAt, mul_one, product, dotBound] using
    dot_spec l r none width small hl hr (by trivial)

private theorem zero_row_checked (xs : Slice I32) (width : Usize) :
    row xs width 0#usize = ok ⟨xs, 0#usize, 1#usize⟩ := by
  obtain ⟨offset, run, value⟩ := row_checked xs width 0#usize (by simp)
  have h : offset = 0#usize := UScalar.eq_of_val_eq (by simpa using value)
  simpa only [h] using run

private theorem next_index (i width : Usize) (inside : i.val < width.val) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have fits : width.val ≤ Usize.max := by scalar_tac
  have addFits : i.val + (1#usize : Usize).val ≤ Usize.max := by
    change i.val + 1 ≤ Usize.max
    omega
  exact spec_imp_exists (Usize.add_spec addFits)

private theorem suffix_step {P : Nat → Prop} {i width : Nat} (first : P i) :
    (∀ j, i ≤ j → j < width → P j) ↔ (∀ j, i + 1 ≤ j → j < width → P j) := by
  constructor
  · intro prior j later inRange
    exact prior j (by omega) inRange
  · intro rest j later inRange
    by_cases same : j = i
    · exact same ▸ first
    · exact rest j (by omega) inRange

private theorem execute_loop (width : Usize) (scale : I128) (feedback target load : Slice I32)
    (witness : FeedbackWitness) (small : width.val ≤ 64) (scaleSmall : scale.val.natAbs ≤ 2 ^ 32)
    (shape : FeedbackShape width.val feedback target load witness) (i : Usize) :
    ∃ passed, feedback_matches_loop width scale feedback target load witness.particular
      witness.factor i = ok passed ∧ (passed = true ↔ ∀ j, i.val ≤ j → j < width.val →
        CompatibleRow width.val scale.val feedback load witness j ∧
          FactorColumn width.val scale.val feedback target witness j) := by
  classical
  by_cases inside : i.val < width.val
  · have offsetFits := (Nat.mul_le_mul_right width.val inside.le).trans (square_fits small)
    obtain ⟨offset, rowRun, start⟩ := row_checked feedback width i offsetFits
    let frow : Span := ⟨feedback, offset, 1#usize⟩
    let zrow : Span := ⟨witness.particular, 0#usize, 1#usize⟩
    let wrow : Span := ⟨witness.factor, 0#usize, 1#usize⟩
    let fcol : Span := ⟨feedback, i, width⟩
    obtain ⟨lhs, lhsRun, lhsValue, _⟩ := dot_unweighted frow zrow width small
      (row_span_bound feedback shape.feedback_length inside start)
      (vector_span_bound witness.particular shape.particular_length rfl)
    have readLoad := read_word load i (shape.load_length ▸ inside)
    obtain ⟨rhs, rhsRun, rhsValue⟩ := scale_checked scale (load.val[i.val]?.getD 0#i32) scaleSmall
    have rowCmp : lhs = rhs ↔ CompatibleRow width.val scale.val feedback load witness i.val := by
      rw [IScalar.eq_equiv, lhsValue, rhsValue,
        show spanValue frow = _ from row_span_value feedback offset,
        show spanValue zrow = _ from zero_span_value witness.particular, start]
      rfl
    obtain ⟨leftFactor, leftRun, leftValue, _⟩ := dot_unweighted wrow fcol width small
      (vector_span_bound witness.factor shape.factor_length rfl)
      (column_span_bound feedback width i shape.feedback_length inside)
    have readTarget := read_word target i (shape.target_length ▸ inside)
    obtain ⟨rightFactor, rightRun, rightValue⟩ :=
      scale_checked scale (target.val[i.val]?.getD 0#i32) scaleSmall
    have colCmp : leftFactor = rightFactor ↔ FactorColumn width.val scale.val feedback target witness i.val := by
      rw [IScalar.eq_equiv, leftValue, rightValue,
        show spanValue wrow = _ from zero_span_value witness.factor,
        show spanValue fcol = _ from column_span_value feedback width i]
      rfl
    obtain ⟨next, nextRun, nextValue⟩ := next_index i width inside
    have body : feedback_matches_loop.body width scale feedback target load witness.particular
        witness.factor i = ok (if CompatibleRow width.val scale.val feedback load witness i.val ∧
        FactorColumn width.val scale.val feedback target witness i.val then cont next else done false) := by
      change dot frow zrow none width = ok lhs at lhsRun
      change dot wrow fcol none width = ok leftFactor at leftRun
      change row feedback width i = ok frow at rowRun
      have zrun : row witness.particular width 0#usize = ok zrow := zero_row_checked _ _
      have wrun : row witness.factor width 0#usize = ok wrow := zero_row_checked _ _
      have crun : column feedback width i = ok fcol := rfl
      simp only [feedback_matches_loop.body, UScalar.lt_equiv, inside, if_true, rowRun, zrun, wrun,
        crun, lhsRun, readLoad, lift, rhsRun, leftRun, readTarget, rightRun, nextRun, bind_tc_ok,
        bne_iff_ne, ne_eq, rowCmp, colCmp, ite_not]
      by_cases compatible : CompatibleRow width.val scale.val feedback load witness i.val <;>
        by_cases factored : FactorColumn width.val scale.val feedback target witness i.val <;>
        simp [compatible, factored]
    by_cases atIndex : CompatibleRow width.val scale.val feedback load witness i.val ∧
        FactorColumn width.val scale.val feedback target witness i.val
    · obtain ⟨passed, run, exactPass⟩ := execute_loop width scale feedback target load witness
        small scaleSmall shape next
      refine ⟨passed, ?_, ?_⟩
      · change loop _ i = _
        rw [loop.eq_1, body, if_pos atIndex]
        exact run
      · rw [exactPass, nextValue]
        exact (suffix_step atIndex).symm
    · refine ⟨false, ?_, ⟨by simp, ?_⟩⟩
      · change loop _ i = _
        rw [loop.eq_1]
        simp only [body, atIndex, if_false]
      · exact fun rest => False.elim (atIndex (rest i.val le_rfl inside))
  · refine ⟨true, ?_, ⟨fun _ j later h => by omega, fun _ => rfl⟩⟩
    change loop _ i = _
    rw [loop.eq_1]
    simp [feedback_matches_loop.body, UScalar.lt_equiv, inside]
termination_by width.val - i.val
decreasing_by omega

private theorem execute_tolerance (width : Usize) (scale : I128) (load : Slice I32)
    (direct : I32) (witness : FeedbackWitness) (small : width.val ≤ 64)
    (scaleSmall : scale.val.natAbs ≤ 2 ^ 32) (loadLength : load.length = width.val)
    (factorLength : witness.factor.length = width.val) :
    ∃ exact delta scaled error limit negative : I128,
      dot ⟨witness.factor, 0#usize, 1#usize⟩ ⟨load, 0#usize, 1#usize⟩ none width = ok exact ∧
      IScalar.cast .I128 witness.reported - IScalar.cast .I128 direct = ok delta ∧
      scale * delta = ok scaled ∧ scaled - exact = ok error ∧
      scale * UScalar.hcast .I128 witness.tolerance = ok limit ∧ -.limit = ok negative ∧
      (negative ≤ error ∧ error ≤ limit ↔ WithinTolerance width.val scale.val load direct witness) := by
  obtain ⟨exact, exactRun, exactValue, exactBound⟩ := dot_unweighted
    ⟨witness.factor, 0#usize, 1#usize⟩ ⟨load, 0#usize, 1#usize⟩ width small
    (vector_span_bound _ factorLength rfl) (vector_span_bound _ loadLength rfl)
  obtain ⟨delta, deltaRun, deltaValue, deltaBound⟩ := sub_checked (IScalar.cast .I128 witness.reported)
    (IScalar.cast .I128 direct) (cast_signed_bound witness.reported) (cast_signed_bound direct) (by decide)
  obtain ⟨scaled, scaledRun, scaledValue, scaledBound⟩ :=
    mul_checked scale delta scaleSmall deltaBound (by decide)
  obtain ⟨error, errorRun, errorValue, _⟩ := sub_checked scaled exact scaledBound exactBound (by decide)
  obtain ⟨limit, limitRun, limitValue, limitBound⟩ := mul_checked scale
    (UScalar.hcast .I128 witness.tolerance) scaleSmall (cast_unsigned_bound witness.tolerance) (by decide)
  obtain ⟨negative, negativeRun, negativeValue⟩ := neg_checked limit (limitBound.trans (by decide))
  refine ⟨exact, delta, scaled, error, limit, negative, exactRun, deltaRun, scaledRun,
    errorRun, limitRun, negativeRun, ?_⟩
  rw [IScalar.le_equiv, IScalar.le_equiv, negativeValue, errorValue, scaledValue, deltaValue, limitValue,
    widen_u32, widen_i32, widen_i32, exactValue]
  simp only [WithinTolerance, discrepancy, zero_span_value]

/-- Integer specification of the verdict after admission and shape checks. -/
noncomputable def exactVerdict (width : Nat) (scale : Int) (feedback target load : Slice I32)
    (direct : I32) (witness : FeedbackWitness) : core.result.Result Unit ReplayError := by
  classical
  exact if FeedbackIdentities width scale feedback target load witness then
    if WithinTolerance width scale load direct witness then .Ok () else .Err .OutsideTolerance
  else .Err .InvalidWitness

theorem check_feedback_target_width_refused (width : Usize) (denominator : U32)
    (feedback target load : Slice I32) (direct : I32) (witness : FeedbackWitness)
    (invalid : width.val = 0 ∨ 64 < width.val) :
    check_feedback_target width denominator feedback target load direct witness = ok (.Err .Width) := by
  simp [check_feedback_target, admit_width_refused width denominator invalid]

theorem check_feedback_target_denominator_refused (width : Usize) (denominator : U32)
    (feedback target load : Slice I32) (direct : I32) (witness : FeedbackWitness)
    (positive : 0 < width.val) (small : width.val ≤ 64) (zero : denominator.val = 0) :
    check_feedback_target width denominator feedback target load direct witness =
      ok (.Err .InvalidWitness) := by
  simp [check_feedback_target, admit_denominator_refused width denominator positive small zero]

theorem check_feedback_target_shape_refused (width : Usize) (denominator : U32)
    (feedback target load : Slice I32) (direct : I32) (witness : FeedbackWitness)
    (positive : 0 < width.val) (small : width.val ≤ 64) (denominatorPositive : 0 < denominator.val)
    (invalid : ¬ FeedbackShape width.val feedback target load witness) :
    check_feedback_target width denominator feedback target load direct witness = ok (.Err .Shape) := by
  obtain ⟨profile, admitted, _, squareVal, _⟩ :=
    admit_spec width denominator positive small denominatorPositive
  simp only [check_feedback_target, admitted, bind_tc_ok, bne_iff_ne, ne_eq, UScalar.eq_equiv,
    Slice.len_val, squareVal]
  by_cases feedbackLength : feedback.length = width.val * width.val <;> simp [feedbackLength]
  by_cases targetLength : target.length = width.val <;> simp [targetLength]
  by_cases loadLength : load.length = width.val <;> simp [loadLength]
  by_cases particularLength : witness.particular.length = width.val <;> simp [particularLength]
  by_cases factorLength : witness.factor.length = width.val <;> simp [factorLength]
  exact False.elim (invalid ⟨feedbackLength, targetLength, loadLength, particularLength, factorLength⟩)

/-- Every shaped admitted replay terminates without a checked arithmetic or indexing failure.
Both exact residual identities are required before the closed tolerance comparison. -/
theorem check_feedback_target_spec (width : Usize) (denominator : U32) (feedback target load : Slice I32)
    (direct : I32) (witness : FeedbackWitness) (positive : 0 < width.val) (small : width.val ≤ 64)
    (denominatorPositive : 0 < denominator.val) (shape : FeedbackShape width.val feedback target load witness) :
    check_feedback_target width denominator feedback target load direct witness =
      ok (exactVerdict width.val (denominator.val : Int) feedback target load direct witness) := by
  classical
  obtain ⟨profile, admitted, profileWidth, squareVal, scaleVal⟩ :=
    admit_spec width denominator positive small denominatorPositive
  have scaleSmall : profile.scale.val.natAbs ≤ 2 ^ 32 := by
    rw [scaleVal, Int.natAbs_natCast]
    exact u32_abs denominator
  have matrixLength : Slice.len feedback = profile.square := by
    rw [UScalar.eq_equiv, Slice.len_val, squareVal, shape.feedback_length]
  have targetLength : Slice.len target = width := by
    rw [UScalar.eq_equiv, Slice.len_val, shape.target_length]
  have loadLength : Slice.len load = width := by
    rw [UScalar.eq_equiv, Slice.len_val, shape.load_length]
  have particularLength : Slice.len witness.particular = width := by
    rw [UScalar.eq_equiv, Slice.len_val, shape.particular_length]
  have factorLength : Slice.len witness.factor = width := by
    rw [UScalar.eq_equiv, Slice.len_val, shape.factor_length]
  obtain ⟨passed, run, exactPass⟩ := execute_loop width profile.scale feedback target load witness
    small scaleSmall shape 0#usize
  have matchRun : feedback_matches profile feedback target load witness.particular witness.factor = ok passed := by
    simpa only [feedback_matches, profileWidth] using run
  have passIff : passed = true ↔ FeedbackIdentities width.val (denominator.val : Int) feedback target load witness := by
    simpa only [FeedbackIdentities, scaleVal, show (0#usize : Usize).val = 0 by rfl, Nat.zero_le,
      true_implies] using exactPass
  simp only [check_feedback_target, admitted, bind_tc_ok, matrixLength, targetLength, loadLength,
    particularLength, factorLength, bne_self_eq_false, Bool.false_eq_true, if_false, matchRun]
  cases passed with
  | false =>
    have invalid : ¬ FeedbackIdentities width.val (denominator.val : Int) feedback target load witness := by
      simpa using passIff.symm
    simp [exactVerdict, invalid]
  | true =>
    have valid := passIff.mp rfl
    obtain ⟨exact, delta, scaled, error, limit, negative, exactRun, deltaRun, scaledRun, errorRun,
      limitRun, negativeRun, tolerance⟩ := execute_tolerance width profile.scale load direct witness small
        scaleSmall shape.load_length shape.factor_length
    rw [scaleVal] at tolerance
    simp only [if_true, zero_row_checked, bind_tc_ok, exactRun, lift, deltaRun,
      scaledRun, errorRun, limitRun, negativeRun, exactVerdict, valid]
    by_cases lower : error < negative
    · have outside : ¬ WithinTolerance width.val (denominator.val : Int) load direct witness :=
        fun h => (not_le_of_gt lower) (tolerance.mpr h).1
      simp [lower, outside]
    · by_cases upper : error > limit
      · have outside : ¬ WithinTolerance width.val (denominator.val : Int) load direct witness :=
          fun h => (not_le_of_gt upper) (tolerance.mpr h).2
        simp [lower, upper, outside]
      · have within := tolerance.mp ⟨le_of_not_gt lower, le_of_not_gt upper⟩
        simp [lower, upper, within]

private theorem represented_product (width : Nat) (d : ℚ) (a b : Nat → Int) :
    (∑ i : Fin width, (a i.val : ℚ) / d * ((b i.val : ℚ) / d)) =
      (product width a b : ℚ) / (d * d) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (a i : ℚ) / d * ((b i : ℚ) / d)) width]
  simp only [product, Int.cast_sum, Int.cast_mul, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_assoc, mul_comm, mul_left_comm]

private theorem scaled_identity {d a b : Int} (positive : 0 < d) (eq : a = d * b) :
    (a : ℚ) / ((d : ℚ) * (d : ℚ)) = (b : ℚ) / (d : ℚ) := by
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt positive)
  rw [eq, Int.cast_mul]
  field_simp

/-- A vector of words interpreted with the common denominator. -/
def representedVector (width : Nat) (scale : Int) (words : Slice I32) : Fin width → ℚ :=
  fun i => (word words i.val : ℚ) / (scale : ℚ)

/-- A square row-major matrix interpreted with the common denominator. -/
def representedMatrix (width : Nat) (scale : Int) (words : Slice I32) :
    Matrix (Fin width) (Fin width) ℚ :=
  fun i j => (word words (i.val * width + j.val) : ℚ) / (scale : ℚ)

/-- A scalar-valued target or factor interpreted with the common denominator. -/
def representedRow (width : Nat) (scale : Int) (words : Slice I32) :
    Matrix Unit (Fin width) ℚ :=
  fun _ j => (word words j.val : ℚ) / (scale : ℚ)

/-- The checked particular vector supplies compatibility. The factored target is then the
same for every solution of the original residual, including when that residual is singular. -/
theorem rational_target (width : Nat) (scale : Int) (feedback target load : Slice I32)
    (witness : FeedbackWitness) (positive : 0 < scale)
    (checked : FeedbackIdentities width scale feedback target load witness) :
    let D := representedMatrix width scale feedback
    let T := representedRow width scale target
    let W := representedRow width scale witness.factor
    let b := representedVector width scale load
    let z := representedVector width scale witness.particular
    D.mulVec z = b ∧ ∀ y, D.mulVec y = b → T.mulVec y = W.mulVec b := by
  dsimp only
  let D := representedMatrix width scale feedback
  let T := representedRow width scale target
  let W := representedRow width scale witness.factor
  let b := representedVector width scale load
  let z := representedVector width scale witness.particular
  change D.mulVec z = b ∧ ∀ y, D.mulVec y = b → T.mulVec y = W.mulVec b
  have particular : D.mulVec z = b := by
    funext i
    change (∑ j : Fin width, (word feedback (i.val * width + j.val) : ℚ) / (scale : ℚ) *
      ((word witness.particular j.val : ℚ) / (scale : ℚ))) = (word load i.val : ℚ) / (scale : ℚ)
    exact (represented_product width (scale : ℚ) (fun j => word feedback (i.val * width + j))
      (word witness.particular)).trans (scaled_identity positive (checked i.val i.isLt).1)
  have factor : W * D = T := by
    ext u i
    change (∑ j : Fin width, (word witness.factor j.val : ℚ) / (scale : ℚ) *
      ((word feedback (j.val * width + i.val) : ℚ) / (scale : ℚ))) = (word target i.val : ℚ) / (scale : ℚ)
    exact (represented_product width (scale : ℚ) (word witness.factor)
      (fun j => word feedback (j * width + i.val))).trans
        (scaled_identity positive (checked i.val i.isLt).2)
  have factored : W.mulVecLin.comp D.mulVecLin = T.mulVecLin := by
    rw [← Matrix.mulVecLin_mul, factor]
  exact ⟨particular, fun y solves => Max.ResidualTarget.target_eq factored solves⟩

/-- The closed integer comparison is exactly the rational tolerance on the reported value. -/
theorem rational_tolerance (width : Nat) (scale : Int) (load : Slice I32) (direct : I32)
    (witness : FeedbackWitness) (positive : 0 < scale) :
    WithinTolerance width scale load direct witness ↔
      |(witness.reported.val : ℚ) / (scale : ℚ) - ((direct.val : ℚ) / (scale : ℚ) +
        (representedRow width scale witness.factor).mulVec (representedVector width scale load) ())| ≤
        (witness.tolerance.val : ℚ) / (scale : ℚ) := by
  let d : ℚ := scale
  let t : ℚ := witness.tolerance.val
  let e : ℚ := (witness.reported.val : ℚ) / d - ((direct.val : ℚ) / d +
    (representedRow width scale witness.factor).mulVec (representedVector width scale load) ())
  change WithinTolerance width scale load direct witness ↔ |e| ≤ t / d
  have hd : 0 < d := by
    change (0 : ℚ) < (scale : ℚ)
    exact_mod_cast positive
  have sqPos : 0 < d * d := mul_pos hd hd
  have exactValue : (representedRow width scale witness.factor).mulVec
      (representedVector width scale load) () = (product width (word witness.factor) (word load) : ℚ) / (d * d) :=
    represented_product width d (word witness.factor) (word load)
  have errorScaled : e * (d * d) = (discrepancy width scale load direct witness : ℚ) := by
    dsimp only [e]
    rw [exactValue]
    simp only [discrepancy, Int.cast_sub, Int.cast_mul]
    change ((witness.reported.val : ℚ) / d - ((direct.val : ℚ) / d +
      (product width (word witness.factor) (word load) : ℚ) / (d * d))) * (d * d) =
      d * ((witness.reported.val : ℚ) - (direct.val : ℚ)) -
      (product width (word witness.factor) (word load) : ℚ)
    field_simp [ne_of_gt hd]
    ring
  have limitScaled : t / d * (d * d) = d * t := by
    field_simp [ne_of_gt hd]
  have lower : -(d * t) ≤ (discrepancy width scale load direct witness : ℚ) ↔ -(t / d) ≤ e := by
    rw [← errorScaled, ← limitScaled, ← neg_mul]
    exact mul_le_mul_iff_left₀ sqPos
  have upper : (discrepancy width scale load direct witness : ℚ) ≤ d * t ↔ e ≤ t / d := by
    rw [← errorScaled, ← limitScaled]
    exact mul_le_mul_iff_left₀ sqPos
  rw [abs_le, ← lower, ← upper]
  change WithinTolerance width scale load direct witness ↔
    -((scale : ℚ) * (witness.tolerance.val : ℚ)) ≤ (discrepancy width scale load direct witness : ℚ) ∧
    (discrepancy width scale load direct witness : ℚ) ≤ (scale : ℚ) * (witness.tolerance.val : ℚ)
  simp only [WithinTolerance]
  norm_cast

/-- Acceptance requires compatibility and the factor identity as well as the report bound. -/
theorem check_feedback_target_accepts_iff (width : Usize) (denominator : U32)
    (feedback target load : Slice I32) (direct : I32) (witness : FeedbackWitness)
    (positive : 0 < width.val) (small : width.val ≤ 64) (denominatorPositive : 0 < denominator.val)
    (shape : FeedbackShape width.val feedback target load witness) :
    check_feedback_target width denominator feedback target load direct witness = ok (.Ok ()) ↔
      FeedbackIdentities width.val (denominator.val : Int) feedback target load witness ∧
      WithinTolerance width.val (denominator.val : Int) load direct witness := by
  classical
  rw [check_feedback_target_spec width denominator feedback target load direct witness positive small
    denominatorPositive shape]
  by_cases valid : FeedbackIdentities width.val (denominator.val : Int) feedback target load witness <;>
    by_cases within : WithinTolerance width.val (denominator.val : Int) load direct witness <;>
    simp [exactVerdict, valid, within]

/-- Every solution of the original residual satisfies the accepted rational report bound.
The submitted particular vector supplies one such solution. -/
theorem check_feedback_target_rational (width : Usize) (denominator : U32)
    (feedback target load : Slice I32) (direct : I32) (witness : FeedbackWitness)
    (positive : 0 < width.val) (small : width.val ≤ 64) (denominatorPositive : 0 < denominator.val)
    (shape : FeedbackShape width.val feedback target load witness)
    (accepted : check_feedback_target width denominator feedback target load direct witness = ok (.Ok ())) :
    let d : Int := denominator.val
    let D := representedMatrix width.val d feedback
    let T := representedRow width.val d target
    let b := representedVector width.val d load
    let z := representedVector width.val d witness.particular
    D.mulVec z = b ∧ ∀ y, D.mulVec y = b →
      |(witness.reported.val : ℚ) / (d : ℚ) - ((direct.val : ℚ) / (d : ℚ) + T.mulVec y ())| ≤
        (witness.tolerance.val : ℚ) / (d : ℚ) := by
  obtain ⟨identities, within⟩ := (check_feedback_target_accepts_iff width denominator feedback target
    load direct witness positive small denominatorPositive shape).mp accepted
  have scalePositive : 0 < (denominator.val : Int) := by exact_mod_cast denominatorPositive
  obtain ⟨particular, factor⟩ := rational_target width.val (denominator.val : Int) feedback target load
    witness scalePositive identities
  refine ⟨particular, ?_⟩
  intro y solves
  have bound := (rational_tolerance width.val (denominator.val : Int) load direct witness scalePositive).mp within
  have same := congrFun (factor y solves) ()
  simpa only [same] using bound

end Max.CertificateReplayFeedback

/-- info: 'Max.CertificateReplayFeedback.check_feedback_target_shape_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CertificateReplayFeedback.check_feedback_target_shape_refused

/-- info: 'Max.CertificateReplayFeedback.check_feedback_target_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CertificateReplayFeedback.check_feedback_target_spec

/-- info: 'Max.CertificateReplayFeedback.check_feedback_target_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CertificateReplayFeedback.check_feedback_target_accepts_iff

/-- info: 'Max.CertificateReplayFeedback.rational_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CertificateReplayFeedback.rational_target

/-- info: 'Max.CertificateReplayFeedback.rational_tolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CertificateReplayFeedback.rational_tolerance

/-- info: 'Max.CertificateReplayFeedback.check_feedback_target_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CertificateReplayFeedback.check_feedback_target_rational
