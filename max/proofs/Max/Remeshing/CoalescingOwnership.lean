import Max.Generated.CoalescingOwnershipSource
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Exact ownership labels for the captured coalescing grid classifiers. -/

namespace Max.CoalescingOwnership

open Aeneas Aeneas.Std Result WP MaxCoalescingOwnershipSource

set_option autoImplicit false

noncomputable section

def decodeTick (word : I16) : ℝ := (word.val : ℝ) / 256

def shearEpsilon : ShearProfile → ℝ
  | .Touch => 0
  | .Split => 1 / 4

def shearGap (profile : ShearProfile) (x : ℝ) : ℝ := x ^ 2 - shearEpsilon profile

def ShearStratumAt (profile : ShearProfile) (x : ℝ) : ShearStratum → Prop
  | .Outside => x < -1 ∨ 1 < x
  | .Positive => -1 ≤ x ∧ x ≤ 1 ∧ 0 < shearGap profile x
  | .Negative => -1 ≤ x ∧ x ≤ 1 ∧ shearGap profile x < 0
  | .LeftCrossing => profile = .Split ∧ x = -1 / 2
  | .RightCrossing => profile = .Split ∧ x = 1 / 2
  | .DoubleTouch => profile = .Touch ∧ x = 0

def foldLambda : ℝ := 3 / 4

def FoldMember (x z : ℝ) : Prop :=
  0 < x ∧ x ≤ 1 ∧ x - foldLambda ≤ z ^ 2 ∧ z ^ 2 < x

def FoldOwnerAt (x z : ℝ) : FoldOwner → Prop
  | .Outside => ¬ FoldMember x z
  | .Connected => FoldMember x z ∧ x ≤ foldLambda
  | .Lower => FoldMember x z ∧ foldLambda < x ∧ z < 0
  | .Upper => FoldMember x z ∧ foldLambda < x ∧ 0 < z

private theorem signed_eq (x y : I16) : x = y ↔ x.val = y.val :=
  ⟨congrArg IScalar.val, IScalar.eq_of_val_eq⟩

private theorem tick_lt (x : I16) (n : ℤ) : decodeTick x < (n : ℝ) / 256 ↔ x.val < n := by
  rw [decodeTick, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 256), Int.cast_lt]

private theorem lt_tick (x : I16) (n : ℤ) : (n : ℝ) / 256 < decodeTick x ↔ n < x.val := by
  rw [decodeTick, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 256), Int.cast_lt]

private theorem tick_eq (x : I16) (n : ℤ) : decodeTick x = (n : ℝ) / 256 ↔ x.val = n := by
  rw [decodeTick, div_left_inj' (by norm_num : (256 : ℝ) ≠ 0), Int.cast_inj]

theorem split_negative (x : ℝ) : shearGap .Split x < 0 ↔ -1 / 2 < x ∧ x < 1 / 2 := by
  calc
    _ ↔ x ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      norm_num [shearGap, shearEpsilon]
    _ ↔ _ := by
      rw [sq_lt_sq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_lt]
      norm_num

theorem split_positive (x : ℝ) : 0 < shearGap .Split x ↔ x < -1 / 2 ∨ 1 / 2 < x := by
  calc
    _ ↔ (1 / 2 : ℝ) ^ 2 < x ^ 2 := by
      norm_num [shearGap, shearEpsilon]
    _ ↔ _ := by
      rw [sq_lt_sq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), lt_abs]
      have neg : (1 / 2 : ℝ) < -x ↔ x < -1 / 2 := by constructor <;> intro h <;> linarith
      rw [neg, or_comm]

theorem split_zero (x : ℝ) : shearGap .Split x = 0 ↔ x = -1 / 2 ∨ x = 1 / 2 := by
  have factor : shearGap .Split x = (x + 1 / 2) * (x - 1 / 2) := by
    simp only [shearGap, shearEpsilon]
    ring
  rw [factor, mul_eq_zero]
  constructor <;> rintro (left | right)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Each successful result is exactly its real base stratum, including all equalities. -/
theorem classify_shear_iff (profile : ShearProfile) (x : I16) (stratum : ShearStratum) :
    classify_shear profile x = ok stratum ↔ ShearStratumAt profile (decodeTick x) stratum := by
  have left : decodeTick x < -1 ↔ x.val < -256 := by simpa using tick_lt x (-256)
  have right : 1 < decodeTick x ↔ 256 < x.val := by simpa using lt_tick x 256
  have leftHalf : ((-128 : ℤ) : ℝ) / 256 = -1 / 2 := by norm_num
  have rightHalf : ((128 : ℤ) : ℝ) / 256 = 1 / 2 := by norm_num
  have leftCross : decodeTick x = -1 / 2 ↔ x.val = -128 := by
    simpa only [leftHalf] using tick_eq x (-128)
  have rightCross : decodeTick x = 1 / 2 ↔ x.val = 128 := by
    simpa only [rightHalf] using tick_eq x 128
  have touch : decodeTick x = 0 ↔ x.val = 0 := by simpa using tick_eq x 0
  have leftPos : decodeTick x < -1 / 2 ↔ x.val < -128 := by
    simpa only [leftHalf] using tick_lt x (-128)
  have rightPos : 1 / 2 < decodeTick x ↔ 128 < x.val := by
    simpa only [rightHalf] using lt_tick x 128
  have leftNeg : -1 / 2 < decodeTick x ↔ -128 < x.val := by
    simpa only [leftHalf] using lt_tick x (-128)
  have rightNeg : decodeTick x < 1 / 2 ↔ x.val < 128 := by
    simpa only [rightHalf] using tick_lt x 128
  have baseLeft : -1 ≤ decodeTick x ↔ -256 ≤ x.val := by
    rw [← not_lt, left, not_lt]
  have baseRight : decodeTick x ≤ 1 ↔ x.val ≤ 256 := by
    rw [← not_lt, right, not_lt]
  have touchPos : 0 < shearGap .Touch (decodeTick x) ↔ x.val ≠ 0 := by
    simp only [shearGap, shearEpsilon, sub_zero, sq_pos_iff, ne_eq, touch]
  have touchNeg : ¬ shearGap .Touch (decodeTick x) < 0 := by
    simpa [shearGap, shearEpsilon] using (sq_nonneg (decodeTick x)).not_gt
  cases profile <;> cases stratum <;>
    simp only [classify_shear, IScalar.lt_equiv, signed_eq, ShearStratumAt,
      left, right, leftCross, rightCross, touch, baseLeft, baseRight, split_positive,
      split_negative, leftPos, rightPos, leftNeg, rightNeg, touchPos, touchNeg] <;>
    simp <;> split_ifs <;> simp_all <;> omega

theorem classify_shear_total (profile : ShearProfile) (x : I16) :
    ∃ stratum, classify_shear profile x = ok stratum := by
  cases profile <;> unfold classify_shear <;> split_ifs <;> exact ⟨_, rfl⟩

private theorem widen (word : I16) :
    ∃ out : I32, lift (IScalar.cast .I32 word) = ok out ∧ out.val = word.val := by
  exact spec_imp_exists (IScalar.cast_inBounds_spec .I32 word (by scalar_tac))

private theorem int_square_bound (word : I16) : word.val * word.val ≤ 1073741824 := by
  have h : |word.val| ≤ 32768 := by
    apply abs_le.mpr
    have lo := word.hmin
    have hi := word.hmax
    change -32768 ≤ word.val at lo
    change word.val < 32768 at hi
    omega
  have square : word.val ^ 2 ≤ (32768 : ℤ) ^ 2 := (sq_le_sq).mpr (by simpa using h)
  norm_num [pow_two] at square
  exact square

private theorem fold_execution (x z : I16) :
    classify_fold x z = ok (
      if x.val ≤ 0 then .Outside
      else if 256 < x.val then .Outside
      else if z.val * z.val < x.val * 256 - 49152 then .Outside
      else if x.val * 256 ≤ z.val * z.val then .Outside
      else if x.val * 256 ≤ 49152 then .Connected
      else if z.val < 0 then .Lower
      else .Upper) := by
  by_cases nonpos : x.val ≤ 0
  · simp [classify_fold, IScalar.le_equiv, nonpos]
  by_cases tooHigh : 256 < x.val
  · simp [classify_fold, IScalar.le_equiv, IScalar.lt_equiv, nonpos, tooHigh]
  obtain ⟨wideX, castX, wideXVal⟩ := widen x
  obtain ⟨wideZ, castZ, wideZVal⟩ := widen z
  obtain ⟨scaledX, mulX, scaledXVal⟩ := spec_imp_exists
    (I32.mul_spec (x := wideX) (y := 256#i32)
      (by change I32.min ≤ wideX.val * 256; rw [wideXVal]; norm_num [I32.min_eq]; omega)
      (by change wideX.val * 256 ≤ I32.max; rw [wideXVal]; norm_num [I32.max_eq]; omega))
  obtain ⟨squareZ, mulZ, squareZVal⟩ := spec_imp_exists
    (I32.mul_spec (x := wideZ) (y := wideZ)
      (by have h := mul_self_nonneg wideZ.val; norm_num [I32.min_eq]; omega)
      (by rw [wideZVal]; norm_num [I32.max_eq]; exact (int_square_bound z).trans (by decide)))
  have scaled : scaledX.val = x.val * 256 := by simpa [wideXVal] using scaledXVal
  have square : squareZ.val = z.val * z.val := by simpa [wideZVal] using squareZVal
  obtain ⟨lower, subFold, lowerVal⟩ := spec_imp_exists
    (I32.sub_spec (x := scaledX) (y := 49152#i32)
      (by change I32.min ≤ scaledX.val - 49152; rw [scaled]; norm_num [I32.min_eq]; omega)
      (by change scaledX.val - 49152 ≤ I32.max; rw [scaled]; norm_num [I32.max_eq]; omega))
  have lowerBound : lower.val = x.val * 256 - 49152 := by simpa [scaled] using lowerVal
  simp [classify_fold, IScalar.le_equiv, IScalar.lt_equiv, nonpos, tooHigh,
    castX, castZ, mulX, mulZ, subFold, wideZVal, scaled, square, lowerBound]
  split_ifs <;> rfl

private theorem tick_fold_member (x z : I16) :
    FoldMember (decodeTick x) (decodeTick z) ↔
      0 < x.val ∧ x.val ≤ 256 ∧
      x.val * 256 - 49152 ≤ z.val * z.val ∧ z.val * z.val < x.val * 256 := by
  have left : 0 < decodeTick x ↔ 0 < x.val := by simpa using lt_tick x 0
  have right : decodeTick x ≤ 1 ↔ x.val ≤ 256 := by
    rw [← not_lt, show 1 < decodeTick x ↔ 256 < x.val by simpa using lt_tick x 256, not_lt]
  have lower : decodeTick x - foldLambda ≤ (decodeTick z) ^ 2 ↔
      (x.val : ℝ) * 256 - 49152 ≤ (z.val : ℝ) * (z.val : ℝ) := by
    unfold decodeTick foldLambda
    constructor <;> intro h <;> nlinarith only [h]
  have upper : (decodeTick z) ^ 2 < decodeTick x ↔
      (z.val : ℝ) * (z.val : ℝ) < (x.val : ℝ) * 256 := by
    unfold decodeTick
    constructor <;> intro h <;> nlinarith only [h]
  unfold FoldMember
  rw [left, right, lower, upper]
  norm_cast

private theorem tick_gap_excludes_zero (x z : I16) (event : 49152 < x.val * 256)
    (member : x.val * 256 - 49152 ≤ z.val * z.val) : z.val ≠ 0 := by
  intro h
  simp [h] at member
  omega

/-- The widened captured computation decides each real branch on the entire i16 grid. -/
theorem classify_fold_iff (x z : I16) (owner : FoldOwner) :
    classify_fold x z = ok owner ↔ FoldOwnerAt (decodeTick x) (decodeTick z) owner := by
  have split : foldLambda < decodeTick x ↔ 49152 < x.val * 256 := by
    have event : ((192 : ℤ) : ℝ) / 256 = foldLambda := by norm_num [foldLambda]
    have h : foldLambda < decodeTick x ↔ 192 < x.val := by
      simpa only [event] using lt_tick x 192
    rw [h]
    omega
  have merged : decodeTick x ≤ foldLambda ↔ x.val * 256 ≤ 49152 := by
    rw [← not_lt, split, not_lt]
  have negative : decodeTick z < 0 ↔ z.val < 0 := by simpa using tick_lt z 0
  have positive : 0 < decodeTick z ↔ 0 < z.val := by simpa using lt_tick z 0
  rw [fold_execution]
  cases owner <;>
    simp only [FoldOwnerAt, tick_fold_member, split, merged, negative, positive] <;>
    split_ifs <;> simp_all <;>
    first
    | omega
    | have nonzero := tick_gap_excludes_zero x z (by omega) (by omega)
      omega

theorem classify_fold_total (x z : I16) : ∃ owner, classify_fold x z = ok owner :=
  ⟨_, fold_execution x z⟩

end

end Max.CoalescingOwnership

/-- info: 'Max.CoalescingOwnership.classify_shear_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoalescingOwnership.classify_shear_iff

/-- info: 'Max.CoalescingOwnership.classify_fold_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoalescingOwnership.classify_fold_iff
