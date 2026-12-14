import Max.Frontiers.CertificateReplayArithmetic
import Max.Geometry.PartialPlanarTerminalCompletion
import Mathlib.Data.Rat.Cast.Order

/-! # Cleared word checks for two measured rows at six terminals

Each row has its own positive common denominator. Overlap compares
cross products. Both terms of a same-arc determinant have the same
positive denominator. The cleared decision needs only signed 64-bit
temporaries. -/

namespace Max.PartialPlanarTerminalWords

open Aeneas Aeneas.Std Result WP
open Max.CertificateReplayArithmetic (i32_abs)
open Max.PartialPlanarTerminalCompletion

set_option autoImplicit false

structure Row where
  numerator : Fin 6 → I32
  denominator : U32
  positive : 0 < denominator.val

def Row.coefficient (row : Row) (j : Fin 6) : ℚ :=
  ((row.numerator j).val : ℚ) / (row.denominator.val : ℚ)

private theorem Row.scale_pos (row : Row) : 0 < (row.denominator.val : ℚ) := by
  exact_mod_cast row.positive

theorem row_sum_iff (row : Row) :
    (∑ j, row.coefficient j) = 0 ↔ (∑ j, (row.numerator j).val) = 0 := by
  simp only [Row.coefficient, div_eq_mul_inv, ← Finset.sum_mul, ← Int.cast_sum,
    mul_eq_zero, inv_eq_zero, row.scale_pos.ne', or_false, Int.cast_eq_zero]

theorem off_diagonal_sign_iff (row : Row) (j : Fin 6) :
    row.coefficient j ≤ 0 ↔ (row.numerator j).val ≤ 0 := by
  rw [Row.coefficient, div_le_iff₀ row.scale_pos, zero_mul]
  exact_mod_cast Iff.rfl

theorem overlap_iff (a b : Row) (i j : Fin 6) :
    a.coefficient i = b.coefficient j ↔
      (a.numerator i).val * (b.denominator.val : Int) =
        (b.numerator j).val * (a.denominator.val : Int) := by
  rw [Row.coefficient, Row.coefficient, div_eq_div_iff a.scale_pos.ne' b.scale_pos.ne']
  constructor <;> intro h <;> exact_mod_cast h

/-- The negatives of the two coefficients have the same product as the original
coefficients. This computes an attachment product directly from signed words. -/
def crossProduct (a b : Row) (i j : Fin 6) : Int :=
  (a.numerator i).val * (b.numerator j).val

private theorem cross_product_value (a b : Row) (i j : Fin 6) :
    (-a.coefficient i) * (-b.coefficient j) =
      (crossProduct a b i j : ℚ) / ((a.denominator.val : ℚ) * (b.denominator.val : ℚ)) := by
  simp [Row.coefficient, crossProduct, div_mul_div_comm]

theorem zero_cross_product_iff (a b : Row) (i j : Fin 6) :
    (-a.coefficient j) * (-b.coefficient i) = 0 ↔ crossProduct a b j i = 0 := by
  rw [cross_product_value, div_eq_zero_iff]
  simp [a.scale_pos.ne', b.scale_pos.ne']

theorem determinant_sign_iff (a b : Row) (i j : Fin 6) :
    0 ≤ (-a.coefficient i) * (-b.coefficient j) - (-a.coefficient j) * (-b.coefficient i) ↔
      0 ≤ crossProduct a b i j - crossProduct a b j i := by
  rw [cross_product_value, cross_product_value, ← sub_div,
    le_div_iff₀ (mul_pos a.scale_pos b.scale_pos), zero_mul]
  constructor <;> intro h <;> exact_mod_cast h

def FitsI64 (value : Int) : Prop :=
  I64.min ≤ value ∧ value ≤ I64.max

theorem widen_coefficient (word : I32) : (IScalar.cast .I64 word).val = word.val :=
  IScalar.val_mod_pow_greater_numBits .I64 word (by decide)

theorem widen_denominator (scale : U32) :
    (UScalar.hcast .I64 scale).val = (scale.val : Int) := by
  have bound : (scale.val : Int) ≤ IScalar.max .I64 := by
    have size : scale.val < 2 ^ 32 := scale.bv.isLt
    norm_num [IScalar.max, IScalarTy.numBits, I64.max_eq]
    omega
  simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I64 scale bound

private theorem fits_of_abs {value : Int} (h : value.natAbs < 2 ^ 63) : FitsI64 value := by
  have bound : (value.natAbs : Int) < (2 : Int) ^ 63 := by exact_mod_cast h
  rw [Int.natCast_natAbs, abs_lt] at bound
  unfold FitsI64
  rw [I64.min_eq, I64.max_eq]
  omega

theorem row_prefix_fits (row : Row) (positions : Finset (Fin 6)) :
    FitsI64 (∑ j ∈ positions, (row.numerator j).val) := by
  apply fits_of_abs
  have lower : ∑ _ ∈ positions, (-(2 : Int) ^ 31) ≤ ∑ j ∈ positions, (row.numerator j).val :=
    Finset.sum_le_sum fun j _ => (row.numerator j).hmin
  have upper : ∑ j ∈ positions, (row.numerator j).val ≤ ∑ _ ∈ positions, (2 : Int) ^ 31 :=
    Finset.sum_le_sum fun j _ => (row.numerator j).hmax.le
  have card : positions.card ≤ 6 := by simpa using positions.card_le_univ
  simp only [Finset.sum_const, nsmul_eq_mul] at lower upper
  have range : |∑ j ∈ positions, (row.numerator j).val| < (2 : Int) ^ 63 := by
    rw [abs_lt]
    omega
  exact_mod_cast (show ((∑ j ∈ positions, (row.numerator j).val).natAbs : Int) < (2 : Int) ^ 63 by
    rwa [Int.natCast_natAbs])

theorem overlap_product_fits (word : I32) (scale : U32) :
    FitsI64 (word.val * (scale.val : Int)) := by
  apply fits_of_abs
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_right _ (i32_abs word)).trans_lt
    ((Nat.mul_lt_mul_of_pos_left scale.bv.isLt (by decide : 0 < 2 ^ 31)).trans_eq (by decide))

private theorem cross_product_bound (a b : Row) (i j : Fin 6) :
    (crossProduct a b i j).natAbs ≤ 2 ^ 62 := by
  rw [crossProduct, Int.natAbs_mul]
  exact (Nat.mul_le_mul (i32_abs (a.numerator i)) (i32_abs (b.numerator j))).trans_eq (by decide)

theorem cross_product_fits (a b : Row) (i j : Fin 6) : FitsI64 (crossProduct a b i j) :=
  fits_of_abs ((cross_product_bound a b i j).trans_lt (by decide))

/-- Once off-diagonal signs pass, subtraction of the two nonnegative products also fits. -/
theorem determinant_fits (a b : Row) (i j : Fin 6)
    (ai : (a.numerator i).val ≤ 0) (aj : (a.numerator j).val ≤ 0)
    (bi : (b.numerator i).val ≤ 0) (bj : (b.numerator j).val ≤ 0) :
    FitsI64 (crossProduct a b i j - crossProduct a b j i) := by
  have p : 0 ≤ crossProduct a b i j := mul_nonneg_of_nonpos_of_nonpos ai bj
  have q : 0 ≤ crossProduct a b j i := mul_nonneg_of_nonpos_of_nonpos aj bi
  have upper (k l : Fin 6) (hn : 0 ≤ crossProduct a b k l) :
      crossProduct a b k l ≤ (2 : Int) ^ 62 := by
    rw [← abs_of_nonneg hn, ← Int.natCast_natAbs]
    exact_mod_cast cross_product_bound a b k l
  have hp := upper i j p
  have hq := upper j i q
  unfold FitsI64
  rw [I64.min_eq, I64.max_eq]
  omega

private theorem negative_positive_iff (row : Row) (j : Terminal) :
    0 < -row.coefficient j ↔ (row.numerator j).val < 0 := by
  rw [neg_pos, Row.coefficient, div_lt_iff₀ row.scale_pos, zero_mul]
  exact_mod_cast Iff.rfl

private theorem negative_zero_iff (row : Row) (j : Terminal) :
    -row.coefficient j = 0 ↔ (row.numerator j).val = 0 := by
  simp [Row.coefficient, row.scale_pos.ne']

/-- The integer checks at a normalized pair of complete rows. -/
structure ClearedRows (s : Separation) (a b : Row) : Prop where
  overlap :
    (a.numerator s.second).val * (b.denominator.val : Int) =
      (b.numerator 0).val * (a.denominator.val : Int)
  conservativeA : ∑ j, (a.numerator j).val = 0
  conservativeB : ∑ j, (b.numerator j).val = 0
  signsA : ∀ j, j ≠ 0 → (a.numerator j).val ≤ 0
  signsB : ∀ j, j ≠ s.second → (b.numerator j).val ≤ 0
  arcs :
    (((a.numerator s.second).val < 0) ∧
      ∀ i j, s.earlier i j → 0 ≤ crossProduct a b i j - crossProduct a b j i) ∨
    (((a.numerator s.second).val = 0) ∧
      ∀ i j, s.earlier i j → crossProduct a b j i = 0)

/-- The cleared row checks decide the full circular-minor completion of the decoded rows. -/
theorem clearedRows_iff (s : Separation) (a b : Row) :
    ClearedRows s a b ↔ FullRowsCompatible s a.coefficient b.coefficient := by
  let o := observationOfRows s a.coefficient b.coefficient
  rw [fullRowsCompatible_iff_observedTest]
  have arcs :
      ((0 < o.c ∧ ∀ i j, s.earlier i j → 0 ≤ o.delta i j) ∨
       (o.c = 0 ∧ ∀ i j, s.earlier i j → o.crossing i j = 0)) ↔
      (((a.numerator s.second).val < 0) ∧
        ∀ i j, s.earlier i j → 0 ≤ crossProduct a b i j - crossProduct a b j i) ∨
      (((a.numerator s.second).val = 0) ∧
        ∀ i j, s.earlier i j → crossProduct a b j i = 0) := by
    simp only [o, observationOfRows, Observation.delta, Observation.crossing,
      negative_positive_iff, negative_zero_iff, determinant_sign_iff, zero_cross_product_iff]
  constructor
  · intro h
    refine ⟨⟨(overlap_iff a b s.second 0).mpr h.overlap, (row_sum_iff a).mpr h.conservativeA,
      (row_sum_iff b).mpr h.conservativeB⟩, ⟨?_, ?_⟩, arcs.mpr h.arcs⟩
    · exact neg_nonneg.mpr ((off_diagonal_sign_iff a s.second).mpr
        (h.signsA s.second s.second_pos.ne'))
    · intro i hi
      exact ⟨neg_nonneg.mpr ((off_diagonal_sign_iff a i).mpr (h.signsA i hi.1)),
        neg_nonneg.mpr ((off_diagonal_sign_iff b i).mpr (h.signsB i hi.2))⟩
  · rintro ⟨⟨overlap, sumA, sumB⟩, ⟨nonnegative, branch⟩⟩
    refine ⟨(overlap_iff a b s.second 0).mp overlap, (row_sum_iff a).mp sumA,
      (row_sum_iff b).mp sumB, ?_, ?_, arcs.mp branch⟩
    · intro i hi
      apply (off_diagonal_sign_iff a i).mp
      by_cases atSecond : i = s.second
      · subst i
        exact neg_nonneg.mp nonnegative.1
      · exact neg_nonneg.mp (nonnegative.2 i ⟨hi, atSecond⟩).1
    · intro i hi
      apply (off_diagonal_sign_iff b i).mp
      by_cases atFirst : i = 0
      · subst i
        rw [← overlap]
        exact neg_nonneg.mp nonnegative.1
      · exact neg_nonneg.mp (nonnegative.2 i ⟨atFirst, hi⟩).2

private def wrongSignA : Row :=
  ⟨![(-3)#i32, (-1)#i32, 1#i32, 1#i32, 1#i32, 1#i32], 1#u32, by decide⟩

private def wrongSignB : Row :=
  ⟨![(-2)#i32, (-6)#i32, 2#i32, 2#i32, 2#i32, 2#i32], 2#u32, by decide⟩

/-- The row sums, mixed-scale overlap and zero arc determinants can all pass
when positive reported off-diagonals still exclude completion. -/
theorem positive_off_diagonals_refused :
    let o := observationOfRows .adjacent wrongSignA.coefficient wrongSignB.coefficient
    RowsConservativeReciprocal .adjacent wrongSignA.coefficient wrongSignB.coefficient ∧
    (0 < o.c ∧ ∀ i j, Separation.adjacent.earlier i j → o.delta i j = 0) ∧
    ¬ FullRowsCompatible .adjacent wrongSignA.coefficient wrongSignB.coefficient := by
  intro o
  refine ⟨?_, by decide +kernel, ?_⟩
  · unfold RowsConservativeReciprocal
    decide +kernel
  · intro fits
    have checked := (clearedRows_iff .adjacent wrongSignA wrongSignB).mpr fits
    exact (by decide : ¬ (wrongSignA.numerator 2).val ≤ 0) (checked.signsA 2 (by decide))

end Max.PartialPlanarTerminalWords

/-- info: 'Max.PartialPlanarTerminalWords.clearedRows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PartialPlanarTerminalWords.clearedRows_iff

/-- info: 'Max.PartialPlanarTerminalWords.row_prefix_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PartialPlanarTerminalWords.row_prefix_fits

/-- info: 'Max.PartialPlanarTerminalWords.determinant_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PartialPlanarTerminalWords.determinant_fits
