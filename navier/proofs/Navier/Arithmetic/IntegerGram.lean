import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bounds from integer Gram residuals

The integer matrix `M` represents a scaled symmetric form `A`. The proposed
factor `Z` may be rectangular. Neither the rounding errors nor `M` need be
symmetric. A diagonal surplus contributes to the lower bound with its sign.
The off-diagonal charges use the signed dot product before taking absolute
values. An exact entry can be given zero rounding allowance.
-/

namespace Navier.Arithmetic.IntegerGram

set_option autoImplicit false

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Signed integer residual in units of the Gram product. -/
def residual (unit : ℤ) (M : ι → ι → ℤ) (Z : ι → κ → ℤ) (i j : ι) : ℤ :=
  unit * M i j - ∑ k, Z i k * Z j k

/-- Lower bound on the diagonal minus the absolute off-diagonal row sum. -/
def margin (unit : ℤ) (M : ι → ι → ℤ) (Z : ι → κ → ℤ) (error : ι → ι → ℤ) (i : ι) : ℤ :=
  ∑ j, ((if i = j then residual unit M Z i j else -|residual unit M Z i j|) - error i j)

omit [DecidableEq ι] in
theorem gram_identity (Z : ι → κ → ℤ) (x : ι → ℝ) :
    ∑ k, (∑ i, (Z i k : ℝ) * x i) ^ 2 =
      ∑ i, ∑ j, ((∑ k, Z i k * Z j k : ℤ) : ℝ) * x i * x j := by
  simp only [sq, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem row_bound (B : ι → ι → ℝ) (symm : ∀ i j, B i j = B j i) (x : ι → ℝ) :
    (∑ i, (∑ j, if i = j then B i j else -|B i j|) * x i ^ 2) ≤
      ∑ i, ∑ j, B i j * x i * x j := by
  let f := fun i j => (if i = j then B i j else -|B i j|) * x i ^ 2
  have pair (i j : ι) : f i j + f j i ≤ 2 * (B i j * x i * x j) := by
    by_cases h : i = j
    · subst j
      simp only [f, if_true]
      exact le_of_eq (by ring)
    simp only [f, if_neg h, if_neg (Ne.symm h), symm j i]
    rcases le_total 0 (B i j) with pos | neg
    · rw [abs_of_nonneg pos]
      linarith only [mul_nonneg pos (sq_nonneg (x i + x j))]
    · rw [abs_of_nonpos neg]
      linarith only [mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg (x i - x j))]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => pair i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [Finset.sum_comm (f := fun i j => f j i)] at h
  simp only [Finset.sum_mul]
  change (∑ i, ∑ j, f i j) ≤ _
  linarith only [h]

/-- Transfer positivity from a shifted approximation. Only the total
absolute error in each row is charged against the diagonal shift. -/
theorem nonneg_of_row_error {A B : ι → ι → ℝ} {δ : ℝ}
    (symm : ∀ i j, A i j = A j i) (mirror : ∀ i j, B i j = B j i)
    (error : ∀ i, ∑ j, |A i j - B i j - (if i = j then δ else 0)| ≤ δ)
    (positive : ∀ x : ι → ℝ, 0 ≤ ∑ i, ∑ j, B i j * x i * x j) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, A i j * x i * x j := by
  let D := fun i j => A i j - B i j
  have hs : ∀ i j, D i j = D j i := fun i j => by
    unfold D
    rw [symm i j, mirror i j]
  have row (i : ι) : 0 ≤ ∑ j, if i = j then D i j else -|D i j| := by
    have term (j : ι) : (if i = j then δ else 0) -
        |A i j - B i j - (if i = j then δ else 0)| ≤
        if i = j then D i j else -|D i j| := by
      split
      · unfold D
        linarith only [neg_le_abs (A i j - B i j - δ)]
      · simp [D]
    apply le_trans _ (Finset.sum_le_sum fun j _ => term j)
    simpa only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      using sub_nonneg.mpr (error i)
  have diff := (Finset.sum_nonneg fun i _ => mul_nonneg (row i) (sq_nonneg (x i))).trans
    (row_bound D hs x)
  simp only [D, sub_mul, Finset.sum_sub_distrib] at diff
  exact (positive x).trans (sub_nonneg.mp diff)

variable {scale : ℝ} {unit : ℤ} {A : ι → ι → ℝ} {M : ι → ι → ℤ} {Z : ι → κ → ℤ}

/-- Keep both the proposed Gram squares and the certified slack in every row.
Only the real form must be symmetric. The lower bound also holds for negative
margins, without a definiteness or rank hypothesis. -/
theorem lower_bound (Z : ι → κ → ℤ) {error : ι → ι → ℤ}
    (symm : ∀ i j, A i j = A j i)
    (rounding : ∀ i j, |scale * A i j - (unit : ℝ) * (M i j : ℝ)| ≤ (error i j : ℝ))
    (x : ι → ℝ) :
    (∑ k, (∑ i, (Z i k : ℝ) * x i) ^ 2) +
      (∑ i, (margin unit M Z error i : ℝ) * x i ^ 2) ≤
      scale * ∑ i, ∑ j, A i j * x i * x j := by
  let B := fun i j => scale * A i j - ((∑ k, Z i k * Z j k : ℤ) : ℝ)
  have hs (i j : ι) : B i j = B j i := by
    unfold B
    rw [symm i j, show (∑ k, Z i k * Z j k) = ∑ k, Z j k * Z i k from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  have row (i : ι) : (margin unit M Z error i : ℝ) ≤
      ∑ j, if i = j then B i j else -|B i j| := by
    rw [margin, Int.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hd : |B i j - (residual unit M Z i j : ℝ)| ≤ (error i j : ℝ) := by
      rw [residual, Int.cast_sub, Int.cast_mul, show B i j -
        ((unit : ℝ) * (M i j : ℝ) - ((∑ k, Z i k * Z j k : ℤ) : ℝ)) =
        scale * A i j - (unit : ℝ) * (M i j : ℝ) by unfold B; ring]
      exact rounding i j
    split
    · rw [Int.cast_sub]
      linarith only [(abs_le.mp hd).1]
    · rw [Int.cast_sub, Int.cast_neg, Int.cast_abs]
      linarith only [hd, abs_sub_abs_le_abs_sub (B i j) (residual unit M Z i j : ℝ)]
  have bound := (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (row i) (sq_nonneg (x i))).trans (row_bound B hs x)
  rw [gram_identity]
  simp only [B, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at bound
  simp only [mul_assoc]
  linarith only [bound]

end Navier.Arithmetic.IntegerGram

/-- info: 'Navier.Arithmetic.IntegerGram.gram_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.IntegerGram.gram_identity

/-- info: 'Navier.Arithmetic.IntegerGram.lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.IntegerGram.lower_bound

/-- info: 'Navier.Arithmetic.IntegerGram.nonneg_of_row_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.IntegerGram.nonneg_of_row_error
