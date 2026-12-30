import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Schedule
import Mathlib.Data.Int.NatAbs

/-! # An integer upper bound for the interpolation determinant

Use the permutation expansion and N! ≤ N^N. The extra factor in the logarithmic
row count fits the numerical margin. The multiplicative exponents must still
be summed exactly in order to use the average degree.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Envelope

open Pullback Rows Cube Cleared Schedule
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

theorem permutation {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)
    (u : I → ℕ) (h : ∀ i j, (A i j).natAbs ≤ u i) :
    A.det.natAbs ≤ Fintype.card I ^ Fintype.card I * ∏ i, u i := by
  rw [Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  have term (σ : Equiv.Perm I) :
      (((Equiv.Perm.sign σ : ℤ) : ℤ) * ∏ i, A (σ i) i).natAbs ≤ ∏ i, u i := by
    rw [Int.natAbs_mul, Int.units_natAbs, one_mul]
    calc
      _ = ∏ i, (A (σ i) i).natAbs := map_prod Int.natAbsHom _ _
      _ ≤ ∏ i, u (σ i) := Finset.prod_le_prod' fun i _ => h _ _
      _ = ∏ i, u i := Equiv.prod_comp σ u
  simp only [Int.cast_id]
  refine (Finset.sum_le_sum (fun σ _ => term σ)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)

/-- The product of the integer bases. -/
def product (γ : Triple) : ℕ := (γ 0).natAbs * (γ 1).natAbs * (γ 2).natAbs

def multSum (K L : ℕ) : ℕ := ∑ r : Row K L, r.1.val

def majorant (γ : Triple) (B L : ℕ) (r : Row (order L) L) : ℕ :=
  height B L ^ r.2.1.val * (product γ ^ bound L) ^ r.1.val

variable {c γ : Triple} {L B : ℕ}

theorem product_pos (hg : ∀ i, 0 < γ i) : 0 < product γ :=
  Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr (hg 0).ne')
    (Int.natAbs_pos.mpr (hg 1).ne')) (Int.natAbs_pos.mpr (hg 2).ne')

theorem exponential (hg : ∀ i, 0 < γ i) {i : Index} (hi : i ∈ grid L (side L)) :
    (weight γ i).natAbs ≤ product γ ^ bound L := by
  obtain ⟨h₁, h₂, h₃⟩ := limits hi
  have pos (j) : 0 < (γ j).natAbs := Int.natAbs_pos.mpr (hg j).ne'
  simp only [weight, Int.natAbs_mul, Int.natAbs_pow, product, mul_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (pos _) h₁.le)
    (Nat.pow_le_pow_right (pos _) h₂.le)) (Nat.pow_le_pow_right (pos _) h₃.le)

theorem term (hg : ∀ i, 0 < γ i) (hL : 0 < L) (h : vecInfNorm c ≤ B)
    (r : Row (order L) L) {i : Index} (hi : i ∈ grid L (side L)) :
    (integerEntry c γ r i).natAbs ≤ majorant γ B L r := by
  obtain ⟨h₁, h₂⟩ := coordinates hL h hi
  simp only [integerEntry, Int.natAbs_mul, Int.natAbs_pow, majorant, ← degree r.2, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _)
    (Nat.pow_le_pow_left h₂ _)) (Nat.pow_le_pow_left (exponential hg hi) _)

theorem all_rows (γ : Triple) (B L : ℕ) :
    ∏ r, majorant γ B L r =
      height B L ^ jetPolyDegreeSum (order L) L *
      (product γ ^ bound L) ^ multSum (order L) L := by
  simp only [majorant, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, degree_sum, multSum]

/-- An exact integer estimate. This includes zero determinants. -/
theorem integer (hg : ∀ i, 0 < γ i) (hL : 0 < L) (h : vecInfNorm c ≤ B)
    (e : Selection L) :
    (determinant c γ e).natAbs ≤
      jetRowCount (order L) L ^ jetRowCount (order L) L *
      (height B L ^ jetPolyDegreeSum (order L) L *
      (product γ ^ bound L) ^ multSum (order L) L) := by
  rw [← all_rows, ← count]
  exact permutation _ (majorant γ B L) (fun r j => term hg hL h r (e j).property)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Envelope
