import Navier.Arithmetic.IntegerGram
import Mathlib.Data.Fintype.BigOperators

/-! Recover the uniform diagonal reserve test from the signed row margins. -/

namespace Navier.Arithmetic.IntegerGram

set_option autoImplicit false

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The row cost of a fixed diagonal reserve and uniform rounding allowance. -/
def charge (unit reserve error : ℤ) (M : ι → ι → ℤ) (Z : ι → κ → ℤ) (i : ι) : ℤ :=
  (∑ j, |residual unit M Z i j - (if i = j then reserve else 0)|) +
    (Fintype.card ι : ℤ) * error

/-- Relabel the matrix and the factor columns independently. -/
theorem charge_reindex {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] [DecidableEq ι']
    (unit reserve error : ℤ) (M : ι → ι → ℤ) (Z : ι → κ → ℤ)
    (e : ι' ≃ ι) (f : κ' ≃ κ) (i : ι') :
    charge unit reserve error (fun i j => M (e i) (e j)) (fun i k => Z (e i) (f k)) i =
      charge unit reserve error M Z (e i) := by
  unfold charge residual
  rw [Fintype.card_congr e]
  congr 1
  symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.apply_eq_iff_eq, Equiv.sum_comp f (fun k => Z (e i) k * Z (e j) k)]

/-- Charging the absolute diagonal error can only decrease the certified floor. -/
theorem reserve_sub_charge_le_margin (unit reserve error : ℤ)
    (M : ι → ι → ℤ) (Z : ι → κ → ℤ) (i : ι) :
    reserve - charge unit reserve error M Z i ≤ margin unit M Z (fun _ _ => error) i := by
  have h (j : ι) : (if i = j then reserve else 0) -
      |residual unit M Z i j - (if i = j then reserve else 0)| - error ≤
      (if i = j then residual unit M Z i j else -|residual unit M Z i j|) - error := by
    split
    · linarith only [neg_le_abs (residual unit M Z i j - reserve)]
    · simp
  have bound := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  simpa only [margin, charge, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← sub_sub] using bound

variable {unit reserve error : ℤ} {A : ι → ι → ℝ} {M : ι → ι → ℤ} {Z : ι → κ → ℤ}

/-- A checker using one reserve also certifies any common slack left in every row. -/
theorem lower_of_charge {scale : ℝ} {floor : ℤ}
    (symm : ∀ i j, A i j = A j i)
    (rounding : ∀ i j, |scale * A i j - (unit : ℝ) * (M i j : ℝ)| ≤ (error : ℝ))
    (budget : ∀ i, charge unit reserve error M Z i + floor ≤ reserve)
    (x : ι → ℝ) :
    (floor : ℝ) * (∑ i, x i ^ 2) ≤ scale * ∑ i, ∑ j, A i j * x i * x j := by
  refine le_trans ?_ (lower_bound Z (error := fun _ _ => error) symm rounding x)
  refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  apply Int.cast_le.mpr
  exact (le_sub_iff_add_le.mpr ((add_comm ..).trans_le (budget i))).trans
    (reserve_sub_charge_le_margin unit reserve error M Z i)

/-- A uniform entry bound gives an integer row budget without inspecting the factor. -/
theorem charge_le_of_entries {cap : ℤ} (error : ℤ)
    (entries : ∀ i j, |residual unit M Z i j - (if i = j then reserve else 0)| ≤ cap)
    (i : ι) : charge unit reserve error M Z i ≤ (Fintype.card ι : ℤ) * (cap + error) := by
  unfold charge
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun j _ => entries i j

/-- Only lower-triangular rounding and residual proofs are needed. Mirroring
the checked entries gives the same budget at both ends of each pair. -/
theorem lower_of_triangle {α : Type*} [Fintype α] [LinearOrder α]
    {A : α → α → ℝ} {M : α → α → ℤ} {Z : α → κ → ℤ}
    {scale : ℝ} {cap floor : ℤ}
    (symm : ∀ i j, A i j = A j i)
    (rounding : ∀ i j, j ≤ i → |scale * A i j - (unit : ℝ) * (M i j : ℝ)| ≤ (error : ℝ))
    (entries : ∀ i j, j ≤ i →
      |residual unit M Z i j - (if i = j then reserve else 0)| ≤ cap)
    (budget : (Fintype.card α : ℤ) * (cap + error) + floor ≤ reserve)
    (x : α → ℝ) :
    (floor : ℝ) * (∑ i, x i ^ 2) ≤ scale * ∑ i, ∑ j, A i j * x i * x j := by
  let N := fun i j => if j ≤ i then M i j else M j i
  refine lower_of_charge (unit := unit) (reserve := reserve) (error := error)
    (M := N) (Z := Z) symm ?_ ?_ x
  · intro i j
    unfold N
    split
    next h => exact rounding i j h
    next h =>
      rw [symm i j]
      exact rounding j i (le_of_not_ge h)
  · have full (i j : α) : |residual unit N Z i j - (if i = j then reserve else 0)| ≤ cap := by
      unfold residual N
      split
      next h => exact entries i j h
      next h =>
        simp only [eq_comm (a := i) (b := j), show (∑ k, Z i k * Z j k) =
          ∑ k, Z j k * Z i k from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
        exact entries j i (le_of_not_ge h)
    exact fun i => (add_le_add (charge_le_of_entries error full i) le_rfl).trans budget

end Navier.Arithmetic.IntegerGram

/-- info: 'Navier.Arithmetic.IntegerGram.charge_reindex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.IntegerGram.charge_reindex

/-- info: 'Navier.Arithmetic.IntegerGram.reserve_sub_charge_le_margin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.IntegerGram.reserve_sub_charge_le_margin

/-- info: 'Navier.Arithmetic.IntegerGram.lower_of_charge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.IntegerGram.lower_of_charge

/-- info: 'Navier.Arithmetic.IntegerGram.charge_le_of_entries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.IntegerGram.charge_le_of_entries

/-- info: 'Navier.Arithmetic.IntegerGram.lower_of_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Arithmetic.IntegerGram.lower_of_triangle
