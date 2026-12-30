import Max.Hypotheses.PolyMax.Scratch.SignSpread.Product
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! # A finite real and modular certificate for a diagonal

A strict approximation to a row-scaled diagonal is nonsingular. For an
integer matrix, the product of its absolute row sums bounds the price
at infinity. When a set of coprime moduli has product greater than the
square of the row budget, one modular factorization must use at least
half the dimension. There is no dependence on the number of moduli.

Constructing such a simultaneous approximation from the sources is open.
Separate real and modular approximations do not meet these hypotheses.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Rows

open Finset Modular

set_option autoImplicit false
noncomputable section

variable {n t : ℕ} {A : Square n ℤ} {ι : Type*} {P : Finset ι} {m : ι → ℕ}

/-- Absolute determinant bounded by the product of the row sums.
The full product sums over all maps and contains every permutation. -/
theorem bound (A : Square n ℝ) : |A.det| ≤ ∏ i, ∑ j, |A i j| := by
  classical
  rw [← Matrix.det_transpose,Matrix.det_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let f (a : Fin n → Fin n) := ∏ i, |A i (a i)|
  let g (σ : Equiv.Perm (Fin n)) : Fin n → Fin n := σ
  have inj : Function.Injective g := fun _ _ h => Equiv.ext (congrFun h)
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), f (g σ) := by
      refine sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;>
        simp [e,f,g,abs_prod]
    _ = ∑ a ∈ univ.image g, f a := (sum_image inj.injOn).symm
    _ ≤ ∑ a, f a := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      prod_nonneg fun _ _ => abs_nonneg _
    _ = _ := (Fintype.prod_sum (fun i j => |A i j|)).symm

def entries (A : Square n ℤ) := A.map (Int.castRingHom ℝ)

theorem cast (A : Square n ℤ) : (entries A).det = (A.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det A).symm

def Dominant (A : Square n ℤ) :=
  ∀ i, ∑ j ∈ univ.erase i, |entries A i j| < |entries A i i|

theorem nonsingular (h : Dominant A) : A.det ≠ 0 := by
  have live : (entries A).det ≠ 0 := det_ne_zero_of_sum_row_lt_diag
    fun i => by simpa only [Real.norm_eq_abs] using h i
  rw [cast] at live
  exact fun e => live (by simp [e])

theorem price {H : ℝ} (h : ∀ i, ∑ j, |entries A i j| ≤ H) :
    (A.det.natAbs : ℝ) ≤ H^n := by
  rw [Nat.cast_natAbs,Int.cast_abs,← cast]
  refine (bound _).trans ?_
  simpa using prod_le_prod (s := univ) (fun i _ => sum_nonneg fun j _ =>
    abs_nonneg (entries A i j)) (fun i _ => h i)

theorem twice {H : ℝ} (reg : Dominant A) (row : ∀ i, ∑ j, |entries A i j| ≤ H)
    (pos : ∀ i ∈ P, 0 < m i) (cop : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Nat.Coprime (m i) (m j))
    (localRank : ∀ i ∈ P, Compressed A (m i) t)
    (gain : H^2 < ∏ i ∈ P, (m i : ℝ)) : n ≤ 2*t := by
  by_cases zero : n = 0
  · omega
  apply Product.twice (nonsingular reg) pos cop localRank
  have strict := pow_lt_pow_left₀ gain (sq_nonneg H) zero
  rw [pow_right_comm] at strict
  have h := (pow_le_pow_left₀ (by positivity) (price row) 2).trans_lt strict
  exact_mod_cast h

/-- Strict approximation in relative row sum is enough, even for signed diagonals. -/
theorem near {d : Fin n → ℝ} (h : ∀ i,
    ∑ j, |entries A i j - Matrix.diagonal d i j| < |d i|) :
    Dominant A ∧ ∀ i, ∑ j, |entries A i j| ≤ 2 * |d i| := by
  have row (i) : |entries A i i - d i| + ∑ j ∈ univ.erase i, |entries A i j| < |d i| := by
    have e := h i
    rw [← add_sum_erase _ _ (mem_univ i),Matrix.diagonal_apply_eq] at e
    have eq : ∑ j ∈ univ.erase i, |entries A i j - Matrix.diagonal d i j| =
        ∑ j ∈ univ.erase i, |entries A i j| := sum_congr rfl fun j hj => by
      rw [Matrix.diagonal_apply_ne _ (mem_erase.mp hj).1.symm,sub_zero]
    rwa [eq] at e
  constructor
  · intro i
    have le := abs_sub_abs_le_abs_sub (d i) (entries A i i)
    rw [abs_sub_comm] at le
    linarith [row i]
  intro i
  rw [← add_sum_erase _ _ (mem_univ i)]
  linarith [row i,abs_sub_abs_le_abs_sub (entries A i i) (d i)]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Rows
