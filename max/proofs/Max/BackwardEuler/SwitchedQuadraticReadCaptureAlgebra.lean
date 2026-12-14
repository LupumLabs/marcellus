import Max.BackwardEuler.SwitchedQuadraticRead
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Decoding row-major sums over common denominators -/

namespace Max.SwitchedQuadraticReadCapture

open scoped BigOperators

set_option autoImplicit false

/-- An entry with signed numerator and a common table denominator. -/
def fraction (a : ℤ) (d : ℕ) : ℚ := (a : ℚ) / d

theorem fraction_product (a b : ℤ) (d e : ℕ) :
    fraction a d * fraction b e = fraction (a * b) (d * e) := by
  simp only [fraction, div_mul_div_comm, Int.cast_mul, Nat.cast_mul]

theorem sum_products (n : ℕ) (a b : ℕ → ℤ) (d e : ℕ) :
    (∑ i : Fin n, fraction (a i) d * fraction (b i) e) =
      fraction (∑ k ∈ Finset.range n, a k * b k) (d * e) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => fraction (a k) d * fraction (b k) e)]
  simp_rw [fraction_product]
  simp only [fraction, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]

/-- Both full matrix coordinates are present; the right-hand index is exactly
the native offset of the entry in a row-major square. -/
theorem sum_row_major {K : Type*} [AddCommMonoid K] (n : ℕ) (f : ℕ → K) :
    (∑ p : Fin n × Fin n, f (p.1.val * n + p.2.val)) =
      ∑ k ∈ Finset.range (n*n), f k := by
  calc
    _ = ∑ p : Fin n × Fin n, f (finProdFinEquiv p).val := by
      apply Finset.sum_congr rfl
      intro p _
      change f _ = f (p.2.val + n * p.1.val)
      congr 1; ac_rfl
    _ = ∑ k : Fin (n*n), f k := Equiv.sum_comp finProdFinEquiv (fun k => f k.val)
    _ = _ := Fin.sum_univ_eq_sum_range f _

theorem flat_index_lt {i rows j width : ℕ} (hi : i < rows) (hj : j < width) :
    i * width + j < rows * width := by
  have h := Nat.mul_le_mul_right width hi
  rw [Nat.succ_mul] at h
  omega

theorem flat_index_div {i j width : ℕ} (hj : j < width) :
    (i * width + j) / width = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right j i (by omega), Nat.div_eq_of_lt hj, zero_add]

theorem signed_products (n : ℕ) (l u r v : ℕ → ℤ) (d e : ℕ) :
    -((∑ k : Fin n, fraction (l k) d * fraction (u k) e) +
      (∑ k : Fin n, fraction (r k) d * fraction (v k) e)) =
      fraction (∑ k ∈ Finset.range n, (-(l k * u k) - v k * r k)) (d*e) := by
  rw [sum_products n l u, sum_products n r v]
  simp only [fraction, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Int.cast_sub, Int.cast_neg,
    mul_comm (v _) (r _)]
  ring

theorem read_of_numerator (n : ℕ) (f g : ℕ → ℤ) (d e : ℕ)
    (zero : (∑ k ∈ Finset.range (n*n), g k * f k) = 0) :
    (∑ p : Fin n × Fin n, fraction (f (p.1.val*n + p.2.val)) d *
      fraction (g (p.1.val*n + p.2.val)) e) = 0 := by
  rw [sum_row_major n (fun k => fraction (f k) d * fraction (g k) e),
    ← Fin.sum_univ_eq_sum_range (fun k => fraction (f k) d * fraction (g k) e),
    sum_products (n*n) f g]
  simp only [mul_comm (f _) (g _), zero, fraction, Int.cast_zero, zero_div]

end Max.SwitchedQuadraticReadCapture
