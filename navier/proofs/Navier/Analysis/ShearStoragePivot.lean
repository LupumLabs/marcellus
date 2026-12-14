import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Conservative Schur elimination for the signed storage matrix -/

namespace Navier.Shear.Joint

set_option autoImplicit false

/-- An inexact rank-one update costs the sum of absolute entry errors
on each diagonal. In integer ticks e is zero on exact divisions and
one elsewhere. The lower block is tested after debiting this cost. -/
theorem rounded_pivot {ι : Type*} (s : Finset ι) (p : ℝ) (v : ι → ℝ)
    (r e : ι → ι → ℝ) (hp : 0 < p) (sym : ∀ i j, e i j = e j i)
    (err : ∀ i j, |v i*v j/p - r i j| ≤ e i j)
    (x : ι → ℝ) (y L : ℝ)
    (next : (∑ i ∈ s, ∑ j ∈ s, r i j*x i*x j) +
      ∑ i ∈ s, (∑ j ∈ s, e i j)*x i^2 ≤ L) :
    0 ≤ p*y^2 + 2*y*(∑ i ∈ s, v i*x i) + L := by
  have entry (i j : ι) :
      v i*x i*(v j*x j)/p ≤ r i j*x i*x j +
        (e i j*x i^2 + e j i*x j^2)/2 := by
    rw [sym j i]
    have h := err i j
    have cost := (abs_nonneg _).trans h
    have eq : v i*x i*(v j*x j)/p - r i j*x i*x j =
        (v i*v j/p - r i j) * (x i*x j) := by ring
    have bound := mul_le_mul h (show |x i*x j| ≤ (x i^2+x j^2)/2 by
      rw [abs_le]
      constructor <;> linarith only [sq_nonneg (x i-x j), sq_nonneg (x i+x j)])
      (abs_nonneg _) cost
    rw [← abs_mul, ← eq] at bound
    linarith only [(le_abs_self _).trans bound]
  have total := Finset.sum_le_sum (s := s) fun i _ =>
    Finset.sum_le_sum (s := s) fun j _ => entry i j
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib] at total
  rw [Finset.sum_comm (f := fun i j => e j i*x j^2)] at total
  simp_rw [← Finset.sum_mul] at total
  let b := ∑ i ∈ s, v i*x i
  have le : b*b/p ≤ L := by unfold b; linarith only [total, next]
  have pos := div_nonneg (sq_nonneg (p*y+b)) hp.le
  rw [show (p*y+b)^2/p = p*y^2 + 2*y*b + b*b/p by field_simp; ring] at pos
  change 0 ≤ p*y^2 + 2*y*b + L
  linarith only [le, pos]

end Navier.Shear.Joint

/-- info: 'Navier.Shear.Joint.rounded_pivot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.rounded_pivot
