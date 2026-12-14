import Navier.Analysis.ShearAssemblyFrame
import Navier.Analysis.ShearAssemblyGauge

/-!
# Evaluation of the sector quadratic form

Collect the diagonal and the two orientations separately. Transposition
gives two copies of the forward sum. The factor two cancels the exact
division in each integer block.
-/

namespace Navier.Shear.Joint.Assembly

set_option autoImplicit false
noncomputable section

private theorem forward_row (D : Data) (a : ℤ) (x : Index → ℝ) (i : Index) :
    (∑ j ∈ indices a, (forward D i j : ℝ) * x i * x j) =
    ∑ d ∈ shifts, if i.1+d ∈ waves a then
      ∑ s : Bool, (block D d (frame i.1 i.2) (frame (i.1+d) s) : ℝ) * x i * x (i.1+d,s)
    else 0 := by
  simp only [forward, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [indices, Finset.sum_product, Finset.sum_comm]
  simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq]
  split <;> simp

private theorem forward_sum (D : Data) (a : ℤ) (x : Index → ℝ) (h : Scalar D) :
    2 * (∑ i ∈ indices a, ∑ j ∈ indices a, (forward D i j : ℝ) * x i * x j) =
    ∑ k ∈ waves a, ∑ d ∈ shifts, if k+d ∈ waves a then
      (coeff D d : ℝ) * numerator d (realize x k) (realize x (k+d)) else 0 := by
  simp only [forward_row]
  rw [indices, Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hk : k+d ∈ waves a
  · simp only [if_pos hk]
    exact realize_block D d k (k+d) x (h d hd).1
  · simp [hk]

private theorem diagonal_sum (D : Data) (a : ℤ) (x : Index → ℝ) :
    (∑ i ∈ indices a, ∑ j ∈ indices a,
      ((if i = j then diagonal D i.1 * dot (frame i.1 i.2) (frame i.1 i.2) else 0 : ℤ) : ℝ) *
        x i * x j) =
    ∑ k ∈ waves a, (diagonal D k : ℝ) * (realize x k).mass := by
  simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq]
  rw [indices, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  rw [realize_mass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp [hk, mul_assoc]

/-- The two real copies obey this same sector estimate. No condition is
imposed on f off the indicated nonzero waves. -/
theorem sector (D : Data) (a : ℤ) (h : Scalar D) (hp : PSD D a)
    (f : Wave → Mode) (hf : ∀ k ∈ waves a, (f k).dot k = 0) :
    0 ≤ ∑ k ∈ waves a, ((diagonal D k : ℝ) * (f k).mass -
      ∑ d ∈ shifts, if k+d ∈ waves a then
        (coeff D d : ℝ) * numerator d (f k) (f (k+d)) else 0) := by
  let x := coordinates f
  have eq (k : Wave) (hk : k ∈ waves a) : realize x k = f k :=
    span f (Finset.mem_erase.mp hk).1 (hf k hk)
  have transpose :
      (∑ i ∈ indices a, ∑ j ∈ indices a, (forward D j i : ℝ) * x i * x j) =
      (∑ i ∈ indices a, ∑ j ∈ indices a, (forward D i j : ℝ) * x i * x j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  have p := hp x
  simp only [entry, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib] at p
  rw [diagonal_sum, transpose, ← two_mul, forward_sum D a x h, ← Finset.sum_sub_distrib] at p
  refine p.trans_eq (Finset.sum_congr rfl fun k hk => ?_)
  rw [eq k hk]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  split
  · next hl => rw [eq (k+d) hl]
  · rfl

end
end Navier.Shear.Joint.Assembly

/-- info: 'Navier.Shear.Joint.Assembly.sector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.Assembly.sector
