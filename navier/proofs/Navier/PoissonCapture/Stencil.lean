import Navier.PoissonCapture.Symbol
import Mathlib.Tactic.LinearCombination

/-! Real Hartley and cosine basis functions on cell centres. The extension
to neighbouring indices agrees with periodic or reflecting ghosts. -/

namespace Navier.PoissonCapture

open scoped Real

set_option autoImplicit false
noncomputable section

def basis (n : ℕ) (walls : Bool) (k : ℕ) (j : ℝ) : ℝ :=
  let a := angle n walls k
  if walls then Real.cos ((2 * j + 1) * a)
  else Real.sin (2 * j * a) + Real.cos (2 * j * a)

theorem constant (n : ℕ) (walls : Bool) (j : ℝ) :
    basis n walls 0 j = 1 := by simp [basis, angle]

theorem periodic {n : ℕ} (hn : 0 < n) (k : ℕ) (j : ℝ) :
    basis n false k (j + n) = basis n false k j := by
  have nz : (n : ℝ) ≠ 0 := by positivity
  let a := angle n false k
  have eq : 2 * (j + n) * a = 2 * j * a + k * (2 * π) := by
    simp only [a, angle, Bool.false_eq_true, ↓reduceIte]
    field_simp
  simp only [basis, Bool.false_eq_true, ↓reduceIte]
  rw [eq, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

theorem reflected {n : ℕ} (hn : 0 < n) (k : ℕ) :
    basis n true k (-1) = basis n true k 0 ∧
    basis n true k n = basis n true k ((n : ℝ) - 1) := by
  have nz : (n : ℝ) ≠ 0 := by positivity
  let a := angle n true k
  have edge : 2 * (n:ℝ) * a = k * π := by
    simp only [a, angle, ↓reduceIte]
    field_simp
  simp only [basis, ↓reduceIte]
  constructor
  · rw [show (2 * (-1:ℝ) + 1) * a = -a by ring, Real.cos_neg, mul_zero, zero_add, one_mul]
  · rw [show (2 * (n:ℝ) + 1) * a = k * π + a by rw [← edge]; ring,
      show (2 * ((n:ℝ) - 1) + 1) * a = k * π - a by rw [← edge]; ring,
      Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi, zero_mul, sub_zero, add_zero]

/-- The eigenvalue is for the negative second difference. -/
theorem second_difference (n : ℕ) (h : ℝ) (walls : Bool) (k : ℕ) (j : ℝ) :
    (1 / h)^2 * (2 * basis n walls k j -
      basis n walls k (j - 1) - basis n walls k (j + 1)) =
        eigen n h walls k * basis n walls k j := by
  let a := angle n walls k
  have shift (x y : ℝ) :
      (1 / h)^2 * (2 * Real.cos x - Real.cos (x - 2 * y) - Real.cos (x + 2 * y)) =
        4 * (1 / h)^2 * Real.sin y ^ 2 * Real.cos x ∧
      (1 / h)^2 * (2 * Real.sin x - Real.sin (x - 2 * y) - Real.sin (x + 2 * y)) =
        4 * (1 / h)^2 * Real.sin y ^ 2 * Real.sin x := by
    rw [Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add, Real.cos_two_mul_eq_one_sub]
    constructor <;> ring
  by_cases w : walls = true
  · simp only [basis, eigen, if_pos w]
    rw [show (2 * (j - 1) + 1) * a = (2 * j + 1) * a - 2 * a by ring,
      show (2 * (j + 1) + 1) * a = (2 * j + 1) * a + 2 * a by ring]
    exact (shift _ _).1
  · simp only [basis, eigen, if_neg w]
    rw [show 2 * (j - 1) * a = 2 * j * a - 2 * a by ring,
      show 2 * (j + 1) * a = 2 * j * a + 2 * a by ring]
    obtain ⟨c, s⟩ := shift (2 * j * a) a
    unfold a at c s
    linear_combination c + s

/-- A nonconstant basis function sums to zero by telescoping its stencil. -/
theorem zero_sum {n k : ℕ} (walls : Bool) (hk : k < n) (nz : k ≠ 0) :
    ∑ j : Fin n, basis n walls k j.val = 0 := by
  have hn : 0 < n := by omega
  have pos := (eigen_range walls hk (show (0:ℝ) < 1 by norm_num)).2.not.mpr nz
  let b := basis n walls k
  let flux (j : ℕ) := b j - b ((j : ℝ) - 1)
  have close : flux 0 = flux n := by
    cases walls
    case true =>
      obtain ⟨lo, hi⟩ := reflected hn k
      simp only [flux, b, Nat.cast_zero, zero_sub, lo, hi, sub_self]
    case false =>
      have left := periodic hn k 0
      have right := periodic hn k (-1)
      rw [zero_add] at left
      rw [add_comm, ← sub_eq_add_neg] at right
      simp only [flux, b, Nat.cast_zero, zero_sub, left, right]
  apply (mul_eq_zero.mp ?_).resolve_left pos
  rw [Finset.mul_sum, ← Finset.sum_range (fun j => eigen n 1 walls k * b j)]
  calc
    _ = ∑ j ∈ Finset.range n, (flux j - flux (j+1)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have step := second_difference n 1 walls k j
      simp only [flux, b, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [← step]
      ring
    _ = 0 := by rw [Finset.sum_range_sub', close, sub_self]

end
/-- info: 'Navier.PoissonCapture.periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms periodic

/-- info: 'Navier.PoissonCapture.reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflected

/-- info: 'Navier.PoissonCapture.second_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms second_difference

/-- info: 'Navier.PoissonCapture.zero_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_sum

end Navier.PoissonCapture
