import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Sixth-moment bounds on independent blocks of admitted coordinates. -/

namespace Max.SixthMomentBlocks

open scoped BigOperators

set_option autoImplicit false

private theorem sum_cubes_le_cube_sum {J : Type*} (blocks : Finset J) (energy : J → ℝ)
    (nonnegative : ∀ j, 0 ≤ energy j) :
    ∑ j ∈ blocks, energy j ^ 3 ≤ (∑ j ∈ blocks, energy j) ^ 3 := by
  classical
  induction blocks using Finset.induction_on with
  | empty => simp
  | @insert j blocks outside ih =>
    rw [Finset.sum_insert outside, Finset.sum_insert outside]
    let a := energy j
    let b := ∑ k ∈ blocks, energy k
    have ha : 0 ≤ a := nonnegative j
    have hb : 0 ≤ b := Finset.sum_nonneg fun k _ => nonnegative k
    calc
      a ^ 3 + ∑ k ∈ blocks, energy k ^ 3 ≤ a ^ 3 + b ^ 3 := add_le_add_right ih _
      _ ≤ a ^ 3 + b ^ 3 + 3 * a * b * (a + b) := by
        exact le_add_of_nonneg_right <|
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb) (add_nonneg ha hb)
      _ = (a + b) ^ 3 := by ring

/-- The bound is exact for independent admitted blocks when the energy and
moment are additive. Activating a single block recovers each local test. -/
theorem blockwise_bound_iff {J : Type*} [Fintype J] {V : J → Type*} [∀ j, Zero (V j)]
    (energy moment : (j : J) → V j → ℝ) {K : ℝ} (boundNonnegative : 0 ≤ K)
    (energyNonnegative : ∀ j v, 0 ≤ energy j v)
    (energyZero : ∀ j, energy j 0 = 0) (momentZero : ∀ j, moment j 0 = 0) :
    (∀ i v, moment i v ≤ K * energy i v ^ 3) ↔
      (∀ field : (j : J) → V j, ∑ j, moment j (field j) ≤ K * (∑ j, energy j (field j)) ^ 3) := by
  constructor
  · intro localBound field
    calc
      _ ≤ ∑ j, K * energy j (field j) ^ 3 := Finset.sum_le_sum fun j _ => localBound j (field j)
      _ = K * ∑ j, energy j (field j) ^ 3 := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_cubes_le_cube_sum Finset.univ (fun j => energy j (field j))
          (fun j => energyNonnegative j (field j))) boundNonnegative
  · intro globalBound i v
    classical
    let field := Function.update (fun j => (0 : V j)) i v
    have selected (f : (j : J) → V j → ℝ) (zeroValue : ∀ j, f j 0 = 0) :
        ∑ j, f j (field j) = f i v := by
      rw [Finset.sum_eq_single i (fun j _ different => by
        simp only [field, Function.update_of_ne different, zeroValue]) (by simp)]
      simp only [field, Function.update_self]
    simpa only [selected moment momentZero, selected energy energyZero] using globalBound field

/-- A shared coefficient can prevent the single-block probe. Two identical
energies and moments on the same coordinate have a smaller joint ratio. -/
theorem shared_coefficient_bound :
    (∀ x : ℝ, x ^ 6 + x ^ 6 = (1 / 4) * (x ^ 2 + x ^ 2) ^ 3) ∧
      ¬ (∀ x : ℝ, x ^ 6 ≤ (1 / 4) * (x ^ 2) ^ 3) := by
  constructor
  · intro x
    ring
  · intro localBound
    have one := localBound 1
    norm_num at one

end Max.SixthMomentBlocks

/-- info: 'Max.SixthMomentBlocks.blockwise_bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SixthMomentBlocks.blockwise_bound_iff
