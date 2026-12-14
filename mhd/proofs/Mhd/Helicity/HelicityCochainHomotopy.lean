import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A short primitive on an aligned refinement block

A coarse interval contains `r > 0` fine edges of spacing `d > 0`. Nodal density
restriction followed by prolongation interpolates the two endpoints. Edge density
restriction followed by prolongation repeats the block mean. The prefix primitive
vanishes at both endpoints, so adjacent blocks can share their endpoints, including
a periodic seam. The norm estimate counts the left endpoint once and omits the
duplicate right endpoint. These are one-dimensional block statements.
-/

namespace Mhd.HelicityCochainHomotopy

open Finset

noncomputable section

/-- Input arrays are inspected at indices `0 ≤ j < r`. -/
def edgeMean (r : ℕ) (u : ℕ → ℝ) : ℝ := (∑ j ∈ range r, u j) / r

/-- The nodal round trip uses the two inherited vertex values. -/
def nodalInterpolant (r : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  v 0 + (i : ℝ) / r * (v r - v 0)

/-- Oriented exterior derivative in edge density units. -/
def difference (d : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ := (v (i + 1) - v i) / d

/-- Integrate the edge density in excess of its coarse-block average to node `i`. -/
def prefixPrimitive (d : ℝ) (r : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  d * ((∑ j ∈ range i, u j) - (i : ℝ) * edgeMean r u)

/-- The restricted derivative is the coarse difference of the inherited endpoints. -/
theorem edgeMean_difference (d : ℝ) (r : ℕ) (a : ℕ → ℝ) :
    edgeMean r (difference d a) = (a r - a 0) / ((r : ℝ) * d) := by
  simp only [edgeMean, difference, div_eq_mul_inv, ← sum_mul, sum_range_sub, mul_inv_rev]
  ring

/-- One Cartesian component of the native midpoint contraction on a block. -/
def blockPair (d : ℝ) (r : ℕ) (a b : ℕ → ℝ) : ℝ :=
  d * ∑ i ∈ range r, ((a i + a (i + 1)) / 2) * b i

/-- Subdividing a linear nodal potential and a constant transverse face density
preserves their native pairing at every ratio. -/
theorem interpolated_pair (d : ℝ) {r : ℕ} (hr : 0 < r) (a : ℕ → ℝ) (b : ℝ) :
    blockPair d r (nodalInterpolant r a) (fun _ ↦ b) =
      ((r : ℝ) * d) * ((a 0 + a r) / 2) * b := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  let F (j : ℕ) := (j : ℝ) * a 0 + (j : ℝ) ^ 2 * (a r - a 0) / r / 2
  have step (j : ℕ) : (nodalInterpolant r a j + nodalInterpolant r a (j + 1)) / 2 =
      F (j + 1) - F j := by
    simp only [F, nodalInterpolant, Nat.cast_add_one]
    ring
  simp only [blockPair, step, ← sum_mul, sum_range_sub]
  dsimp [F]
  field_simp
  ring

/-- For a transverse potential path, the fine-minus-coarse helicity contribution
is the signed polygon sum minus its endpoint chord. The coarse densities in the
left side are the averages of the oriented fine curls on this block. The
coarsening ledger uses coarse minus fine and takes the negative of this
block contribution. -/
theorem axial_block_jump {d : ℝ} (hd : 0 < d) {r : ℕ} (hr : 0 < r) (ax ay : ℕ → ℝ) :
    blockPair d r ax (fun i ↦ -difference d ay i) + blockPair d r ay (difference d ax) -
      ((r : ℝ) * d) * (((ax 0 + ax r) / 2) * edgeMean r (fun i ↦ -difference d ay i) +
        ((ay 0 + ay r) / 2) * edgeMean r (difference d ax)) =
    (∑ i ∈ range r, (ay i * ax (i + 1) - ax i * ay (i + 1))) -
      (ay 0 * ax r - ax 0 * ay r) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have fine : blockPair d r ax (fun i ↦ -difference d ay i) +
      blockPair d r ay (difference d ax) =
        ∑ i ∈ range r, (ay i * ax (i + 1) - ax i * ay (i + 1)) := by
    simp only [blockPair, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold difference
    field_simp
    ring
  have meanNeg : edgeMean r (fun i ↦ -difference d ay i) = -edgeMean r (difference d ay) := by
    simp [edgeMean, neg_div]
  rw [fine, meanNeg, edgeMean_difference, edgeMean_difference]
  field_simp
  ring

theorem endpoints_zero (d : ℝ) {r : ℕ} (hr : 0 < r) (u : ℕ → ℝ) :
    prefixPrimitive d r u 0 = 0 ∧ prefixPrimitive d r u r = 0 := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp [prefixPrimitive, edgeMean, mul_div_cancel₀ _ hr']

/-- The derivative of the primitive is the discarded edge density at each fine edge. -/
theorem difference_prefix {d : ℝ} (hd : 0 < d) (r : ℕ) (u : ℕ → ℝ) (i : Fin r) :
    difference d (prefixPrimitive d r u) i = u i - edgeMean r u := by
  unfold difference prefixPrimitive
  rw [sum_range_succ, Nat.cast_add_one]
  field_simp
  ring

/-- On nodal inputs the primitive of the derivative subtracts endpoint interpolation. -/
theorem prefix_difference {d : ℝ} (hd : 0 < d) {r : ℕ} (hr : 0 < r) (v : ℕ → ℝ)
    (i : Fin (r + 1)) :
    prefixPrimitive d r (difference d v) i = v i - nodalInterpolant r v i := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [prefixPrimitive, edgeMean, difference, nodalInterpolant, div_eq_mul_inv,
    ← sum_mul, sum_range_sub]
  field_simp
  ring

/-- Row of the primitive matrix in fine edge coordinates, before multiplication by `d`. -/
def weight (r i j : ℕ) : ℝ := (if j < i then 1 else 0) - (i : ℝ) / r

private theorem sum_prefix_indicator {r i : ℕ} (hi : i ≤ r) (u : ℕ → ℝ) :
    (∑ j ∈ range r, if j < i then u j else 0) = ∑ j ∈ range i, u j := by
  have hf : (range r).filter (· < i) = range i := by
    ext j
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun hj ↦ lt_of_lt_of_le hj hi)
  rw [← sum_filter, hf]

theorem prefix_weighted_sum (d : ℝ) {r i : ℕ} (hi : i ≤ r) (u : ℕ → ℝ) :
    prefixPrimitive d r u i = d * ∑ j ∈ range r, weight r i j * u j := by
  simp only [prefixPrimitive, edgeMean, weight, sub_mul, ite_mul, one_mul, zero_mul,
    sum_sub_distrib, sum_prefix_indicator hi, ← mul_sum]
  ring

/-- Exact squared row norm, including both zero endpoints. -/
theorem weight_norm_sq {r i : ℕ} (hr : 0 < r) (hi : i ≤ r) :
    (∑ j ∈ range r, weight r i j ^ 2) = (i : ℝ) * (1 - (i : ℝ) / r) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have row (j : ℕ) : weight r i j ^ 2 =
      (if j < i then 1 - 2 * ((i : ℝ) / r) else 0) + ((i : ℝ) / r) ^ 2 := by
    by_cases hj : j < i <;> simp [weight, hj]
    ring
  simp only [row, sum_add_distrib, sum_prefix_indicator hi, sum_const, card_range,
    nsmul_eq_mul]
  field_simp
  ring

/-- The primitive on one node has a computable Cauchy bound from its actual offset. -/
theorem prefix_node_bound (d : ℝ) {r i : ℕ} (hr : 0 < r) (hi : i ≤ r) (u : ℕ → ℝ) :
    prefixPrimitive d r u i ^ 2 ≤
      d ^ 2 * ((i : ℝ) * (1 - (i : ℝ) / r)) * ∑ j ∈ range r, u j ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (range r) (weight r i) u
  rw [weight_norm_sq hr hi] at h
  rw [prefix_weighted_sum d hi, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg d)

/-- Squared density-norm operator estimate with coarse spacing `H = r*d`.
The same positive cell weight `d` scales both sums in the density norm. -/
theorem prefix_block_bound (d : ℝ) {r : ℕ} (hr : 0 < r) (u : ℕ → ℝ) :
    (∑ i ∈ range r, prefixPrimitive d r u i ^ 2) ≤
      ((r : ℝ) * d / 2) ^ 2 * ∑ j ∈ range r, u j ^ 2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hu : 0 ≤ ∑ j ∈ range r, u j ^ 2 := sum_nonneg (fun j _ ↦ sq_nonneg (u j))
  have hrow (i : ℕ) : (i : ℝ) * (1 - (i : ℝ) / r) ≤ r / 4 := by
    calc
      (i : ℝ) * (1 - (i : ℝ) / r) = r / 4 - ((r : ℝ) / 2 - i) ^ 2 / r := by
        field_simp
        ring
      _ ≤ (r : ℝ) / 4 := sub_le_self _ (div_nonneg (sq_nonneg _) hr'.le)
  calc
    (∑ i ∈ range r, prefixPrimitive d r u i ^ 2) ≤
        ∑ _i ∈ range r, d ^ 2 * ((r : ℝ) / 4) * ∑ j ∈ range r, u j ^ 2 := by
      apply sum_le_sum
      intro i hi
      exact (prefix_node_bound d hr (mem_range.mp hi).le u).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg d)) hu)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

end

/-- info: 'Mhd.HelicityCochainHomotopy.interpolated_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms interpolated_pair

/-- info: 'Mhd.HelicityCochainHomotopy.axial_block_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms axial_block_jump

/-- info: 'Mhd.HelicityCochainHomotopy.endpoints_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoints_zero

/-- info: 'Mhd.HelicityCochainHomotopy.difference_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms difference_prefix

/-- info: 'Mhd.HelicityCochainHomotopy.prefix_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prefix_difference

/-- info: 'Mhd.HelicityCochainHomotopy.weight_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weight_norm_sq

/-- info: 'Mhd.HelicityCochainHomotopy.prefix_node_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prefix_node_bound

/-- info: 'Mhd.HelicityCochainHomotopy.prefix_block_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prefix_block_bound

end Mhd.HelicityCochainHomotopy
