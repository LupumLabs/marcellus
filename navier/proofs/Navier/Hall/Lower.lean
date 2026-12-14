import Navier.Hall.Sample
import Navier.Hall.LowerData
import Navier.Analysis.HallThreshold

/-!
# The signed obstruction at rate 6480000

Multiplying every squared sine by the same positive scale cancels from
each Lagrange factor. The resulting numerator and absolute denominator
products have integer enclosures. Only the first and third knots are
needed in the positive moment.
-/

namespace Navier.Analysis.Hall.Lower

open Finset Frontier Necessity Grid Polynomial

set_option autoImplicit false
noncomputable section

private def x (i : ℕ) : ℝ := (sample i * 2 ^ 80) ^ 2
private def w := knots S (fun i => sample i ^ 2)

variable {i j : ℕ}

private theorem increasing (a : i ∈ S) (b : j ∈ S) (lt : i < j) : x i < x j := by
  simp only [x, mul_pow]
  exact mul_lt_mul_of_pos_right (sample_strictMono (sub a) (sub b) lt) (by positivity)

private theorem x_nonneg (i : ℕ) : 0 ≤ x i := sq_nonneg _

private theorem formula (i : ℕ) :
    w i = ∏ j ∈ S.erase i, x j / (x j - x i) := by
  rw [w, knots, Lagrange.basis, eval_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub,
    ← div_eq_inv_mul, neg_div, ← div_neg, neg_sub]
  simp only [x, mul_pow, ← sub_mul, mul_div_mul_right _ _ (by positivity : ((2 : ℝ) ^ 80) ^ 2 ≠ 0)]

private theorem magnitude (i : ℕ) :
    |w i| = (∏ j ∈ S.erase i, x j) / ∏ j ∈ S.erase i, |x j - x i| := by
  rw [formula, abs_prod, ← prod_div_distrib]
  exact prod_congr rfl fun j _ => by rw [abs_div, abs_of_nonneg (x_nonneg j)]

private theorem first_pos : 0 ≤ w 1 := by
  rw [formula]
  apply prod_nonneg
  intro j hj
  obtain ⟨ne, mem⟩ := mem_erase.mp hj
  have lt := (mem_Icc.mp (sub mem)).1.lt_of_ne ne.symm
  exact div_nonneg (x_nonneg j) (sub_nonneg.mpr (increasing first.1 mem lt).le)

private theorem third_pos : 0 ≤ w 3 := by
  obtain ⟨a, b, c⟩ := first
  have a' : 1 ∈ S.erase 3 := mem_erase.mpr ⟨by decide, a⟩
  have b' : 2 ∈ (S.erase 3).erase 1 :=
    mem_erase.mpr ⟨by decide, mem_erase.mpr ⟨by decide, b⟩⟩
  rw [formula, ← prod_erase_mul _ _ a', ← prod_erase_mul _ _ b', mul_assoc]
  refine mul_nonneg (prod_nonneg ?_) (mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonneg_of_nonpos (x_nonneg 2) (sub_nonpos.mpr (increasing b c (by decide)).le))
    (div_nonpos_of_nonneg_of_nonpos (x_nonneg 1) (sub_nonpos.mpr (increasing a c (by decide)).le)))
  intro j hj
  simp only [mem_erase] at hj
  have m := hj.2.2.2
  have h := (mem_Icc.mp (sub m)).1
  exact div_nonneg (x_nonneg j) (sub_nonneg.mpr (increasing c m (by omega)).le)

private theorem endpoints (a : i ∈ S) :
    (bottom i : ℝ) ≤ x i ∧ x i ≤ (top i : ℝ) := by
  obtain ⟨l, h⟩ := sample_bounds (sub a)
  rw [bottom, top, Nat.cast_pow, Nat.cast_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mp l) 2,
    pow_le_pow_left₀ (mul_nonneg (sample_pos (sub a)).le (by positivity))
      ((le_div_iff₀ (by positivity)).mp h) 2⟩

private theorem difference (a : i ∈ S) (b : j ∈ S) (lt : i < j) :
    (↑(bottom j - top i) : ℝ) ≤ x j - x i ∧ x j - x i ≤ ↑(top j - bottom i) := by
  have inc := (increasing a b lt).le
  obtain ⟨il, ih⟩ := endpoints a
  obtain ⟨jl, jh⟩ := endpoints b
  constructor
  · by_cases h : top i ≤ bottom j
    · rw [Nat.cast_sub h]
      exact sub_le_sub jl ih
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
    exact sub_nonneg.mpr inc
  have h : bottom i ≤ top j := by exact_mod_cast il.trans (inc.trans jh)
  rw [Nat.cast_sub h]
  exact sub_le_sub jh il

private theorem gaps (a : i ∈ S) (b : j ∈ S.erase i) :
    (narrow i j : ℝ) ≤ |x j - x i| ∧ |x j - x i| ≤ (wide i j : ℝ) := by
  obtain ⟨ne, mem⟩ := mem_erase.mp b
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [narrow, wide, if_neg lt.not_gt, if_neg lt.not_gt, abs_sub_comm,
      abs_of_pos (sub_pos.mpr (increasing mem a lt))]
    exact difference mem a lt
  rw [narrow, wide, if_pos gt, if_pos gt, abs_of_pos (sub_pos.mpr (increasing a mem gt))]
  exact difference a mem gt

private theorem numerators (a : i ∈ S) :
    (product i bottom : ℝ) ≤ ∏ j ∈ S.erase i, x j ∧
      (∏ j ∈ S.erase i, x j) ≤ (product i top : ℝ) := by
  rw [product_eq a, product_eq a, Nat.cast_prod, Nat.cast_prod]
  exact ⟨prod_le_prod (fun _ _ => by positivity)
    (fun _ b => (endpoints (mem_erase.mp b).2).1),
    prod_le_prod (fun j _ => x_nonneg j) (fun _ b => (endpoints (mem_erase.mp b).2).2)⟩

private theorem denominators (a : i ∈ S) :
    (product i (narrow i) : ℝ) ≤ ∏ j ∈ S.erase i, |x j - x i| ∧
      (∏ j ∈ S.erase i, |x j - x i|) ≤ (product i (wide i) : ℝ) := by
  rw [product_eq a, product_eq a, Nat.cast_prod, Nat.cast_prod]
  exact ⟨prod_le_prod (fun _ _ => by positivity) (fun _ b => (gaps a b).1),
    prod_le_prod (fun _ _ => abs_nonneg _) (fun _ b => (gaps a b).2)⟩

private theorem resolved (a : i ∈ S) : 0 < product i (narrow i) := by
  have bound : cost i ≤ 6000138300000 :=
    (single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) a).trans cost_total
  by_contra! h
  rw [cost, if_pos (Nat.eq_zero_of_le_zero h)] at bound
  exact (by decide : ¬ (10 ^ 13 : ℕ) ≤ 6000138300000) bound

private theorem denominator_pos (a : i ∈ S) :
    0 < ∏ j ∈ S.erase i, |x j - x i| :=
  (Nat.cast_pos.mpr (resolved a)).trans_le (denominators a).1

private theorem upper (a : i ∈ S) : 10 ^ 12 * |w i| ≤ (cost i : ℝ) := by
  have bound : 10 ^ 12 * product i top ≤ product i (narrow i) * cost i := by
    rw [cost, if_neg (resolved a).ne']
    exact (Nat.lt_mul_div_succ _ (resolved a)).le
  rw [magnitude, ← mul_div_assoc, div_le_iff₀ (denominator_pos a), mul_comm (cost i : ℝ)]
  refine (mul_le_mul_of_nonneg_left (numerators a).2 (by positivity)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (denominators a).1 (Nat.cast_nonneg _)))
  exact_mod_cast bound

private theorem mass : 10 ^ 12 * variation S w ≤ 6000138300000 := by
  rw [variation, mul_sum]
  apply (sum_le_sum fun _ a => upper a).trans
  rw [← Nat.cast_sum]
  exact_mod_cast cost_total

private theorem contribution {m : ℕ} (a : i ∈ S) (pos : 0 ≤ w i) (p : Paid i m) :
    (m : ℝ) ≤ max (w i) 0 * (1 / (sample i ^ 2) ^ 2) := by
  have live := sample_pos (sub a)
  rw [max_eq_left pos, ← abs_of_nonneg pos, magnitude, ← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity), le_div_iff₀ (denominator_pos a)]
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (2 ^ 80) ^ 4)
  rw [← mul_assoc]
  have eq : ((2 : ℝ) ^ 80) ^ 4 * ((m : ℝ) * (sample i ^ 2) ^ 2) = m * x i ^ 2 := by
    rw [x]
    ring
  rw [eq]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (x_nonneg i) (endpoints a).2 2) (by positivity))
    (denominators a).2 (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (numerators a).1 (by positivity)))
  unfold Paid at p
  exact_mod_cast p

private theorem moment : 2480236000 ≤ ∑ i ∈ S, max (w i) 0 * (1 / (sample i ^ 2) ^ 2) := by
  have inc : ({1, 3} : Finset ℕ) ⊆ S := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨first.1, first.2.2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg inc
    (fun _ _ _ => mul_nonneg (le_max_right _ _) (by positivity)))
  rw [sum_pair (by decide : (1 : ℕ) ≠ 3)]
  have p := add_le_add (contribution first.1 first_pos paid.1)
    (contribution first.2.2 third_pos paid.2)
  norm_num at p
  simpa only [one_div] using p

/-- The physical weak obstruction through radius 441 at the upper rate. -/
theorem obstruction : Threshold.Obstruction S 6480000 := by
  change 32 * (6480000 : ℝ) ^ 2 * max (variation S w - 6) 0 <
    75 * ∑ i ∈ S, max (w i) 0 * (1 / (sample i ^ 2) ^ 2)
  have slack : max (variation S w - 6) 0 ≤ 1383 / 10000000 :=
    max_le (by linarith only [mass]) (by norm_num)
  linarith only [moment, slack]

end
end Navier.Analysis.Hall.Lower

/-- info: 'Navier.Analysis.Hall.Lower.obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Lower.obstruction
