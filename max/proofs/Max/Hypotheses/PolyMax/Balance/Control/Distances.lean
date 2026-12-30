import Max.Hypotheses.Electrostatics.Coulomb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Unscaled distances to the negative sites

A signed secant identity holds for any two exceptional points. Each
term with positive charge is nonnegative and detects a change in the
distance to its site. Matching the negative-site distances therefore
forces all distances to agree.
-/

namespace Max.Hypotheses.PolyMax.Balance

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x y : V}

private theorem squared_diff (hx : Exceptional p q x) (y : V) :
    ∑ i, weight p q x i * (dist y (p i) ^ 2 - dist x (p i) ^ 2) = 0 := by
  have expand (i : ι) : weight p q x i * (dist y (p i) ^ 2 - dist x (p i) ^ 2) =
      weight p q x i * ‖y - x‖ ^ 2 + 2 * ⟪y - x, weight p q x i • (x - p i)⟫ := by
    rw [dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel y x (p i), norm_add_sq_real,
      real_inner_smul_right]
    ring
  have zero : ∑ i, weight p q x i • (x - p i) = 0 := hx.1.2
  simp_rw [expand, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← inner_sum, zero, hx.2, zero_mul, inner_zero_right, mul_zero, add_zero]

/-- Signed inverse-cube pairing of two distance profiles. -/
theorem secant_sum (hx : Exceptional p q x) (hy : Exceptional p q y) :
    ∑ i, (weight p q x i - weight p q y i) *
      (dist y (p i) ^ 2 - dist x (p i) ^ 2) = 0 := by
  have expand (i : ι) : (weight p q x i - weight p q y i) *
      (dist y (p i) ^ 2 - dist x (p i) ^ 2) =
      weight p q x i * (dist y (p i) ^ 2 - dist x (p i) ^ 2) +
      weight p q y i * (dist x (p i) ^ 2 - dist y (p i) ^ 2) := by ring
  simp_rw [expand, Finset.sum_add_distrib, squared_diff hx, squared_diff hy, add_zero]

private theorem secant_pos {r s c : ℝ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (ne : r ≠ s) : 0 < (c / r ^ 3 - c / s ^ 3) * (s ^ 2 - r ^ 2) := by
  rcases ne.lt_or_gt with lt | lt
  · exact mul_pos (sub_pos.mpr (div_lt_div_of_pos_left hc (by positivity)
      (pow_lt_pow_left₀ lt hr.le (by decide)))) (sub_pos.mpr ((sq_lt_sq₀ hr.le hs.le).mpr lt))
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (div_lt_div_of_pos_left hc (by positivity)
      (pow_lt_pow_left₀ lt hs.le (by decide)))) (sub_neg.mpr ((sq_lt_sq₀ hs.le hr.le).mpr lt))

/-- Distances to one sign class determine the entire distance profile.
The later five-site example shows why the common scale matters. -/
theorem dist_eq_of_negative (hq : ∀ i, q i ≠ 0) (hx : Exceptional p q x)
    (hy : Exceptional p q y)
    (match_neg : ∀ i, q i < 0 → dist x (p i) = dist y (p i)) (i : ι) :
    dist x (p i) = dist y (p i) := by
  have pos (k : ι) (ne : dist x (p k) ≠ dist y (p k)) :
      0 < (weight p q x k - weight p q y k) * (dist y (p k) ^ 2 - dist x (p k) ^ 2) :=
    secant_pos (dist_pos.mpr (hx.1.1 k)) (dist_pos.mpr (hy.1.1 k))
      (lt_of_le_of_ne (le_of_not_gt (fun h => ne (match_neg k h))) (hq k).symm) ne
  by_contra ne
  apply (Finset.sum_pos' _ ⟨i, Finset.mem_univ i, pos i ne⟩).ne' (secant_sum hx hy)
  intro k _
  by_cases e : dist x (p k) = dist y (p k)
  · rw [e, sub_self, mul_zero]
  exact (pos k e).le

end
end Max.Hypotheses.PolyMax.Balance
