import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.Electrostatics.Kelvin

/-! # A distance gap at a positive Coulomb equilibrium

The field equation makes the equilibrium the weighted barycenter of
the sites. Expressing both distance moments about another center gives
a lower bound for the variance in terms of a gap in the site distances.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- Squared length D² = V/S, the weighted mean of squared distances off the sites. -/
def lengthSq (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  Kelvin.potential p q x / ∑ i, weight p q x i

private theorem wt_pos (pos : ∀ i, 0 < q i) (off : ∀ i, x ≠ p i) (i : Fin n) :
    0 < weight p q x i := div_pos (pos i) (pow_pos (dist_pos.mpr (off i)) _)

/-- The weighted second moment about any center is the sum of the central
moment and the squared displacement times the total weight. -/
theorem second_moment (eq : Equilibrium p q x) (c : Space) :
    ∑ i, dist c (p i) ^ 2 * weight p q x i =
      dist x c ^ 2 * (∑ i, weight p q x i) + Kelvin.potential p q x := by
  have term (i) :
      dist c (p i) ^ 2 * weight p q x i =
        ‖x - c‖ ^ 2 * weight p q x i -
          2 * ⟪x - c, weight p q x i • (x - p i)⟫ + q i / dist x (p i) := by
    rw [dist_comm, dist_eq_norm, ← sub_sub_sub_cancel_left c (p i) x, norm_sub_sq_real,
      real_inner_smul_right, ← dist_eq_norm x (p i), weight]
    have hi := dist_ne_zero.mpr (eq.1 i)
    field_simp
  have he := eq.2
  unfold field at he
  rw [dist_eq_norm x c]
  simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← inner_sum, he,
    inner_zero_right, mul_zero, sub_zero, Kelvin.potential]

variable [NeZero n]

private theorem total_pos (pos : ∀ i, 0 < q i) (off : ∀ i, x ≠ p i) :
    0 < ∑ i, weight p q x i := sum_pos (fun i _ => wt_pos pos off i) univ_nonempty

theorem lengthSq_lower (pos : ∀ i, 0 < q i) (off : ∀ i, x ≠ p i)
    {d : ℝ} (hd : 0 ≤ d) (low : ∀ i, d ≤ dist x (p i)) : d ^ 2 ≤ lengthSq p q x := by
  rw [lengthSq, le_div_iff₀ (total_pos pos off), mul_sum, Kelvin.potential]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd (low i) 2) (wt_pos pos off i).le).trans ?_
  have hi := dist_ne_zero.mpr (off i)
  rw [weight]
  exact le_of_eq (by field_simp)

private theorem first_moment (pos : ∀ i, 0 < q i) (eq : Equilibrium p q x) (c : Space) :
    dist x c * (∑ i, weight p q x i) ≤ ∑ i, dist c (p i) * weight p q x i := by
  have mean : ∑ i, weight p q x i • (p i - c) = (∑ i, weight p q x i) • (x - c) := by
    have e := eq.2
    rw [field_eq, sub_eq_zero] at e
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, e]
  have h := norm_sum_le univ (fun i => weight p q x i • (p i - c))
  rw [mean, norm_smul, Real.norm_of_nonneg (total_pos pos eq.1).le, mul_comm, ← dist_eq_norm] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (wt_pos pos eq.1 i).le, ← dist_eq_norm, dist_comm, mul_comm]

theorem exists_far (pos : ∀ i, 0 < q i) (eq : Equilibrium p q x)
    {s : ℝ} {c : Space} (large : s < dist x c) : ∃ i, s < dist c (p i) := by
  by_contra! small
  have h : dist x c * (∑ i, weight p q x i) ≤ s * (∑ i, weight p q x i) := by
    refine (first_moment pos eq c).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (small i) (wt_pos pos eq.1 i).le
  exact h.not_gt (mul_lt_mul_of_pos_right large (total_pos pos eq.1))

/-- A gap in the distances to any center bounds the variance from below.
At a nearest site with distance d and s = d/2 this gives dL ≤ 3D². -/
theorem gap_variance (pos : ∀ i, 0 < q i) (eq : Equilibrium p q x)
    {s L : ℝ} {c : Space} (hs : 0 < s) (hL : s < L)
    (gap : ∀ i, s < dist c (p i) → L ≤ dist c (p i)) :
    (L - dist x c) * (dist x c - s) ≤ lengthSq p q x := by
  have term (i) : (L + s) * dist c (p i) - s * L ≤ dist c (p i) ^ 2 := by
    by_cases h : s < dist c (p i)
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (gap i h))]
    have e := le_of_not_gt h
    nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr (e.trans hL.le))]
  have b : (L + s) * dist x c - s * L ≤ dist x c ^ 2 + lengthSq p q x := by
    have total := total_pos pos eq.1
    apply le_of_mul_le_mul_right _ total
    rw [lengthSq, add_mul (dist x c ^ 2), div_mul_cancel₀ _ total.ne', ← second_moment eq, sub_mul, mul_assoc]
    refine (sub_le_sub (mul_le_mul_of_nonneg_left (first_moment pos eq c)
      (add_nonneg (hs.trans hL).le hs.le)) (le_refl _)).trans ?_
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (term i) (wt_pos pos eq.1 i).le
  linarith only [b]

/-- Suppose the sites are at least 2s from the equilibrium. For any center
at distance between 2s and 6s from the equilibrium, a gap (s,L) among its
distances to sites forces D² ≥ sL/2. No regularity of the zero is required. -/
theorem distance_gap (pos : ∀ i, 0 < q i) (eq : Equilibrium p q x)
    {s L : ℝ} {c : Space} (hs : 0 < s) (hL : s < L) (low : ∀ i, 2*s ≤ dist x (p i))
    (lo : 2*s ≤ dist x c) (hi : dist x c ≤ 6*s)
    (gap : ∀ i, s < dist c (p i) → L ≤ dist c (p i)) :
    s * L ≤ 2 * lengthSq p q x := by
  have vl : L * (dist x c - s) ≤ dist x c ^ 2 + lengthSq p q x := by
    nlinarith [gap_variance pos eq hs hL gap, mul_nonneg hs.le (dist_nonneg (x := x) (y := c))]
  have ds := lengthSq_lower pos eq.1 (by positivity) low
  have qa : dist x c ^ 2 + 4*s^2 ≤ 8*s*(dist x c - s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have b : s * (dist x c ^ 2 + lengthSq p q x) ≤
      2 * lengthSq p q x * (dist x c - s) := by
    have non : 0 ≤ 2 * dist x c - 3*s := by linarith
    linarith only [mul_le_mul_of_nonneg_left qa hs.le, mul_le_mul_of_nonneg_right ds non]
  apply le_of_mul_le_mul_right _ (show 0 < dist x c - s by linarith)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left vl hs.le).trans b

end
end Max.Hypotheses.PolyMax.Packing
