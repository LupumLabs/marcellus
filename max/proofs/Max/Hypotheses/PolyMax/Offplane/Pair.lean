import Max.Hypotheses.PolyMax.Offplane.Field
import Max.Hypotheses.PolyMax.Offplane.Position

/-! # Pairs of equilibria off the plane

The weights of two equilibria off the plane of the sites, paired with the
squared distances from both points, give an identity in which every term
has the sign of its charge or vanishes. Suppose no charge vanishes. Two
equilibria on one side of the plane at equal distances from the sites of
one sign are then at equal distances from all sites, and so coincide unless
the sites are on one line. With one negative charge and every other charge
positive, the distance to the site of the negative charge separates the
equilibria on each side.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Finset Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x x' : Space} {b : ℝ}

/-- Two equilibria off the plane of the sites: the charges, weighted by the change of the
squared distance times the change of the inverse cubed distance, sum to zero. -/
theorem pair (level : ∀ j, ⟪v, p j⟫ = b) (hx : x ∈ equilibria q p) (off : ⟪v, x⟫ ≠ b)
    (hx' : x' ∈ equilibria q p) (off' : ⟪v, x'⟫ ≠ b) :
    ∑ j, q j * (dist x' (p j) ^ 2 - dist x (p j) ^ 2) *
      (1 / dist x (p j) ^ 3 - 1 / dist x' (p j) ^ 3) = 0 := by
  have w := (equilibrium_iff level off).mp hx
  have w' := (equilibrium_iff level off').mp hx'
  calc _ = ∑ j, weight p q x j * (dist x' (p j) ^ 2 - dist x (p j) ^ 2) -
        ∑ j, weight p q x' j * (dist x' (p j) ^ 2 - dist x (p j) ^ 2) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by rw [weight,weight]; ring
    _ = 0 := by simp only [mul_sub,sum_sub_distrib,moment w,moment w',sub_self]

private theorem term_pos {r r' : ℝ} (h : 0 < r) (h' : 0 < r') (ne : r ≠ r') :
    0 < (r' ^ 2 - r ^ 2) * (1 / r ^ 3 - 1 / r' ^ 3) := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · have a : r ^ 2 < r' ^ 2 := by gcongr
    have c : 1 / r' ^ 3 < 1 / r ^ 3 := by gcongr
    exact mul_pos (by linarith) (by linarith)
  · have a : r' ^ 2 < r ^ 2 := by gcongr
    have c : 1 / r ^ 3 < 1 / r' ^ 3 := by gcongr
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

private theorem term_nonneg {r r' : ℝ} (h : 0 < r) (h' : 0 < r') :
    0 ≤ (r' ^ 2 - r ^ 2) * (1 / r ^ 3 - 1 / r' ^ 3) := by
  rcases eq_or_ne r r' with rfl | ne
  · rw [sub_self,zero_mul]
  · exact (term_pos h h' ne).le

/-- Two points on one side of the plane at equal distances from the sites are equal,
unless the sites are on one line. -/
theorem eq_of_dist (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (side : 0 < (⟪v, x⟫ - b) * (⟪v, x'⟫ - b))
    (h : ∀ j, dist x (p j) = dist x' (p j)) : x = x' := by
  have cut (j) : ⟪x - x', p j⟫ = ⟪x - x', x + x'⟫ / 2 := by
    have e := congrArg (· ^ 2) (h j)
    simp only [dist_sq] at e
    simp only [inner_sub_left,inner_add_right,real_inner_self_eq_norm_sq,real_inner_comm x x']
    linarith
  have skew : x - x' = ⟪v, x - x'⟫ • v :=
    of_not_not fun skew => line (collinear_of_level hv level skew cut)
  obtain ⟨_,j,-⟩ : (Set.range p).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun e => line (e ▸ collinear_empty _ _)
  have hc := cut j
  rw [skew,real_inner_smul_left,real_inner_smul_left,level,inner_add_right] at hc
  have key : ⟪v, x - x'⟫ * ((⟪v, x⟫ - b) + (⟪v, x'⟫ - b)) = 0 := by
    linear_combination -2 * hc
  rcases mul_eq_zero.mp key with h0 | h0
  · rw [← sub_eq_zero,skew,h0,zero_smul]
  · rw [show ⟪v, x'⟫ - b = -(⟪v, x⟫ - b) by linarith] at side
    nlinarith [sq_nonneg (⟪v, x⟫ - b)]

/-- Two equilibria on one side of the plane at equal distances from every site of negative
charge are equal, when no charge vanishes and the sites are not on one line. -/
theorem eq_of_negative (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (nz : ∀ j, q j ≠ 0)
    (line : ¬Collinear ℝ (Set.range p)) {s : ℝ} (hx : x ∈ side p q v b s)
    (hx' : x' ∈ side p q v b s) (same : ∀ j, q j < 0 → dist x (p j) = dist x' (p j)) :
    x = x' := by
  have r (j) := dist_pos.mpr ((mem_iff.mp hx.1).1 j)
  have r' (j) := dist_pos.mpr ((mem_iff.mp hx'.1).1 j)
  have term (j) : 0 ≤ q j * (dist x' (p j) ^ 2 - dist x (p j) ^ 2) *
      (1 / dist x (p j) ^ 3 - 1 / dist x' (p j) ^ 3) := by
    rcases lt_or_gt_of_ne (nz j) with neg | pos
    · rw [same j neg,sub_self,mul_zero,zero_mul]
    · rw [mul_assoc]
      exact mul_nonneg pos.le (term_nonneg (r j) (r' j))
  have zero := (sum_eq_zero_iff_of_nonneg fun j _ => term j).mp
    (pair level hx.1 (side_off hx) hx'.1 (side_off hx'))
  refine eq_of_dist hv level line (same_side hx hx') fun j => ?_
  rcases lt_or_gt_of_ne (nz j) with neg | pos
  · exact same j neg
  · by_contra ne
    have z := zero j (mem_univ j)
    rw [mul_assoc] at z
    exact (mul_pos pos (term_pos (r j) (r' j) ne)).ne' z

private theorem side_neg {s : ℝ} : side p (-q) v b s = side p q v b s := by
  ext x
  simp only [side,Set.mem_setOf_eq,mem_iff,Equilibrium,field,weight,Pi.neg_apply,neg_div,
    neg_smul,sum_neg_distrib,neg_eq_zero]

/-- Two equilibria on one side of the plane at equal distances from every site of positive
charge are equal, when no charge vanishes and the sites are not on one line. -/
theorem eq_of_positive (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (nz : ∀ j, q j ≠ 0)
    (line : ¬Collinear ℝ (Set.range p)) {s : ℝ} (hx : x ∈ side p q v b s)
    (hx' : x' ∈ side p q v b s) (same : ∀ j, 0 < q j → dist x (p j) = dist x' (p j)) :
    x = x' := by
  rw [← side_neg] at hx hx'
  exact eq_of_negative hv level (fun j => neg_ne_zero.mpr (nz j)) line hx hx'
    fun j neg => same j (by simpa using neg)

/-- With one negative charge and every other charge positive, the distance to the site of
the negative charge separates the equilibria on one side of the plane, when the sites are
not on one line. -/
theorem injOn_dist (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) {k : Fin n} (neg : q k < 0)
    (pos : ∀ j, j ≠ k → 0 < q j) (s : ℝ) :
    Set.InjOn (fun x => dist x (p k)) (side p q v b s) := by
  intro x hx x' hx' h
  refine eq_of_negative hv level (fun j => ?_) line hx hx' fun j hj => ?_
  · rcases eq_or_ne j k with rfl | ne
    · exact neg.ne
    · exact (pos j ne).ne'
  · rcases eq_or_ne j k with rfl | ne
    · exact h
    · exact absurd hj (pos j ne).not_gt

end
end Max.Hypotheses.PolyMax.Offplane
