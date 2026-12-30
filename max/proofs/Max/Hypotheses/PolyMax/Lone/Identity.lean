import Max.Hypotheses.PolyMax.Offplane.Lone.Form

/-! # Squared distances at an equilibrium

At an equilibrium the weights annihilate the displacements to the sites.
Paired with these weights, the squared distances from a second point
exceed those from the equilibrium by the sum of the weights times the
squared distance between the two points (`Lone.shift`). `Lone.excess`
rewrites the difference of the potential at the two points: each charge
times the height of the inverse square root above its tangent line,
minus half the sum of the weights times the squared distance. The
heights are nonnegative when the second point is not a site
(`Lone.gap_nonneg`). `Lone.pair` is the resulting identity for two
equilibria, in which every term on the left has the sign of its charge
or vanishes. No condition is put on the signs of the charges or on the
positions of the sites.

Take two equilibria whose weights have nonpositive total sum. If they
are at equal distances from every site of negative charge, they are at
equal distances from every site of positive charge
(`Lone.dist_positive`). The Hessian of the potential has trace zero at
a point that is not a site (`Lone.trace`).
-/

namespace Max.Hypotheses.PolyMax.Lone

open Electrostatics Finset Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x x' y : Space}

/-- The height of the inverse square root at the square of s above its tangent line at the
square of r. -/
def gap (r s : ℝ) : ℝ :=
  1 / s - 1 / r + (s ^ 2 - r ^ 2) / (2 * r ^ 3)

theorem gap_eq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    gap r s = (s - r) ^ 2 * (s + 2 * r) / (2 * r ^ 3 * s) := by
  rw [gap]
  field_simp
  ring

/-- The inverse square root lies above its tangent lines. -/
theorem gap_nonneg {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 ≤ gap r s := by
  rw [gap_eq hr hs]
  positivity

theorem gap_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ne : r ≠ s) : 0 < gap r s := by
  have h : s - r ≠ 0 := sub_ne_zero.mpr ne.symm
  rw [gap_eq hr hs]
  positivity

@[simp]
theorem gap_self (r : ℝ) : gap r r = 0 := by
  simp [gap]

/-- Paired with the weights at an equilibrium, the squared distances from any point to the
sites exceed those from the equilibrium by the sum of the weights times the squared distance
between the two points. -/
theorem shift (hx : x ∈ equilibria q p) (y : Space) :
    ∑ j, weight p q x j * dist y (p j) ^ 2 =
      ∑ j, weight p q x j * dist x (p j) ^ 2 + (∑ j, weight p q x j) * dist y x ^ 2 := by
  have zero : ∑ j, weight p q x j * ⟪y - x, x - p j⟫ = 0 := by
    have h := congrArg (fun z => ⟪y - x, z⟫) (mem_iff.mp hx).2
    simpa only [field,inner_sum,real_inner_smul_right,inner_zero_right] using h
  have each (j : Fin n) : weight p q x j * dist y (p j) ^ 2 =
      weight p q x j * dist x (p j) ^ 2 + weight p q x j * dist y x ^ 2 +
        2 * (weight p q x j * ⟪y - x, x - p j⟫) := by
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← sub_add_sub_cancel y x (p j),
      norm_add_sq_real]
    ring
  rw [sum_congr rfl fun j _ => each j,sum_add_distrib,sum_add_distrib,← mul_sum,zero,
    ← sum_mul]
  ring

/-- From an equilibrium to any point the potential changes by the sum over the sites of the
charge times the height of the inverse square root above its tangent line at the squared
distance from the equilibrium, taken at the squared distance from the point, minus half the
sum of the weights at the equilibrium times the squared distance between the two points. -/
theorem excess (hx : x ∈ equilibria q p) (y : Space) :
    potential q p y - potential q p x =
      ∑ j, q j * gap (dist x (p j)) (dist y (p j)) -
        (∑ j, weight p q x j) / 2 * dist y x ^ 2 := by
  calc potential q p y - potential q p x
      = ∑ j, q j * gap (dist x (p j)) (dist y (p j)) -
          1 / 2 * (∑ j, weight p q x j * dist y (p j) ^ 2 -
            ∑ j, weight p q x j * dist x (p j) ^ 2) := by
        simp only [potential,Kelvin.potential,gap,weight,mul_sum,← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
    _ = _ := by
        rw [shift hx y]
        ring

/-- Two equilibria: the charges, weighted by the change of the squared distance times the
change of the inverse cubed distance, sum to the sum of the weights at both points times the
squared distance between them. -/
theorem pair (hx : x ∈ equilibria q p) (hx' : x' ∈ equilibria q p) :
    ∑ j, q j * (dist x' (p j) ^ 2 - dist x (p j) ^ 2) *
        (1 / dist x (p j) ^ 3 - 1 / dist x' (p j) ^ 3) =
      (∑ j, weight p q x j + ∑ j, weight p q x' j) * dist x x' ^ 2 := by
  calc _ = ∑ j, weight p q x j * (dist x' (p j) ^ 2 - dist x (p j) ^ 2) -
        ∑ j, weight p q x' j * (dist x' (p j) ^ 2 - dist x (p j) ^ 2) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by rw [weight,weight]; ring
    _ = _ := by
        simp only [mul_sub,sum_sub_distrib]
        rw [shift hx x',shift hx' x,dist_comm x' x]
        ring

theorem term_pos {r r' : ℝ} (h : 0 < r) (h' : 0 < r') (ne : r ≠ r') :
    0 < (r' ^ 2 - r ^ 2) * (1 / r ^ 3 - 1 / r' ^ 3) := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · have a : r ^ 2 < r' ^ 2 := by gcongr
    have c : 1 / r' ^ 3 < 1 / r ^ 3 := by gcongr
    exact mul_pos (by linarith) (by linarith)
  · have a : r' ^ 2 < r ^ 2 := by gcongr
    have c : 1 / r ^ 3 < 1 / r' ^ 3 := by gcongr
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem term_nonneg {r r' : ℝ} (h : 0 < r) (h' : 0 < r') :
    0 ≤ (r' ^ 2 - r ^ 2) * (1 / r ^ 3 - 1 / r' ^ 3) := by
  rcases eq_or_ne r r' with rfl | ne
  · rw [sub_self,zero_mul]
  · exact (term_pos h h' ne).le

/-- Two equilibria whose weights have nonpositive total sum, at equal distances from every
site of negative charge, are at equal distances from every site of positive charge. -/
theorem dist_positive (hx : x ∈ equilibria q p) (hx' : x' ∈ equilibria q p)
    (mass : ∑ j, weight p q x j + ∑ j, weight p q x' j ≤ 0)
    (same : ∀ j, q j < 0 → dist x (p j) = dist x' (p j)) {j : Fin n} (hj : 0 < q j) :
    dist x (p j) = dist x' (p j) := by
  have r (i) := dist_pos.mpr ((mem_iff.mp hx).1 i)
  have r' (i) := dist_pos.mpr ((mem_iff.mp hx').1 i)
  have term (i : Fin n) (_ : i ∈ univ) : 0 ≤ q i * (dist x' (p i) ^ 2 - dist x (p i) ^ 2) *
      (1 / dist x (p i) ^ 3 - 1 / dist x' (p i) ^ 3) := by
    rcases lt_or_ge (q i) 0 with neg | pos
    · rw [same i neg,sub_self,mul_zero,zero_mul]
    · rw [mul_assoc]
      exact mul_nonneg pos (term_nonneg (r i) (r' i))
  have zero : ∑ i, q i * (dist x' (p i) ^ 2 - dist x (p i) ^ 2) *
      (1 / dist x (p i) ^ 3 - 1 / dist x' (p i) ^ 3) = 0 := by
    refine le_antisymm ?_ (sum_nonneg term)
    rw [pair hx hx']
    exact mul_nonpos_of_nonpos_of_nonneg mass (sq_nonneg _)
  by_contra ne
  have z := (sum_eq_zero_iff_of_nonneg term).mp zero j (mem_univ j)
  rw [mul_assoc] at z
  exact (mul_pos hj (term_pos (r j) (r' j) ne)).ne' z

/-- The Hessian of the potential has trace zero at a point that is not a site. -/
theorem trace (hy : ∀ j, y ≠ p j) :
    ∑ i : Fin 3, iteratedFDeriv ℝ 2 (potential q p) y
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = 0 := by
  have sq (u : Space) : ∑ i : Fin 3, ⟪u, EuclideanSpace.single i (1:ℝ)⟫ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_congr rfl fun i _ => by simp [EuclideanSpace.inner_single_right]
  have each (j : Fin n) : q j / dist y (p j) ^ 5 * ‖y - p j‖ ^ 2 = weight p q y j := by
    have ne := (dist_pos.mpr (hy j)).ne'
    rw [weight,← dist_eq_norm]
    field_simp
  calc _ = ∑ i : Fin 3, (3 * ∑ j, q j / dist y (p j) ^ 5 *
        ⟪y - p j, EuclideanSpace.single i (1:ℝ)⟫ ^ 2 - ∑ j, weight p q y j) :=
        sum_congr rfl fun i _ => by simp [Offplane.hessian_self hy]
    _ = 3 * ∑ j, q j / dist y (p j) ^ 5 *
        ∑ i : Fin 3, ⟪y - p j, EuclideanSpace.single i (1:ℝ)⟫ ^ 2 -
          3 * ∑ j, weight p q y j := by
        rw [sum_sub_distrib,← mul_sum,sum_comm,sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul]
        simp only [mul_sum]
        norm_num
    _ = 0 := by
        simp only [sq,each]
        ring

end
end Max.Hypotheses.PolyMax.Lone
