import Max.Hypotheses.PolyMax.Conditioned.Basic

/-! # Relative Taylor bound for the Coulomb field

Expand the radial inverse cube using the ratio of the new and old distances.
After subtracting the linear term in the squared distance, the scalar
remainder has a double factor at ratio one. This gives a quadratic bound
without differentiating the field twice.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics

set_option autoImplicit false
noncomputable section

private theorem radial {u t : ℝ} (small : t ≤ 1/2) (close : |u - 1| ≤ t) :
    |1/u^3 - 1| ≤ 56*t ∧ |1/u^3 - 1 + (3/2)*(u^2 - 1 - t^2)| ≤ 256*t^2 := by
  have hl : 1/2 ≤ u := by linarith [(abs_le.mp close).1]
  have hu : u ≤ 2 := by linarith [(abs_le.mp close).2]
  have pos : 0 < u := by linarith
  have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hl 3
  have h₂ := pow_le_pow_left₀ pos.le hu 2
  have h₃ := pow_le_pow_left₀ pos.le hu 3
  constructor
  · have id : 1/u^3 - 1 = -(u - 1) * ((u^2 + u + 1)/u^3) := by
      field_simp
      ring
    rw [id, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (u^2 + u + 1)/u^3), mul_comm]
    exact mul_le_mul ((div_le_iff₀ (by positivity)).mpr (by linarith)) close
      (abs_nonneg _) (by norm_num)
  · let B := (3*u^3 + 6*u^2 + 4*u + 2)/(2*u^3)
    have hb : 0 < B := by unfold B; positivity
    have le : B ≤ 232 := by
      unfold B
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have id : 1/u^3 - 1 + (3/2)*(u^2 - 1 - t^2) =
        B * (u - 1)^2 - (3/2)*t^2 := by
      unfold B
      field_simp
      ring
    have hsq : (u - 1)^2 ≤ t^2 := sq_le_sq.mpr (close.trans (le_abs_self _))
    rw [id]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ B * (u - 1)^2),
      abs_of_nonneg (by positivity : 0 ≤ (3/2)*t^2)]
    linarith [mul_le_mul le hsq (sq_nonneg _) (by norm_num), sq_nonneg t]

private theorem single_remainder (x y a : Space) (q : ℝ)
    (hd : 0 < dist x a) (close : dist x y ≤ dist x a / 2) :
    ‖(q / dist y a ^ 3) • (y - a) - (q / dist x a ^ 3) • (x - a) -
      ((q / dist x a ^ 3) • (y - x) -
        (3*q / dist x a ^ 5 * inner ℝ (x - a) (y - x)) • (x - a))‖ ≤
      |q| / dist x a ^ 2 * (512 * (dist x y / dist x a)^2) := by
  let d := dist x a
  let t := dist x y / d
  let u := dist y a / d
  let w := q / d^3
  have ht : t ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith)
  have hu : |u - 1| ≤ t := by
    unfold u t d
    rw [div_sub_one hd.ne', abs_div, abs_of_pos hd, abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) hd.le
  obtain ⟨h₁,h₂⟩ := radial ht hu
  have ne : 0 < dist y a := by linarith [dist_triangle x y a]
  have lin : 3*q / d^5 * inner ℝ (x - a) (y - x) =
      w * ((3/2)*(u^2 - 1 - t^2)) := by
    have sq := norm_add_sq_real (x - a) (y - x)
    rw [show x - a + (y - x) = y - a by abel, ← dist_eq_norm, ← dist_eq_norm,
      ← dist_eq_norm, dist_comm y x] at sq
    unfold w u t d
    rw [div_pow, sq]
    field_simp
    ring
  have rescale : q / dist y a ^ 3 = w * (1/u^3) := by
    unfold w u d
    field_simp
  change ‖_ - w • (x - a) - (w • (y - x) -
    (3*q / d^5 * inner ℝ (x - a) (y - x)) • (x - a))‖ ≤ _
  let B := 1/u^3 - 1 + (3/2)*(u^2 - 1 - t^2)
  rw [rescale, lin, show y - a = y - x + (x - a) by abel]
  calc
    _ = ‖(w * (1/u^3 - 1)) • (y - x) + (w * B) • (x - a)‖ := by
      congr 1
      unfold B
      module
    _ ≤ |w| * (56*t) * dist x y + |w| * (256*t^2) * d := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, ← dist_eq_norm, dist_comm y x]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) dist_nonneg)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)) dist_nonneg)
    _ = |q| / d^2 * (312*t^2) := by
      unfold w t d
      rw [abs_div, abs_of_pos (by positivity : 0 < dist x a ^ 3)]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by norm_num : (312 : ℝ) ≤ 512) (sq_nonneg t)) (by positivity)

/-- Scale of the spatial derivative, adding the inverse-cube weights
before any cancellations. -/
def slope {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  ∑ j, |q j| / dist x (p j)^3

/-- Compare the minimum gain directly to the inverse-cube scale. -/
structure SlopeResolved {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ)
    (x : Space) : Prop where
  root : Equilibrium p q x
  gain : ∀ v : Space, slope p q x * ‖v‖ ≤ (2 : ℝ)^L * ‖fderiv ℝ (field p q) x v‖

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space} {r : ℝ}

/-- The first-order remainder is controlled by the sum of the absolute
inverse-cube contributions, times the step and its relative size. -/
theorem field_remainder (hr : 0 < r) (low : ∀ j, r ≤ dist x (p j))
    (close : dist x y ≤ r/2) :
    ‖field p q y - field p q x - fderiv ℝ (field p q) x (y - x)‖ ≤
      slope p q x * dist x y * (512 * (dist x y / r)) := by
  have hd (j : Fin n) : 0 < dist x (p j) := hr.trans_le (low j)
  rw [fderiv_field (fun j => dist_pos.mp (hd j)), jacobian_apply, field, field,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    slope, Finset.sum_mul, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  refine (single_remainder x y (p j) (q j) (hd j) (by linarith [low j])).trans ?_
  calc
    _ = |q j| / dist x (p j)^3 * dist x y * (512 * (dist x y / dist x (p j))) := by
      have := hd j
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left dist_nonneg hr (low j))
        (by norm_num)) (by positivity)

end
end Max.Hypotheses.PolyMax.Conditioned
