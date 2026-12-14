import Max.Remeshing.RemeshingProjectionCycle

/-! # Fixed-read approximation budgets along the actual projection word -/

namespace Max.RemeshingProjectionReadBudget

open RemeshingProjectionCycle
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The sum of squared approximation errors for one physical read. -/
noncomputable def readBudget (w : List (Projection H)) (g : H) : ℝ :=
  (w.map fun p => ‖g - p g‖ ^ 2).sum

theorem readBudget_nonnegative (w : List (Projection H)) (g : H) :
    0 ≤ readBudget w g := by
  induction w with
  | nil => simp [readBudget]
  | cons p w ih => exact add_nonneg (sq_nonneg ‖g - p g‖) ih

/-- Any registered target approximants give an upper bound for the instrument budget. -/
theorem readBudget_le_of_approximants (w : List (Projection H)) (g : H)
    (y : Projection H → H) (fixed : ∀ p ∈ w, p (y p) = y p) :
    readBudget w g ≤ (w.map fun p => ‖g - y p‖ ^ 2).sum := by
  induction w with
  | nil => simp [readBudget]
  | cons p w ih =>
    have h := p.residual_le_of_fixed g (y p) (fixed p (List.mem_cons_self ..))
    change ‖g - p g‖ ^ 2 + readBudget w g ≤
      ‖g - y p‖ ^ 2 + (w.map fun q => ‖g - y q‖ ^ 2).sum
    exact add_le_add (by nlinarith [norm_nonneg (g-p g), norm_nonneg (g-y p)])
      (ih fun q hq => fixed q (List.mem_cons_of_mem _ hq))

private theorem residual_pair (p : Projection H) (g x : H) :
    ⟪g, x - p x⟫_ℝ = ⟪g - p g, x - p x⟫_ℝ := by
  rw [inner_sub_left, show ⟪p g, x - p x⟫_ℝ = 0 by
    rw [inner_sub_right, p.symmetric g x, p.symmetric g (p x), p.idempotent, sub_self], sub_zero]

private theorem combine {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*b+c*d ≤ Real.sqrt (a^2+c^2)*Real.sqrt (b^2+d^2) := by
  have le : (a*b+c*d)^2 ≤ (a^2+c^2)*(b^2+d^2) := by
    nlinarith only [sq_nonneg (a*d-c*b)]
  have a2 := add_nonneg (sq_nonneg a) (sq_nonneg c)
  have b2 := add_nonneg (sq_nonneg b) (sq_nonneg d)
  have rhs : (Real.sqrt (a^2+c^2)*Real.sqrt (b^2+d^2))^2 = (a^2+c^2)*(b^2+d^2) := by
    rw [mul_pow, Real.sq_sqrt a2, Real.sq_sqrt b2]
  have l0 := add_nonneg (mul_nonneg ha hb) (mul_nonneg hc hd)
  have r0 := mul_nonneg (Real.sqrt_nonneg (a^2+c^2)) (Real.sqrt_nonneg (b^2+d^2))
  nlinarith only [le, rhs, l0, r0]

/-- The bound holds for an open or closed word and arbitrary changing target spaces. -/
theorem signed_read_le (w : List (Projection H)) (g x : H) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ Real.sqrt (readBudget w g) * Real.sqrt (2 * loss w x) := by
  induction w generalizing x with
  | nil => simp [readBudget, loss]
  | cons p w ih =>
    have current : |⟪g, x - p x⟫_ℝ| ≤ ‖g - p g‖ * ‖x - p x‖ := by
      rw [residual_pair]
      exact abs_real_inner_le_norm _ _
    have split : ⟪g, wordMap (p :: w) x - x⟫_ℝ =
        ⟪g, wordMap w (p x) - p x⟫_ℝ - ⟪g, x - p x⟫_ℝ := by
      simp only [wordMap_cons, inner_sub_right]
      ring
    have main := combine (norm_nonneg (g - p g)) (norm_nonneg (x - p x))
      (Real.sqrt_nonneg (readBudget w g)) (Real.sqrt_nonneg (2 * loss w (p x)))
    rw [Real.sq_sqrt (readBudget_nonnegative w g),
      Real.sq_sqrt (mul_nonneg (by norm_num) (loss_nonnegative w (p x)))] at main
    have a : readBudget (p :: w) g = ‖g - p g‖ ^ 2 + readBudget w g := rfl
    have b : 2 * loss (p :: w) x = ‖x - p x‖ ^ 2 + 2 * loss w (p x) := by
      simp only [loss]
      ring
    rw [split, a, b]
    calc
      _ ≤ |⟪g, wordMap w (p x) - p x⟫_ℝ| + |⟪g, x - p x⟫_ℝ| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le ⟪g, wordMap w (p x) - p x⟫_ℝ (-⟪g, x - p x⟫_ℝ)
      _ ≤ _ := (add_le_add (ih (p x)) current).trans (by simpa only [add_comm] using main)

end Max.RemeshingProjectionReadBudget
