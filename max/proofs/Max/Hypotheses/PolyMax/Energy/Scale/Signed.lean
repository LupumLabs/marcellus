import Max.Hypotheses.PolyMax.Energy.Scale

/-! # Signed square-root flux with a positive reference configuration

The physical charges may have either sign. The positive reference
weights dominate their absolute values and determine both W and U.
-/

namespace Max.Hypotheses.PolyMax.Energy.Scale

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {R : ℝ}

variable {m : Fin n → ℝ}

theorem field_le_moment (dom : ∀ i, |q i| ≤ m i) (away : ∀ i, x ≠ p i) :
    ‖field p q x‖ ≤ moment 2 p m x := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have := dist_pos.mpr (away i)
  rw [norm_smul, weight, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos this _),
    ← dist_eq_norm]
  field_simp
  exact dom i

variable [NeZero n]

theorem root_le_of_dom (pos : ∀ i, 0 < m i) (dom : ∀ i, |q i| ≤ m i)
    (away : ∀ i, x ≠ p i) :
    √‖field p q x‖ * U p m x ≤ W p m x := by
  have v := potential_pos pos away
  have w := W_pos pos away
  have l : ‖field p q x‖ / Kelvin.potential p m x ≤ W p m x := by
    apply (Real.le_sqrt (by positivity) (div_pos (moment_pos 3 pos away) v).le).mpr
    rw [div_pow, sq (Kelvin.potential p m x), ← div_div]
    apply div_le_div_of_nonneg_right _ v.le
    have a := moment_variance 1 1 pos away
    rw [moment_one] at a
    exact (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (field_le_moment dom away) 2) v.le).trans a
  rw [U_eq m away, ← Real.sqrt_mul (norm_nonneg _), Real.sqrt_le_left w.le,
    ← mul_div_assoc, mul_comm ‖field p q x‖, mul_div_assoc, sq]
  exact mul_le_mul_of_nonneg_left l w.le

theorem source_le_of_dom (pos : ∀ i, 0 < m i) (dom : ∀ i, |q i| ≤ m i)
    (away : ∀ i, x ≠ p i) :
    √‖field p q x‖ * (Δ (U p m)) x ≤ 3/4 * (Δ (W p m)) x := by
  have a := mul_le_mul_of_nonneg_left
    (sub_le_self ((Δ (W p m)) x / W p m x) (sub_nonneg.mpr (axis_one_sq_le pos away)))
    (by norm_num : (0:ℝ) ≤ 3/4)
  rw [← laplacian_U pos away, div_le_iff₀ (U_pos pos away)] at a
  refine (mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg _)).trans ?_
  rw [mul_comm _ (U p m x), ← mul_assoc]
  have w := W_pos pos away
  have l := laplacian_W_nonneg pos away
  refine (mul_le_mul_of_nonneg_right (root_le_of_dom pos dom away) (by positivity)).trans_eq ?_
  field_simp

/-- The pole terms and the term at infinity use the physical and
reference strengths separately. -/
theorem weighted_total_of_dom (hp : Function.Injective p) (nz : ∃ i, q i ≠ 0)
    (pos : ∀ i, 0 < m i) (dom : ∀ i, |q i| ≤ m i) :
    (∫ x, RootTest.density p q x * U p m x) ≤
      4 * π * (3/4 * (n - 1 : ℝ) + (∑ i, √|q i| / √(m i)) - √|∑ i, q i| / √(∑ i, m i)) := by
  have h := (root_law hp nz).upper (U_weight hp pos) ((W_total hp pos).1.const_mul (3/4))
    (fun _ hx => by
      rw [density_eq m hx]
      exact source_le_of_dom pos dom hx)
  simp only [integral_const_mul, (W_total hp pos).2, U_pole hp, ← div_eq_mul_inv] at h
  exact h.trans_eq (by ring)

theorem weighted_integrable_signed (hp : Function.Injective p) (nz : ∀ i, q i ≠ 0) :
    Integrable (fun x => RootTest.density p q x * U p (fun i => |q i|) x) :=
  (U_weight hp (fun i => abs_pos.mpr (nz i))).integrable
    (root_law hp (q := q) ⟨0, nz 0⟩).integrable

/-- Taking the absolute charges as reference normalizes all poles.
Neutral configurations have zero outer contribution. -/
theorem weighted_total_signed (hp : Function.Injective p) (nz : ∀ i, q i ≠ 0) :
    (∫ x, RootTest.density p q x * U p (fun i => |q i|) x) ≤
      4 * π * (3/4 * (n - 1 : ℝ) + n - √|∑ i, q i| / √(∑ i, |q i|)) := by
  have a (i : Fin n) : √|q i| / √|q i| = 1 :=
    div_self (Real.sqrt_pos.mpr (abs_pos.mpr (nz i))).ne'
  simpa only [a, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using weighted_total_of_dom hp (q := q) ⟨0, nz 0⟩
      (fun i => abs_pos.mpr (nz i)) (fun _ => le_rfl)

end
end Max.Hypotheses.PolyMax.Energy.Scale
