import Navier.CyclicTail.StrongTest

/-! Charge the retained test only on the retained component of the dual vector. -/

namespace Navier.CyclicTail.Lattice.StrongTest

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

variable {n : ℕ} {S H : Lattice →L[ℝ] Lattice} {l e f M r m : ℝ}

/-- Young's inequality applied separately to the two orthogonal components. -/
theorem test_cost (hS : ‖core n S‖ ≤ M) (hr : 0 ≤ r) (y x : Lattice) :
    2 * r * ⟪test n S y, x⟫_ℝ ≤ ‖y‖ ^ 2 +
      r ^ 2 * (M ^ 2 * ‖inside n x‖ ^ 2 + ‖exterior n x‖ ^ 2) := by
  have hp : ⟪core n S y, x⟫_ℝ ≤ M * ‖inside n y‖ * ‖inside n x‖ := by
    have inner : ⟪core n S y, inside n x⟫_ℝ = ⟪core n S y, x⟫_ℝ := by
      rw [inside, sub_apply, id_apply, inner_sub_right, ← exterior_inner, core_support,
        inner_zero_left, sub_zero]
    rw [← inner, ← core_inside n S y]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (((core n S).le_opNorm _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _)))
      (norm_nonneg _))
  have hq : ⟪exterior n y, x⟫_ℝ ≤ ‖exterior n y‖ * ‖exterior n x‖ := by
    have q := real_inner_le_norm (exterior n y) (exterior n x)
    rwa [← exterior_inner, exterior_idem] at q
  rw [test, add_apply, inner_add_left, split_mass n y]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hp hq) hr,
    sq_nonneg (‖inside n y‖ - r * M * ‖inside n x‖),
    sq_nonneg (‖exterior n y‖ - r * ‖exterior n x‖)]

/-- A fixed square completion keeps the tested pairing affine in H. -/
theorem Bounds.weighted_form (b : Bounds n S H l e f) (hr : 0 ≤ r)
    (c : Comparison (2 * r * l - r ^ 2 * M ^ 2) (2 * r * e - r ^ 2) (2 * r * f) (m ^ 2))
    (x : Lattice) :
    m ^ 2 * ‖x‖ ^ 2 + r ^ 2 * (M ^ 2 * ‖inside n x‖ ^ 2 + ‖exterior n x‖ ^ 2) ≤
      2 * r * ⟪test n S (H x), x⟫_ℝ := by
  rw [split_mass n x]
  linarith only [c.lower ‖inside n x‖ ‖exterior n x‖, mul_le_mul_of_nonneg_left (b.form x) hr]

theorem Bounds.weighted (b : Bounds n S H l e f) (hS : ‖core n S‖ ≤ M) (hr : 0 ≤ r)
    (c : Comparison (2 * r * l - r ^ 2 * M ^ 2) (2 * r * e - r ^ 2) (2 * r * f) (m ^ 2))
    (x : Lattice) : m * ‖x‖ ≤ ‖H x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  exact le_of_add_le_add_right ((b.weighted_form hr c x).trans (test_cost hS hr _ _))

theorem Record.weighted_endpoint (h : Record S) (x : Lattice) :
    245199 / 1000000 * ‖x‖ ≤ ‖atAmplitude 20 x‖ := by
  apply (h.bounds (a := 20) (by constructor <;> norm_num)).weighted h.norm
    (by norm_num : (0 : ℝ) ≤ 5 / 27)
  constructor <;> norm_num

/-- The next millionth is impossible for this scalar comparison at twenty.
The obstructing masses 25 and 33 need not come from a singular vector. -/
theorem comparison_ceiling (r : ℝ) :
    ¬ Comparison (2 * r * (9999 / 10000) - r ^ 2 * (7 / 4) ^ 2)
      (2 * r * (43 / 75) - r ^ 2) (2 * r * (21 / 50)) ((245200 / 1000000) ^ 2) := by
  intro c
  let A : ℝ := 9999 / 10000 * 25 ^ 2 + 43 / 75 * 33 ^ 2 - 2 * (21 / 50) * 25 * 33
  let B : ℝ := (7 / 4) ^ 2 * 25 ^ 2 + 33 ^ 2
  have square := sq_nonneg (B * r - A)
  unfold A B at square
  linarith only [c.lower 25 33, square]

end Navier.CyclicTail.Lattice.StrongTest

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Record.weighted_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Record.weighted_endpoint

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.comparison_ceiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.comparison_ceiling
