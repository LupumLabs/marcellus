import Navier.Semantics.UnitSign.WeightedBridge
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.NormNum.Prime

/-! The obstruction cubic and its vertical translates.

`cubic d = 32 X^3 - 80 X^2 + 42 X + d` with `d = 7` for the obstruction.
On `[0, 1]` the minimum is `d - 6`,
attained only at `1`, since `cubic d - (d - 6) = 2 (1 - X) (3 + 24 X - 16 X^2)` and the last factor
is at least `3` there. Every translate is squarefree over `ℚ`: a repeated factor of a cubic is
linear, and the derivative `96 X^2 - 160 X + 42` has no rational root (its discriminant is
`256 * 37`). -/

namespace Navier.Semantics.UnitSign

open Polynomial Weighted

set_option autoImplicit false

noncomputable section

namespace WeightedObstruction

/-- The vertical translates `32 X^3 - 80 X^2 + 42 X + d`. -/
def cubic (d : ℚ) : ℚ[X] := 32 * X ^ 3 - 80 * X ^ 2 + 42 * X + C d

theorem cubic_natDegree (d : ℚ) : (cubic d).natDegree = 3 := by
  unfold cubic
  compute_degree!

theorem cubic_ne_zero (d : ℚ) : cubic d ≠ 0 := by
  intro h
  have := cubic_natDegree d
  rw [h, natDegree_zero] at this
  exact absurd this (by norm_num)

theorem cubic_eval (d u : ℚ) : (cubic d).eval u = 32 * u ^ 3 - 80 * u ^ 2 + 42 * u + d := by
  simp [cubic]

theorem aeval_cubic (d : ℚ) (u : ℝ) :
    aeval u (cubic d) = 32 * u ^ 3 - 80 * u ^ 2 + 42 * u + d := by
  simp [cubic, map_ofNat]

/-- The minimum identity: `cubic d - (d - 6) = 2 (1 - X) (3 + 24 X - 16 X^2)`. -/
theorem cubic_sub_min (d : ℚ) :
    cubic d - C (d - 6) = 2 * (1 - X) * (3 + 24 * X - 16 * X ^ 2) := by
  simp only [cubic, C_sub]
  rw [show (C 6 : ℚ[X]) = 6 from map_ofNat C 6]
  ring

/-- On `[0, 1]`: `cubic d ≥ d - 6`, with equality only at `1`. -/
theorem cubic_min (d : ℚ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (d - 6 : ℝ) ≤ aeval u (cubic d) ∧ (aeval u (cubic d) = d - 6 ↔ u = 1) := by
  have h0 := hu.1
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hq : 3 ≤ 3 + 24 * u - 16 * u ^ 2 := by nlinarith
  have hid : aeval u (cubic d) - (d - 6) = 2 * (1 - u) * (3 + 24 * u - 16 * u ^ 2) := by
    rw [aeval_cubic]
    ring
  refine ⟨by nlinarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h2 : 2 * (1 - u) * (3 + 24 * u - 16 * u ^ 2) = 0 := by rw [← hid, h]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  · subst h
    linarith

/-- No rational number squares to `37`. -/
theorem rat_sq_ne_37 (q : ℚ) : q ^ 2 ≠ 37 := by
  intro hq
  have hirr : Irrational (√(37 : ℝ)) := by
    simpa using Nat.Prime.irrational_sqrt (p := 37) (by norm_num)
  apply hirr
  refine ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  exact_mod_cast hq

/-- The derivative `96 X^2 - 160 X + 42` of every translate has no rational root. -/
theorem cubic_derivative_eval_ne (d r : ℚ) : (derivative (cubic d)).eval r ≠ 0 := by
  intro h
  have hd : (derivative (cubic d)).eval r = 96 * r ^ 2 - 160 * r + 42 := by
    simp only [cubic, derivative_add, derivative_sub, derivative_C, derivative_mul,
      derivative_X_pow, derivative_X, derivative_ofNat, eval_add, eval_sub, eval_mul, eval_C,
      eval_pow, eval_X, eval_ofNat, eval_one, eval_zero]
    norm_num
    ring
  rw [hd] at h
  apply rat_sq_ne_37 (12 * r - 10)
  linear_combination (3 : ℚ) / 2 * h

/-- Every translate is squarefree over `ℚ`. -/
theorem squarefree_cubic (d : ℚ) : Squarefree (cubic d) := by
  intro x hx
  have hp := cubic_ne_zero d
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_dvd_iff] at hx
    exact hp hx
  have hdeg : x.natDegree + x.natDegree ≤ 3 := by
    have := natDegree_le_of_dvd hx hp
    rwa [natDegree_mul hx0 hx0, cubic_natDegree] at this
  rcases (by omega : x.natDegree = 0 ∨ x.natDegree = 1) with h0 | h1
  · rw [eq_C_of_natDegree_eq_zero h0] at hx0 ⊢
    refine isUnit_C.mpr (IsUnit.mk0 _ ?_)
    intro h
    exact hx0 (by rw [h, C_0])
  · exfalso
    have ha : x.coeff 1 ≠ 0 := by
      rw [← h1]
      exact mt leadingCoeff_eq_zero.mp hx0
    have hx1 : x = C (x.coeff 1) * (X - C (-(x.coeff 0) / x.coeff 1)) := by
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h1.le]
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ ha, C_neg]
      ring
    obtain ⟨a, r, hxr⟩ : ∃ a r : ℚ, x = C a * (X - C r) := ⟨_, _, hx1⟩
    obtain ⟨q, hq⟩ := hx
    have hfac : cubic d = (X - C r) ^ 2 * (C a ^ 2 * q) := by
      rw [hq, hxr]
      ring
    apply cubic_derivative_eval_ne d r
    rw [hfac, derivative_mul, derivative_X_sub_C_sq]
    simp

end WeightedObstruction

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.WeightedObstruction.squarefree_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedObstruction.squarefree_cubic

/-- info: 'Navier.Semantics.UnitSign.WeightedObstruction.cubic_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedObstruction.cubic_min
