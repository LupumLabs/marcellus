import Max.BackwardEuler.AttenuatedGridRowExact

/-! # Recovery of weights on a supplied support

A convex combination in grid coordinates forces the Cramer numerators of a
counterclockwise triangle to be feasible. On a segment it forces both the
collinearity test and the feasible signed numerator on the first nonzero axis.
-/

namespace Max.AttenuatedGridRow

set_option autoImplicit false

/-- A supplied affine combination for the grid target `P / L`. -/
structure Barycentric (L : ℤ) (P a b c : Point) (α β γ : ℚ) : Prop where
  sum_eq : α + β + γ = 1
  x_eq : (L : ℚ) * (α * a.1 + β * b.1 + γ * c.1) = P.1
  y_eq : (L : ℚ) * (α * a.2 + β * b.2 + γ * c.2) = P.2

private theorem residual_coordinate {L p a b c : ℤ} {α β γ : ℚ}
    (hs : α + β + γ = 1) (h : (L : ℚ) * (α * a + β * b + γ * c) = p) :
    (p : ℚ) - L * a = L * (β * ((b : ℚ) - a) + γ * ((c : ℚ) - a)) := by
  linear_combination -h + (L : ℚ) * a * hs

/-- The three Cramer numerators recover every supplied affine witness, with the
same common scale on all three slots. -/
theorem triangle_recovers {L : ℤ} {P a b c : Point} {α β γ : ℚ}
    (h : Barycentric L P a b c α β γ) :
    let w := triangle L P a b c
    (w.n0 : ℚ) = α * w.den ∧ (w.n1 : ℚ) = β * w.den ∧ (w.n2 : ℚ) = γ * w.den := by
  let w := triangle L P a b c
  have hx := residual_coordinate h.sum_eq h.x_eq
  have hy := residual_coordinate h.sum_eq h.y_eq
  have h1 : (w.n1 : ℚ) = β * w.den := by
    dsimp [w, triangle, det, delta, residual]
    push_cast
    rw [hx, hy]
    ring
  have h2 : (w.n2 : ℚ) = γ * w.den := by
    dsimp [w, triangle, det, delta, residual]
    push_cast
    rw [hx, hy]
    ring
  refine ⟨?_, h1, h2⟩
  change (w.n0 : ℚ) = α * w.den
  have h0 : w.n0 = w.den - w.n1 - w.n2 := rfl
  rw [h0]
  push_cast
  rw [h1, h2]
  linear_combination -(w.den : ℚ) * h.sum_eq

private theorem numerator_nonneg {α : ℚ} {n E : ℤ} (hn : (n : ℚ) = α * E)
    (hα : 0 ≤ α) (hE : 0 ≤ E) : 0 ≤ n := by
  exact_mod_cast (show (0 : ℚ) ≤ n by rw [hn]; exact mul_nonneg hα (by exact_mod_cast hE))

theorem triangle_feasible_of_convex {L : ℤ} {P a b c : Point} {α β γ : ℚ} (hL : 0 < L)
    (ccw : 0 < det (delta b a) (delta c a)) (h : Barycentric L P a b c α β γ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) : (triangle L P a b c).Feasible := by
  obtain ⟨h0, h1, h2⟩ := triangle_recovers h
  have hE : 0 ≤ (triangle L P a b c).den := (mul_pos hL ccw).le
  exact ⟨numerator_nonneg h0 hα hE, numerator_nonneg h1 hβ hE, numerator_nonneg h2 hγ hE⟩

theorem segment_recovers {L : ℤ} {P a b : Point} {α β : ℚ}
    (h : Barycentric L P a b a α β 0) :
    let w := segment L P a b
    det (delta b a) (residual L P a) = 0 ∧ (w.n0 : ℚ) = α * w.den ∧
      (w.n1 : ℚ) = β * w.den := by
  let u := delta b a
  let t := residual L P a
  let w := segment L P a b
  have hx : (t.1 : ℚ) = L * β * u.1 := by
    simpa [t, u, residual, delta, mul_assoc] using residual_coordinate h.sum_eq h.x_eq
  have hy : (t.2 : ℚ) = L * β * u.2 := by
    simpa [t, u, residual, delta, mul_assoc] using residual_coordinate h.sum_eq h.y_eq
  have hcol : (det u t : ℚ) = 0 := by
    unfold det
    push_cast
    rw [hx, hy]
    ring
  have selected : (axis u t : ℚ) = L * β * axis u u := by
    by_cases e : u.1 = 0 <;> simp only [axis, e, if_true, if_false] <;> assumption
  have h1 : (w.n1 : ℚ) = β * w.den := by
    change ((if axis u u < 0 then -axis u t else axis u t : ℤ) : ℚ) =
      β * ((L * |axis u u| : ℤ) : ℚ)
    by_cases hn : axis u u < 0
    · rw [if_pos hn, abs_of_neg hn]
      push_cast
      rw [selected]
      ring
    · rw [if_neg hn, abs_of_nonneg (le_of_not_gt hn)]
      push_cast
      rw [selected]
      ring
  refine ⟨by exact_mod_cast hcol, ?_, h1⟩
  change (w.n0 : ℚ) = α * w.den
  have h0 : w.n0 = w.den - w.n1 := rfl
  rw [h0]
  push_cast
  rw [h1]
  linear_combination -(w.den : ℚ) * h.sum_eq

theorem segment_feasible_of_convex {L : ℤ} {P a b : Point} {α β : ℚ} (hL : 0 < L)
    (hne : b ≠ a) (h : Barycentric L P a b a α β 0) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    det (delta b a) (residual L P a) = 0 ∧ (segment L P a b).Feasible := by
  obtain ⟨hcol, h0, h1⟩ := segment_recovers h
  have hE : 0 ≤ (segment L P a b).den := (mul_pos hL (abs_pos.mpr (axis_ne_zero hne))).le
  exact ⟨hcol, numerator_nonneg h0 hα hE, numerator_nonneg h1 hβ hE, le_rfl⟩

end Max.AttenuatedGridRow

/-- info: 'Max.AttenuatedGridRow.triangle_feasible_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedGridRow.triangle_feasible_of_convex

/-- info: 'Max.AttenuatedGridRow.segment_feasible_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedGridRow.segment_feasible_of_convex
