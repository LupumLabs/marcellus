import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRaySupport
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisField

/-! # The true vertical field on a bisector ray with arbitrary sites

Allow all sites to leave the bisector. Their squared distances to it become
the B parameters of the scalar calculation. Each marked label is a constant
term in the rescaled field, so its tangent residual vanishes. A pair of actual
maxima forces strict negativity of the sum of residuals over all other labels.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayField

open Challenge Electrostatics Filter Topology Finset Ridge RidgeAxisFrame
open RidgeRayScalar RidgeRaySupport
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
  {v e : Space} {b x y : ℝ} (A : Axes p i l v e b)

/-- Squared distance of label j to the whole perpendicular bisector. -/
def B (j : Fin n) := dist (p j) (A.axis (A.z j)) ^ 2

/-- Superposition, with both marked labels included. -/
def total (q : Fin n → ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (y : ℝ) :=
  ∑ j, q j * F (A.L ^ 2) (B A j) (A.z j) y

theorem B_nonneg (j : Fin n) : 0 ≤ B A j := sq_nonneg _

theorem proj (j : Fin n) (y : ℝ) : ⟪A.axis y - p j, A.u⟫ = y - A.z j := by
  rw [Axes.axis, Axes.z, Axes.height, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, A.up, inner_sub_left]
  ring

theorem dist_sq (j : Fin n) (y : ℝ) :
    dist (A.axis y) (p j) ^ 2 = B A j + (y - A.z j) ^ 2 := by
  have perp := proj A j (A.z j)
  rw [sub_self] at perp
  have sub : A.axis y - p j = A.axis (A.z j) - p j + (y - A.z j) • A.u := by
    unfold Axes.axis
    module
  rw [B, dist_comm (p j), dist_eq_norm, dist_eq_norm, sub, norm_add_sq_real,
    real_inner_smul_right, perp, norm_smul, A.up, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem D_pos {j : Fin n} (away : A.axis y ≠ p j) : 0 < D (A.L ^ 2) (B A j) (A.z j) y := by
  rw [D, ← dist_sq]
  exact div_pos (pow_pos (dist_pos.mpr away) 2)
    (add_pos_of_pos_of_nonneg (pow_pos A.pos 2) (sq_nonneg _))

private theorem unit_term (j : Fin n) (hy : 0 < y) :
    1 / dist (A.axis y) (p j) ^ 3 * ⟪A.axis y - p j, A.u⟫ * RidgeAxisScalar.cube (A.L ^ 2) y =
      y * W (A.L ^ 2) (B A j) (A.z j) y := by
  have ha := pow_pos A.pos 2
  have hr : 0 < A.L ^ 2 + y ^ 2 := by positivity
  rw [proj, W, D, ← dist_sq]
  by_cases h : A.axis y = p j
  · simp [h]
  have hd := dist_pos.mpr h
  have hs := Real.sqrt_pos.mpr hr
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hd.le, RidgeAxisScalar.cube, L]
  field_simp

/-- Multiplying the true field by the cube of the marked distance cancels
the denominator in the normalized vertical field. -/
theorem normalized (q : Fin n → ℝ) (hy : 0 < y) :
    RidgeAxisField.vertical A q y * RidgeAxisScalar.cube (A.L ^ 2) y = y * total A q W y := by
  rw [RidgeAxisField.vertical, field, sum_inner, total, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, weight]
  linear_combination q j * unit_term A j hy

private theorem first (q : Fin n → ℝ) (hy : 0 < y) (away : ∀ j, A.axis y ≠ p j) :
    HasDerivAt (total A q W) (y / (A.L ^ 2 + y ^ 2) ^ 2 * total A q J y) y := by
  unfold total
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  rw [mul_left_comm]
  exact (hW (pow_pos A.pos 2) hy (D_pos A (away j))).const_mul (q j)

/-- Every actual maximum on this ray gives an upward zero of the normalized field. -/
theorem crossing (hy : 0 < y) (h : Maximum p q v b (A.axis y)) :
    total A q W y = 0 ∧ 0 < total A q J y := by
  obtain ⟨away, eq⟩ := mem_iff.mp h.1
  have zero : RidgeAxisField.vertical A q y = 0 := by
    rw [RidgeAxisField.vertical, eq, inner_zero_left]
  have lev := normalized A q hy
  rw [zero, zero_mul, eq_comm, mul_eq_zero] at lev
  have ht := lev.resolve_left hy.ne'
  refine ⟨ht, ?_⟩
  obtain ⟨d, hd, hp⟩ := RidgeAxisField.upward A h
  have ha := pow_pos A.pos 2
  have prod := hd.fun_mul (RidgeAxisScalar.hcube ha y)
  have norm := (hasDerivAt_id' y).fun_mul (first A q hy away)
  have link := prod.unique (norm.congr_of_eventuallyEq
    ((lt_mem_nhds hy : Set.Ioi (0 : ℝ) ∈ 𝓝 y) |>.mono fun _ h => normalized A q h))
  rw [zero, zero_mul, add_zero, ht, mul_zero, zero_add] at link
  have good := (mul_pos hp (RidgeAxisScalar.cube_pos ha y)).trans_eq link
  exact pos_of_mul_pos_right (pos_of_mul_pos_right good hy.le) (by positivity)

/-- A single source's tangent residual at the two candidate heights. -/
def residual (x y : ℝ) (j : Fin n) := gap (A.L ^ 2) (B A j) (A.z j) x y

theorem mark_zero (j : Fin n) (hm : j = i ∨ j = l) (x y : ℝ) :
    residual A x y j = 0 := by
  obtain ⟨hi, hl⟩ := A.mark_dot 0
  have hz : A.z j = 0 := by
    have eq := proj A j 0
    rcases hm with rfl | rfl
    · linarith
    linarith
  have hB : B A j = A.L ^ 2 := by
    rw [B, hz, dist_comm]
    rcases hm with rfl | rfl
    · simpa using (A.mark_dist 0).1
    simpa using (A.mark_dist 0).2
  have same (t : ℝ) : D (A.L ^ 2) (A.L ^ 2) 0 t = 1 := by
    rw [D, sub_zero, div_self (add_pos_of_pos_of_nonneg (pow_pos A.pos 2) (sq_nonneg _)).ne']
  simp [residual, gap, W, J, N, P, L, hz, hB, same]

/-- The weighted sum of the unmarked tangent residuals is strictly negative. -/
theorem strict (hx : 0 < x) (xy : x < y)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis y)) :
    ∑ j ∈ rest i l, q j * residual A x y j < 0 := by
  have eq : (∑ j, q j * residual A x y j) =
      total A q W y - total A q W x - step (A.L ^ 2) x y * total A q J x := by
    unfold residual gap total
    simp only [mul_sub, mul_sum, sum_sub_distrib, mul_left_comm (q _)]
  obtain ⟨ex, up⟩ := crossing A hx h
  have ey := (crossing A (hx.trans xy) h').1
  rw [RidgeAxisFrame.split A.f, mark_zero A _ (Or.inl rfl), mark_zero A _ (Or.inr rfl),
    mul_zero, mul_zero, zero_add, zero_add, ex, ey, sub_zero, zero_sub] at eq
  exact eq.trans_lt (neg_neg_of_pos (mul_pos (step_pos (pow_pos A.pos 2) hx xy) up))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayField
