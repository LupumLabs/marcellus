import Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Family

/-! # The admissible ellipse for a planted maximum

At a fixed point, stationarity determines both linear coefficients. For fixed
weighted trace, a nondegenerate maximum then requires the two free entries of
the background Hessian to lie inside an explicit ellipse. We also exhibit a
counterexample strictly inside the coefficient box used for seed 19 of Probe.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Ellipse

open Cubic Family Local

set_option autoImplicit false
noncomputable section

/-- Negative definiteness of a real symmetric plane form by its first minor and
determinant. -/
theorem form_negative_iff (a b d : ℝ) :
    (∀ v : Plane, v ≠ 0 → form a b d v v < 0) ↔ a < 0 ∧ b ^ 2 < a * d := by
  constructor
  · intro neg
    have ha : a < 0 := by simpa [ex, form] using neg ex ex_ne
    have ne : !₂[b, -a] ≠ (0 : Plane) := by
      intro eq
      have h := congrArg (fun v : Plane => v 1) eq
      simp at h
      exact ha.ne h
    have ht := neg _ ne
    norm_num [form] at ht
    refine ⟨ha, ?_⟩
    apply lt_of_mul_lt_mul_left _ (neg_nonneg.mpr ha.le)
    linarith only [ht]
  · rintro ⟨ha, hd⟩ v hv
    by_cases h : v 1 = 0
    · have h₀ : v 0 ≠ 0 := fun h₀ => hv (PiLp.ext (Fin.forall_fin_two.mpr ⟨h₀, h⟩))
      simpa [form, h, sq, mul_assoc] using mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero h₀)
    have ht := mul_pos (sub_pos.mpr hd) (sq_pos_of_ne_zero h)
    apply lt_of_mul_lt_mul_left _ (neg_nonneg.mpr ha.le)
    unfold form
    linarith only [ht, sq_nonneg (a * v 0 + b * v 1)]

/-- The positive pole weight appearing in the gradient. -/
def q (z : Plane) : ℝ := 1 / ‖z‖ ^ 3

/-- The drop in the weighted trace caused by adding the negative pole. -/
def drop (z : Plane) : ℝ := 3 * z 1 ^ 2 / ‖z‖ ^ 5

/-- The coefficient on y in the second gradient equation. -/
def slope (p : Data) (z : Plane) : ℝ := p.d - 3 * p.c * z 0 + q z

/-- The mixed entry of the model Hessian. -/
def cross (p : Data) (z : Plane) : ℝ :=
  p.b - 3 * p.c * z 1 - 3 * z 0 * z 1 / ‖z‖ ^ 5

/-- The squared radius in coordinates. -/
theorem norm_sq (z : Plane) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [radius, Real.sq_sqrt (by positivity)]

variable (p : Data) {z : Plane}

/-- The two gradient equations determine the linear coefficients. -/
theorem stationary_iff (hz : z ≠ 0) :
    fderiv ℝ (model p) z = 0 ↔
      dx p z + q z * z 0 = 0 ∧ p.b * z 0 + p.m + slope p z * z 1 = 0 := by
  constructor
  · intro crit
    have x := model_deriv p hz ex
    have y := model_deriv p hz ey
    rw [crit, poly_deriv, dot] at x y
    norm_num [ex, ey, dy] at x y
    unfold slope q
    simp only [div_eq_mul_inv] at x y ⊢
    constructor <;> linarith only [x, y]
  · rintro ⟨hx, hy⟩
    apply ContinuousLinearMap.ext
    intro u
    rw [model_deriv p hz, poly_deriv, dot]
    unfold dy
    unfold slope at hy
    unfold q at hx hy
    simp only [zero_apply]
    linear_combination u 0 * hx + u 1 * hy

/-- The model Hessian written with the trace, drop and second gradient slope. -/
theorem entries (hz : z ≠ 0) (u v : Plane) :
    hess (model p) z u v =
      form (p.a + 2 * p.d - 2 * slope p z + drop z) (cross p z)
        (slope p z - drop z) u v := by
  rw [model_hess p hz, poly_hess, dot, dot, dot]
  have ne := norm_ne_zero_iff.mpr hz
  unfold form slope drop cross q
  field_simp
  linear_combination 3 * u 0 * v 0 * (norm_sq z)

/-- The determinant criterion is equivalent to membership in an open ellipse. -/
theorem ellipse_iff (s u A B : ℝ) :
    (s - 2 * A + u < 0 ∧ B ^ 2 < (s - 2 * A + u) * (A - u)) ↔
      s < u ∧ (4 * A - s - 3 * u) ^ 2 + 8 * B ^ 2 < (u - s) ^ 2 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have ha : A < u := by
      by_contra! h
      exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg h₁.le
        (sub_nonneg.mpr h)).trans (sq_nonneg B))) h₂
    constructor <;> linarith
  · rintro ⟨hs, h⟩
    constructor
    · by_contra! h₁
      linarith only [h, sq_nonneg B, sq_le_sq₀
        (by linarith : 0 ≤ u - s) (by linarith : 0 ≤ -(4 * A - s - 3 * u)) |>.mpr
        (by linarith)]
    · linarith only [h]

/-- A complete test at any nonzero point. The ellipse concerns the two free
quadratic coefficients once the trace and the point are fixed. -/
theorem max_iff (hz : z ≠ 0) :
    NondegenerateLocalMax (model p) z ↔
      (dx p z + q z * z 0 = 0 ∧ p.b * z 0 + p.m + slope p z * z 1 = 0) ∧
      p.a + 2 * p.d < drop z ∧
      (4 * slope p z - (p.a + 2 * p.d) - 3 * drop z) ^ 2 + 8 * cross p z ^ 2 <
        (drop z - (p.a + 2 * p.d)) ^ 2 := by
  rw [nondegenerate_iff (model_smooth p hz), stationary_iff p hz, ← ellipse_iff,
    ← form_negative_iff]
  simp_rw [entries p hz]

/-- A perturbation of the family that keeps (0,1) stationary. -/
def planted (b t : ℝ) : Data := ⟨1, -2, b, t, 3 / 2 - b, -(t + 1)⟩

/-- The exact permitted width in the mixed coefficient. -/
theorem planted_max_iff (b t : ℝ) :
    NondegenerateLocalMax (model (planted b t)) ey ↔ (b - 3) ^ 2 < 2 - t := by
  rw [max_iff _ ey_ne]
  norm_num [planted, ey, dx, q, radius, slope, cross, drop]
  constructor
  · rintro h
    linarith
  · intro h
    constructor <;> linarith only [h, sq_nonneg (b - 3)]

/-- The seed 19 sampling box has h₁,h₂ in [-3,3], linear entries in [-9,9],
and weighted trace in [0,0.9]. This point is strictly inside every interval. -/
theorem interior :
    ∃ p : Data, p.c = 1 ∧ |p.a| < 3 ∧ |p.b| < 3 ∧ |p.l| < 9 ∧ |p.m| < 9 ∧
      0 < p.a + 2 * p.d ∧ p.a + 2 * p.d < 9 / 10 ∧
      (∀ z, ¬NondegenerateLocalMax (poly p) z) ∧ NondegenerateLocalMax (model p) ey := by
  refine ⟨planted (5 / 2) (5 / 4), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [planted]
  · norm_num [planted]
  · norm_num [planted]
  · norm_num [planted]
  · norm_num [planted]
  · norm_num [planted]
  · intro z
    apply not_max_of_trace (poly_smooth _ z)
    rw [trace_poly]
    norm_num [planted]
  rw [planted_max_iff]
  norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Corner.Ellipse
