import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Region

/-! # The map of a triangle to the disc: the sign outside the triangle

Three sites p of the complex plane and parameters x, with weights λ of sum 1 and of any signs,
point z and Pᵢ = z − pᵢ. The power of the point is Π = Σ λᵢ ‖Pᵢ‖² (`Disc.power`). Since z is
the barycentre of the sites, Π = Σ λᵢ ‖pᵢ‖² − ‖z‖², which is the sum over the pairs i < j of
λᵢ λⱼ ‖pᵢ − pⱼ‖² (`Disc.power_eq`). For the copy (`Disc.copy`) of three sites of space not on
one line it is the power `Triangle.power` of the sites of space (`Disc.power_copy_eq`).

Write Ξ = `Disc.map p x`. `Disc.norm_map_sq_area` holds at every point off the sites, whatever
the signs of the weights. Bringing its three terms to the common denominator
‖P₀‖² ‖P₁‖² ‖P₂‖² turns their numerator into Π, so

  1 − ‖Ξ‖² = 4 (area p)² λ₀ λ₁ λ₂ Π / (‖P₀‖² ‖P₁‖² ‖P₂‖²)

(`Disc.one_sub_norm_map_sq`). For sites not on one line the point is no site when no weight is
zero (`Disc.off_of_ne`), and off the sites ‖Ξ‖ < 1 if and only if λ₀ λ₁ λ₂ Π > 0, and ‖Ξ‖ > 1
if and only if λ₀ λ₁ λ₂ Π < 0 (`Disc.norm_map_lt_one_iff`, `Disc.one_lt_norm_map_iff`).

Let the sites not be on one line. Outside the closed triangle two weights are negative or
exactly one is. Let λ₀, λ₁ < 0, put u = −λ₀, v = −λ₁, so that λ₂ = 1 + u + v, and let a, b, c
be the lengths of the edges p₁p₂, p₀p₂, p₀p₁, with b > 0. Then
Π = uv c² − (1 + u + v)(u b² + v a²). Since c ≤ a + b,
uv c² ≤ uv (a + b)² ≤ (u + v)(u b² + v a²), the last difference being (ub − va)². So
Π ≤ −(u b² + v a²) < 0 (`Disc.power_neg`). There λ₀ λ₁ λ₂ > 0, so ‖Ξ‖ > 1
(`Disc.one_lt_of_vertex`). For λ₀, λ₁ > 0 > λ₂ the product of the weights is negative, so
‖Ξ‖ < 1 where Π < 0 (`Disc.norm_lt_one_of_edge`) and ‖Ξ‖ > 1 where Π > 0
(`Disc.one_lt_of_cap`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open ComplexConjugate Triangle

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → ℂ} {x : ℝ × ℝ}

/-- The power of the point: the sum of the weights times its squared distances from the sites. -/
def power (p : Fin 3 → ℂ) (x : ℝ × ℝ) : ℝ := ∑ i, weights x i * ‖point p x - p i‖ ^ 2

/-- The power is the sum over the pairs i < j of the product of weights i and j times the
squared distance of sites i and j. -/
theorem power_eq (p : Fin 3 → ℂ) (x : ℝ × ℝ) : power p x =
    weights x 0 * weights x 1 * ‖p 0 - p 1‖ ^ 2 + weights x 0 * weights x 2 * ‖p 0 - p 2‖ ^ 2 +
      weights x 1 * weights x 2 * ‖p 1 - p 2‖ ^ 2 := by
  simp only [power,point,weights,Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,
    Matrix.head_cons,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

/-- For sites of space not on one line and each parameter x, the power of the sites of space is
the power of their copy in the complex plane. -/
theorem power_copy_eq {s : Fin 3 → Space} (line : ¬Collinear ℝ (Set.range s)) (x : ℝ × ℝ) :
    Triangle.power s x = power (copy s) x :=
  power_copy line x

/-- If the point is none of the sites, 1 minus the squared norm of the map is four times the
squared area times the product of the weights times the power, divided by the product of the
squared distances of the point from the sites. -/
theorem one_sub_norm_map_sq (off : ∀ i, point p x ≠ p i) :
    1 - ‖map p x‖ ^ 2 = 4 * area p ^ 2 * (weights x 0 * weights x 1 * weights x 2) * power p x /
      (‖point p x - p 0‖ ^ 2 * ‖point p x - p 1‖ ^ 2 * ‖point p x - p 2‖ ^ 2) := by
  have r (i : Fin 3) : ‖point p x - p i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off i))
  have := r 0
  have := r 1
  have := r 2
  rw [norm_map_sq_area off,power,Fin.sum_univ_three]
  field_simp
  ring

/-- For sites not on one line, if the point is site i then the weights other than weight i
are zero. -/
private theorem flat (line : area p ≠ 0) {i : Fin 3} (h : point p x = p i) :
    ∀ j, j ≠ i → weights x j = 0 := by
  have z := sub_eq_zero.mpr h
  have c0 := cross_zero_one p x
  have c1 := cross_one_two p x
  have c2 := cross_two_zero p x
  intro j hj
  fin_cases i <;> fin_cases j <;> simp_all

/-- For sites not on one line, if no weight is zero then the point is not site i. -/
theorem off_of_ne (line : area p ≠ 0) (h : ∀ i, weights x i ≠ 0) (i : Fin 3) :
    point p x ≠ p i := by
  intro e
  obtain ⟨j,hj⟩ := exists_ne i
  exact h j (flat line e j hj)

/-- For sites not on one line, if the point is none of the sites, then 1 minus the squared norm
of the map is a positive number times the product of the weights times the power. -/
private theorem scale (line : area p ≠ 0) (off : ∀ i, point p x ≠ p i) :
    ∃ c : ℝ, 0 < c ∧
      1 - ‖map p x‖ ^ 2 = c * (weights x 0 * weights x 1 * weights x 2 * power p x) := by
  have r (i : Fin 3) : 0 < ‖point p x - p i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (off i))
  have a : 0 < area p ^ 2 := (sq_nonneg _).lt_of_ne (pow_ne_zero 2 line).symm
  refine ⟨4 * area p ^ 2 /
    (‖point p x - p 0‖ ^ 2 * ‖point p x - p 1‖ ^ 2 * ‖point p x - p 2‖ ^ 2),
    div_pos (by positivity) (by have := r 0; have := r 1; have := r 2; positivity),?_⟩
  rw [one_sub_norm_map_sq off]
  ring

/-- For sites not on one line, if the point is none of the sites, then the map has norm less
than 1 if and only if the product of the weights times the power is positive. -/
theorem norm_map_lt_one_iff (line : area p ≠ 0) (off : ∀ i, point p x ≠ p i) :
    ‖map p x‖ < 1 ↔ 0 < weights x 0 * weights x 1 * weights x 2 * power p x := by
  obtain ⟨c,hc,e⟩ := scale line off
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,← sub_pos,e]
  exact mul_pos_iff_of_pos_left hc

/-- For sites not on one line, if the point is none of the sites, then the map has norm greater
than 1 if and only if the product of the weights times the power is negative. -/
theorem one_lt_norm_map_iff (line : area p ≠ 0) (off : ∀ i, point p x ≠ p i) :
    1 < ‖map p x‖ ↔ weights x 0 * weights x 1 * weights x 2 * power p x < 0 := by
  obtain ⟨c,hc,e⟩ := scale line off
  rw [← one_lt_pow_iff_of_nonneg (norm_nonneg _) two_ne_zero,← sub_neg,e]
  exact ⟨fun h => neg_of_mul_neg_right h hc.le,mul_neg_of_pos_of_neg hc⟩

/-- For sites not on one line, sites 0 and 2 differ. -/
private theorem ne_zero_two (line : area p ≠ 0) : p 0 ≠ p 2 := by
  intro h
  apply line
  rw [area,h,sub_self,mul_zero,Complex.zero_im]

/-- For sites not on one line and weights 0 and 1 negative, the power is negative. -/
theorem power_neg (line : area p ≠ 0) (h0 : weights x 0 < 0) (h1 : weights x 1 < 0) :
    power p x < 0 := by
  have one : weights x 0 + weights x 1 + weights x 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact weights_sum x
  have tri : ‖p 0 - p 1‖ ≤ ‖p 0 - p 2‖ + ‖p 1 - p 2‖ := by
    rw [← norm_neg (p 1 - p 2),neg_sub]
    exact (congrArg norm (sub_add_sub_cancel (p 0) (p 2) (p 1))).symm.le.trans
      (norm_add_le _ _)
  have sq := pow_le_pow_left₀ (norm_nonneg _) tri 2
  have b : 0 < ‖p 0 - p 2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_zero_two line))
  have uv : 0 < weights x 0 * weights x 1 := mul_pos_of_neg_of_neg h0 h1
  have m := mul_le_mul_of_nonneg_left sq uv.le
  have ub : 0 < -weights x 0 * ‖p 0 - p 2‖ ^ 2 := mul_pos (neg_pos.mpr h0) (pow_pos b 2)
  have va : 0 ≤ -weights x 1 * ‖p 1 - p 2‖ ^ 2 := mul_nonneg (neg_pos.mpr h1).le (sq_nonneg _)
  rw [power_eq]
  have e : weights x 2 = 1 - weights x 0 - weights x 1 := by linarith
  rw [e]
  nlinarith [sq_nonneg (weights x 0 * ‖p 0 - p 2‖ - weights x 1 * ‖p 1 - p 2‖)]

/-- For sites not on one line and weights 0 and 1 negative, the map has norm greater than 1. -/
theorem one_lt_of_vertex (line : area p ≠ 0) (h0 : weights x 0 < 0) (h1 : weights x 1 < 0) :
    1 < ‖map p x‖ := by
  have one : weights x 0 + weights x 1 + weights x 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact weights_sum x
  have h2 : 0 < weights x 2 := by linarith
  have off := off_of_ne (x := x) line fun i => by
    fin_cases i
    exacts [h0.ne,h1.ne,h2.ne']
  rw [one_lt_norm_map_iff line off]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos_of_neg_of_neg h0 h1) h2) (power_neg line h0 h1)

/-- For sites not on one line, weights 0 and 1 positive, weight 2 negative and the power
negative, the map has norm less than 1. -/
theorem norm_lt_one_of_edge (line : area p ≠ 0) (h0 : 0 < weights x 0) (h1 : 0 < weights x 1)
    (h2 : weights x 2 < 0) (hP : power p x < 0) : ‖map p x‖ < 1 := by
  have off := off_of_ne (x := x) line fun i => by
    fin_cases i
    exacts [h0.ne',h1.ne',h2.ne]
  rw [norm_map_lt_one_iff line off]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos h0 h1) h2) hP

/-- For sites not on one line, weights 0 and 1 positive, weight 2 negative and the power
positive, the map has norm greater than 1. -/
theorem one_lt_of_cap (line : area p ≠ 0) (h0 : 0 < weights x 0) (h1 : 0 < weights x 1)
    (h2 : weights x 2 < 0) (hP : 0 < power p x) : 1 < ‖map p x‖ := by
  have off := off_of_ne (x := x) line fun i => by
    fin_cases i
    exacts [h0.ne',h1.ne',h2.ne]
  rw [one_lt_norm_map_iff line off]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos h0 h1) h2) hP

end

end Max.Hypotheses.PolyMax.Offplane.Disc
