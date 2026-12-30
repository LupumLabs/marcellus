import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisFrame
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisGap

/-! # From Coulomb maxima to upward crossings

On the perpendicular bisector, multiply the vertical component of the field
by the cube of the common marked distance. The product equals height times
the sum of the two marked strengths and the mixture W. At a nondegenerate
maximum the derivative of the actual field in that direction is positive.
The product rule transfers this to positivity of the mixture T.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisField

open Challenge Electrostatics Filter Topology Finset Ridge RidgeAxisFrame
open RidgeAxisScalar RidgeAxisGap
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
  {v e : Space} {b y : ℝ} (A : Axes p i l v e b)

/-- Vertical field along the perpendicular bisector. -/
def vertical (q : Fin n → ℝ) (y : ℝ) := ⟪field p q (A.axis y), A.u⟫

private theorem dist_cube {d : ℝ} (hd : 0 ≤ d) (eq : d ^ 2 = A.L ^ 2 + y ^ 2) :
    d ^ 3 = cube (A.L ^ 2) y := by
  rw [cube, ← eq, Real.sqrt_sq hd, pow_succ]

private theorem term (q : Fin n → ℝ) (j : Fin n)
    (site : dist (p j) (p i) = dist (p j) (p l)) (hy : 0 < y) :
    q j / dist (A.axis y) (p j) ^ 3 * ⟪A.axis y - p j, A.u⟫ * cube (A.L ^ 2) y =
      y * (q j * W (A.L ^ 2) (A.z j) y) := by
  have eq := A.site j site
  rw [← eq, A.axis_dist, A.axis_sub, mul_left_comm y, W_eq _ _ hy]
  ring

/-- The normalized vertical field identity is valid on the entire positive ray. -/
theorem normalized (q : Fin n → ℝ)
    (sites : ∀ j ∈ rest i l, dist (p j) (p i) = dist (p j) (p l)) (hy : 0 < y) :
    vertical A q y * cube (A.L ^ 2) y =
      y * (q i + q l + blend (rest i l) q A.z (A.L ^ 2) W y) := by
  have hL := pow_pos A.pos 2
  have hc := cube_pos hL y
  obtain ⟨di, dl⟩ := A.mark_dist y
  obtain ⟨hi, hl⟩ := A.mark_dot y
  rw [vertical, field, sum_inner]
  simp only [real_inner_smul_left, weight]
  rw [sum_mul, RidgeAxisFrame.split A.f, hi, hl, dist_cube A dist_nonneg di,
    dist_cube A dist_nonneg dl, mul_add, blend, mul_sum]
  congr 1
  · field_simp
  exact sum_congr rfl fun j hj => term A q j (sites j hj) hy

/-- The projected field has positive derivative at a genuine maximum. -/
theorem upward (h : Maximum p q v b (A.axis y)) :
    ∃ d, HasDerivAt (vertical A q) d y ∧ 0 < d := by
  have away := (mem_iff.mp h.1).1
  have path : HasDerivAt A.axis A.u y := by
    simpa only [one_smul] using!
      HasDerivAt.const_add A.o ((hasDerivAt_id' y).smul_const A.u)
  have hd := (hasStrictFDerivAt_field (q := q) away).hasFDerivAt.comp_hasDerivAt y path
  have down := h.2.2 A.u A.vertical A.u_ne
  rw [hessian_apply away, fderiv_field away, neg_lt_zero] at down
  refine ⟨_, ?_, down⟩
  simpa only [Function.comp_def, inner_zero_right, zero_add] using!
    hd.inner ℝ (hasDerivAt_const y A.u)

/-- At a maximum on the positive ray, the mixture has prescribed level and
positive scaled slope. The two marked charges need not be equal for this test. -/
theorem crossing (sites : ∀ j ∈ rest i l, dist (p j) (p i) = dist (p j) (p l))
    (hy : 0 < y) (h : Maximum p q v b (A.axis y)) :
    (∀ j ∈ rest i l, y ≠ A.z j) ∧
    blend (rest i l) q A.z (A.L ^ 2) W y = -(q i + q l) ∧
    0 < blend (rest i l) q A.z (A.L ^ 2) T y := by
  obtain ⟨away, eq⟩ := mem_iff.mp h.1
  have miss (j) (hj : j ∈ rest i l) : y ≠ A.z j :=
    fun he => away j ((congrArg A.axis he).trans (A.site j (sites j hj)))
  have zero : vertical A q y = 0 := by rw [vertical, eq, inner_zero_left]
  have level := normalized A q sites hy
  rw [zero, zero_mul, eq_comm, mul_eq_zero] at level
  have hl := level.resolve_left hy.ne'
  refine ⟨miss, eq_neg_of_add_eq_zero_right hl, ?_⟩
  obtain ⟨d, hd, hp⟩ := upward A h
  have hL := pow_pos A.pos 2
  have prod := hd.fun_mul (hcube hL y)
  have norm := (hasDerivAt_id' y).fun_mul ((first hL hy miss q).const_add (q i + q l))
  have link := prod.unique (norm.congr_of_eventuallyEq
    ((lt_mem_nhds hy : Set.Ioi (0 : ℝ) ∈ 𝓝 y) |>.mono fun t ht => normalized A q sites ht))
  rw [zero, zero_mul, add_zero, hl, mul_zero, zero_add] at link
  have good := (mul_pos hp (cube_pos hL y)).trans_eq link
  exact (div_pos_iff_of_pos_right (pow_pos hy 2)).mp (pos_of_mul_pos_right good hy.le)

/-- There is a positive site strictly between two maxima on the positive ray. -/
theorem separate (pos : ∀ j ∈ rest i l, 0 < q j)
    (sites : ∀ j ∈ rest i l, dist (p j) (p i) = dist (p j) (p l))
    {r : ℝ} (hy : 0 < y) (hr : y < r)
    (h : Maximum p q v b (A.axis y)) (k : Maximum p q v b (A.axis r)) :
    ∃ j ∈ rest i l, y < A.z j ∧ A.z j < r := by
  obtain ⟨ay, ey, sy⟩ := crossing A sites hy h
  obtain ⟨ar, er, sr⟩ := crossing A sites (hy.trans hr) k
  exact between (pow_pos A.pos 2) (fun j hj => (pos j hj).le) hy hr ay ar (ey.trans er.symm) sy sr

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisField
