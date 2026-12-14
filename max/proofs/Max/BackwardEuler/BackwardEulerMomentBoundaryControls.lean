import Max.BackwardEuler.BackwardEulerMomentChartControls

/-! # Boundary crossings of the reflected Euler moment hull

At cutoff `1/3`, two paths through the first spectral axis have different
normalized feasible regimes. The same fixed generators and tensor Euler target
are used throughout.
-/

namespace Max.BackwardEulerCoupled

open Set Metric

set_option autoImplicit false
noncomputable section

/-- An affine state path in the first spectral basis. -/
def boundaryState (a t : ℝ) : Fin 3 → ℝ := ![1, a * t, -t]

/-- A single coordinate's nonnegative endpoint polynomial at cutoff `1 / 3`. -/
def boundaryPolynomial (u : ℝ) : ℝ := (1 - u) * (u - 1 / 3)

private def boundaryFirst (a u : ℝ) : ℝ := a * (u - 1 / 2) - (u ^ 2 - 1 / 3)

private def boundarySecondShift (a u v : ℝ) : ℝ :=
  (a / 2) * (u * v - 1 / 4) + (u * (u * v) - 1 / 6)

private def boundaryThirdShift (a u v : ℝ) : ℝ :=
  a * (v * (u * v) - 1 / 6) + (1 / 2) * ((u * v) ^ 2 - 1 / 9)

/-- The centered rows with the disappearing first row divided by its parameter factor. -/
def boundaryChartAtom (a t : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![boundaryFirst a p.1,
    p.2 - 1 / 2 - t * boundarySecondShift a p.1 p.2,
    p.2 ^ 2 - 1 / 3 + t * boundaryThirdShift a p.1 p.2]

/-- The divided hull keeps the original joint cutoff on the two base coordinates. -/
def boundaryChartHull (a t : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (boundaryChartAtom a t '' coupledBaseDomain (1 / 3))

/-- The physical row map scales the divided rows by `-(2/3) diag(t,1,1)`. -/
def boundaryChartLift (t : ℝ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun z j := -(2 / 3) * (![t, 1, 1] : Fin 3 → ℝ) j * z j
  map_add' x y := by ext j; simp [PiLp.add_apply, mul_add]
  map_smul' r x := by ext j; simp [PiLp.smul_apply, mul_assoc, mul_left_comm]

/-- The divided coordinates lift exactly to the reflected physical residual
for the tensor Euler target, including at the exceptional axis. -/
theorem boundary_chart_factor (a t : ℝ) (p : ℝ × ℝ) :
    boundaryChartLift t (boundaryChartAtom a t p) = (reflectedChartAtom (boundaryState a t) p).ofLp := by
  rcases p with ⟨u, v⟩
  ext j
  fin_cases j <;>
    norm_num [boundaryChartLift, boundaryChartAtom, boundaryFirst, boundarySecondShift,
      boundaryThirdShift, reflectedChartAtom, coordinateRowResidual, boundaryState, reflection,
      Fin.sum_univ_three, Matrix.cons_val_two, Fin.ext_iff, PiLp.toLp_apply] <;> ring

private theorem boundary_chart_lift_injective {t : ℝ} (ht : t ≠ 0) :
    Function.Injective (boundaryChartLift t) := by
  intro x y eq
  ext j
  have row := congrFun eq j
  apply mul_left_cancel₀ (a := -(2 / 3 : ℝ) * (![t, 1, 1] : Fin 3 → ℝ) j) _ row
  fin_cases j <;> norm_num [ht]

/-- Exponent pairs of the eight nonconstant tensor moment features. -/
def boundaryFeaturePowers : Fin 8 → ℕ × ℕ :=
  ![(1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (0, 2), (1, 2), (2, 2)]

/-- The features are centered at the tensor unit Euler target. -/
def boundaryCenteredFeatures (p : ℝ × ℝ) (k : Fin 8) : ℝ :=
  let (i, j) := boundaryFeaturePowers k
  p.1 ^ i * p.2 ^ j - unitMoment i * unitMoment j

/-- The sparse coefficient matrix of the three divided rows. -/
def boundaryChartCoefficients (a t : ℝ) : Matrix (Fin 3) (Fin 8) ℝ :=
  !![a, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, -(a / 2) * t, -t, 0, 0, 0;
     0, 0, 0, 0, 0, 1, a * t, t / 2]

/-- The raw coefficient matrix obtained by the same physical chart lift. -/
def boundaryRawCoefficients (a t : ℝ) : Matrix (Fin 3) (Fin 8) ℝ :=
  Matrix.diagonal (fun j => -(2 / 3) * (![t, 1, 1] : Fin 3 → ℝ) j) *
    boundaryChartCoefficients a t

/-- Evaluating the sparse matrix against its centered features gives all divided rows. -/
theorem boundary_chart_coefficients_eval (a t : ℝ) (p : ℝ × ℝ) :
    (boundaryChartCoefficients a t).mulVec (boundaryCenteredFeatures p) =
      (boundaryChartAtom a t p).ofLp := by
  ext j
  fin_cases j <;>
    norm_num [boundaryChartCoefficients, boundaryCenteredFeatures, boundaryFeaturePowers,
      boundaryChartAtom, boundaryFirst, boundarySecondShift, boundaryThirdShift,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.cons_val, unitMoment] <;> ring

/-- The sparse raw matrix evaluates to the actual reflected tensor-target residual. -/
theorem boundary_raw_coefficients_eval (a t : ℝ) (p : ℝ × ℝ) :
    (boundaryRawCoefficients a t).mulVec (boundaryCenteredFeatures p) =
      (reflectedChartAtom (boundaryState a t) p).ofLp := by
  rw [boundaryRawCoefficients, ← Matrix.mulVec_mulVec, boundary_chart_coefficients_eval,
    ← boundary_chart_factor]
  ext j
  simp [Matrix.mulVec_diagonal, boundaryChartLift]

private def boundaryMinorCols : Fin 3 → Fin 8 := ![0, 2, 5]

private theorem boundary_chart_column_five (a t : ℝ) (j : Fin 3) :
    boundaryChartCoefficients a t j 5 = (![0, 0, 1] : Fin 3 → ℝ) j := by
  fin_cases j <;> rfl

private theorem boundary_chart_minor (a t : ℝ) :
    ((boundaryChartCoefficients a t).submatrix id boundaryMinorCols).det = a := by
  rw [Matrix.det_fin_three]
  change a * 1 * 1 - a * 0 * 0 - 0 * 0 * 1 + 0 * 0 * 0 + 0 * 0 * 0 - 0 * 1 * 0 = a
  ring

/-- The raw coefficient minor on `u,v,v²` has a simple zero at the axis. -/
theorem boundary_raw_minor (a t : ℝ) :
    ((boundaryRawCoefficients a t).submatrix id boundaryMinorCols).det = -(8 / 27) * a * t := by
  let d : Fin 3 → ℝ := fun j => -(2 / 3) * (![t, 1, 1] : Fin 3 → ℝ) j
  have factor : (boundaryRawCoefficients a t).submatrix id boundaryMinorCols =
      Matrix.diagonal d * (boundaryChartCoefficients a t).submatrix id boundaryMinorCols := by
    ext i j
    simp only [boundaryRawCoefficients, Matrix.submatrix_apply, Matrix.diagonal_mul, id_eq, d]
  rw [factor, Matrix.det_mul, Matrix.det_diagonal, boundary_chart_minor, Fin.prod_univ_three]
  norm_num [d, Matrix.cons_val_two]
  ring

private theorem boundary_rank_three_of_minor {M : Matrix (Fin 3) (Fin 8) ℝ}
    (h : (M.submatrix id boundaryMinorCols).det ≠ 0) : M.rank = 3 := by
  apply le_antisymm M.rank_le_height
  have minor := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have le := Matrix.rank_submatrix_le M id boundaryMinorCols
  rwa [minor, Fintype.card_fin] at le

/-- The divided coefficient matrix has rank three for every parameter when the slope is nonzero. -/
theorem boundary_chart_coefficient_rank {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    (boundaryChartCoefficients a t).rank = 3 :=
  boundary_rank_three_of_minor (by rwa [boundary_chart_minor])

/-- At every nonzero parameter, the raw coefficient matrix has rank three. -/
theorem boundary_raw_coefficient_rank {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) :
    (boundaryRawCoefficients a t).rank = 3 := by
  apply boundary_rank_three_of_minor
  rw [boundary_raw_minor]
  exact mul_ne_zero (mul_ne_zero (by norm_num) ha) ht

/-- At the axis, exactly the two surviving rows contribute to the raw coefficient rank. -/
theorem boundary_raw_axis_rank (a : ℝ) : (boundaryRawCoefficients a 0).rank = 2 := by
  let cols : Fin 2 → Fin 8 := ![2, 5]
  have lower := Matrix.rank_submatrix_le (boundaryRawCoefficients a 0) Fin.succ cols
  have minor : ((boundaryRawCoefficients a 0).submatrix Fin.succ cols).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [boundaryRawCoefficients, Matrix.submatrix_apply, Matrix.diagonal_mul, cols,
      Matrix.cons_val_zero, Matrix.cons_val_one, boundary_chart_column_five]
    norm_num [boundaryChartCoefficients, Matrix.cons_val, Matrix.cons_val_two]
  have rank := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr minor))
  rw [rank, Fintype.card_fin] at lower
  apply le_antisymm _ lower
  let L : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; -(2 / 3), 0; 0, -(2 / 3)]
  have eq : boundaryRawCoefficients a 0 = L * (boundaryChartCoefficients a 0).submatrix Fin.succ id := by
    ext i j
    rw [boundaryRawCoefficients, Matrix.diagonal_mul, Matrix.mul_apply]
    fin_cases i <;> simp [L, Fin.sum_univ_two, Matrix.cons_val_two]
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans L.rank_le_width

/-- A common finite law lifts to the physical rows, and away from the axis
those rows also recover the divided equations. -/
theorem boundary_chart_mean_iff_raw {K : Type*} [Fintype K] (a t : ℝ) (ht : t ≠ 0)
    (s : K → ℝ × ℝ) (w : K → ℝ) :
    (∑ k, w k • boundaryChartAtom a t (s k)) = 0 ↔
      ∀ j, ∑ k, w k * (reflectedChartAtom (boundaryState a t) (s k)) j = 0 :=
  chart_mean_eq_zero_iff_rows_of_injective (boundaryChartLift t) (boundary_chart_lift_injective ht)
    (boundaryChartAtom a t) (fun p => (reflectedChartAtom (boundaryState a t) p).ofLp)
    (boundary_chart_factor a t) s w

private theorem boundary_base_bounds {p : ℝ × ℝ} (hp : p ∈ coupledBaseDomain (1 / 3)) :
    p.1 ∈ Icc (1 / 3) 1 ∧ p.2 ∈ Icc (1 / 3) 1 := by
  have hu := mul_le_mul_of_nonneg_left hp.2.1.2 hp.1.1
  have hv := mul_le_mul_of_nonneg_right hp.1.2 hp.2.1.1
  exact ⟨⟨hp.2.2.trans (by simpa using hu), hp.1.2⟩,
    ⟨hp.2.2.trans (by simpa using hv), hp.2.1.2⟩⟩

private theorem boundary_base_sum {p : ℝ × ℝ} (hp : p ∈ coupledBaseDomain (1 / 3)) :
    1 ≤ p.1 + p.2 := by
  by_contra! h
  have prod := mul_nonneg (sub_nonneg.mpr h.le)
    (show 0 ≤ 1 + (p.1 + p.2) from by linarith only [hp.1.1, hp.2.1.1])
  nlinarith only [prod, sq_nonneg (p.1 - p.2), hp.2.2]

private theorem boundary_polynomial_nonneg {u : ℝ} (hu : u ∈ Icc (1 / 3) 1) :
    0 ≤ boundaryPolynomial u :=
  mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hu.1)

private theorem boundary_polynomial_eq_zero {u : ℝ} :
    boundaryPolynomial u = 0 ↔ u = 1 / 3 ∨ u = 1 := by
  rw [boundaryPolynomial, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), or_comm]

private theorem boundary_first_persistent (t : ℝ) (p : ℝ × ℝ) :
    boundaryChartAtom (4 / 3) t p 0 = boundaryPolynomial p.1 := by
  simp [boundaryChartAtom, boundaryFirst, boundaryPolynomial]
  ring

private theorem boundary_log_deadline : -Real.log (1 / 3 : ℝ) = Real.log 3 := by
  rw [one_div, Real.log_inv, neg_neg]

private theorem boundary_physical_of_law {K : Type*} [Fintype K] {a t : ℝ} (s : K → ℝ × ℝ)
    (w : K → ℝ) (hs : ∀ k, s k ∈ coupledBaseDomain (1 / 3))
    (hw : ∀ k, 0 ≤ w k) (mass : ∑ k, w k = 1)
    (mean : ∑ k, w k • boundaryChartAtom a t (s k) = 0) :
    let x := WithLp.toLp 2 (boundaryState a t)
    unitEulerPair firstGenerator secondGenerator x ∈
      pointwiseTimeHull firstGenerator secondGenerator x (Real.log 3) := by
  dsimp only
  rw [← boundary_log_deadline]
  refine reflected_euler_mem_pointwiseTimeHull_of_rows (boundaryState a t) w
    (fun k => (s k).1) (fun k => (s k).2) ?_ ?_ hw mass (by norm_num)
    (fun k _ => (hs k).2.2) ?_
  · intro k
    have h := (boundary_base_bounds (hs k)).1
    exact ⟨lt_of_lt_of_le (by norm_num) h.1, h.2⟩
  · intro k
    have h := (boundary_base_bounds (hs k)).2
    exact ⟨lt_of_lt_of_le (by norm_num) h.1, h.2⟩
  · exact rowResidual_of_chart_mean (boundaryChartLift t) (boundaryChartAtom a t)
      (fun p => (reflectedChartAtom (boundaryState a t) p).ofLp)
      (boundary_chart_factor a t) s w mean

/-- A zero divided mean gives the true ordered Euler endpoint within time `log 3`. -/
theorem boundary_physical_of_chartHull {a t : ℝ} (h : 0 ∈ boundaryChartHull a t) :
    let x := WithLp.toLp 2 (boundaryState a t)
    unitEulerPair firstGenerator secondGenerator x ∈
      pointwiseTimeHull firstGenerator secondGenerator x (Real.log 3) := by
  obtain ⟨K, _, w, z, hw, mass, hz, mean⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose s hs eq using hz
  exact boundary_physical_of_law s w hs hw mass (by simpa only [eq] using mean)

/-- The physical deadline and the divided hull membership are equivalent off the axis. -/
theorem boundary_physical_iff_chartHull {a t : ℝ} (ht : t ≠ 0) :
    let x := WithLp.toLp 2 (boundaryState a t)
    (unitEulerPair firstGenerator secondGenerator x ∈
      pointwiseTimeHull firstGenerator secondGenerator x (Real.log 3)) ↔
      0 ∈ boundaryChartHull a t := by
  dsimp only
  refine ⟨?_, boundary_physical_of_chartHull⟩
  intro feasible
  obtain ⟨K, _, w, τ, hw, mass, times, eq⟩ := mem_pointwiseTimeHull_iff.mp feasible
  let s (k : K) := (decay (τ k).1, decay (τ k).2)
  have hs (k : K) : s k ∈ coupledBaseDomain (1 / 3) := by
    refine ⟨⟨(Real.exp_pos _).le, decay_le_one _⟩, ⟨(Real.exp_pos _).le, decay_le_one _⟩, ?_⟩
    have product := total_time_le_iff.mp (times k)
    simpa only [Real.exp_neg, Real.exp_log (show (0 : ℝ) < 3 by norm_num), one_div] using product
  have rows := (reflected_pointwise_mixture_iff_rows (boundaryState a t) w τ mass).mp eq
  have raw := (reflectedMomentRows_iff (boundaryState a t) w
    (fun k => (s k).1) (fun k => (s k).2) mass).mp rows
  exact mem_convexHull_of_exists_fintype w (fun k => boundaryChartAtom a t (s k)) hw mass
    (fun k => ⟨s k, hs k, rfl⟩) ((boundary_chart_mean_iff_raw a t ht s w).mpr raw)

/-- All slopes share the axis state, where the endpoint law has two nodes at cutoff `1/3`. -/
theorem boundary_axis_pointwise (a : ℝ) :
    let x := WithLp.toLp 2 (boundaryState a 0)
    unitEulerPair firstGenerator secondGenerator x ∈
      pointwiseTimeHull firstGenerator secondGenerator x (Real.log 3) := by
  have state : boundaryState a 0 = rankDropState 0 := by simp [boundaryState, rankDropState]
  simpa only [state] using rank_drop_axis_pointwise

/-- The scalar shift in the separating direction is the same combination
on both sides of the parameter origin. -/
def boundaryNormalShift (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  (4 / 3) * boundarySecondShift a p.1 p.2 + boundaryThirdShift a p.1 p.2

private theorem boundary_normal_shift_expand (a : ℝ) (p : ℝ × ℝ) :
    boundaryNormalShift a p = (2 * a / 3) * (p.1 * p.2) +
      (4 / 3) * p.1 * (p.1 * p.2) + a * p.2 * (p.1 * p.2) +
      (1 / 2) * (p.1 * p.2) ^ 2 - (a / 3 + 5 / 18) := by
  unfold boundaryNormalShift boundarySecondShift boundaryThirdShift
  ring

private theorem boundary_normal_shift_lower {a : ℝ} (ha : 0 ≤ a) (hle : a ≤ 4 / 3)
    {p : ℝ × ℝ} (hp : p ∈ coupledBaseDomain (1 / 3)) :
    2 * a / 9 - 2 / 9 ≤ boundaryNormalShift a p := by
  have positive : 0 ≤ p.1 * p.2 := by linarith only [hp.2.2]
  have mix : p.1 * p.2 ≤ (p.1 + p.2) * (p.1 * p.2) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (boundary_base_sum hp) positive
  have sq : (1 / 3 : ℝ) ^ 2 ≤ (p.1 * p.2) ^ 2 := pow_le_pow_left₀ (by norm_num) hp.2.2 2
  have raised := mul_nonneg (sub_nonneg.mpr hle) (mul_nonneg hp.1.1 positive)
  have linear := mul_le_mul_of_nonneg_left hp.2.2 ha
  have mixed := mul_le_mul_of_nonneg_left (hp.2.2.trans mix) ha
  rw [boundary_normal_shift_expand]
  nlinarith only [raised, sq, linear, mixed]

/-- The bounded raw covector `(0,-6/5,9/10)` has the same value as the divided
unit covector `(0,4/5,-3/5)` for every parameter and schedule. -/
theorem boundary_separator_value (a t : ℝ) (p : ℝ × ℝ) :
    let g := reflectedChartAtom (boundaryState a t) p
    let h := boundaryChartAtom a t p
    show Prop from
      -(6 / 5) * g 1 + (9 / 10) * g 2 = (4 / 5) * h 1 - (3 / 5) * h 2 ∧
      (4 / 5) * h 1 - (3 / 5) * h 2 =
        (3 / 5) * (boundaryPolynomial p.2 - t * boundaryNormalShift a p) := by
  dsimp only
  constructor
  · have row₁ := congrFun (boundary_chart_factor a t p) (1 : Fin 3)
    have row₂ := congrFun (boundary_chart_factor a t p) (2 : Fin 3)
    norm_num [boundaryChartLift, Matrix.cons_val_two] at row₁ row₂
    linarith only [row₁, row₂]
  · simp [boundaryChartAtom, boundaryPolynomial, boundaryNormalShift, Matrix.cons_val_two]
    ring

private theorem boundary_separator_lower {a t c : ℝ} (ht : t ≤ 0)
    {p : ℝ × ℝ} (hp : p ∈ coupledBaseDomain (1 / 3)) (hc : c ≤ boundaryNormalShift a p) :
    (3 / 5) * c * |t| ≤
      -(6 / 5) * reflectedChartAtom (boundaryState a t) p 1 +
        (9 / 10) * reflectedChartAtom (boundaryState a t) p 2 := by
  rw [(boundary_separator_value a t p).1, (boundary_separator_value a t p).2, abs_of_nonpos ht]
  have h := mul_le_mul_of_nonneg_left hc (neg_nonneg.mpr ht)
  nlinarith only [h, boundary_polynomial_nonneg (boundary_base_bounds hp).2]

/-- At slope `4/3` the raw separator gap is at least `(2/45)|t|`
on every admissible schedule, for all nonpositive parameters. -/
theorem persistent_boundary_separator {t : ℝ} (ht : t ≤ 0)
    {p : ℝ × ℝ} (hp : p ∈ coupledBaseDomain (1 / 3)) :
    (2 / 45) * |t| ≤
      -(6 / 5) * reflectedChartAtom (boundaryState (4 / 3) t) p 1 +
        (9 / 10) * reflectedChartAtom (boundaryState (4 / 3) t) p 2 := by
  have lower := boundary_normal_shift_lower (a := 4 / 3) (by norm_num) le_rfl hp
  norm_num at lower
  linarith only [boundary_separator_lower ht hp lower]

/-- At slope `13/10` the same raw covector gives a gap at least `|t|/25`. -/
theorem transverse_boundary_separator {t : ℝ} (ht : t ≤ 0)
    {p : ℝ × ℝ} (hp : p ∈ coupledBaseDomain (1 / 3)) :
    (1 / 25) * |t| ≤
      -(6 / 5) * reflectedChartAtom (boundaryState (13 / 10) t) p 1 +
        (9 / 10) * reflectedChartAtom (boundaryState (13 / 10) t) p 2 := by
  have lower := boundary_normal_shift_lower (a := 13 / 10) (by norm_num) (by norm_num) hp
  norm_num at lower
  linarith only [boundary_separator_lower ht hp lower]

private theorem boundary_negative_not_pointwise {a t c : ℝ} (ht : t < 0) (hc : 0 < c)
    (lower : ∀ p ∈ coupledBaseDomain (1 / 3), c ≤ boundaryNormalShift a p) :
    let x := WithLp.toLp 2 (boundaryState a t)
    unitEulerPair firstGenerator secondGenerator x ∉
      pointwiseTimeHull firstGenerator secondGenerator x (Real.log 3) := by
  dsimp only
  intro feasible
  obtain ⟨K, _, w, z, hw, mass, hz, mean⟩ := mem_convexHull_iff_exists_fintype.mp
    ((boundary_physical_iff_chartHull ht.ne).mp feasible)
  have hlower (k : K) : (3 / 5) * c * |t| ≤ (4 / 5) * z k 1 - (3 / 5) * z k 2 := by
    obtain ⟨p, hp, eq⟩ := hz k
    rw [← eq, ← (boundary_separator_value a t p).1]
    exact boundary_separator_lower ht.le hp (lower p hp)
  have bound : (3 / 5) * c * |t| ≤ ∑ k, w k * ((4 / 5) * z k 1 - (3 / 5) * z k 2) := by
    rw [← one_mul ((3 / 5) * c * |t|), ← mass, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hlower k) (hw k)
  have row (j : Fin 3) : ∑ k, w k * z k j = 0 := by
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] using
      congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y j) mean
  have cancel : (∑ k, w k * ((4 / 5) * z k 1 - (3 / 5) * z k 2)) = 0 := by
    simp only [mul_sub, mul_left_comm (w _), Finset.sum_sub_distrib, ← Finset.mul_sum,
      row, mul_zero, sub_zero]
  have pos : 0 < (3 / 5) * c * |t| := mul_pos (mul_pos (by norm_num) hc) (abs_pos.mpr ht.ne)
  exact pos.not_ge (bound.trans_eq cancel)

/-- Every negative parameter on the persistent-face path is physically infeasible. -/
theorem persistent_boundary_negative {t : ℝ} (ht : t < 0) :
    let x := WithLp.toLp 2 (boundaryState (4 / 3) t)
    unitEulerPair firstGenerator secondGenerator x ∉
      pointwiseTimeHull firstGenerator secondGenerator x (Real.log 3) :=
  boundary_negative_not_pointwise ht (c := 2 / 27) (by norm_num) fun _ hp => by
    linarith only [boundary_normal_shift_lower (a := 4 / 3) (by norm_num) le_rfl hp]

/-- Every negative parameter on the transverse path is physically infeasible. -/
theorem transverse_boundary_negative {t : ℝ} (ht : t < 0) :
    let x := WithLp.toLp 2 (boundaryState (13 / 10) t)
    unitEulerPair firstGenerator secondGenerator x ∉
      pointwiseTimeHull firstGenerator secondGenerator x (Real.log 3) :=
  boundary_negative_not_pointwise ht (c := 1 / 15) (by norm_num) fun _ hp => by
    linarith only [boundary_normal_shift_lower (a := 13 / 10) (by norm_num) (by norm_num) hp]

/-- The three fixed schedules realizing the persistent-face crossing. -/
def persistentBoundaryNodes : Fin 3 → ℝ × ℝ := ![(1, 1 / 3), (1, 1 / 2), (1, 1)]

private def persistentBoundaryDen (t : ℝ) : ℝ := 4 * (3 - 5 * t) * (6 + 11 * t)

/-- The exact three weights, in the order of `persistentBoundaryNodes`. -/
def persistentBoundaryWeights (t : ℝ) (k : Fin 3) : ℝ :=
  (![3 * (18 - 231 * t - 232 * t ^ 2), 288 * t * (2 * t + 3),
    18 - 159 * t - 100 * t ^ 2] : Fin 3 → ℝ) k / persistentBoundaryDen t

private theorem boundary_parameter_sq_le {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ 1 / 16) :
    t ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ ht hle 2

private theorem persistent_boundary_den_pos {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ 1 / 16) :
    0 < persistentBoundaryDen t := by
  unfold persistentBoundaryDen
  have left : 0 < 3 - 5 * t := by linarith only [hle]
  have right : 0 < 6 + 11 * t := by linarith only [ht]
  positivity

/-- The submitted law has positive mass at each of its three nodes
throughout the positive certified interval. -/
theorem persistent_boundary_weights_pos {t : ℝ} (ht : 0 < t) (hle : t ≤ 1 / 16) (k : Fin 3) :
    0 < persistentBoundaryWeights t k := by
  refine div_pos ?_ (persistent_boundary_den_pos ht.le hle)
  have sq := boundary_parameter_sq_le ht.le hle
  fin_cases k <;> norm_num [Matrix.cons_val_two]
  · linarith only [sq, hle]
  · positivity
  · linarith only [sq, hle]

/-- The fixed schedules and rational masses give a joint law with all three
divided means zero. The formula extends to the axis with zero middle mass. -/
theorem persistent_boundary_law {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ 1 / 16) :
    (∀ k, persistentBoundaryNodes k ∈ coupledBaseDomain (1 / 3)) ∧
    (∀ k, 0 ≤ persistentBoundaryWeights t k) ∧
    (∑ k, persistentBoundaryWeights t k = 1) ∧
    (∑ k, persistentBoundaryWeights t k • boundaryChartAtom (4 / 3) t (persistentBoundaryNodes k)) = 0 := by
  have den := (persistent_boundary_den_pos ht hle).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [persistentBoundaryNodes, coupledBaseDomain, mem_Icc, Matrix.cons_val_two]
  · intro k
    rcases ht.eq_or_lt with zero | pos
    · rw [← zero]
      fin_cases k <;> norm_num [persistentBoundaryWeights, persistentBoundaryDen, Matrix.cons_val_two]
    · exact (persistent_boundary_weights_pos pos hle k).le
  · norm_num [persistentBoundaryWeights, Fin.sum_univ_three, Matrix.cons_val_two]
    field_simp [den]
    unfold persistentBoundaryDen
    ring
  · ext j
    fin_cases j <;> norm_num [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_three, PiLp.smul_apply,
      PiLp.zero_apply, persistentBoundaryWeights, persistentBoundaryNodes, boundaryChartAtom, boundaryFirst,
      boundarySecondShift, boundaryThirdShift, Matrix.cons_val_two] <;> field_simp [den] <;> ring

/-- The persistent-face path attains the deadline with the submitted joint law. -/
theorem persistent_boundary_positive {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ 1 / 16) :
    let x := WithLp.toLp 2 (boundaryState (4 / 3) t)
    unitEulerPair firstGenerator secondGenerator x ∈
      pointwiseTimeHull firstGenerator secondGenerator x (Real.log 3) := by
  obtain ⟨hs, hw, mass, mean⟩ := persistent_boundary_law ht hle
  exact boundary_physical_of_law persistentBoundaryNodes (persistentBoundaryWeights t) hs hw mass mean

/-- In every divided law at slope `4/3`, a positive-mass schedule is on
one of the first-coordinate endpoints. The lower endpoint forces the second
coordinate to be one. -/
theorem persistent_boundary_law_support {K : Type*} [Fintype K] {t : ℝ}
    (s : K → ℝ × ℝ) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hs : ∀ k, 0 < w k → s k ∈ coupledBaseDomain (1 / 3))
    (mean : ∑ k, w k • boundaryChartAtom (4 / 3) t (s k) = 0)
    {k : K} (hk : 0 < w k) :
    (s k).1 = 1 ∨ s k = (1 / 3, 1) := by
  have row : ∑ i, w i * boundaryPolynomial (s i).1 = 0 := by
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      boundary_first_persistent] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) mean
  have nonneg (i : K) : 0 ≤ w i * boundaryPolynomial (s i).1 := by
    rcases (hw i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact mul_nonneg h.le (boundary_polynomial_nonneg (boundary_base_bounds (hs i h)).1)
  have vanish := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)).mp row k (Finset.mem_univ k)
  rcases boundary_polynomial_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_left hk.ne') with h | h
  · right
    have support := (hs k hk).2.2
    rw [h] at support
    exact Prod.ext h (le_antisymm (hs k hk).2.1.2 (by linarith only [support]))
  · exact Or.inl h

/-- The positive-mass support restriction holds for every physical law off the axis. -/
theorem persistent_boundary_raw_law_support {K : Type*} [Fintype K] {t : ℝ} (ht : t ≠ 0)
    (s : K → ℝ × ℝ) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hs : ∀ k, 0 < w k → s k ∈ coupledBaseDomain (1 / 3))
    (rows : ∀ j, ∑ k, w k * reflectedChartAtom (boundaryState (4 / 3) t) (s k) j = 0)
    {k : K} (hk : 0 < w k) :
    (s k).1 = 1 ∨ s k = (1 / 3, 1) :=
  persistent_boundary_law_support s w hw hs ((boundary_chart_mean_iff_raw (4 / 3) t ht s w).mpr rows) hk

/-- The first divided row exposes a supporting half-space for every parameter. -/
theorem persistent_boundary_chart_halfspace (t : ℝ) :
    boundaryChartHull (4 / 3) t ⊆ {z | 0 ≤ z 0} := by
  apply convexHull_min
  · rintro _ ⟨p, hp, rfl⟩
    change 0 ≤ boundaryChartAtom (4 / 3) t p 0
    rw [boundary_first_persistent]
    exact boundary_polynomial_nonneg (boundary_base_bounds hp).1
  · intro x hx y hy a b ha hb _
    change 0 ≤ x 0 at hx
    change 0 ≤ y 0 at hy
    change 0 ≤ (a • x + b • y) 0
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- On the feasible interval the support in direction `(-1,0,0)` is exactly
zero, giving a persistent face through the target. -/
theorem persistent_boundary_support_zero {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ 1 / 16) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ boundaryChartHull (4 / 3) t ∧
    sSup ((fun z : EuclideanSpace ℝ (Fin 3) => -z 0) '' boundaryChartHull (4 / 3) t) = 0 := by
  obtain ⟨hs, hw, mass, mean⟩ := persistent_boundary_law ht hle
  have origin : 0 ∈ boundaryChartHull (4 / 3) t :=
    mem_convexHull_of_exists_fintype (persistentBoundaryWeights t)
      (fun k => boundaryChartAtom (4 / 3) t (persistentBoundaryNodes k))
      hw mass (fun k => ⟨persistentBoundaryNodes k, hs k, rfl⟩) mean
  have upper (y : ℝ) (hy : y ∈ (fun z : EuclideanSpace ℝ (Fin 3) => -z 0) ''
      boundaryChartHull (4 / 3) t) : y ≤ 0 := by
    rcases hy with ⟨z, hz, rfl⟩
    exact neg_nonpos.mpr (persistent_boundary_chart_halfspace t hz)
  have zero_mem : (0 : ℝ) ∈ (fun z : EuclideanSpace ℝ (Fin 3) => -z 0) ''
      boundaryChartHull (4 / 3) t := ⟨0, origin, by simp⟩
  exact ⟨origin, le_antisymm (csSup_le ⟨0, zero_mem⟩ upper) (le_csSup ⟨0, upper⟩ zero_mem)⟩

/-- The feasible target on the persistent face belongs to the frontier
in the full normalized space. -/
theorem persistent_boundary_frontier {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ 1 / 16) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ frontier (boundaryChartHull (4 / 3) t) := by
  refine ⟨subset_closure (persistent_boundary_support_zero ht hle).1, ?_⟩
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => z 0
  have open_f : IsOpenMap f := PiLp.isOpenMap_apply 2 _ (0 : Fin 3)
  intro inside
  have h : 0 ∈ interior (f ⁻¹' Ici 0) := interior_mono (persistent_boundary_chart_halfspace t) inside
  rw [← open_f.preimage_interior_eq_interior_preimage (by fun_prop), interior_Ici] at h
  simp [f] at h

/-- On either positive branch, any common divided law gives positive mass to
some schedule away from the limiting second-coordinate endpoints. -/
theorem boundary_law_leaves_limit_face {K : Type*} [Fintype K] {a t : ℝ}
    (ha : 1 < a) (hle : a ≤ 4 / 3) (ht : 0 < t) (s : K → ℝ × ℝ) (w : K → ℝ)
    (hw : ∀ k, 0 ≤ w k) (mass : ∑ k, w k = 1)
    (hs : ∀ k, 0 < w k → s k ∈ coupledBaseDomain (1 / 3))
    (mean : ∑ k, w k • boundaryChartAtom a t (s k) = 0) :
    ∃ k, 0 < w k ∧ (s k).2 ∈ Ioo (1 / 3) 1 := by
  by_contra! missing
  let c : ℝ := 2 * a / 9 - 2 / 9
  have hc : 0 < c := by dsimp [c]; linarith only [ha]
  let z k := boundaryChartAtom a t (s k)
  have bound (k : K) : w k * ((4 / 5) * z k 1 - (3 / 5) * z k 2) ≤
      w k * (-(3 / 5) * t * c) := by
    rcases (hw k).eq_or_lt with zero | pos
    · rw [← zero, zero_mul, zero_mul]
    have hp := hs k pos
    have hv := (boundary_base_bounds hp).2
    have edge : (s k).2 = 1 / 3 ∨ (s k).2 = 1 := by
      rcases hv.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm hv.2 (not_lt.mp (fun h' => missing k pos ⟨h, h'⟩)))
    apply mul_le_mul_of_nonneg_left _ pos.le
    change (4 / 5) * boundaryChartAtom a t (s k) 1 - (3 / 5) * boundaryChartAtom a t (s k) 2 ≤ _
    rw [(boundary_separator_value a t (s k)).2, boundary_polynomial_eq_zero.mpr edge, zero_sub]
    have shift : c ≤ boundaryNormalShift a (s k) :=
      boundary_normal_shift_lower (by linarith only [ha]) hle hp
    nlinarith only [mul_le_mul_of_nonneg_left shift ht.le]
  have row (j : Fin 3) : ∑ k, w k * z k j = 0 := by
    simpa only [z, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] using
      congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y j) mean
  have cancel : (∑ k, w k * ((4 / 5) * z k 1 - (3 / 5) * z k 2)) = 0 := by
    simp only [mul_sub, mul_left_comm (w _), Finset.sum_sub_distrib, ← Finset.mul_sum,
      row, mul_zero, sub_zero]
  have total := Finset.sum_le_sum (s := Finset.univ) fun k _ => bound k
  rw [cancel, ← Finset.sum_mul, mass, one_mul] at total
  have negative : -(3 / 5) * t * c < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) ht) hc
  exact negative.not_ge total

/-- The four fixed schedules used for the transverse path, in determinant order. -/
def transverseBoundaryNodes : Fin 4 → ℝ × ℝ := ![(1, 1 / 3), (1, 1), (1 / 2, 1), (1, 1 / 2)]

private theorem transverse_boundary_nodes_admissible (k : Fin 4) :
    transverseBoundaryNodes k ∈ coupledBaseDomain (1 / 3) := by
  fin_cases k <;> norm_num [transverseBoundaryNodes, coupledBaseDomain, mem_Icc, Matrix.cons_val]

private def boundaryAugmented (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i k => Fin.cons (α := fun _ => ℝ) 1 (p k).ofLp i

/-- The four-node chart matrix has a first row of ones and the three divided
atom rows below it. -/
def boundaryPilotMatrix (a t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  boundaryAugmented fun k => boundaryChartAtom a t (transverseBoundaryNodes k)

private theorem boundary_augmented_det (A : Matrix (Fin 4) (Fin 4) ℝ) (top : ∀ k, A 0 k = 1) :
    A.det = (Matrix.of (fun i j : Fin 3 => A i.succ j.succ - A i.succ 0)).det := by
  let B := A.updateCol 1 fun k => A k 1 + (-1 : ℝ) • A k 0
  let C := B.updateCol 2 fun k => B k 2 + (-1 : ℝ) • B k 0
  let D := C.updateCol 3 fun k => C k 3 + (-1 : ℝ) • C k 0
  have det : D.det = A.det := calc
    _ = C.det := Matrix.det_updateCol_add_smul_self C (by decide : (3 : Fin 4) ≠ 0) (-1)
    _ = B.det := Matrix.det_updateCol_add_smul_self B (by decide : (2 : Fin 4) ≠ 0) (-1)
    _ = A.det := Matrix.det_updateCol_add_smul_self A (by decide : (1 : Fin 4) ≠ 0) (-1)
  have col₀ (i : Fin 4) : D i 0 = A i 0 := by
    simp [D, C, B]
  have cols (i : Fin 4) (j : Fin 3) : D i j.succ = A i j.succ - A i 0 := by
    fin_cases j <;> simp [D, C, B, sub_eq_add_neg]
  have top₀ : D 0 0 = 1 := (col₀ 0).trans (top 0)
  have top₁ : D 0 1 = 0 := by
    change D 0 (0 : Fin 3).succ = 0
    rw [cols, top, top, sub_self]
  have top₂ : D 0 2 = 0 := by
    change D 0 (1 : Fin 3).succ = 0
    rw [cols, top, top, sub_self]
  have top₃ : D 0 3 = 0 := by
    change D 0 (2 : Fin 3).succ = 0
    rw [cols, top, top, sub_self]
  rw [← det, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, top₀, top₁, top₂, top₃, mul_zero, zero_mul, add_zero, Fin.val_zero,
    pow_zero, one_mul]
  congr 1
  ext i j
  exact cols _ _

/-- The exact augmented determinant for the fixed four-node table, for any slope. -/
theorem boundary_pilot_det (a t : ℝ) :
    (boundaryPilotMatrix a t).det =
      (3 / 4 - a / 2) * (1 - (a / 2 + 1) * t) * (1 + (a + 1 / 2) * t) / 18 := by
  rw [boundary_augmented_det _ (fun _ => rfl), Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  have entry (i : Fin 3) (j : Fin 4) :
      boundaryPilotMatrix a t i.succ j = boundaryChartAtom a t (transverseBoundaryNodes j) i := rfl
  simp only [entry]
  norm_num [boundaryChartAtom, transverseBoundaryNodes, Matrix.cons_val_two, Matrix.cons_val_three,
    boundaryFirst, boundarySecondShift, boundaryThirdShift]
  ring

private theorem boundary_affineIndependent_of_det {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (h : (boundaryAugmented p).det ≠ 0) : AffineIndependent ℝ p := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w₁ w₂ mass₁ mass₂ eq
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Matrix.mulVec, dotProduct, boundaryAugmented, mass₁, mass₂]
  · rw [Finset.univ.affineCombination_eq_linear_combination _ _ mass₁,
      Finset.univ.affineCombination_eq_linear_combination _ _ mass₂] at eq
    simpa only [Matrix.mulVec, dotProduct, boundaryAugmented, Fin.cons_succ, WithLp.ofLp_sum,
      Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, mul_comm] using
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x j) eq

private theorem boundary_points_span {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (h : AffineIndependent ℝ p) : affineSpan ℝ (range p) = ⊤ :=
  h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)

private theorem boundary_pilot_det_pos {a t : ℝ} (ha : 0 ≤ a) (hle : a ≤ 4 / 3)
    (ht : |t| ≤ 1 / 16) : 0 < (boundaryPilotMatrix a t).det := by
  rw [boundary_pilot_det]
  have h₁ : 0 < 3 / 4 - a / 2 := by linarith only [hle]
  have h₂ : 0 < 1 - (a / 2 + 1) * t := by
    have bound := mul_le_mul_of_nonneg_left (abs_le.mp ht).2
      (show 0 ≤ a / 2 + 1 by positivity)
    linarith only [bound, hle]
  have h₃ : 0 < 1 + (a + 1 / 2) * t := by
    have bound := mul_le_mul_of_nonneg_left (abs_le.mp ht).1
      (show 0 ≤ a + 1 / 2 by positivity)
    linarith only [bound, hle]
  positivity

/-- The divided hull has full affine span for both example slopes, on both
sides of the crossing and at the axis. -/
theorem boundary_chart_full_span {a t : ℝ} (ha : 0 ≤ a) (hle : a ≤ 4 / 3)
    (ht : |t| ≤ 1 / 16) : affineSpan ℝ (boundaryChartHull a t) = ⊤ := by
  let p := fun k => boundaryChartAtom a t (transverseBoundaryNodes k)
  have basis := boundary_points_span (boundary_affineIndependent_of_det (p := p)
    (boundary_pilot_det_pos ha hle ht).ne')
  have sub : range p ⊆ boundaryChartAtom a t '' coupledBaseDomain (1 / 3) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨_, transverse_boundary_nodes_admissible k, rfl⟩
  rw [boundaryChartHull, affineSpan_convexHull, eq_top_iff, ← basis]
  exact affineSpan_mono ℝ sub

private def transverseBoundaryDen (t : ℝ) : ℝ := (9 * t + 5) * (20 - 33 * t) / 18000

private theorem transverse_boundary_det (t : ℝ) :
    (boundaryPilotMatrix (13 / 10) t).det = transverseBoundaryDen t := by
  rw [boundary_pilot_det]
  unfold transverseBoundaryDen
  ring

private def transverseBoundaryNumerator (t : ℝ) : Fin 4 → ℝ :=
  ![(1200 - 8920 * t - 12147 * t ^ 2) / 288000,
    (400 - 6000 * t - 4299 * t ^ 2) / 864000,
    transverseBoundaryDen t / 6, t * (481 * t + 556) / 14400]

/-- The four exact weights on the transverse path. -/
def transverseBoundaryWeights (t : ℝ) (k : Fin 4) : ℝ :=
  transverseBoundaryNumerator t k / transverseBoundaryDen t

private theorem transverse_boundary_den_pos {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ 1 / 16) :
    0 < transverseBoundaryDen t := by
  rw [← transverse_boundary_det]
  exact boundary_pilot_det_pos (by norm_num) (by norm_num) (by rwa [abs_of_nonneg ht])

/-- Each of the four transverse law atoms has positive mass throughout the
positive certified interval. -/
theorem transverse_boundary_weights_pos {t : ℝ} (ht : 0 < t) (hle : t ≤ 1 / 16) (k : Fin 4) :
    0 < transverseBoundaryWeights t k := by
  have den := transverse_boundary_den_pos ht.le hle
  have sq := boundary_parameter_sq_le ht.le hle
  refine div_pos ?_ den
  fin_cases k <;> norm_num [transverseBoundaryNumerator, Matrix.cons_val]
  · linarith only [sq, hle]
  · linarith only [sq, hle]
  · positivity
  · positivity

/-- The four fixed transverse schedules with their stated rational weights
give zero mean in every divided row. -/
theorem transverse_boundary_law {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ 1 / 16) :
    (∀ k, transverseBoundaryNodes k ∈ coupledBaseDomain (1 / 3)) ∧
    (∀ k, 0 ≤ transverseBoundaryWeights t k) ∧
    (∑ k, transverseBoundaryWeights t k = 1) ∧
    (∑ k, transverseBoundaryWeights t k • boundaryChartAtom (13 / 10) t (transverseBoundaryNodes k)) = 0 := by
  have den := (transverse_boundary_den_pos ht hle).ne'
  refine ⟨transverse_boundary_nodes_admissible, ?_, ?_, ?_⟩
  · intro k
    rcases ht.eq_or_lt with zero | pos
    · rw [← zero]
      fin_cases k <;> norm_num [transverseBoundaryWeights, transverseBoundaryNumerator,
        transverseBoundaryDen, Matrix.cons_val]
    · exact (transverse_boundary_weights_pos pos hle k).le
  · norm_num [transverseBoundaryWeights, transverseBoundaryNumerator, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
    field_simp [den]
    unfold transverseBoundaryDen
    ring
  · ext j
    fin_cases j <;> norm_num [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_four, PiLp.smul_apply,
      PiLp.zero_apply, transverseBoundaryWeights, transverseBoundaryNumerator, transverseBoundaryNodes,
      boundaryChartAtom, boundaryFirst, boundarySecondShift, boundaryThirdShift, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      field_simp [den] <;> unfold transverseBoundaryDen <;> ring

/-- A positive law on a full affine basis puts zero in the interior of the
normalized transverse hull on the entire certified positive interval. -/
theorem transverse_boundary_interior {t : ℝ} (ht : 0 < t) (hle : t ≤ 1 / 16) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (boundaryChartHull (13 / 10) t) := by
  let p := fun k => boundaryChartAtom (13 / 10) t (transverseBoundaryNodes k)
  have independent := boundary_affineIndependent_of_det (p := p)
    ((transverse_boundary_det t).trans_ne (transverse_boundary_den_pos ht.le hle).ne')
  let b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ⟨p, independent, boundary_points_span independent⟩
  obtain ⟨_, _, mass, mean⟩ := transverse_boundary_law ht.le hle
  have comb : Finset.univ.affineCombination ℝ b (transverseBoundaryWeights t) = 0 := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ mass]
    exact mean
  have inside : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ (range b)) := by
    rw [b.interior_convexHull]
    intro k
    rw [← comb, b.coord_apply_combination_of_mem (Finset.mem_univ k) mass]
    exact transverse_boundary_weights_pos ht hle k
  refine interior_mono (convexHull_mono ?_) inside
  rintro _ ⟨k, rfl⟩
  exact ⟨transverseBoundaryNodes k, transverse_boundary_nodes_admissible k, rfl⟩

/-- The transverse path gives a physical joint law within time `log 3`
at every certified nonnegative parameter. -/
theorem transverse_boundary_positive {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ 1 / 16) :
    let x := WithLp.toLp 2 (boundaryState (13 / 10) t)
    unitEulerPair firstGenerator secondGenerator x ∈
      pointwiseTimeHull firstGenerator secondGenerator x (Real.log 3) := by
  obtain ⟨hs, hw, mass, mean⟩ := transverse_boundary_law ht hle
  exact boundary_physical_of_law transverseBoundaryNodes (transverseBoundaryWeights t) hs hw mass mean

private theorem boundary_raw_atom_affine (a t : ℝ) (p : ℝ × ℝ) (j : Fin 3) :
    reflectedChartAtom (boundaryState a t) p j =
      reflectedChartAtom (boundaryState a 0) p j +
        t * (reflectedChartAtom (boundaryState a 1) p j - reflectedChartAtom (boundaryState a 0) p j) := by
  fin_cases j <;>
    norm_num [reflectedChartAtom, coordinateRowResidual, boundaryState, reflection,
      Fin.sum_univ_three, Matrix.cons_val_two, Fin.ext_iff] <;> ring

private theorem boundary_chart_atom_affine (a t : ℝ) (p : ℝ × ℝ) (j : Fin 3) :
    boundaryChartAtom a t p j =
      boundaryChartAtom a 0 p j + t * (boundaryChartAtom a 1 p j - boundaryChartAtom a 0 p j) := by
  fin_cases j <;> simp [boundaryChartAtom, Matrix.cons_val_two]
  all_goals ring

private def boundaryPathPolynomial (f : ℝ → ℝ) (direction : ℝ) (k : ℕ) : Polynomial ℝ :=
  Polynomial.C (f 0) + Polynomial.C (direction * (f 1 - f 0)) * Polynomial.X ^ k

/-- The raw row polynomial along the state reparametrized by `direction * t ^ k`. -/
def boundaryRawPathPolynomial (a direction : ℝ) (k : ℕ) (p : ℝ × ℝ) (j : Fin 3) : Polynomial ℝ :=
  boundaryPathPolynomial (fun t => reflectedChartAtom (boundaryState a t) p j) direction k

/-- The divided row polynomial with the same reparametrization and chart orientation. -/
def boundaryChartPathPolynomial (a direction : ℝ) (k : ℕ) (p : ℝ × ℝ) (j : Fin 3) : Polynomial ℝ :=
  boundaryPathPolynomial (fun t => boundaryChartAtom a t p j) direction k

/-- Evaluating the two polynomial rows gives their physical raw and divided coordinates. -/
theorem boundary_path_polynomial_eval (a direction t : ℝ) (k : ℕ) (p : ℝ × ℝ) (j : Fin 3) :
    (boundaryRawPathPolynomial a direction k p j).eval t =
      reflectedChartAtom (boundaryState a (direction * t ^ k)) p j ∧
    (boundaryChartPathPolynomial a direction k p j).eval t =
      boundaryChartAtom a (direction * t ^ k) p j := by
  constructor
  · simp only [boundaryRawPathPolynomial, boundaryPathPolynomial, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rw [boundary_raw_atom_affine a (direction * t ^ k) p j]
    ring
  · simp only [boundaryChartPathPolynomial, boundaryPathPolynomial, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rw [boundary_chart_atom_affine a (direction * t ^ k) p j]
    ring

/-- Opposite choices of the reparametrization sign agree below order `k`,
in every raw and divided physical row. -/
theorem boundary_power_paths_match_jets {k n : ℕ} (hn : n < k)
    (a : ℝ) (p : ℝ × ℝ) (j : Fin 3) :
    (boundaryRawPathPolynomial a 1 k p j).coeff n =
      (boundaryRawPathPolynomial a (-1) k p j).coeff n ∧
    (boundaryChartPathPolynomial a 1 k p j).coeff n =
      (boundaryChartPathPolynomial a (-1) k p j).coeff n := by
  simp only [boundaryRawPathPolynomial, boundaryChartPathPolynomial, boundaryPathPolynomial,
    Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_neg hn.ne, add_zero, and_self]

/-- For either slope and every positive integer exponent, the positive
reparametrization is physically feasible and the negative one is infeasible
throughout the same punctured interval. -/
theorem boundary_power_paths_opposite_feasibility {a t : ℝ} {k : ℕ}
    (ha : a = 4 / 3 ∨ a = 13 / 10) (hk : 0 < k) (ht : 0 < t) (hle : t ≤ 1 / 16) :
    let xPos := WithLp.toLp 2 (boundaryState a (t ^ k))
    let xNeg := WithLp.toLp 2 (boundaryState a (-(t ^ k)))
    unitEulerPair firstGenerator secondGenerator xPos ∈
        pointwiseTimeHull firstGenerator secondGenerator xPos (Real.log 3) ∧
      unitEulerPair firstGenerator secondGenerator xNeg ∉
        pointwiseTimeHull firstGenerator secondGenerator xNeg (Real.log 3) := by
  have bound : t ^ k ≤ 1 / 16 := by
    have one : t ≤ 1 := hle.trans (by norm_num)
    have power : t ^ k ≤ t ^ 1 := pow_le_pow_of_le_one ht.le one (Nat.succ_le_of_lt hk)
    rw [pow_one] at power
    exact power.trans hle
  have pos := pow_pos ht k
  rcases ha with rfl | rfl
  · exact ⟨persistent_boundary_positive pos.le bound, persistent_boundary_negative (neg_lt_zero.mpr pos)⟩
  · exact ⟨transverse_boundary_positive pos.le bound, transverse_boundary_negative (neg_lt_zero.mpr pos)⟩

end

end Max.BackwardEulerCoupled
