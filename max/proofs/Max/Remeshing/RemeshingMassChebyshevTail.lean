import Max.Remeshing.RemeshingMassProjectionTail
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Chebyshev block tail for a sparse real mass matrix

For `0 < a < b`, the normalized Chebyshev residual on `[a,b]` produces an
inverse approximation of degree at most `n`. The orthonormal eigenbasis
controls the error in both Euclidean coordinates and the mass energy. Applied
to a seed-supported load, the polynomial vanishes beyond `n` steps of the
mass sparsity graph.
-/

namespace Max.RemeshingMassChebyshevTail

open Matrix Polynomial
open scoped BigOperators

set_option autoImplicit false

/-- Chebyshev decay rate of a mass matrix with spectral interval `[a,b]`. -/
noncomputable def rate (a b : ℝ) : ℝ :=
  (Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)

private theorem sqrt_ratio_gt_one {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    1 < Real.sqrt (b / a) := by
  apply (Real.lt_sqrt zero_le_one).mpr
  simpa only [one_pow] using (one_lt_div ha).mpr hab

/-- Strictly separated positive endpoints give a positive rate. -/
theorem rate_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < rate a b := by
  have hs := sqrt_ratio_gt_one ha hab
  exact div_pos (sub_pos.mpr hs) (by linarith)

/-- The square-root rate is strictly less than one. -/
theorem rate_lt_one {a b : ℝ} :
    rate a b < 1 := by
  have hs := Real.sqrt_nonneg (b / a)
  exact (div_lt_one (by linarith : 0 < Real.sqrt (b / a) + 1)).mpr (by linarith)

private theorem center_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (a + b) / (b - a) = (rate a b + (rate a b)⁻¹) / 2 := by
  let s := Real.sqrt (b / a)
  have hs : 1 < s := sqrt_ratio_gt_one ha hab
  have hsqr : s ^ 2 * a = b :=
    (eq_div_iff ha.ne').mp (Real.sq_sqrt (div_nonneg (ha.trans hab).le ha.le))
  change (a + b) / (b - a) = ((s - 1) / (s + 1) + ((s - 1) / (s + 1))⁻¹) / 2
  rw [show a + b = a * (1 + s ^ 2) by linarith,
    show b - a = a * (s + 1) * (s - 1) by nlinarith]
  have hp : s + 1 ≠ 0 := by linarith
  have hm : s - 1 ≠ 0 := by linarith
  field_simp [ha.ne', hp, hm]
  ring

private theorem chebyshev_denominator {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    (Chebyshev.T ℝ k).eval ((a + b) / (b - a)) =
      ((rate a b) ^ k + ((rate a b) ^ k)⁻¹) / 2 := by
  have hq := rate_pos ha hab
  rw [center_eq ha hab, ← Real.cosh_log hq, Chebyshev.T_real_cosh, Real.cosh_eq,
    Real.exp_neg, Int.cast_natCast, Real.exp_nat_mul, Real.exp_log hq]

/-- The normalized Chebyshev inverse residual on `[a,b]` for `0 < a < b`. -/
noncomputable def chebyshevResidual (a b : ℝ) (n : ℕ) : ℝ :=
  ((Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval ((a + b) / (b - a)))⁻¹

private theorem chebyshev_denominator_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    0 < (Chebyshev.T ℝ (k : ℤ)).eval ((a + b) / (b - a)) := by
  rw [chebyshev_denominator ha hab k]
  have hqk : 0 < rate a b ^ k := pow_pos (rate_pos ha hab) _
  positivity

/-- The reciprocal Chebyshev denominator is nonnegative on a positive interval. -/
theorem chebyshevResidual_nonneg {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    0 ≤ chebyshevResidual a b n :=
  inv_nonneg.mpr (chebyshev_denominator_pos ha hab (n + 1)).le

/-- The exact residual written in terms of the square-root decay rate. -/
theorem chebyshevResidual_eq_rate {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    chebyshevResidual a b n =
      2 * rate a b ^ (n + 1) / (1 + (rate a b ^ (n + 1)) ^ 2) := by
  rw [chebyshevResidual, chebyshev_denominator ha hab]
  let q := rate a b ^ (n + 1)
  have hq : 0 < q := pow_pos (rate_pos ha hab) _
  have hsum : 0 < q + q⁻¹ := add_pos hq (inv_pos.mpr hq)
  have hden : 0 < 1 + q ^ 2 := by positivity
  change ((q + q⁻¹) / 2)⁻¹ = 2 * q / (1 + q ^ 2)
  field_simp [hq.ne', hsum.ne', hden.ne']
  ring

private def chebyshevPair (d : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, d)
  | n + 1 =>
    let (t, u) := chebyshevPair d n
    (u, 2 * d * u - t)

private theorem chebyshevPair_eq (d : ℚ) (n : ℕ) :
    chebyshevPair d n =
      ((Chebyshev.T ℚ (n : ℤ)).eval d, (Chebyshev.T ℚ ((n + 1 : ℕ) : ℤ)).eval d) := by
  induction n with
  | zero => simp [chebyshevPair]
  | succ n ih =>
    rw [chebyshevPair, ih]
    simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Prod.mk.injEq, true_and, add_assoc,
      one_add_one_eq_two, eval_sub, eval_mul, eval_ofNat, eval_X] using
      (congrArg (eval d) (Chebyshev.T_add_two ℚ (n : ℤ))).symm

/-- The reciprocal residual for rational endpoints, computed with the scalar
Chebyshev recurrence. The residual bound uses `0 < a < b`. -/
def chebyshevResidualRat (a b : ℚ) (n : ℕ) : ℚ :=
  (chebyshevPair ((a + b) / (b - a)) n).2⁻¹

/-- Casting the rational recurrence gives the real residual coefficient. -/
theorem cast_chebyshevResidualRat (a b : ℚ) (n : ℕ) :
    (chebyshevResidualRat a b n : ℝ) = chebyshevResidual (a : ℝ) (b : ℝ) n := by
  rw [chebyshevResidualRat, chebyshevPair_eq, chebyshevResidual, Rat.cast_inv]
  congr 1
  have h := Chebyshev.algebraMap_eval_T (R' := ℝ) ((a + b) / (b - a)) ((n + 1 : ℕ) : ℤ)
  change ((Chebyshev.T ℚ _).eval _ : ℝ) =
    (Chebyshev.T ℝ _).eval (↑((a + b) / (b - a) : ℚ)) at h
  simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_sub] using h

/-- The normalized Chebyshev polynomial gives an inverse approximant of degree at most `n`
with uniform residual bounded by the reciprocal denominator on `[a,b]`. -/
theorem exists_inverse_polynomial_exact {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x ∈ Set.Icc a b,
      |1 - p.eval x * x| ≤ chebyshevResidual a b n := by
  let k := n + 1
  let t := Chebyshev.T ℝ (k : ℤ)
  let coord : ℝ[X] := (C (a + b) - C 2 * X) * C (b - a)⁻¹
  let denom := t.eval ((a + b) / (b - a))
  let r := C denom⁻¹ * t.comp coord
  let p := (1 - r).divX
  have hpos : 0 < denom := chebyshev_denominator_pos ha hab k
  have eval_coord (x : ℝ) : coord.eval x = (a + b - 2 * x) / (b - a) := by
    simp [coord, div_eq_mul_inv]
  have coord_degree : coord.natDegree ≤ 1 := by
    apply (natDegree_mul_C_le _ _).trans
    exact (natDegree_sub_le_iff_right (by simp : (C (a + b)).natDegree ≤ 1)).mpr
      ((natDegree_C_mul_le _ _).trans (by simp))
  have deg : r.natDegree ≤ k := by
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_comp]
    simpa [t] using Nat.mul_le_mul_left k coord_degree
  have r_zero : r.eval 0 = 1 := by
    simp only [r, eval_mul, eval_C, eval_comp, eval_coord, mul_zero, sub_zero]
    exact inv_mul_cancel₀ hpos.ne'
  have zero_coeff : ((1 : ℝ[X]) - r).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_one, r_zero, sub_self]
  have quotient : p * X = 1 - r := by
    have h := divX_mul_X_add ((1 : ℝ[X]) - r)
    rw [zero_coeff, C_0, add_zero] at h
    exact h
  refine ⟨p, ?_, ?_⟩
  · change (1 - r).divX.natDegree ≤ n
    rw [natDegree_divX_eq_natDegree_tsub_one]
    have h := (natDegree_sub_le_iff_right (by simp : (1 : ℝ[X]).natDegree ≤ k)).mpr deg
    exact Nat.sub_le_sub_right h 1
  · intro x hx
    have interval : |coord.eval x| ≤ 1 := by
      rw [eval_coord, abs_le]
      constructor
      · apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
        linarith [hx.2]
      · apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
        linarith [hx.1]
    have t_bound : |t.eval (coord.eval x)| ≤ 1 := Chebyshev.abs_eval_T_real_le_one _ interval
    have polynomial_identity := congrArg (eval x) quotient
    simp only [eval_mul, eval_X, eval_sub, eval_one] at polynomial_identity
    have normalized : 1 - p.eval x * x = r.eval x := by linarith
    rw [normalized, show r.eval x = denom⁻¹ * t.eval (coord.eval x) by
      simp [r], abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    change _ ≤ denom⁻¹
    simpa only [mul_one] using mul_le_mul_of_nonneg_left t_bound (inv_nonneg.mpr hpos.le)

/-- A polynomial of degree at most `n` has uniformly small inverse residual on `[a,b]`. -/
theorem exists_inverse_polynomial {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x ∈ Set.Icc a b,
      |1 - p.eval x * x| ≤ 2 * (rate a b) ^ (n + 1) := by
  obtain ⟨p, deg, residual⟩ := exists_inverse_polynomial_exact ha hab n
  have coarse : chebyshevResidual a b n ≤ 2 * rate a b ^ (n + 1) := by
    rw [chebyshevResidual_eq_rate ha hab]
    have hq := rate_pos ha hab
    exact div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  exact ⟨p, deg, fun x hx => (residual x hx).trans coarse⟩

variable {E : Type*} [Fintype E]

private theorem mulVec_dot_eigenvector
    {M : Matrix E E ℝ} (symmetric : M.IsSymm) {v : E → ℝ} {μ : ℝ}
    (eigen : M.mulVec v = μ • v) (w : E → ℝ) :
    M.mulVec w ⬝ᵥ v = μ * (w ⬝ᵥ v) := by
  calc
    _ = v ⬝ᵥ M.mulVec w := dotProduct_comm _ _
    _ = w ⬝ᵥ M.mulVec v := by
      simpa only [symmetric.eq] using Matrix.dotProduct_transpose_mulVec M v w
    _ = _ := by rw [eigen, dotProduct_smul, smul_eq_mul]

private theorem aeval_mulVec_dot_eigenvector [DecidableEq E]
    {M : Matrix E E ℝ} (symmetric : M.IsSymm) {v : E → ℝ} {μ : ℝ}
    (eigen : M.mulVec v = μ • v) (p : ℝ[X]) (x : E → ℝ) :
    (aeval M p).mulVec x ⬝ᵥ v = p.eval μ * (x ⬝ᵥ v) := by
  have diagonal_pow (k : ℕ) : (M ^ k).mulVec x ⬝ᵥ v = μ ^ k * (x ⬝ᵥ v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' M, ← Matrix.mulVec_mulVec, mulVec_dot_eigenvector symmetric eigen, ih,
        pow_succ' μ, mul_assoc]
  rw [aeval_eq_sum_range, Matrix.sum_mulVec, sum_dotProduct, eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul, diagonal_pow, mul_assoc]

private theorem polynomial_weighted_spectral_bound [DecidableEq E]
    {M : Matrix E E ℝ} {a b δ : ℝ} (hM : M.IsHermitian)
    (lower : ∀ x, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ M.mulVec x)
    (upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2)
    (p : ℝ[X]) (bound : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ δ)
    (weight : ℝ → ℝ) (nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ weight x) (z : E → ℝ) :
    (∑ j, weight (hM.eigenvalues j) * ((aeval M p).mulVec z ⬝ᵥ (hM.eigenvectorBasis j).ofLp) ^ 2)
      ≤ δ ^ 2 * ∑ j, weight (hM.eigenvalues j) * (z ⬝ᵥ (hM.eigenvectorBasis j).ofLp) ^ 2 := by
  have symmetric := Matrix.isHermitian_iff_isSymm.mp hM
  let v (j : E) : E → ℝ := (hM.eigenvectorBasis j).ofLp
  have interval (j : E) : hM.eigenvalues j ∈ Set.Icc a b := by
    have normalized : (∑ i, (v j i) ^ 2) = 1 := by
      change (∑ i, ((hM.eigenvectorBasis j) i) ^ 2) = 1
      rw [← EuclideanSpace.real_norm_sq_eq, hM.eigenvectorBasis.orthonormal.1 j, one_pow]
    have energy : hM.eigenvalues j = v j ⬝ᵥ M.mulVec (v j) := by
      simpa only [star_trivial, RCLike.re_to_real, v] using hM.eigenvalues_eq j
    have lo := lower (v j)
    have hi := upper (v j)
    rw [normalized, mul_one, ← energy] at lo hi
    exact ⟨lo, hi⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [aeval_mulVec_dot_eigenvector symmetric (hM.mulVec_eigenvectorBasis j), mul_pow]
  have hb := abs_le.mp (bound _ (interval j))
  calc
    _ ≤ weight (hM.eigenvalues j) * (δ ^ 2 * (z ⬝ᵥ v j) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sq_le_sq' hb.1 hb.2) (sq_nonneg _))
        (nonneg _ (interval j))
    _ = _ := by ring

/-- A scalar bound on a polynomial over the quadratic-form interval controls the sum of
squares of the matrix polynomial applied to any vector. -/
theorem polynomial_spectral_bound [DecidableEq E] {M : Matrix E E ℝ} {a b δ : ℝ}
    (symmetric : M.IsSymm)
    (lower : ∀ x, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ M.mulVec x)
    (upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2)
    (p : ℝ[X]) (bound : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ δ) (z : E → ℝ) :
    (∑ i, ((aeval M p).mulVec z i) ^ 2) ≤ δ ^ 2 * ∑ i, (z i) ^ 2 := by
  let hM := Matrix.isHermitian_iff_isSymm.mpr symmetric
  have parseval (x : E → ℝ) :
      (∑ i, (x i) ^ 2) = ∑ j, (x ⬝ᵥ (hM.eigenvectorBasis j).ofLp) ^ 2 := by
    have h := hM.eigenvectorBasis.sum_sq_inner_right (WithLp.toLp 2 x)
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp] using h.symm
  rw [parseval ((aeval M p).mulVec z), parseval z]
  simpa only [one_mul] using
    polynomial_weighted_spectral_bound hM lower upper p bound (fun _ => 1) (fun _ _ => zero_le_one) z

/-- The scalar polynomial bound also controls the mass energy `x ⬝ᵥ M.mulVec x`.
In the eigenbasis, each squared coordinate is weighted by its nonnegative eigenvalue. -/
theorem polynomial_mass_energy_le [DecidableEq E] {M : Matrix E E ℝ} {a b δ : ℝ}
    (ha : 0 ≤ a) (symmetric : M.IsSymm)
    (lower : ∀ x, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ M.mulVec x)
    (upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2)
    (p : ℝ[X]) (bound : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ δ) (z : E → ℝ) :
    (aeval M p).mulVec z ⬝ᵥ M.mulVec ((aeval M p).mulVec z) ≤ δ ^ 2 * (z ⬝ᵥ M.mulVec z) := by
  let hM := Matrix.isHermitian_iff_isSymm.mpr symmetric
  have energy (x : E → ℝ) : x ⬝ᵥ M.mulVec x =
      ∑ j, hM.eigenvalues j * (x ⬝ᵥ (hM.eigenvectorBasis j).ofLp) ^ 2 := by
    have expansion := hM.eigenvectorBasis.sum_inner_mul_inner
      (WithLp.toLp 2 (M.mulVec x)) (WithLp.toLp 2 x)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at expansion
    rw [← expansion]
    apply Finset.sum_congr rfl
    intro j _
    rw [dotProduct_comm (hM.eigenvectorBasis j).ofLp (M.mulVec x),
      mulVec_dot_eigenvector symmetric (hM.mulVec_eigenvectorBasis j)]
    ring
  rw [energy ((aeval M p).mulVec z), energy z]
  exact polynomial_weighted_spectral_bound hM lower upper p bound id (fun _ hx => ha.trans hx.1) z

open Max.RemeshingMassProjectionTail

private theorem reach_monotone {V : Type*} (adj : V → V → Prop) (seed : Set V) :
    Monotone (reach adj seed) :=
  monotone_nat_of_le_succ fun _ _ hi => Or.inl hi

/-- Applying a matrix polynomial of degree at most `n` propagates a seed-supported
load by at most `n` graph steps. -/
theorem polynomial_supported [DecidableEq E] {M : Matrix E E ℝ} {h : E → ℝ}
    {adj : E → E → Prop} {seed : Set E}
    (sparse : ∀ i j, i ≠ j → ¬ adj j i → M i j = 0)
    (load : ∀ i ∉ seed, h i = 0) (p : ℝ[X]) {n : ℕ} (deg : p.natDegree ≤ n) :
    ∀ i ∉ reach adj seed n, (aeval M p).mulVec h i = 0 := by
  have powers (k : ℕ) : ∀ i ∉ reach adj seed k, (M ^ k).mulVec h i = 0 := by
    induction k with
    | zero => simpa only [reach, pow_zero, Matrix.one_mulVec] using load
    | succ k ih =>
      intro i hi
      rw [pow_succ' M, ← Matrix.mulVec_mulVec]
      apply Finset.sum_eq_zero
      intro j _
      change M i j * (M ^ k).mulVec h j = 0
      by_cases hj : j ∈ reach adj seed k
      · have ne : i ≠ j := by rintro rfl; exact hi (Or.inl hj)
        rw [sparse i j ne (fun e => hi (Or.inr ⟨j, hj, e⟩)), zero_mul]
      · rw [ih j hj, mul_zero]
  intro i hi
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le deg) M, Matrix.sum_mulVec, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k hk
  have outside : i ∉ reach adj seed k := fun reached =>
    hi (reach_monotone adj seed (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) reached)
  rw [Matrix.smul_mulVec, Pi.smul_apply, powers k i outside, smul_zero]

/-- An inverse approximant of degree at most `n` on `0 < a < b` has squared mass-energy
error bounded by the squared reciprocal Chebyshev denominator times the original energy. -/
theorem exists_mass_energy_approximation [DecidableEq E] {M : Matrix E E ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (symmetric : M.IsSymm)
    (lower : ∀ x, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ M.mulVec x)
    (upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2) (z : E → ℝ) (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧
      (z - (aeval M p).mulVec (M.mulVec z)) ⬝ᵥ M.mulVec (z - (aeval M p).mulVec (M.mulVec z)) ≤
        chebyshevResidual a b n ^ 2 * (z ⬝ᵥ M.mulVec z) := by
  obtain ⟨p, deg, residual⟩ := exists_inverse_polynomial_exact ha hab n
  refine ⟨p, deg, ?_⟩
  have bound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |((1 : ℝ[X]) - p * X).eval x| ≤ chebyshevResidual a b n := by
    simpa only [eval_sub, eval_one, eval_mul, eval_X] using residual x hx
  have estimate := polynomial_mass_energy_le ha.le symmetric lower upper _ bound z
  simpa only [map_sub, map_one, map_mul, aeval_X, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec] using estimate

/-- A degree-`n` polynomial in the mass matrix approximates its inverse on a load
`M *ᵥ z`, with Euclidean squared error controlled by the spectral interval. -/
theorem exists_mass_inverse_approximation [DecidableEq E] {M : Matrix E E ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (symmetric : M.IsSymm)
    (lower : ∀ x, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ M.mulVec x)
    (upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2) (z : E → ℝ) (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧
      (∑ i, (z i - (aeval M p).mulVec (M.mulVec z) i) ^ 2) ≤
        4 * rate a b ^ (2 * (n + 1)) * ∑ i, (z i) ^ 2 := by
  obtain ⟨p, deg, residual⟩ := exists_inverse_polynomial ha hab n
  refine ⟨p, deg, ?_⟩
  have bound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |((1 : ℝ[X]) - p * X).eval x| ≤ 2 * rate a b ^ (n + 1) := by
    simpa only [eval_sub, eval_one, eval_mul, eval_X] using residual x hx
  have estimate := polynomial_spectral_bound symmetric lower upper _ bound z
  calc
    _ ≤ (2 * rate a b ^ (n + 1)) ^ 2 * ∑ i, (z i) ^ 2 := by
      simpa only [map_sub, map_one, map_mul, aeval_X, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, Pi.sub_apply] using estimate
    _ = _ := by rw [Nat.mul_comm 2 (n + 1), pow_mul]; ring

/-- All coefficients outside the first `n` graph layers satisfy a single squared-norm
bound, independent of the number of edges selected by `copied`. -/
theorem copied_tail_le {M : Matrix E E ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (symmetric : M.IsSymm)
    (lower : ∀ x, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ M.mulVec x)
    (upper : ∀ x, x ⬝ᵥ M.mulVec x ≤ b * ∑ i, (x i) ^ 2)
    {adj : E → E → Prop} {seed : Set E}
    (sparse : ∀ i j, i ≠ j → ¬ adj j i → M i j = 0)
    (z : E → ℝ) (load : ∀ i ∉ seed, M.mulVec z i = 0) (n : ℕ) (copied : Finset E)
    (outside : ∀ i ∈ copied, i ∉ reach adj seed n) :
    (∑ i ∈ copied, (z i) ^ 2) ≤ 4 * rate a b ^ (2 * (n + 1)) * ∑ i, (z i) ^ 2 := by
  classical
  obtain ⟨p, deg, estimate⟩ := exists_mass_inverse_approximation ha hab symmetric lower upper z n
  have localized := polynomial_supported sparse load p deg
  calc
    _ = ∑ i ∈ copied, (z i - (aeval M p).mulVec (M.mulVec z) i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [localized i (outside i hi), sub_zero]
    _ ≤ ∑ i, (z i - (aeval M p).mulVec (M.mulVec z) i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := estimate

end Max.RemeshingMassChebyshevTail

/-- info: 'Max.RemeshingMassChebyshevTail.cast_chebyshevResidualRat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassChebyshevTail.cast_chebyshevResidualRat

/-- info: 'Max.RemeshingMassChebyshevTail.exists_inverse_polynomial_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassChebyshevTail.exists_inverse_polynomial_exact

/-- info: 'Max.RemeshingMassChebyshevTail.exists_inverse_polynomial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassChebyshevTail.exists_inverse_polynomial

/-- info: 'Max.RemeshingMassChebyshevTail.polynomial_spectral_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassChebyshevTail.polynomial_spectral_bound

/-- info: 'Max.RemeshingMassChebyshevTail.polynomial_mass_energy_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassChebyshevTail.polynomial_mass_energy_le

/-- info: 'Max.RemeshingMassChebyshevTail.polynomial_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassChebyshevTail.polynomial_supported

/-- info: 'Max.RemeshingMassChebyshevTail.exists_mass_energy_approximation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassChebyshevTail.exists_mass_energy_approximation

/-- info: 'Max.RemeshingMassChebyshevTail.exists_mass_inverse_approximation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassChebyshevTail.exists_mass_inverse_approximation

/-- info: 'Max.RemeshingMassChebyshevTail.copied_tail_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMassChebyshevTail.copied_tail_le
