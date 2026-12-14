import Max.BackwardEuler.BackwardEulerCoupledMoments
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Sharp total times for two chronological Euler steps

For two copies of `diag(1,2)` only the product of the two exponential bases is visible.
For `diag(0,1,2)` followed by its conjugate by the Householder reflection normal to
`(1,1,1)`, all nine bidegrees are visible. Both examples concern convex combinations
of operators and hence represent every initial state with the same law on schedules.
-/

namespace Max.BackwardEulerCoupled

open Matrix LossRelative
open scoped InnerProductSpace NNReal

set_option autoImplicit false
noncomputable section

private theorem diagonal_eigen {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    (diagonal fun j => (a j : ℝ)).toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℝ i) =
      (a i : ℝ) • EuclideanSpace.basisFun (Fin n) ℝ i := by
  rw [EuclideanSpace.basisFun_apply]
  apply WithLp.ofLp_injective 2
  change (diagonal fun j => (a j : ℝ)) *ᵥ (EuclideanSpace.single i 1).ofLp =
    (a i : ℝ) • (EuclideanSpace.single i 1).ofLp
  funext j
  by_cases h : j = i
  · subst j
    simp [mulVec_diagonal]
  · simp [mulVec_diagonal, h]

private def logTime (r : ℝ) (hr : 1 ≤ r) : ℝ≥0 := ⟨Real.log r, Real.log_nonneg hr⟩

private theorem decay_logTime (r : ℝ) (hr : 1 ≤ r) : decay (logTime r hr) = r⁻¹ := by
  change Real.exp (-Real.log r) = r⁻¹
  rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans_le hr)]

private theorem log_nine : Real.log 9 = 2 * Real.log 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Nat.cast_two]

/-- The two-dimensional repeated generator, with rates one and two. -/
def repeatedGenerator : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i => ((i.val + 1 : ℕ) : ℝ)

theorem repeatedGenerator_psd : repeatedGenerator.PosSemidef :=
  Matrix.PosSemidef.diagonal fun _ => Nat.cast_nonneg _

/-- Repeating one generator reduces two-time moment matching to the first two moments
of a scalar, the decay over the sum of the durations. -/
theorem repeated_mixture_iff {K : Type*} [Fintype K] (w : K → ℝ) (t : K → ℝ≥0 × ℝ≥0) :
    (∑ k, w k • exactPair repeatedGenerator repeatedGenerator (t k)) =
        unitEulerPair repeatedGenerator repeatedGenerator ↔
      (∑ k, w k * (decay (t k).1 * decay (t k).2)) = 1 / 4 ∧
      (∑ k, w k * (decay (t k).1 * decay (t k).2) ^ 2) = 1 / 9 := by
  let u := EuclideanSpace.basisFun (Fin 2) ℝ
  let a := fun i : Fin 2 => i.val + 1
  rw [mixture_iff_mixed_moments repeatedGenerator_psd repeatedGenerator_psd u u a a
    (diagonal_eigen a) (diagonal_eigen a) w t]
  have hu (i j : Fin 2) : ⟪u i, u j⟫_ℝ = (if i = j then 1 else 0) :=
    orthonormal_iff_ite.mp u.orthonormal i j
  constructor
  · intro hm
    have e0 := hm 0 0 (by simp)
    have e1 := hm 1 1 (by simp)
    norm_num [a, moment, unitMoment, mul_pow] at e0 e1 ⊢
    exact ⟨e0, e1⟩
  · rintro ⟨h1, h2⟩ i j h
    have hij : j = i := by
      by_contra hne
      exact h (by simp [hu, hne])
    subst j
    fin_cases i <;> norm_num [a, moment, unitMoment, mul_pow] at h1 h2 ⊢ <;> assumption

/-- The shortest total window for two unit resolvents of `diag(1,2)`. The two attaining
atoms have total durations zero and `log(27/5)` and masses `7/88` and `81/88`. -/
theorem repeated_sharp_total_time (H : ℝ) :
    unitEulerPair repeatedGenerator repeatedGenerator ∈ totalTimeHull repeatedGenerator repeatedGenerator H ↔
      Real.log (27 / 5) ≤ H := by
  rw [mem_totalTimeHull_iff]
  constructor
  · rintro ⟨K, inst, w, t, hw, mass, ht, eq⟩
    obtain ⟨h1, h2⟩ := (repeated_mixture_iff w t).1 eq
    let x := fun k : K => decay (t k).1 * decay (t k).2
    have hx (k : K) : x k ≤ 1 := mul_le_one₀ (decay_le_one _) (Real.exp_pos _).le (decay_le_one _)
    have h := scalar_support_dual w x hw hx (fun k => total_time_le_iff.mp (ht k))
    change (∑ k, w k * x k) = 1 / 4 at h1
    change (∑ k, w k * x k ^ 2) = 1 / 9 at h2
    rw [mass, h1, h2] at h
    have h' : Real.exp (-H) ≤ (27 / 5 : ℝ)⁻¹ := by linarith
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by norm_num)] at h'
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h'
  · intro h
    let T := logTime (27 / 5) (by norm_num)
    let w : Fin 2 → ℝ := ![7 / 88, 81 / 88]
    let t : Fin 2 → ℝ≥0 × ℝ≥0 := ![(0, 0), (T, 0)]
    have hT : (T : ℝ) = Real.log (27 / 5) := rfl
    have base : decay T = 5 / 27 := by norm_num [T, decay_logTime]
    refine ⟨Fin 2, inferInstance, w, t, ?_, ?_, ?_, (repeated_mixture_iff w t).2 ?_⟩
    · intro k
      fin_cases k <;> norm_num [w]
    · norm_num [w, Fin.sum_univ_two]
    · intro k
      fin_cases k
      · simpa [t] using (T.coe_nonneg.trans (hT ▸ h))
      · simpa [t, hT] using h
    · norm_num [w, t, Fin.sum_univ_two, base, show decay 0 = 1 by simp [decay]]

/-- The exact coupled budget of the repeated generator is shorter than two single-step
windows of length `log 3`. -/
theorem repeated_time_lt_two_log_three : Real.log (27 / 5) < 2 * Real.log 3 := by
  rw [← log_nine]
  exact (Real.log_lt_log_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- The first generator in the fully coupled three-dimensional example. -/
def firstGenerator : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun i => (i.val : ℝ)

/-- The Householder reflection in the plane normal to `(1,1,1)`. -/
def reflection : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j then 1 / 3 else -(2 / 3)

/-- The second generator has the reflected eigenbasis. -/
def secondGenerator : Matrix (Fin 3) (Fin 3) ℝ := reflection * firstGenerator * reflectionᴴ

theorem firstGenerator_psd : firstGenerator.PosSemidef :=
  Matrix.PosSemidef.diagonal fun _ => Nat.cast_nonneg _

theorem firstGenerator_eigen (i : Fin 3) :
    firstGenerator.toEuclideanLin (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      (i.val : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ i :=
  diagonal_eigen Fin.val i

theorem secondGenerator_psd : secondGenerator.PosSemidef :=
  firstGenerator_psd.mul_mul_conjTranspose_same reflection

theorem reflection_orthogonal : reflectionᴴ * reflection = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [reflection, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Both generators have the same three distinct real spectral values. -/
theorem generator_spectra :
    spectrum ℝ firstGenerator = {0, 1, 2} ∧ spectrum ℝ secondGenerator = {0, 1, 2} := by
  have hf : spectrum ℝ firstGenerator = {0, 1, 2} := by
    rw [firstGenerator, spectrum_diagonal]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> norm_num
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
  let U : unitary (Matrix (Fin 3) (Fin 3) ℝ) :=
    ⟨reflection, Matrix.mem_unitaryGroup_iff'.mpr reflection_orthogonal⟩
  have hs : spectrum ℝ secondGenerator = spectrum ℝ firstGenerator :=
    Unitary.spectrum_star_right_conjugate (R := ℝ) (a := firstGenerator) (U := U)
  exact ⟨hf, hs.trans hf⟩

/-- The ordered example uses two different, noncommuting positive semidefinite matrices. -/
theorem generators_do_not_commute : ¬ Commute firstGenerator secondGenerator := by
  intro eq
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) eq.eq
  simp +decide [firstGenerator, secondGenerator, reflection, Matrix.mul_apply, diagonal_apply,
    Fin.sum_univ_three] at h
  norm_num at h

private def reflectedColumn (j : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => reflection i j

private theorem reflected_orthonormal : Orthonormal ℝ reflectedColumn := by
  rw [orthonormal_iff_ite]
  intro i j
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) reflection_orthogonal
  simpa [reflectedColumn, EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply,
    Matrix.one_apply, mul_comm] using h

/-- Columns of the rational reflection, bundled as an orthonormal basis. -/
def reflectedBasis : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (basisOfOrthonormalOfCardEqFinrank reflected_orthonormal (by simp)).toOrthonormalBasis
    (by simpa using reflected_orthonormal)

private theorem reflectedBasis_apply (j : Fin 3) : reflectedBasis j = reflectedColumn j := by
  simp [reflectedBasis]

theorem reflected_eigen (j : Fin 3) :
    secondGenerator.toEuclideanLin (reflectedBasis j) = (j.val : ℝ) • reflectedBasis j := by
  rw [reflectedBasis_apply]
  have intertwine : secondGenerator * reflection = reflection * firstGenerator := by
    rw [secondGenerator, Matrix.mul_assoc _ reflectionᴴ, reflection_orthogonal, Matrix.mul_one]
  apply WithLp.ofLp_injective 2
  funext i
  change (secondGenerator * reflection) i j = (j.val : ℝ) * reflection i j
  rw [intertwine, firstGenerator, Matrix.mul_diagonal, mul_comm]

/-- The signed overlap with output row `j` and input column `i`. -/
theorem reflected_overlap (j i : Fin 3) :
    ⟪reflectedBasis j, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ = reflection j i := by
  rw [EuclideanSpace.inner_basisFun_real, reflectedBasis_apply]
  change reflection i j = reflection j i
  simp [reflection, eq_comm]

/-- All nine overlaps are nonzero, so all nine mixed moments are identified. -/
theorem overlap_ne_zero (i j : Fin 3) :
    ⟪reflectedBasis j, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ ≠ 0 := by
  rw [reflected_overlap]
  unfold reflection
  split <;> norm_num

theorem reflected_mixture_iff {K : Type*} [Fintype K] (w : K → ℝ) (t : K → ℝ≥0 × ℝ≥0) :
    (∑ k, w k • exactPair firstGenerator secondGenerator (t k)) =
        unitEulerPair firstGenerator secondGenerator ↔
      ∀ i j : Fin 3, moment w (fun k => decay (t k).1) (fun k => decay (t k).2) i.val j.val =
        unitMoment i.val * unitMoment j.val := by
  rw [mixture_iff_mixed_moments firstGenerator_psd secondGenerator_psd
    (EuclideanSpace.basisFun (Fin 3) ℝ) reflectedBasis Fin.val Fin.val
    firstGenerator_eigen reflected_eigen w t]
  exact ⟨fun h i j => h i j (overlap_ne_zero i j), fun h i j _ => h i j⟩

/-- The product of the two endpoint rules for unit-step rates `0, 1, 2`.
Every atom uses at most `log 3` in each coordinate. -/
theorem unitQuadratic_product_rule :
    ∃ (w : Fin 2 × Fin 2 → ℝ) (t : Fin 2 × Fin 2 → ℝ≥0 × ℝ≥0),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
        (∀ k, ((t k).1 : ℝ) ≤ Real.log 3 ∧ ((t k).2 : ℝ) ≤ Real.log 3) ∧
        ∀ i j : Fin 3,
          moment w (fun k => decay (t k).1) (fun k => decay (t k).2) i.val j.val =
            unitMoment i.val * unitMoment j.val := by
  let T := logTime 3 (by norm_num)
  let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let n : Fin 2 → ℝ≥0 := ![0, T]
  have pick (i : Fin 2) : (n i : ℝ) ≤ Real.log 3 := by
    fin_cases i
    · exact Real.log_nonneg (by norm_num)
    · rfl
  have positive (i : Fin 2) : 0 ≤ p i := by fin_cases i <;> norm_num [p]
  have mass : ∑ i, p i = 1 := by norm_num [p, Fin.sum_univ_two]
  have m (i : Fin 3) : ∑ k, p k * decay (n k) ^ i.val = unitMoment i.val := by
    fin_cases i <;> norm_num [p, n, T, Fin.sum_univ_two, unitMoment, decay_logTime,
      show decay 0 = 1 by simp [decay]]
  let w := fun k : Fin 2 × Fin 2 => p k.1 * p k.2
  let t := fun k : Fin 2 × Fin 2 => (n k.1, n k.2)
  refine ⟨w, t, fun k => mul_nonneg (positive _) (positive _), ?_, fun k => ⟨pick k.1, pick k.2⟩, ?_⟩
  · simp [w, Fintype.sum_prod_type, ← Finset.mul_sum, mass]
  · intro i j
    rw [← m i, ← m j, Finset.sum_mul_sum, moment, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    dsimp [w, t]
    ring

/-- Every joint law producing the ordered Euler operator needs a total window of at least
`log 9`. The Cartesian product of the two endpoint rules attains that budget. -/
theorem reflected_sharp_total_time (H : ℝ) :
    unitEulerPair firstGenerator secondGenerator ∈ totalTimeHull firstGenerator secondGenerator H ↔
      Real.log 9 ≤ H := by
  rw [mem_totalTimeHull_iff]
  constructor
  · rintro ⟨K, inst, w, t, hw, _, ht, eq⟩
    exact log_nine_le_of_product_moments w t hw ht ((reflected_mixture_iff w t).1 eq)
  · intro h
    obtain ⟨w, t, hw, mass, support, rows⟩ := unitQuadratic_product_rule
    refine ⟨Fin 2 × Fin 2, inferInstance, w, t, hw, mass, fun k => ?_,
      (reflected_mixture_iff w t).2 rows⟩
    have total := add_le_add (support k).1 (support k).2
    rw [← two_mul, ← log_nine] at total
    exact total.trans h

/-- The sum of the two unit Euler durations is an insufficient total window for the
noncommuting example. -/
theorem reflected_mean_budget_fails :
    unitEulerPair firstGenerator secondGenerator ∉ totalTimeHull firstGenerator secondGenerator 2 := by
  rw [reflected_sharp_total_time, log_nine]
  linarith [Real.log_three_gt_d9]

/-- The two marginal operator identities can hold simultaneously on a common schedule
supported below total time two. Swapping the two outer nodes gives an anti-correlated
law with mixed first moment `1/6`, while the ordered Euler operator requires `1/4`. -/
theorem marginals_within_two_do_not_suffice :
    ∃ (w : Fin 3 → ℝ) (t : Fin 3 → ℝ≥0 × ℝ≥0),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧ (∀ k, ((t k).1 : ℝ) + (t k).2 ≤ 2) ∧
      (∑ k, w k • exactFlow firstGenerator (t k).1) = implicitEuler firstGenerator 1 ∧
      (∑ k, w k • exactFlow secondGenerator (t k).2) = implicitEuler secondGenerator 1 ∧
      moment w (fun k => decay (t k).1) (fun k => decay (t k).2) 1 1 = 1 / 6 ∧
      (∑ k, w k • exactPair firstGenerator secondGenerator (t k)) ≠
        unitEulerPair firstGenerator secondGenerator := by
  let w : Fin 3 → ℝ := ![25 / 54, 2 / 27, 25 / 54]
  let a : Fin 3 → ℝ≥0 := ![logTime 5 (by norm_num), logTime 2 (by norm_num),
    logTime (5 / 4) (by norm_num)]
  let b : Fin 3 → ℝ≥0 := ![logTime (5 / 4) (by norm_num), logTime 2 (by norm_num),
    logTime 5 (by norm_num)]
  let t := fun k : Fin 3 => (a k, b k)
  have hBudget : Real.log (25 / 4) < 2 := by
    rw [show (25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num, Real.log_pow, Nat.cast_two]
    have half : Real.log (5 / 2) < 1 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
    linarith
  have wrong : moment w (fun k => decay (t k).1) (fun k => decay (t k).2) 1 1 = 1 / 6 := by
    norm_num [moment, t, w, a, b, Fin.sum_univ_three, Matrix.cons_val_two, decay_logTime]
  refine ⟨w, t, ?_, ?_, ?_, ?_, ?_, wrong, ?_⟩
  · intro k
    fin_cases k <;> norm_num [w, Matrix.cons_val_two]
  · norm_num [w, Fin.sum_univ_three, Matrix.cons_val_two]
  · intro k
    apply le_trans _ hBudget.le
    apply total_time_le_iff.mpr
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    fin_cases k <;> norm_num [t, a, b, Matrix.cons_val_two, decay_logTime]
  · apply marginal_mixture_of_moments firstGenerator_psd (EuclideanSpace.basisFun (Fin 3) ℝ)
      Fin.val (diagonal_eigen Fin.val)
    intro i
    fin_cases i <;> norm_num [t, a, w, Fin.sum_univ_three, Matrix.cons_val_two, decay_logTime,
      unitMoment]
  · apply marginal_mixture_of_moments secondGenerator_psd reflectedBasis Fin.val reflected_eigen
    intro i
    fin_cases i <;> norm_num [t, b, w, Fin.sum_univ_three, Matrix.cons_val_two, decay_logTime,
      unitMoment]
  · intro eq
    have h := (reflected_mixture_iff w t).1 eq 1 1
    change moment w _ _ 1 1 = unitMoment 1 * unitMoment 1 at h
    rw [wrong] at h
    norm_num [unitMoment] at h

/-- info: 'Max.BackwardEulerCoupled.repeated_sharp_total_time' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms repeated_sharp_total_time

/-- info: 'Max.BackwardEulerCoupled.reflected_sharp_total_time' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflected_sharp_total_time

/-- info: 'Max.BackwardEulerCoupled.marginals_within_two_do_not_suffice' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms marginals_within_two_do_not_suffice

end
end Max.BackwardEulerCoupled
