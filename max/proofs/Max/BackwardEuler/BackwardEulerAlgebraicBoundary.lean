import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! # The algebraic support at the five-moment Euler cutoff

The polynomial `(X - C cutoff) * quadratic ^ 2` exposes the boundary at
`cutoff = 4/21`. Its mean follows from the normalized moment table through
degree five, so each atom with positive mass lies at a zero of the polynomial.
-/

namespace Max.BackwardEulerAlgebraicBoundary

open Polynomial
open scoped BigOperators

set_option autoImplicit false
noncomputable section

/-- The lower endpoint of the boundary support. -/
def cutoff : ℚ := 4 / 21

/-- The contact polynomial for the two interior nodes. -/
def quadratic : Polynomial ℚ := C 7245 * X ^ 2 - C 10716 * X + C 3760

/-- The normalized Euler moment table for spacing `17/30`. -/
def moment (k : ℕ) : ℚ := 30 / (30 + 17 * (k : ℚ))

/-- An exact finite law with the cutoff and the six moments of degrees zero through five. -/
structure Law {ι : Type*} [Fintype ι] (node mass : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ mass i
  support : ∀ i, (cutoff : ℝ) ≤ node i ∧ node i ≤ 1
  moments : ∀ k : Fin 6, ∑ i, mass i * (node i) ^ k.val = (moment k.val : ℝ)

theorem quadratic_eval (x : ℝ) :
    aeval x quadratic = 7245 * x ^ 2 - 10716 * x + 3760 := by
  norm_num [quadratic]

/-- The nonnegative test whose zeros contain the boundary law's positive-mass nodes. -/
def exposingPolynomial : Polynomial ℚ := (X - C cutoff) * quadratic ^ 2

private theorem exposing_eval (x : ℝ) :
    aeval x exposingPolynomial = (x - (cutoff : ℝ)) * (aeval x quadratic) ^ 2 := by
  simp [exposingPolynomial, show algebraMap ℚ ℝ cutoff = (cutoff : ℝ) from rfl]

private theorem exposing_eval_nonneg {x : ℝ} (hx : (cutoff : ℝ) ≤ x) :
    0 ≤ aeval x exposingPolynomial := by
  rw [exposing_eval]
  exact mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)

private theorem exposing_eval_eq_zero {x : ℝ} :
    aeval x exposingPolynomial = 0 ↔ x = (cutoff : ℝ) ∨ aeval x quadratic = 0 := by
  rw [exposing_eval, mul_eq_zero, sub_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0)]

private def polynomialMoment (p : Polynomial ℝ) : ℝ :=
  ∑ k : Fin 6, p.coeff k.val * (moment k.val : ℝ)

private theorem eval_eq_sum_powers {p : Polynomial ℝ} (hp : p.natDegree < 6) (x : ℝ) :
    p.eval x = ∑ k : Fin 6, p.coeff k.val * x ^ k.val := by
  rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * x ^ k)]
  exact eval_eq_sum_range' hp x

private theorem quadratic_degree_le : quadratic.natDegree ≤ 2 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) (by simp))

private theorem exposing_degree :
    (exposingPolynomial.map (algebraMap ℚ ℝ)).natDegree < 6 := by
  apply natDegree_map_le.trans_lt
  refine lt_of_le_of_lt (natDegree_mul_le.trans ?_) (by decide : 5 < 6)
  rw [natDegree_X_sub_C]
  have hsquare : (quadratic ^ 2).natDegree ≤ 4 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left 2 quadratic_degree_le)
  exact Nat.add_le_add_left hsquare 1

private theorem coeff_mul_range {R : Type*} [Semiring R] (p q : Polynomial R) (n : ℕ) :
    (p * q).coeff n = ∑ i ∈ Finset.range n.succ, p.coeff i * q.coeff (n - i) :=
  (coeff_mul p q n).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) n)

private theorem rat_algebraMap (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl

private theorem quadratic_coeff (n : ℕ) : quadratic.coeff n =
    (if n = 2 then 7245 else 0) - (if n = 1 then 10716 else 0) +
      if n = 0 then 3760 else 0 := by
  simp only [quadratic, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]

private theorem exposing_moment :
    polynomialMoment (exposingPolynomial.map (algebraMap ℚ ℝ)) = 0 := by
  have h : (∑ k : Fin 6, exposingPolynomial.coeff k.val * moment k.val) = 0 := by
    simp only [exposingPolynomial, sub_mul, coeff_sub, coeff_C_mul, pow_two quadratic]
    norm_num [Fin.sum_univ_succ, coeff_X_mul_zero, coeff_X_mul, coeff_mul_range,
      Finset.sum_range_succ, quadratic_coeff, coeff_X, cutoff, moment]
  simpa only [polynomialMoment, coeff_map, map_sum, map_mul, map_zero, rat_algebraMap] using
    congrArg (algebraMap ℚ ℝ) h

private theorem quadratic_mapped_degree : (quadratic.map (algebraMap ℚ ℝ)).natDegree < 6 :=
  natDegree_map_le.trans_lt (quadratic_degree_le.trans_lt (by decide))

private theorem quadratic_moment :
    polynomialMoment (quadratic.map (algebraMap ℚ ℝ)) = 10115 / 32 := by
  simp only [polynomialMoment, coeff_map, rat_algebraMap]
  norm_num [Fin.sum_univ_succ, quadratic_coeff, moment]

private theorem discriminant_square : (Real.sqrt 5867856) ^ 2 = 5867856 :=
  Real.sq_sqrt (by norm_num)

unseal Nat.sqrt.iter in
private theorem discriminant_sqrt_irrational : Irrational (Real.sqrt 5867856) := by
  decide +kernel

/-- The quadratic's discriminant is an integer nonsquare, so each real root is irrational. -/
theorem irrational_of_quadratic_root {x : ℝ} (hx : aeval x quadratic = 0) :
    Irrational x := by
  rw [quadratic_eval] at hx
  have square : (14490 * x - 10716) ^ 2 = (Real.sqrt 5867856) ^ 2 := by
    rw [discriminant_square]
    linear_combination 28980 * hx
  rintro ⟨a, rfl⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with eq | eq
  · exact discriminant_sqrt_irrational ⟨14490 * a - 10716, by push_cast; exact eq⟩
  · exact discriminant_sqrt_irrational ⟨10716 - 14490 * a, by
      push_cast
      linarith only [eq]⟩

/-- The two quadratic roots have disjoint rational isolating intervals. -/
theorem quadratic_root_brackets :
    (∃ x : ℝ, x ∈ Set.Ioo (1 / 2) (2 / 3) ∧ aeval x quadratic = 0) ∧
      (∃ x : ℝ, x ∈ Set.Ioo (4 / 5) 1 ∧ aeval x quadratic = 0) := by
  have lower : (2400 : ℝ) < Real.sqrt 5867856 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have upper : Real.sqrt 5867856 < 2500 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨⟨(10716 - Real.sqrt 5867856) / 14490, ⟨?_, ?_⟩, ?_⟩,
    ⟨(10716 + Real.sqrt 5867856) / 14490, ⟨?_, ?_⟩, ?_⟩⟩
  · linarith only [upper]
  · linarith only [lower]
  · rw [quadratic_eval]
    linear_combination (1 / 28980 : ℝ) * discriminant_square
  · linarith only [lower]
  · linarith only [upper]
  · rw [quadratic_eval]
    linear_combination (1 / 28980 : ℝ) * discriminant_square

private theorem quadratic_factor {r : ℝ} (hr : aeval r quadratic = 0) (x : ℝ) :
    aeval x quadratic = 7245 * (x - r) * (x - (10716 / 7245 - r)) := by
  rw [quadratic_eval] at hr ⊢
  linear_combination hr

private theorem root_eq_or_other {r x : ℝ} (hr : aeval r quadratic = 0)
    (hx : aeval x quadratic = 0) : x = r ∨ x = 10716 / 7245 - r := by
  rw [quadratic_factor hr, mul_assoc, mul_eq_zero, or_iff_right (by norm_num : (7245 : ℝ) ≠ 0),
    mul_eq_zero, sub_eq_zero, sub_eq_zero] at hx
  exact hx

private def separatingPolynomial (s : ℝ) : Polynomial ℝ :=
  (X - C (cutoff : ℝ)) * (X - C s) ^ 2

private theorem separating_degree (s : ℝ) : (separatingPolynomial s).natDegree < 6 := by
  apply natDegree_mul_le.trans_lt
  rw [natDegree_X_sub_C]
  have hsquare : ((X - C s) ^ 2).natDegree ≤ 2 := by
    apply natDegree_pow_le.trans
    rw [natDegree_X_sub_C]
  exact (Nat.add_le_add_left hsquare 1).trans_lt (by decide)

private theorem separating_moment_pos (s : ℝ) : 0 < polynomialMoment (separatingPolynomial s) := by
  let q : ℝ := (cutoff : ℝ)
  have expansion : separatingPolynomial s =
      C (-(q * s ^ 2)) + C (s ^ 2 + 2 * q * s) * X - C (2 * s + q) * X ^ 2 + X ^ 3 := by
    change (X - C q) * (X - C s) ^ 2 = _
    simp only [map_neg, map_mul, map_pow, map_add, map_ofNat]
    ring
  have completedSquare : polynomialMoment (separatingPolynomial s) =
      (442 / 987) * (s - 645 / 832) ^ 2 + 2824975 / 236500992 := by
    rw [expansion]
    simp only [polynomialMoment, coeff_sub, coeff_add,
      coeff_C_mul_X, coeff_C_mul_X_pow, coeff_X_pow, coeff_C]
    norm_num [q, cutoff, moment, Fin.sum_univ_succ]
    ring
  rw [completedSquare]
  positivity

private theorem separating_eval_zero {r x : ℝ} (hr : aeval r quadratic = 0)
    (hx : x = (cutoff : ℝ) ∨ aeval x quadratic = 0) (hne : x ≠ r) :
    (separatingPolynomial (10716 / 7245 - r)).eval x = 0 := by
  rcases hx with rfl | hx
  · simp [separatingPolynomial]
  · rw [(root_eq_or_other hr hx).resolve_left hne]
    simp [separatingPolynomial]

section Finite

variable {ι : Type*} [Fintype ι] {node mass : ι → ℝ}

/-- Degree zero gives the total mass. -/
theorem Law.mass_eq_one (law : Law node mass) : ∑ i, mass i = 1 := by
  simpa [moment] using law.moments 0

private theorem Law.polynomial_mean (law : Law node mass) {p : Polynomial ℝ}
    (hp : p.natDegree < 6) :
    ∑ i, mass i * p.eval (node i) = polynomialMoment p := by
  simp_rw [eval_eq_sum_powers hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold polynomialMoment
  apply Finset.sum_congr rfl
  intro k _
  rw [← law.moments k, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Every positive-mass atom lies at the cutoff or at a root of the interior quadratic. -/
theorem Law.positive_support (law : Law node mass) {i : ι} (hi : 0 < mass i) :
    node i = (cutoff : ℝ) ∨ aeval (node i) quadratic = 0 := by
  have mean : ∑ j, mass j * aeval (node j) exposingPolynomial = 0 := by
    simpa only [eval_map, ← aeval_def, exposing_moment] using law.polynomial_mean exposing_degree
  have vanish := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (law.nonneg j) (exposing_eval_nonneg (law.support j).1)).mp
    mean i (Finset.mem_univ i)
  exact exposing_eval_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_left hi.ne')

/-- Every exact law has positive mass at the lower endpoint. -/
theorem Law.cutoff_used (law : Law node mass) : ∃ i, 0 < mass i ∧ node i = (cutoff : ℝ) := by
  by_contra! missing
  have vanish (i : ι) : mass i * aeval (node i) quadratic = 0 := by
    rcases (law.nonneg i).eq_or_lt with zero | pos
    · simp [← zero]
    · rw [(law.positive_support pos).resolve_left (missing i pos), mul_zero]
  have mean := law.polynomial_mean quadratic_mapped_degree
  simp only [eval_map, ← aeval_def, vanish, Finset.sum_const_zero, quadratic_moment] at mean
  norm_num at mean

/-- The support lower bound of any such law is at most `cutoff`. -/
theorem Law.cutoff_maximal (law : Law node mass) {c : ℝ}
    (hc : ∀ i, 0 < mass i → c ≤ node i) : c ≤ (cutoff : ℝ) := by
  obtain ⟨i, hi, hq⟩ := law.cutoff_used
  simpa only [hq] using hc i hi

/-- Every exact law assigns positive mass to each root of the quadratic. -/
theorem Law.root_used (law : Law node mass) {r : ℝ} (hr : aeval r quadratic = 0) :
    ∃ i, 0 < mass i ∧ node i = r := by
  by_contra! missing
  let s := 10716 / 7245 - r
  have vanish (i : ι) : mass i * (separatingPolynomial s).eval (node i) = 0 := by
    rcases (law.nonneg i).eq_or_lt with zero | pos
    · simp [← zero]
    · rw [separating_eval_zero hr (law.positive_support pos) (missing i pos), mul_zero]
  have mean := law.polynomial_mean (separating_degree s)
  simp only [vanish, Finset.sum_const_zero] at mean
  exact (separating_moment_pos s).ne' mean.symm

/-- The two isolating intervals each contain a positive-mass irrational atom. -/
theorem Law.irrational_nodes (law : Law node mass) :
    (∃ i, 0 < mass i ∧ node i ∈ Set.Ioo (1 / 2) (2 / 3) ∧ Irrational (node i)) ∧
      (∃ i, 0 < mass i ∧ node i ∈ Set.Ioo (4 / 5) 1 ∧ Irrational (node i)) := by
  obtain ⟨⟨a, ha, hrootA⟩, ⟨b, hb, hrootB⟩⟩ := quadratic_root_brackets
  obtain ⟨i, hi, heqA⟩ := law.root_used hrootA
  obtain ⟨j, hj, heqB⟩ := law.root_used hrootB
  exact ⟨⟨i, hi, heqA ▸ ha, heqA ▸ irrational_of_quadratic_root hrootA⟩,
    ⟨j, hj, heqB ▸ hb, heqB ▸ irrational_of_quadratic_root hrootB⟩⟩

end Finite

section Probability

open MeasureTheory

/-- The support and moment constraints on a Borel probability law. -/
structure ProbabilityLaw (μ : Measure ℝ) : Prop where
  support : ∀ᵐ x ∂μ, x ∈ Set.Icc (cutoff : ℝ) 1
  moments : ∀ k : Fin 6, (∫ x, x ^ k.val ∂μ) = (moment k.val : ℝ)

private theorem ae_ne_of_mass_zero {μ : Measure ℝ} {r : ℝ} (h : μ {r} = 0) :
    ∀ᵐ x ∂μ, x ≠ r := by
  rw [ae_iff]
  simpa using h

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem ProbabilityLaw.integrable_power (law : ProbabilityLaw μ) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) μ := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards [law.support] with x hx
  have hx0 : 0 ≤ x := (show (0 : ℝ) ≤ (cutoff : ℝ) by norm_num [cutoff]).trans hx.1
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 k)]
  exact pow_le_one₀ hx0 hx.2

private theorem ProbabilityLaw.integrable_polynomial (law : ProbabilityLaw μ)
    {p : Polynomial ℝ} (hp : p.natDegree < 6) :
    Integrable (fun x => p.eval x) μ := by
  simp_rw [eval_eq_sum_powers hp]
  exact integrable_finsetSum _ (fun k _ => (law.integrable_power k.val).const_mul _)

private theorem ProbabilityLaw.polynomial_mean (law : ProbabilityLaw μ)
    {p : Polynomial ℝ} (hp : p.natDegree < 6) :
    (∫ x, p.eval x ∂μ) = polynomialMoment p := by
  simp_rw [eval_eq_sum_powers hp]
  rw [integral_finsetSum _ (fun k _ => (law.integrable_power k.val).const_mul _)]
  simp only [polynomialMoment, integral_const_mul, law.moments]

/-- A probability law is concentrated on the cutoff and the two roots. -/
theorem ProbabilityLaw.ae_support (law : ProbabilityLaw μ) :
    ∀ᵐ x ∂μ, x = (cutoff : ℝ) ∨ aeval x quadratic = 0 := by
  have integrable : Integrable (fun x => aeval x exposingPolynomial) μ := by
    simpa only [eval_map, ← aeval_def] using law.integrable_polynomial exposing_degree
  have nonneg : 0 ≤ᵐ[μ] (fun x => aeval x exposingPolynomial) := by
    filter_upwards [law.support] with x hx
    exact exposing_eval_nonneg hx.1
  have mean : (∫ x, aeval x exposingPolynomial ∂μ) = 0 := by
    simpa only [eval_map, ← aeval_def, exposing_moment] using law.polynomial_mean exposing_degree
  have vanish := (integral_eq_zero_iff_of_nonneg_ae nonneg integrable).mp mean
  filter_upwards [vanish] with x hx
  exact exposing_eval_eq_zero.mp hx

/-- Every such probability law has a positive atom at the cutoff. -/
theorem ProbabilityLaw.cutoff_mass_pos (law : ProbabilityLaw μ) : 0 < μ {(cutoff : ℝ)} := by
  by_contra! missing
  have avoid := ae_ne_of_mass_zero (le_antisymm missing zero_le)
  have vanish : (fun x => aeval x quadratic) =ᵐ[μ] (0 : ℝ → ℝ) := by
    filter_upwards [law.ae_support, avoid] with x hx hne
    exact hx.resolve_left hne
  have mean := law.polynomial_mean quadratic_mapped_degree
  simp only [eval_map, ← aeval_def, integral_congr_ae vanish, Pi.zero_apply,
    integral_zero, quadratic_moment] at mean
  norm_num at mean

/-- The lower support bound of any such probability law is at most `cutoff`. -/
theorem ProbabilityLaw.cutoff_maximal (law : ProbabilityLaw μ) {c : ℝ}
    (hc : ∀ᵐ x ∂μ, c ≤ x) : c ≤ (cutoff : ℝ) := by
  by_contra! strict
  apply law.cutoff_mass_pos.ne'
  refine measure_mono_null ?_ (ae_iff.mp hc)
  intro x hx hcx
  exact strict.not_ge (Set.mem_singleton_iff.mp hx ▸ hcx)

/-- Every such probability law has a positive atom at each quadratic root. -/
theorem ProbabilityLaw.root_mass_pos (law : ProbabilityLaw μ) {r : ℝ}
    (hr : aeval r quadratic = 0) : 0 < μ {r} := by
  by_contra! missing
  let s := 10716 / 7245 - r
  have avoid := ae_ne_of_mass_zero (le_antisymm missing zero_le)
  have vanish : (fun x => (separatingPolynomial s).eval x) =ᵐ[μ] (0 : ℝ → ℝ) := by
    filter_upwards [law.ae_support, avoid] with x hx hne
    exact separating_eval_zero hr hx hne
  have mean := law.polynomial_mean (separating_degree s)
  simp only [integral_congr_ae vanish, Pi.zero_apply, integral_zero] at mean
  exact (separating_moment_pos s).ne' mean.symm

/-- The two isolating intervals each contain a positive irrational atom of the measure. -/
theorem ProbabilityLaw.irrational_atoms (law : ProbabilityLaw μ) :
    (∃ x ∈ Set.Ioo (1 / 2) (2 / 3), 0 < μ {x} ∧ Irrational x) ∧
      (∃ x ∈ Set.Ioo (4 / 5) 1, 0 < μ {x} ∧ Irrational x) := by
  obtain ⟨⟨a, ha, hrootA⟩, ⟨b, hb, hrootB⟩⟩ := quadratic_root_brackets
  exact ⟨⟨a, ha, law.root_mass_pos hrootA, irrational_of_quadratic_root hrootA⟩,
    ⟨b, hb, law.root_mass_pos hrootB, irrational_of_quadratic_root hrootB⟩⟩

end Probability

/-- info: 'Max.BackwardEulerAlgebraicBoundary.quadratic_root_brackets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_root_brackets

/-- info: 'Max.BackwardEulerAlgebraicBoundary.irrational_of_quadratic_root' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms irrational_of_quadratic_root

/-- info: 'Max.BackwardEulerAlgebraicBoundary.Law.positive_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Law.positive_support

/-- info: 'Max.BackwardEulerAlgebraicBoundary.Law.cutoff_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Law.cutoff_maximal

/-- info: 'Max.BackwardEulerAlgebraicBoundary.Law.root_used' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Law.root_used

/-- info: 'Max.BackwardEulerAlgebraicBoundary.Law.irrational_nodes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Law.irrational_nodes

/-- info: 'Max.BackwardEulerAlgebraicBoundary.ProbabilityLaw.ae_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityLaw.ae_support

/-- info: 'Max.BackwardEulerAlgebraicBoundary.ProbabilityLaw.cutoff_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityLaw.cutoff_maximal

/-- info: 'Max.BackwardEulerAlgebraicBoundary.ProbabilityLaw.root_mass_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityLaw.root_mass_pos

/-- info: 'Max.BackwardEulerAlgebraicBoundary.ProbabilityLaw.irrational_atoms' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityLaw.irrational_atoms

end

end Max.BackwardEulerAlgebraicBoundary
