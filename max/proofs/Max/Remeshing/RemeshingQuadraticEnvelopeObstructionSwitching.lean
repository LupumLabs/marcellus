import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

/-! # Infinitely many exposed return payoffs on one affine line

For the two-projector example the anchor return has diagonal entries
`a = 9/25` and `b = 16/25`. On the single line `(u,v,λ) = (-1/100,t/100,1)`,
each positive power is the unique maximizer throughout an explicit open
interval. The quadratic terms are retained in this comparison.
-/

namespace Max.RemeshingQuadraticEnvelopeObstruction

open Polynomial
open scoped Polynomial

set_option autoImplicit false

noncomputable def a : ℝ := 9 / 25
noncomputable def b : ℝ := 16 / 25

/-- Terminal payoff after `n` complete returns to the anchor. -/
noncomputable def payoff (n : ℕ) (u v lam : ℝ) : ℝ :=
  (a ^ n * u) ^ 2 + (b ^ n * v) ^ 2 + 2 * lam * (a ^ n * u + b ^ n * v)

/-- The exact supremum over all powers, including the empty word. -/
noncomputable def powerValue (u v lam : ℝ) : ℝ := ⨆ n : ℕ, payoff n u v lam

/-- Threshold where the linear parts of adjacent return payoffs agree. -/
noncomputable def threshold (n : ℕ) : ℝ := (16 / 9) * (9 / 16 : ℝ) ^ n

private theorem threshold_pos (n : ℕ) : 0 < threshold n := by
  unfold threshold
  positivity

private theorem threshold_succ (n : ℕ) : threshold (n + 1) = threshold n * (9 / 16) := by
  unfold threshold
  rw [pow_succ, mul_assoc]

theorem threshold_strictAnti : StrictAnti threshold := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [threshold_succ]
  linarith [threshold_pos n]

/-- The intervals for unique exposure of the full payoffs are nonempty. -/
theorem exposure_interval_nonempty (n : ℕ) : threshold (n + 1) < (3 / 4) * threshold n := by
  rw [threshold_succ]
  linarith [threshold_pos n]

private theorem threshold_mul (k : ℕ) : threshold k * b ^ k = (16 / 9) * a ^ k := by
  rw [threshold, mul_assoc, ← mul_pow]
  norm_num [a, b]

private theorem slice_difference (k : ℕ) (t : ℝ) :
    10000 * (payoff k (-1/100) (t/100) 1 - payoff (k + 1) (-1/100) (t/100) 1) =
      (1 - a ^ 2) * (a ^ k) ^ 2 + (1 - b ^ 2) * (t * b ^ k) ^ 2 +
        200 * ((1 - b) * (t * b ^ k) - (1 - a) * a ^ k) := by
  unfold payoff
  rw [pow_succ a, pow_succ b]
  ring

private theorem increase_estimate {A T : ℝ} (hA : 0 < A) (hA' : A ≤ 1)
    (hT : 0 ≤ T) (hT' : T ≤ (4 / 3) * A) :
    (1 - a ^ 2) * A ^ 2 + (1 - b ^ 2) * T ^ 2 +
      200 * ((1 - b) * T - (1 - a) * A) < 0 := by
  have ha₂ : A ^ 2 ≤ A := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hA')]
  have ht₂ : T ^ 2 ≤ 2 * T := by
    have ht : T ≤ 2 := by linarith
    nlinarith [mul_nonneg hT (sub_nonneg.mpr ht)]
  norm_num [a, b]
  linarith

private theorem before_max {t : ℝ} (k : ℕ) (ht : 0 < t) (hk : t < (3 / 4) * threshold k) :
    payoff k (-1/100) (t/100) 1 < payoff (k + 1) (-1/100) (t/100) 1 := by
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b ^ k := pow_pos (by norm_num [b]) _
  have bound := mul_lt_mul_of_pos_right hk hb
  rw [mul_assoc, threshold_mul] at bound
  have est := increase_estimate (pow_pos ha k) (pow_le_one₀ ha.le (by norm_num [a]))
    (mul_nonneg ht.le hb.le) (by linarith : t * b ^ k ≤ (4 / 3) * a ^ k)
  linarith [slice_difference k t]

private theorem after_max {t : ℝ} (k : ℕ) (hk : threshold k < t) :
    payoff (k + 1) (-1/100) (t/100) 1 < payoff k (-1/100) (t/100) 1 := by
  have bound := mul_lt_mul_of_pos_right hk (pow_pos (by norm_num [b] : 0 < b) k)
  rw [threshold_mul] at bound
  have linear : 0 < (1 - b) * (t * b ^ k) - (1 - a) * a ^ k := by
    norm_num [a, b] at bound ⊢
    linarith
  have h₁ := mul_nonneg (by norm_num [a] : 0 ≤ 1 - a ^ 2) (sq_nonneg (a ^ k))
  have h₂ := mul_nonneg (by norm_num [b] : 0 ≤ 1 - b ^ 2) (sq_nonneg (t * b ^ k))
  linarith [slice_difference k t]

private theorem strict_chain {E : Type*} [Preorder E] {f : ℕ → E} {i j : ℕ}
    (h : i < j) (step : ∀ k, i ≤ k → k < j → f k < f (k + 1)) : f i < f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst j
      exact step i le_rfl (Nat.lt_succ_self _)
    · have hj : i < j := by omega
      exact (ih hj (fun k hi hk => step k hi (by omega))).trans (step j hj.le (by omega))

/-- Every positive return power is strictly exposed on an open interval of
one fixed affine line of initial states at multiplier one. -/
theorem unique_exposed_payoff (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (threshold (n + 1)) ((3 / 4) * threshold n)) (k : ℕ) (hk : k ≠ n + 1) :
    payoff k (-1/100) (t/100) 1 < payoff (n + 1) (-1/100) (t/100) 1 := by
  rcases lt_or_gt_of_ne hk with h | h
  · apply strict_chain (f := fun j => payoff j (-1/100) (t/100) 1) h
    intro j _ hj
    apply before_max j ((threshold_pos _).trans ht.1)
    exact ht.2.trans_le (mul_le_mul_of_nonneg_left
      (threshold_strictAnti.antitone (by omega : j ≤ n)) (by norm_num))
  · apply strict_chain (E := ℝᵒᵈ) (f := fun j => payoff j (-1/100) (t/100) 1) h
    intro j hj _
    exact after_max j ((threshold_strictAnti.antitone hj).trans_lt ht.1)

theorem powerValue_on_interval (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (threshold (n + 1)) ((3 / 4) * threshold n)) :
    powerValue (-1/100) (t/100) 1 = payoff (n + 1) (-1/100) (t/100) 1 := by
  have upper (k : ℕ) : payoff k (-1/100) (t/100) 1 ≤ payoff (n + 1) (-1/100) (t/100) 1 := by
    rcases eq_or_ne k (n+1) with rfl | h
    · rfl
    · exact (unique_exposed_payoff n ht k h).le
  exact le_antisymm (ciSup_le upper)
    (le_ciSup (f := fun k => payoff k (-1/100) (t/100) 1)
      ⟨_, by rintro _ ⟨k, rfl⟩; exact upper k⟩ (n+1))

/-- The payoff polynomial on the line with parameter `t`. -/
noncomputable def branch (n : ℕ) : ℝ[X] :=
  C ((a ^ n / 100) ^ 2 - a ^ n / 50) + C (b ^ n / 50) * X + C ((b ^ n / 100) ^ 2) * X ^ 2

theorem branch_eval (n : ℕ) (t : ℝ) : (branch n).eval t = payoff n (-1/100) (t/100) 1 := by
  simp [branch, payoff]
  ring

theorem branch_injective : Function.Injective branch := by
  intro i j h
  have h₁ := congrArg (fun p : ℝ[X] => p.coeff 1) h
  simp only [branch, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] at h₁
  norm_num at h₁
  exact (pow_right_strictAnti₀ (by norm_num [b] : 0 < b) (by norm_num [b] : b < 1)).injective
    (by linarith)

/-- The exact value on the line satisfies no nonzero bivariate polynomial
identity. Each exposed interval forces a different polynomial root in `ℝ[t]`. -/
theorem polynomial_relation_eq_zero (P : (ℝ[X])[X])
    (identity : ∀ t : ℝ, P.eval₂ (evalRingHom t) (powerValue (-1/100) (t/100) 1) = 0) :
    P = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinj : Function.Injective (fun n : ℕ => branch (n+1)) :=
    fun _ _ he => Nat.succ.inj (branch_injective he)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.Ioo_infinite (exposure_interval_nonempty n)).mono
  intro t ht
  have hz := identity t
  rw [powerValue_on_interval n ht, ← branch_eval] at hz
  change evalRingHom t (P.eval (branch (n+1))) = 0
  rw [← Polynomial.eval₂_hom]
  exact hz

/-- Even assigning an arbitrary polynomial to each of finitely many regions of
the line cannot describe the exact value. No regularity of the regions is needed. -/
theorem no_finite_polynomial_cover {I : Type*} [Fintype I] (pieces : I → ℝ[X]) :
    ¬ ∀ t : ℝ, ∃ i, powerValue (-1/100) (t/100) 1 = (pieces i).eval t := by
  classical
  intro cover
  let P : (ℝ[X])[X] := ∏ i, (X - C (pieces i))
  have nonzero : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero (pieces i)
  apply nonzero
  apply polynomial_relation_eq_zero
  intro t
  obtain ⟨i, hi⟩ := cover t
  dsimp only [P]
  rw [Polynomial.eval₂_finsetProd]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi]

/-! Axiom audits for the infinite comparison and the polynomial obstruction. -/

/-- info: 'Max.RemeshingQuadraticEnvelopeObstruction.unique_exposed_payoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unique_exposed_payoff

/-- info: 'Max.RemeshingQuadraticEnvelopeObstruction.polynomial_relation_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polynomial_relation_eq_zero

end Max.RemeshingQuadraticEnvelopeObstruction
