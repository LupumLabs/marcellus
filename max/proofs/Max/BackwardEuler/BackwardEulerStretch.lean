import Max.BackwardEuler.BackwardEulerExactFitRigidity

/-! # Singleton precision for the stretched cubic Euler moments -/

namespace Max.BackwardEulerStretch

open Max.BackwardEulerMomentAnchors
open Max.BackwardEulerMomentEnclosure
open scoped BigOperators

set_option autoImplicit false

/-- The original cubic degrees dilated together by a power of two. -/
def degrees (q : ℕ) : Fin 3 → ℕ := ![2 ^ q, 2 ^ q * 2, 2 ^ q * 3]

/-- The Euler scale is dilated reciprocally, leaving the moments fixed. -/
def target : Fin 3 → ℚ := ![11 / 18, 11 / 25, 11 / 32]

theorem target_eq_euler (q : ℕ) (i : Fin 3) :
    target i = (1 + (7 / (11 * (2 : ℚ) ^ q)) * (degrees q i : ℚ))⁻¹ := by
  have ht : (2 : ℚ) ^ q ≠ 0 := by positivity
  fin_cases i <;> simp [degrees, target] <;> field_simp <;> ring

private theorem cube_moments {n q : ℕ} {b : ℚ} {c : Certificate n 3} {t : NodeTable n b}
    (law : c.ExactLaw t (degrees q) target) :
    ∀ i : Fin 3, (∑ k, c.mass t (degrees q) target k * (t.node k ^ (2 ^ q)) ^ (i.val + 1)) =
      target i := by
  intro i
  have degree_eq : degrees q i = 2 ^ q * (i.val + 1) := by fin_cases i <;> simp [degrees]
  simpa only [degree_eq, pow_mul] using law.moments i

private theorem moment_differences {ι : Type*} [Fintype ι] (z w : ι → ℚ)
    (first : ∑ k, w k * z k = 11 / 18)
    (second : ∑ k, w k * z k ^ 2 = 11 / 25)
    (third : ∑ k, w k * z k ^ 3 = 11 / 32) :
    (∑ k, w k * z k * (1 - z k)) = 77 / 450 ∧
    (∑ k, w k * z k * (1 - z k) * (9 / 16 - z k)) = 0 := by
  constructor
  · calc
      _ = (∑ k, w k * z k) - ∑ k, w k * z k ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [first, second]; norm_num
  · calc
      _ = (9 / 16) * ((∑ k, w k * z k) - ∑ k, w k * z k ^ 2) -
          ((∑ k, w k * z k ^ 2) - ∑ k, w k * z k ^ 3) := by
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [first, second, third]; norm_num

/-- The first two adjacent moment differences force an effective node of
size at least `9/16` strictly below one. The unit node has zero weight in
the difference identity. -/
theorem exists_nonunit_large_of_moments {n q : ℕ} {b : ℚ} {t : NodeTable n b}
    {w : Fin n → ℚ} (mass_nonneg : ∀ k, 0 ≤ w k)
    (first : ∑ k, w k * t.node k ^ (2 ^ q) = 11 / 18)
    (second : ∑ k, w k * (t.node k ^ (2 ^ q)) ^ 2 = 11 / 25)
    (third : ∑ k, w k * (t.node k ^ (2 ^ q)) ^ 3 = 11 / 32) :
    ∃ k, t.node k < 1 ∧ (9 / 16 : ℚ) ≤ t.node k ^ (2 ^ q) := by
  let z (k : Fin n) := t.node k ^ (2 ^ q)
  let weight (k : Fin n) := w k * z k * (1 - z k)
  have zNonneg (k : Fin n) : 0 ≤ z k := pow_nonneg (t.node_nonneg k) _
  have zLeOne (k : Fin n) : z k ≤ 1 :=
    pow_le_one₀ (t.node_nonneg k) (t.node_le_one k)
  have weightNonneg (k : Fin n) : 0 ≤ weight k :=
    mul_nonneg (mul_nonneg (mass_nonneg k) (zNonneg k)) (sub_nonneg.mpr (zLeOne k))
  obtain ⟨total, balanced⟩ := moment_differences z w first second third
  change ∑ k, weight k = _ at total
  change ∑ k, weight k * (9 / 16 - z k) = 0 at balanced
  by_contra! below
  have nonneg (k : Fin n) : 0 ≤ weight k * (9 / 16 - z k) := by
    rcases (t.node_le_one k).eq_or_lt with one | lt
    · have hz : z k = 1 := by simp [z, one]
      simp [weight, hz]
    · exact mul_nonneg (weightNonneg k) (sub_nonneg.mpr (below k lt).le)
  have sumPos : 0 < ∑ k, weight k := by rw [total]; norm_num
  obtain ⟨k, _, positive⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun k _ => weightNonneg k)).mp sumPos
  have nodeLt : t.node k < 1 := by
    rcases (t.node_le_one k).eq_or_lt with one | lt
    · simp [weight, z, one] at positive
    · exact lt
  have positiveSum := Finset.sum_pos' (fun j _ => nonneg j)
    ⟨k, Finset.mem_univ _, mul_pos positive (sub_pos.mpr (below k nodeLt))⟩
  exact positiveSum.ne' balanced

private theorem le_one_sub_inv_den {x : ℚ} (lt : x < 1) : x ≤ 1 - (x.den : ℚ)⁻¹ := by
  have numLt := Rat.num_lt_denom_iff.mpr lt
  have numLe : x.num ≤ (x.den : ℤ) - 1 := by omega
  have ratLe : (x.num : ℚ) ≤ (x.den : ℚ) - 1 := by exact_mod_cast numLe
  have denPos : (0 : ℚ) < x.den := by exact_mod_cast x.pos
  calc
    x = (x.num : ℚ) / x.den := x.num_div_den.symm
    _ ≤ ((x.den : ℚ) - 1) / x.den := div_le_div_of_nonneg_right ratLe denPos.le
    _ = _ := by rw [sub_div, div_self denPos.ne', one_div]

private theorem pow_le_half_of_den_le {x : ℚ} {d : ℕ} (nonneg : 0 ≤ x) (lt : x < 1)
    (small : x.den ≤ d) : x ^ d ≤ 1 / 2 := by
  let u : ℚ := (x.den : ℚ)⁻¹
  have denPos : (0 : ℚ) < x.den := by exact_mod_cast x.pos
  have uPos : 0 < u := inv_pos.mpr denPos
  have xLe : x ≤ 1 - u := le_one_sub_inv_den lt
  have bernoulli : 1 + (d : ℚ) * u ≤ (1 + u) ^ d :=
    one_add_mul_le_pow (by linarith) d
  have low : (2 : ℚ) ≤ (1 + u) ^ d := by
    have du : (1 : ℚ) ≤ (d : ℚ) * u := by
      rw [show (d : ℚ) * u = (d : ℚ) / x.den by rfl, one_le_div denPos]
      exact_mod_cast small
    linarith
  have product : x * (1 + u) ≤ 1 := by
    calc
      x * (1 + u) ≤ (1 - u) * (1 + u) :=
        mul_le_mul_of_nonneg_right xLe (by linarith)
      _ ≤ _ := by nlinarith [sq_nonneg u]
  have nonnegative : 0 ≤ x ^ d := pow_nonneg nonneg _
  have h : x ^ d * (1 + u) ^ d ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg nonneg (by linarith)) product
  have := (mul_le_mul_of_nonneg_left low nonnegative).trans h
  linarith

/-- An exact law on dyadic nodes at the highest degree needs precision
exponential in the degree's binary length, regardless of mixing or of the
recursion that computed the singleton boxes. -/
theorem precision_le_of_large_grid_node {q p : ℕ} {x : ℚ}
    (nonneg : 0 ≤ x) (lt : x < 1) (large : (9 / 16 : ℚ) ≤ x ^ (2 ^ q))
    (grid : ∃ h : ℕ, x.den = 2 ^ h ∧ h * (2 ^ q * 3) ≤ p) :
    (q + 1) * (2 ^ q * 3) ≤ p := by
  obtain ⟨h, den, fits⟩ := grid
  have height : q + 1 ≤ h := by
    by_contra! under
    have small : x.den ≤ 2 ^ q := by
      rw [den]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have half := pow_le_half_of_den_le nonneg lt small
    linarith
  exact (Nat.mul_le_mul_right _ height).trans fits

theorem precision_le_of_grid_law {n q p : ℕ} {b : ℚ} {c : Certificate n 3}
    {t : NodeTable n b} (law : c.ExactLaw t (degrees q) target)
    (grid : ∀ k, ∃ h : ℕ, (t.node k).den = 2 ^ h ∧ h * (2 ^ q * 3) ≤ p) :
    (q + 1) * (2 ^ q * 3) ≤ p := by
  obtain ⟨k, lt, large⟩ := exists_nonunit_large_of_moments (fun k => (law.mass_pos k).le)
    (by simpa [target] using cube_moments law 0)
    (by simpa [target] using cube_moments law 1)
    (by simpa [target] using cube_moments law 2)
  exact precision_le_of_large_grid_node (t.node_nonneg k) lt large (grid k)

/-- A certificate with zero directed displacement satisfies the stronger
stretched precision floor. No identity-mixing assumption is needed. -/
theorem precision_le_of_zero_errors {n q : ℕ} {b : ℚ} (c : Certificate n 3)
    (t : NodeTable n b) (nonneg : ∀ k j, 0 ≤ c.mix k j)
    (stochastic : ∀ j, ∑ k, c.mix k j = 1) (used : ∀ k, 0 < ∑ j, c.mix k j)
    (first : ∀ j, c.fitted 0 j = 1) (inv : c.fitted * c.inverse = 1)
    (pos : ∀ j, 0 < c.fittedMass target j)
    (zero : ∀ j i, c.coordinateError t (degrees q) j i = 0) :
    (q + 1) * (2 ^ q * 3) ≤ c.precision := by
  apply precision_le_of_grid_law
    (c.exact_law_of_zero_error t (degrees q) target nonneg stochastic used first inv pos zero)
  intro k
  exact (power_width_eq_zero_iff_den_eq_two_pow c.precision (t.node k)
    (t.node_nonneg k) (t.node_le_one k) (d := 2 ^ q * 3) (by positivity)).mp
      (c.node_power_width_eq_zero_of_zero_errors t (degrees q) nonneg used zero k 2)

theorem precision_floor_exceeds_cap {q : ℕ} (stretch : 3 ≤ q) :
    63 < (q + 1) * (2 ^ q * 3) := by
  have power : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) stretch
  have minimum : 4 * (2 ^ 3 * 3) ≤ (q + 1) * (2 ^ q * 3) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 3 power)
  omega

/-- A 63-bit grid cannot support an exact stretched law at `q ≥ 3`.
For the first excluded case the bound is 96. -/
theorem no_grid_law_at_precision_cap {n q p : ℕ} {b : ℚ} {c : Certificate n 3}
    {t : NodeTable n b} (stretch : 3 ≤ q) (cap : p ≤ 63)
    (grid : ∀ k, ∃ h : ℕ, (t.node k).den = 2 ^ h ∧ h * (2 ^ q * 3) ≤ p) :
    ¬ c.ExactLaw t (degrees q) target := by
  intro law
  exact (precision_floor_exceeds_cap stretch).not_ge ((precision_le_of_grid_law law grid).trans cap)

/-- info: 'Max.BackwardEulerStretch.precision_le_of_zero_errors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms precision_le_of_zero_errors

/-- info: 'Max.BackwardEulerStretch.no_grid_law_at_precision_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_grid_law_at_precision_cap

end Max.BackwardEulerStretch
