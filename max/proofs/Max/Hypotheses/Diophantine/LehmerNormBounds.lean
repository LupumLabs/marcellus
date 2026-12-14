import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Two-Norm Lehmer Hypothesis & Sharper `3/4` Bound

Mechanizes the exact counterexamples refuting the literal unified two-norm Lehmer
hypothesis (`G_5(2, -1) = 29 < (7/8)(1 + √2)^4`, `3 ∣ G_9(10, 1) = 940899`,
`2 ∣ G_4(4, 1) = 14`) together with the finite Mobius-product lower bound
proving the sharper `3/4` growth factor for every norm-`-1` Pell pair
`x^2 - D y^2 = -1` (`x, y ≥ 1`, `D ≥ 2`).
-/

namespace Max.Hypotheses.Diophantine.LehmerNormBounds

open scoped BigOperators

set_option autoImplicit false

/-- Exact Lucas sequence `U_n(P, Q)` (`U_0 = 0`, `U_1 = 1`, `U_{n+2} = P U_{n+1} - Q U_n`). -/
def lucasU (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

/-- **Counterexample 1 to Two-Norm Lehmer Hypothesis:**
For norm `-1` Pell pair `(x, y, D) = (1, 1, 2)` (`P = 2, Q = -1`, `α = 1 + √2`),
`G_5(2, -1) = U_5(2, -1) = 29 < (7 / 8) * (1 + √2)^4 = (7 / 8) * (17 + 12 √2)`,
refuting `G_n > (7 / 8) α^{φ(n)}` for norm `-1`. -/
theorem lehmer_norm_minus_one_seven_eighths_counterexample :
    lucasU 2 (-1) 5 = 29 ∧
      (29 : ℝ) < (7 / 8 : ℝ) * (1 + Real.sqrt 2) ^ 4 := by
  constructor
  · decide
  · have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpow : (1 + Real.sqrt 2) ^ 4 = 17 + 12 * Real.sqrt 2 := by
      have h1 : (1 + Real.sqrt 2) ^ 4 =
          1 + 4 * Real.sqrt 2 + 6 * Real.sqrt 2 ^ 2 +
          4 * Real.sqrt 2 ^ 2 * Real.sqrt 2 + (Real.sqrt 2 ^ 2) ^ 2 := by ring
      rw [h1, hs2]; ring
    rw [hpow]
    have hsq : (113 : ℝ) ^ 2 < (84 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, hs2]; norm_num
    have hpos : (0 : ℝ) ≤ 84 * Real.sqrt 2 := by positivity
    have hlt : (113 : ℝ) < 84 * Real.sqrt 2 := by nlinarith
    linarith

/-- **Counterexample 2 to Two-Norm Lehmer Hypothesis:**
Discriminant primes `q ∣ Δ` DO divide `G_n` at composite prime powers `n = q^j` (`j ≥ 2`):
- `D = 6, (5, 2)` (`P = 10, Q = 1`, `3 ∣ Δ`): `G_9 = U_9 / U_3 = 940899` is divisible by `3`,
- `D = 3, (2, 1)` (`P = 4, Q = 1`, `2 ∣ Δ`): `G_4 = U_4 / U_2 = 14` is divisible by `2`. -/
theorem lehmer_discriminant_prime_power_counterexample :
    lucasU 10 1 9 = 940899 * lucasU 10 1 3 ∧ (3 : ℤ) ∣ 940899 ∧
    lucasU 4 1 4 = 14 * lucasU 4 1 2 ∧ (2 : ℤ) ∣ 14 := by
  decide

/-- **Elementary Real Ratio Inequalities for Norm-`-1` Mobius Factors:**
For every `0 < ρ < 1 / 5`, every Mobius factor `(1 + ρ^d)^(-1)` strictly exceeds
`1 - ρ^d` (`d ≥ 1`), and `1 - ρ / (1 - ρ) > 3 / 4`. -/
theorem lehmer_norm_minus_one_three_quarters_factor {ρ : ℝ} (hρ0 : 0 < ρ) (hρ5 : ρ < 1 / 5) :
    (∀ d : ℕ, 1 ≤ d → 1 - ρ ^ d < (1 + ρ ^ d)⁻¹) ∧
      (3 / 4 : ℝ) < 1 - ρ / (1 - ρ) := by
  constructor
  · intro d hd
    have hp : 0 < ρ ^ d := pow_pos hρ0 d
    have hden : 0 < 1 + ρ ^ d := by linarith
    rw [inv_eq_one_div, lt_div_iff₀ hden]
    nlinarith
  · have hden : 0 < 1 - ρ := by linarith
    have hdiv : ρ / (1 - ρ) < 1 / 4 := by
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith

/-- Elementary finite Weierstrass product lower bound:
if `0 ≤ a d ≤ 1` for all `d ∈ S`, then `1 - ∑_{d ∈ S} a d ≤ ∏_{d ∈ S} (1 - a d)`. -/
private lemma one_sub_sum_le_prod_one_sub {S : Finset ℕ} {a : ℕ → ℝ}
    (ha0 : ∀ d ∈ S, 0 ≤ a d) (ha1 : ∀ d ∈ S, a d ≤ 1) :
    1 - ∑ d ∈ S, a d ≤ ∏ d ∈ S, (1 - a d) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert d S hnot ih =>
      rw [Finset.sum_insert hnot, Finset.prod_insert hnot]
      have hd0 : 0 ≤ a d := ha0 d (Finset.mem_insert_self d S)
      have hd1 : a d ≤ 1 := ha1 d (Finset.mem_insert_self d S)
      have hih := ih (fun x hx => ha0 x (Finset.mem_insert_of_mem hx))
        (fun x hx => ha1 x (Finset.mem_insert_of_mem hx))
      have hsum_nn : 0 ≤ ∑ x ∈ S, a x := Finset.sum_nonneg fun x hx =>
        ha0 x (Finset.mem_insert_of_mem hx)
      have hmul : (1 - a d) * (1 - ∑ x ∈ S, a x) ≤ (1 - a d) * ∏ x ∈ S, (1 - a x) :=
        mul_le_mul_of_nonneg_left hih (by linarith)
      nlinarith

/-- Real Pell fundamental unit `α = x + y √D` associated to a norm-`-1` Pell pair `(x, y, D)`. -/
noncomputable def pellUnitAlpha (x y D : ℝ) : ℝ :=
  x + y * Real.sqrt D

/-- **Sharper `3/4` Finite Mobius-Product Growth Bound for Norm-`-1` Pell Pairs:**
For any positive norm-`-1` Pell pair `x, y, D` (`x ≥ 1, y ≥ 1, D ≥ 2`, `x^2 - D y^2 = -1`)
with Pell unit `α = x + y √D` and ratio `ρ = α^(-2)`, we have `0 < ρ < 1 / 5` and for
every finite set `S` of positive divisor exponents (`∀ d ∈ S, 1 ≤ d`) and every real
Mobius-factor product `∏_{d ∈ S} f d` whose factors satisfy `f d ≥ 1 - ρ^d` (which covers
all four `(μ(n/d), d mod 2)` cases `1 - ρ^d`, `1 + ρ^d`, `(1 + ρ^d)^(-1) > 1 - ρ^d`,
`(1 - ρ^d)^(-1) > 1`), the exact normalized cyclotomic factor strictly exceeds `3 / 4`,
yielding `(3 / 4) * α^e < α^e * ∏_{d ∈ S} f d` (improving the `1 / 2`). -/
theorem lehmer_norm_minus_one_mobius_product_gt_three_quarters
    {x y D : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hD : 2 ≤ D)
    {S : Finset ℕ} (hS : ∀ d ∈ S, 1 ≤ d)
    {f : ℕ → ℝ}
    (hf : ∀ d ∈ S, 1 - (pellUnitAlpha x y D)⁻¹ ^ (2 * d) ≤ f d)
    (e : ℕ) :
    let α := pellUnitAlpha x y D
    let ρ := α⁻¹ ^ 2
    0 < ρ ∧ ρ < 1 / 5 ∧
      (3 / 4 : ℝ) * α ^ e < α ^ e * ∏ d ∈ S, f d := by
  intro α ρ
  have hs2 : Real.sqrt 2 ≤ Real.sqrt D := Real.sqrt_le_sqrt hD
  have hα_ge : 1 + Real.sqrt 2 ≤ α := by
    dsimp only [α, pellUnitAlpha]
    have h1 : Real.sqrt 2 ≤ y * Real.sqrt D := by
      calc Real.sqrt 2 = 1 * Real.sqrt 2 := (one_mul _).symm
        _ ≤ y * Real.sqrt D := mul_le_mul hy hs2 (Real.sqrt_nonneg _) (by linarith)
    linarith
  have hα_pos : 0 < α := by
    have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith
  have hα_sq_gt5 : 5 < α ^ 2 := by
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by
      have : (1 + Real.sqrt 2) ^ 2 = 1 + 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2 := by ring
      rw [this, hs2_sq]; ring
    have hsq2 : 1 < Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2]
    have hge_sq : (1 + Real.sqrt 2) ^ 2 ≤ α ^ 2 := by
      have : 0 ≤ 1 + Real.sqrt 2 := by positivity
      nlinarith
    linarith
  have hρ0 : 0 < ρ := pow_pos (inv_pos.mpr hα_pos) 2
  have hρ5 : ρ < 1 / 5 := by
    dsimp only [ρ]
    rw [inv_pow, inv_eq_one_div, div_lt_div_iff₀ (pow_pos hα_pos 2) (by norm_num : (0 : ℝ) < 5)]
    linarith
  have hρ1 : ρ < 1 := by linarith
  have hfac_ge : ∀ d ∈ S, 1 - ρ ^ d ≤ f d := fun d hd => by
    have h := hf d hd
    have hpow : ρ ^ d = α⁻¹ ^ (2 * d) := by
      dsimp only [ρ]
      rw [← pow_mul]
    rwa [hpow]
  have hpow_le1 : ∀ d ∈ S, ρ ^ d ≤ 1 := fun d _ =>
    pow_le_one₀ (le_of_lt hρ0) (le_of_lt hρ1)
  have hprod_ge : 1 - ∑ d ∈ S, ρ ^ d ≤ ∏ d ∈ S, f d := by
    refine le_trans (one_sub_sum_le_prod_one_sub
      (fun d _ => pow_nonneg (le_of_lt hρ0) d) hpow_le1) ?_
    exact Finset.prod_le_prod (fun d hd => sub_nonneg.mpr (hpow_le1 d hd)) hfac_ge
  let M : ℕ := S.sup id
  have hS_sub : S ⊆ (Finset.range (M + 1)).erase 0 := by
    intro d hd
    refine Finset.mem_erase.mpr ⟨by have := hS d hd; omega, Finset.mem_range.mpr ?_⟩
    have hle : d ≤ M := Finset.le_sup (f := id) hd
    omega
  have hsum_le : ∑ d ∈ S, ρ ^ d ≤ ∑ d ∈ (Finset.range (M + 1)).erase 0, ρ ^ d :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun d _ _ => pow_nonneg (le_of_lt hρ0) d
  have hgeom : ∑ d ∈ (Finset.range (M + 1)).erase 0, ρ ^ d < ρ / (1 - ρ) := by
    have h0mem : (0 : ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
    have hsplit : ∑ d ∈ Finset.range (M + 1), ρ ^ d =
        1 + ∑ d ∈ (Finset.range (M + 1)).erase 0, ρ ^ d := by
      rw [← Finset.add_sum_erase _ _ h0mem, pow_zero]
    have hgs : ∀ n : ℕ, (∑ d ∈ Finset.range n, ρ ^ d) * (1 - ρ) = 1 - ρ ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        ring
    have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hpow_pos : 0 < ρ ^ (M + 1) := pow_pos hρ0 (M + 1)
    have hfull : ∑ d ∈ Finset.range (M + 1), ρ ^ d < 1 / (1 - ρ) := by
      rw [lt_div_iff₀ h1m, hgs (M + 1)]
      exact sub_lt_self 1 hpow_pos
    have h1plus : 1 + ρ / (1 - ρ) = 1 / (1 - ρ) := by
      rw [one_add_div (ne_of_gt h1m)]
      have : 1 - ρ + ρ = 1 := sub_add_cancel 1 ρ
      rw [this]
    linarith only [hsplit, hfull, h1plus]
  have h34 : (3 / 4 : ℝ) < 1 - ρ / (1 - ρ) :=
    (lehmer_norm_minus_one_three_quarters_factor hρ0 hρ5).2
  have hprod_gt : (3 / 4 : ℝ) < ∏ d ∈ S, f d := by
    linarith only [hprod_ge, hsum_le, hgeom, h34]
  have hmul : (3 / 4 : ℝ) * α ^ e < α ^ e * ∏ d ∈ S, f d := by
    rw [mul_comm (3 / 4 : ℝ)]
    exact mul_lt_mul_of_pos_left hprod_gt (pow_pos hα_pos e)
  exact ⟨hρ0, hρ5, hmul⟩

end Max.Hypotheses.Diophantine.LehmerNormBounds
