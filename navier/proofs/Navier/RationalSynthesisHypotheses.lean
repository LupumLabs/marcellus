import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic

/-!
# Competing-Hypotheses Formalization for Rational Local-Potential Synthesis

Machine-checked refutations of six natural but false rational-synthesis hypotheses
for shared-denominator local potentials, each paired with the positive bridge theorem
that replaces it:

1. **H1 (Joint `(D, A)` Wronskian Convexity vs. Fixed-`D` Convexity):**
   - Refutation (`joint_wronskian_feasible_set_nonconvex`): the midpoint of normalized
     feasible pairs `(1, u)` and `(1 + 4 u^2, 0)` has Wronskian `-1/2 < 0` at `u = 1`.
   - Positive bridge (`fixed_denominator_wronskian_convex`): for fixed `D`, the Wronskian
     `W(A, D)` is affine in `A`, preserving convexity of the fixed-`D` inner problem.

2. **H2 (Unconditional 512-Bit Fixed-Unit Positive Lower Bound vs. Grid-Floor Obstruction):**
   - Refutation (`fixed_unit_512bit_positive_action_obstruction`): for 1D `S = 2^(-200)` and
     endpoints `0, 2^(-200)`, the exact action `2^(-600) > 0` lies strictly below every
     positive dyadic atom `k / 2^F` (`k >= 1, F <= 511`).
   - Positive bridge (`verified_unit_rescaling_restores_grid_representability`): explicit
     verified unit rescaling by `2^600` restores exact representation at `F = 0`.

3. **H3 (Degree-Elevation Pole Compression vs. Forced `(2^k + 1) | a_q` Height Lower Bound):**
   - Refutation (`exact_pole_arithmetic_height_lower_bound`): every degree-`q` integer
     homogeneous Bernstein denominator with `a_q > 0` vanishing at `-2^(-k)` satisfies
     `(2^k + 1) | a_q` and hence `2^k + 1 <= a_q` (`>= 231` bits at `k = 230`, at any `q`).
   - Positive bridge (`linear_pole_denominator_attains_height_bound`): the linear denominator
     `[1, 2^k + 1]` vanishes at `-2^(-k)` with strictly positive controls and attains `2^k + 1`.

4. **H4 (Dyadic H-Form Repair & Free Strict Floors vs. Odd-Prime Divisibility & `5 delta` Charge):**
   - Refutation 1 (`odd_prime_hform_no_dyadic_solution`): for every odd `p >= 3` (e.g. `257`),
     `p * (m3 / 2^b - m4 / 2^b) = 1` has no dyadic rational solution at any precision `b`.
   - Refutation 2 (`odd_prime_hform_strict_floor_charge_lower_bound`): enforcing strict floor
     `delta > 0` on all 4 parallelogram multipliers and epigraph `H` forces extra charge `>= 5 delta`.
   - Positive bridge (`odd_prime_hform_exact_strict_floor_attained`): explicit rational tuple
     attaining `G + 2 / p + 5 delta`.

5. **H5 (Single-Common-Factor Weighted SOS + Subdivision vs. Grazing Cofactor & Per-Summand SOS):**
   - Refutation (`single_common_factor_weighted_sos_incomplete`): on every nondegenerate
     nonnegative rational leaf `[a, b]` (`0 <= a < b`), `g(u) = (1 + u)(2 u^2 - 1)^2` is
     strictly positive at both endpoints, forcing endpoint exponents `a_exp = b_exp = 0` and
     polynomial identity `g(a + (b - a) s) = sum_i w_i r_i(s)^2`, which contradicts `g(-2) = -49 < 0`.
   - Positive bridge (`per_summand_weighted_sos_certifies_grazing_cofactor`): per-summand
     interval-weighted SOS (`1 * (2 u^2 - 1)^2 + u * (2 u^2 - 1)^2`) certifies `g >= 0` on `[0, 1]`
     directly without subdivision (matching `verify_weighted_unit_sign`).

6. **H6 (Quadratic Rounding Sensitivity vs. Sharp Raw-Bernstein `(m + 1) e` Law & Integer Gauge):**
   - `raw_bernstein_value_bound` & `raw_bernstein_deriv_zero_sharp`: uniform raw control errors
     `|e_k| <= e` satisfy `|E(u)| <= e` on `[0, 1]` and attain `|E'(0)| = (m + 1) e` sharply.
   - `projective_integer_gauge_equivalence`: uniform rescaling `(D, M, N, A) |-> lambda (D, M, N, A)`
     (`lambda > 0`) preserves all quotients and scales Wronskian/B2* rows by `lambda^2 > 0`.
-/

namespace Navier.RationalSynthesisHypotheses

set_option autoImplicit false

/-! ## H1: Joint `(D, A)` Wronskian Nonconvexity vs. Fixed-`D` Convexity -/

/-- Counterexample refuting convexity of the joint `(D, A)` Wronskian feasible cone even
with `M = N = 0` and normalized positive denominators `D(0) = 1, A(0) = 0`.

For `(D1, A1) = (1, u)` (Wronskian `1 >= 0`) and `(D2, A2) = (1 + 4 u^2, 0)` (Wronskian `0 >= 0`),
their midpoint `(1 + 2 u^2, u / 2)` has Wronskian `1/2 - u^2 = -1/2 < 0` at `u = 1`. -/
theorem joint_wronskian_feasible_set_nonconvex :
    let D1 : ℝ → ℝ := fun _ => 1
    let D1' : ℝ → ℝ := fun _ => 0
    let A1 : ℝ → ℝ := fun u => u
    let A1' : ℝ → ℝ := fun _ => 1
    let D2 : ℝ → ℝ := fun u => 1 + 4 * u ^ 2
    let D2' : ℝ → ℝ := fun u => 8 * u
    let A2 : ℝ → ℝ := fun _ => 0
    let A2' : ℝ → ℝ := fun _ => 0
    let Dm : ℝ → ℝ := fun u => (D1 u + D2 u) / 2
    let Dm' : ℝ → ℝ := fun u => (D1' u + D2' u) / 2
    let Am : ℝ → ℝ := fun u => (A1 u + A2 u) / 2
    let Am' : ℝ → ℝ := fun u => (A1' u + A2' u) / 2
    (D1 0 = 1 ∧ D2 0 = 1 ∧ A1 0 = 0 ∧ A2 0 = 0)
      ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < D1 u ∧ 0 < D2 u)
      ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ A1' u * D1 u - A1 u * D1' u)
      ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ A2' u * D2 u - A2 u * D2' u)
      ∧ (Am' 1 * Dm 1 - Am 1 * Dm' 1 = -1 / 2)
      ∧ (Am' 1 * Dm 1 - Am 1 * Dm' 1 < 0) := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro u _
    exact ⟨by norm_num, by nlinarith [sq_nonneg u]⟩
  · intro u _
    norm_num
  · intro u _
    norm_num

/-- Positive bridge: for a fixed denominator `(D, D')`, the Wronskian inequality
`A' * D - A * D' >= g` is convex in `(A, A')`. -/
theorem fixed_denominator_wronskian_convex
    {D D' A1 A1' A2 A2' g θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h1 : g ≤ A1' * D - A1 * D')
    (h2 : g ≤ A2' * D - A2 * D') :
    g ≤ (θ * A1' + (1 - θ) * A2') * D - (θ * A1 + (1 - θ) * A2) * D' := by
  have h1m : 0 ≤ 1 - θ := by linarith
  have hcomb :
      θ * g + (1 - θ) * g
        ≤ θ * (A1' * D - A1 * D') + (1 - θ) * (A2' * D - A2 * D') :=
    add_le_add (mul_le_mul_of_nonneg_left h1 hθ0) (mul_le_mul_of_nonneg_left h2 h1m)
  linarith

/-! ## H2: Fixed-Unit 512-Bit Grid-Floor Obstruction vs. Verified Unit Rescaling -/

/-- Exact action `S * (dx)^2 / T = 2^(-600) > 0` for `S = 2^(-200)`, `dx = 2^(-200)`, `T = 1`
lies strictly below every positive dyadic rational `k / 2^F` (`k >= 1`, `F <= 511`),
ruling out any sound positive lower bound on the `F <= 511` fixed-unit grid. -/
theorem fixed_unit_512bit_positive_action_obstruction
    (k F : ℕ) (hk : 1 ≤ k) (hF : F ≤ 511) :
    let exactAction : ℚ := (1 / (2 ^ 200 : ℚ)) * ((1 / (2 ^ 200 : ℚ)) ^ 2)
    (0 < exactAction) ∧ (exactAction < (k : ℚ) / (2 ^ F : ℚ)) := by
  dsimp only
  have hpos : (0 : ℚ) < (1 / (2 ^ 200 : ℚ)) * ((1 / (2 ^ 200 : ℚ)) ^ 2) := by positivity
  refine ⟨hpos, ?_⟩
  have hpow : (2 ^ F : ℚ) ≤ (2 ^ 511 : ℚ) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hF
  have hk_q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have h2F_pos : (0 : ℚ) < (2 ^ F : ℚ) := pow_pos (by norm_num) F
  have h2_511_pos : (0 : ℚ) < (2 ^ 511 : ℚ) := pow_pos (by norm_num) 511
  have h2_600_pos : (0 : ℚ) < (2 ^ 600 : ℚ) := pow_pos (by norm_num) 600
  have hgrid : (1 : ℚ) / (2 ^ 511 : ℚ) ≤ (k : ℚ) / (2 ^ F : ℚ) := by
    rw [div_le_div_iff₀ h2_511_pos h2F_pos]
    exact mul_le_mul hk_q hpow h2F_pos.le (by positivity)
  have hact_eq : (1 / (2 ^ 200 : ℚ)) * ((1 / (2 ^ 200 : ℚ)) ^ 2) = 1 / (2 ^ 600 : ℚ) := by
    rw [div_pow, one_pow, div_mul_div_comm, one_mul, ← pow_mul, ← pow_add]
  have hlt_pow : (2 ^ 511 : ℚ) < (2 ^ 600 : ℚ) :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (by norm_num : 511 < 600)
  have hlt : (1 : ℚ) / (2 ^ 600 : ℚ) < (1 : ℚ) / (2 ^ 511 : ℚ) := by
    rw [div_lt_div_iff₀ h2_600_pos h2_511_pos, one_mul, one_mul]
    exact hlt_pow
  rw [hact_eq]
  exact lt_of_lt_of_le hlt hgrid

/-- Positive bridge: verified action-unit rescaling by `2^600` maps `2^(-600)` to `1`,
which is exactly representable at `F = 0`. -/
theorem verified_unit_rescaling_restores_grid_representability :
    (2 ^ 600 : ℚ) * ((1 / (2 ^ 200 : ℚ)) * ((1 / (2 ^ 200 : ℚ)) ^ 2)) = (1 : ℚ) / (2 ^ 0 : ℚ) := by
  have hact : (1 / (2 ^ 200 : ℚ)) * ((1 / (2 ^ 200 : ℚ)) ^ 2) = 1 / (2 ^ 600 : ℚ) := by
    rw [div_pow, one_pow, div_mul_div_comm, one_mul, ← pow_mul, ← pow_add]
  rw [hact]
  have hne600 : (2 ^ 600 : ℚ) ≠ 0 := by positivity
  simp [hne600]

/-! ## H3: Exact-Pole Arithmetic Bit-Height Lower Bound -/

/-- Every degree-`q` integer homogeneous Bernstein denominator `D(u) = sum_{i=0}^q a_i u^i (1 - u)^(q - i)`
with positive endpoint `a_q > 0` that vanishes at `u = -2^(-k)` (`k >= 1`) satisfies
`(2^k + 1) | a_q`, forcing `2^k + 1 <= a_q` regardless of degree `q` or reconstruction method. -/
theorem exact_pole_arithmetic_height_lower_bound
    (k q : ℕ) (a : ℕ → ℤ)
    (haq_pos : 0 < a q)
    (hvanish :
      ∑ i ∈ Finset.range (q + 1),
        a i * ((-1 : ℤ) ^ i) * ((2 ^ k + 1 : ℤ) ^ (q - i)) = 0) :
    ((2 ^ k + 1 : ℤ) ∣ a q) ∧ ((2 ^ k + 1 : ℤ) ≤ a q) := by
  have hsplit :
      (∑ i ∈ Finset.range q,
        a i * ((-1 : ℤ) ^ i) * ((2 ^ k + 1 : ℤ) ^ (q - i)))
        + a q * ((-1 : ℤ) ^ q) = 0 := by
    rw [Finset.sum_range_succ] at hvanish
    simpa [Nat.sub_self, pow_zero, mul_one] using hvanish
  have hdvd_sum :
      (2 ^ k + 1 : ℤ) ∣
        ∑ i ∈ Finset.range q,
          a i * ((-1 : ℤ) ^ i) * ((2 ^ k + 1 : ℤ) ^ (q - i)) := by
    refine Finset.dvd_sum ?_
    intro i hi
    have hiq : i < q := Finset.mem_range.mp hi
    have hpos_exp : 1 ≤ q - i := by omega
    have hpow_dvd : (2 ^ k + 1 : ℤ) ∣ (2 ^ k + 1 : ℤ) ^ (q - i) :=
      dvd_pow_self _ (by omega : q - i ≠ 0)
    exact dvd_mul_of_dvd_right hpow_dvd _
  have hdvd_last : (2 ^ k + 1 : ℤ) ∣ a q * ((-1 : ℤ) ^ q) := by
    have heq :
        a q * ((-1 : ℤ) ^ q) =
          -(∑ i ∈ Finset.range q,
            a i * ((-1 : ℤ) ^ i) * ((2 ^ k + 1 : ℤ) ^ (q - i))) := by
      linarith
    rw [heq]
    exact dvd_neg.mpr hdvd_sum
  have hdvd_aq : (2 ^ k + 1 : ℤ) ∣ a q := by
    rcases hdvd_last with ⟨c, hc⟩
    refine ⟨c * ((-1 : ℤ) ^ q), ?_⟩
    have hsq : ((-1 : ℤ) ^ q) * ((-1 : ℤ) ^ q) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      a q = (a q * ((-1 : ℤ) ^ q)) * ((-1 : ℤ) ^ q) := by
        rw [mul_assoc, hsq, mul_one]
      _ = ((2 ^ k + 1 : ℤ) * c) * ((-1 : ℤ) ^ q) := by rw [hc]
      _ = (2 ^ k + 1 : ℤ) * (c * ((-1 : ℤ) ^ q)) := by ring
  refine ⟨hdvd_aq, Int.le_of_dvd haq_pos hdvd_aq⟩

/-- Concrete specialization at `k = 230`: every exact 1-piece denominator at pole `-2^(-230)`
has endpoint control `a_q >= 2^230 + 1` (at least 231 magnitude bits). -/
theorem exact_pole_230_requires_231_bits
    (q : ℕ) (a : ℕ → ℤ)
    (haq_pos : 0 < a q)
    (hvanish :
      ∑ i ∈ Finset.range (q + 1),
        a i * ((-1 : ℤ) ^ i) * ((2 ^ 230 + 1 : ℤ) ^ (q - i)) = 0) :
    (2 ^ 230 + 1 : ℤ) ≤ a q :=
  (exact_pole_arithmetic_height_lower_bound 230 q a haq_pos hvanish).2

/-- Positive bridge: the linear homogeneous denominator `a_0 = 1, a_1 = 2^k + 1` vanishes at
`-2^(-k)`, has strictly positive controls on `[0, 1]`, and attains the lower bound sharply. -/
theorem linear_pole_denominator_attains_height_bound (k : ℕ) :
    let a : ℕ → ℤ := fun i => if i = 0 then 1 else if i = 1 then (2 ^ k + 1 : ℤ) else 0
    (0 < a 0) ∧ (a 1 = 2 ^ k + 1) ∧
      (∑ i ∈ Finset.range 2, a i * ((-1 : ℤ) ^ i) * ((2 ^ k + 1 : ℤ) ^ (1 - i)) = 0) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-! ## H4: Odd-Prime H-Form Dyadic Impossibility & `5 delta` Strict-Floor Charge -/

/-- For every odd integer `p >= 3` (e.g. `p = 257`), the H-form affine facet identity
`p * (Lambda_3(0) - Lambda_4(0)) = 1` has NO solution in dyadic rationals `2^(-b) * Z`
at any bit precision `b`. -/
theorem odd_prime_hform_no_dyadic_solution
    (p : ℕ) (hp_odd : Odd p) (hp_ge : 3 ≤ p) :
    ¬ ∃ (b : ℕ) (m3 m4 : ℤ),
      (p : ℚ) * ((m3 : ℚ) / (2 ^ b : ℚ) - (m4 : ℚ) / (2 ^ b : ℚ)) = 1 := by
  rintro ⟨b, m3, m4, h⟩
  have h2pos : (0 : ℚ) < (2 ^ b : ℚ) := by positivity
  have hmul : (p : ℚ) * ((m3 : ℚ) - (m4 : ℚ)) = (2 ^ b : ℚ) := by
    have h1 := congrArg (fun x : ℚ => x * (2 ^ b : ℚ)) h
    field_simp [ne_of_gt h2pos] at h1
    linarith
  have hint : (p : ℤ) * (m3 - m4) = (2 ^ b : ℤ) := by
    exact_mod_cast hmul
  have hdvd_int : (p : ℤ) ∣ (2 ^ b : ℤ) := ⟨m3 - m4, hint.symm⟩
  have hdvd_nat : p ∣ 2 ^ b := Int.ofNat_dvd.mp hdvd_int
  have hcop : Nat.Coprime p 2 := by
    rcases hp_odd with ⟨r, rfl⟩
    rw [Nat.coprime_comm]
    simp
  have hcop_pow : Nat.Coprime p (2 ^ b) := hcop.pow_right b
  have hp_dvd_one : p ∣ 1 := hcop_pow.dvd_of_dvd_mul_left (by simpa using hdvd_nat)
  have hp_le_one : p ≤ 1 := Nat.le_of_dvd (by norm_num) hp_dvd_one
  omega

/-- Concrete specialization at `p = 257` (the Fermat prime in `affine_probe.py`). -/
theorem index_257_hform_no_dyadic_solution :
    ¬ ∃ (b : ℕ) (m3 m4 : ℤ),
      (257 : ℚ) * ((m3 : ℚ) / (2 ^ b : ℚ) - (m4 : ℚ) / (2 ^ b : ℚ)) = 1 :=
  odd_prime_hform_no_dyadic_solution 257 ⟨128, by norm_num⟩ (by norm_num)

/-- Strict uniform floor `delta` on all 4 parallelogram multipliers and the epigraph `H >= G + delta`
under `lambda1 - lambda2 + (lambda3 - lambda4) = 0` and `p * (lambda3 - lambda4) = 1` (`p > 0`)
forces total scalar charge `H + sum lambda_k >= G + 2 / p + 5 * delta`. -/
theorem odd_prime_hform_strict_floor_charge_lower_bound
    {p G H l1 l2 l3 l4 δ : ℝ}
    (hp : 0 < p)
    (hrow1 : l1 - l2 + (l3 - l4) = 0)
    (hrow2 : p * (l3 - l4) = 1)
    (hH : G + δ ≤ H)
    (hl1 : δ ≤ l1) (hl4 : δ ≤ l4) :
    G + 2 / p + 5 * δ ≤ H + l1 + l2 + l3 + l4 := by
  have hdiff34 : l3 - l4 = 1 / p := by
    field_simp [ne_of_gt hp]
    linarith
  have hdiff21 : l2 - l1 = 1 / p := by linarith
  have htwo : (2 : ℝ) / p = 1 / p + 1 / p := by ring
  linarith

/-- Positive bridge: the exact rational tuple `(delta, delta + 1/p, delta + 1/p, delta)` and
`H = G + delta` satisfies all facet equalities and strict floors while attaining `G + 2/p + 5*delta`. -/
theorem odd_prime_hform_exact_strict_floor_attained
    {p G δ : ℝ} (hp : 0 < p) :
    let l1 : ℝ := δ
    let l2 : ℝ := δ + 1 / p
    let l3 : ℝ := δ + 1 / p
    let l4 : ℝ := δ
    let H : ℝ := G + δ
    (l1 - l2 + (l3 - l4) = 0)
      ∧ (p * (l3 - l4) = 1)
      ∧ (H + l1 + l2 + l3 + l4 = G + 2 / p + 5 * δ) := by
  dsimp only
  refine ⟨by ring, ?_, by ring⟩
  field_simp [ne_of_gt hp]
  ring

/-! ## H5: Single-Common-Factor Weighted SOS Incompleteness vs. Per-Summand Interval SOS -/

/-- Refutation of single-common-factor endpoint-weighted polynomial SOS
`(1 - s)^a_exp * s^b_exp * sum_i w_i * r_i(s)^2` on ANY nondegenerate nonnegative rational
(in particular dyadic) leaf `[a, b]` (`0 <= a < b`) for `g(u) = (1 + u) * (2 u^2 - 1)^2`:
1. `g` is strictly positive at every nonnegative rational `q >= 0` (hence at `s = 0` and
   `s = 1`, forcing `a_exp = b_exp = 0`).
2. Since both sides are polynomials agreeing on the infinite interval `[0, 1]`, they are
   identically equal as polynomials over `R`, forcing `g(-2) = -49 >= 0` at
   `s = (-2 - a) / (b - a)`, contradiction. -/
theorem single_common_factor_weighted_sos_incomplete :
    let g : ℝ → ℝ := fun u => (1 + u) * (2 * u ^ 2 - 1) ^ 2
    (∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → 0 < g (q : ℝ))
      ∧ (g (-2) = -49)
      ∧ (∀ (a b : ℚ), (0 : ℝ) ≤ (a : ℝ) → (a : ℝ) < (b : ℝ) →
          ¬ ∃ (a_exp b_exp n : ℕ) (w : Fin n → ℝ) (r : Fin n → Polynomial ℝ),
            (∀ i, 0 ≤ w i) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1,
              g ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * s) =
                (1 - s) ^ a_exp * s ^ b_exp * ∑ i : Fin n, w i * ((r i).eval s) ^ 2)) := by
  intro g
  have hpos : ∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → 0 < g (q : ℝ) := by
    intro q hq0
    have h1q : (0 : ℝ) < 1 + (q : ℝ) := by linarith
    have hne : (2 : ℝ) * (q : ℝ) ^ 2 - 1 ≠ 0 := by
      intro hz
      have hsq : (2 * (q : ℝ)) ^ 2 = 2 := by nlinarith
      have hsqrt : Real.sqrt 2 = |2 * (q : ℝ)| := by
        rw [← Real.sqrt_sq_eq_abs, hsq]
      have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
      rw [hsqrt] at hirr
      exact hirr ⟨|2 * q|, by push_cast; rfl⟩
    exact mul_pos h1q (sq_pos_of_ne_zero hne)
  refine ⟨hpos, by norm_num [g], ?_⟩
  rintro a b ha hab ⟨a_exp, b_exp, n, w, r, hw, hrepr⟩
  have hb_exp0 : b_exp = 0 := by
    by_contra hbne
    have h0 := hrepr 0 ⟨le_refl 0, by norm_num⟩
    have hga : 0 < g (a : ℝ) := hpos a ha
    have hpow0 : (0 : ℝ) ^ b_exp = 0 := zero_pow hbne
    simp only [mul_zero, add_zero, hpow0, zero_mul] at h0
    linarith
  have ha_exp0 : a_exp = 0 := by
    by_contra hane
    have h1 := hrepr 1 ⟨by norm_num, le_refl 1⟩
    have hgb : 0 < g (b : ℝ) := hpos b (le_of_lt (lt_of_le_of_lt ha hab))
    have hpow0 : (1 - (1 : ℝ)) ^ a_exp = 0 := by rw [sub_self]; exact zero_pow hane
    have hab1 : (a : ℝ) + ((b : ℝ) - (a : ℝ)) * 1 = (b : ℝ) := by ring
    rw [hab1, hpow0, zero_mul, zero_mul] at h1
    linarith
  subst ha_exp0
  subst hb_exp0
  let L : Polynomial ℝ := Polynomial.C (a : ℝ) + Polynomial.C ((b : ℝ) - (a : ℝ)) * Polynomial.X
  let P : Polynomial ℝ := (Polynomial.C 1 + L) * (Polynomial.C 2 * L ^ 2 - Polynomial.C 1) ^ 2
  let Q : Polynomial ℝ := ∑ i : Fin n, Polynomial.C (w i) * (r i) ^ 2
  have hP_eval : ∀ s : ℝ, P.eval s = g ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * s) := by
    intro s
    simp [P, L, g]
  have hQ_eval : ∀ s : ℝ, Q.eval s = ∑ i : Fin n, w i * ((r i).eval s) ^ 2 := by
    intro s
    simp [Q, Polynomial.eval_finsetSum]
  have hdiff_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1, (P - Q).eval s = 0 := by
    intro s hs
    rw [Polynomial.eval_sub, hP_eval, hQ_eval]
    have h := hrepr s hs
    simp only [pow_zero, one_mul] at h
    linarith
  have hPQ : P = Q := by
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ (P - Q).roots.toFinset := by
      intro s hs
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne,
        Polynomial.IsRoot.def]
      exact hdiff_zero s hs
    exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1))
      (((P - Q).roots.toFinset.finite_toSet).subset hsub)
  let sStar : ℝ := (-2 - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
  have hba_ne : (b : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hlhs : P.eval sStar = -49 := by
    rw [hP_eval]
    have hs : (a : ℝ) + ((b : ℝ) - (a : ℝ)) * sStar = -2 := by
      dsimp only [sStar]
      field_simp [hba_ne]
      ring
    rw [hs]
    norm_num [g]
  have hrhs : 0 ≤ Q.eval sStar := by
    rw [hQ_eval]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  rw [hPQ] at hlhs
  linarith

/-- Positive bridge: per-summand interval-weighted SOS (matching `verify_weighted_unit_sign`)
certifies `g(u) = (1 + u) * (2 u^2 - 1)^2 >= 0` on `[0, 1]` at depth 0 via
`g(u) = 1 * (2 u^2 - 1)^2 + u * (2 u^2 - 1)^2`. -/
theorem per_summand_weighted_sos_certifies_grazing_cofactor (u : ℝ) (hu0 : 0 ≤ u) :
    let g : ℝ → ℝ := fun x => (1 + x) * (2 * x ^ 2 - 1) ^ 2
    g u = 1 * (2 * u ^ 2 - 1) ^ 2 + u * (2 * u ^ 2 - 1) ^ 2 ∧ 0 ≤ g u := by
  dsimp only
  refine ⟨by ring, ?_⟩
  have h1 : 0 ≤ 1 * (2 * u ^ 2 - 1) ^ 2 := by positivity
  have h2 : 0 ≤ u * (2 * u ^ 2 - 1) ^ 2 := mul_nonneg hu0 (sq_nonneg _)
  linarith

/-! ## H6: Sharp Raw-Bernstein Rounding Sensitivity & Projective Integer Gauge -/

/-- Uniform raw homogeneous Bernstein control errors `|e_k| <= e` satisfy `|E(u)| <= e`
for all `u in [0, 1]`. -/
theorem raw_bernstein_value_bound
    (m : ℕ) (err : ℕ → ℝ) (e u : ℝ)
    (he : 0 ≤ e) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (herr : ∀ k ≤ m, |err k| ≤ e) :
    |∑ k ∈ Finset.range (m + 1), err k * u ^ k * (1 - u) ^ (m - k)| ≤ e := by
  have h1mu : 0 ≤ 1 - u := by linarith
  have habs_sum :
      |∑ k ∈ Finset.range (m + 1), err k * u ^ k * (1 - u) ^ (m - k)|
        ≤ ∑ k ∈ Finset.range (m + 1), |err k * u ^ k * (1 - u) ^ (m - k)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm_le :
      ∑ k ∈ Finset.range (m + 1), |err k * u ^ k * (1 - u) ^ (m - k)|
        ≤ ∑ k ∈ Finset.range (m + 1), e * ((m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k)) := by
    refine Finset.sum_le_sum ?_
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose_ge1 : (1 : ℝ) ≤ (m.choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos hkm
    have hpow_nn : 0 ≤ u ^ k * (1 - u) ^ (m - k) :=
      mul_nonneg (pow_nonneg hu0 k) (pow_nonneg h1mu (m - k))
    have hrew : |err k * u ^ k * (1 - u) ^ (m - k)| = |err k| * (u ^ k * (1 - u) ^ (m - k)) := by
      rw [mul_assoc, abs_mul, abs_of_nonneg hpow_nn]
    rw [hrew]
    have h1 : |err k| * (u ^ k * (1 - u) ^ (m - k)) ≤ e * (u ^ k * (1 - u) ^ (m - k)) :=
      mul_le_mul_of_nonneg_right (herr k hkm) hpow_nn
    have h2 :
        e * (u ^ k * (1 - u) ^ (m - k))
          ≤ e * ((m.choose k : ℝ) * (u ^ k * (1 - u) ^ (m - k))) := by
      refine mul_le_mul_of_nonneg_left ?_ he
      nlinarith
    linarith
  have hbinom :
      ∑ k ∈ Finset.range (m + 1), e * ((m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k)) = e := by
    rw [← Finset.mul_sum]
    have hsum1 :
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k) = 1 := by
      calc
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * u ^ k * (1 - u) ^ (m - k)
          = ∑ k ∈ Finset.range (m + 1), u ^ k * (1 - u) ^ (m - k) * (m.choose k : ℝ) := by
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = (u + (1 - u)) ^ m := (add_pow u (1 - u) m).symm
        _ = 1 := by ring
    rw [hsum1, mul_one]
  linarith

/-- Sharp first-order derivative rounding law: for every positive degree `m >= 1`, the degree-`m`
raw homogeneous error polynomial `E(u) = sum_{k=0}^m c_k u^k (1 - u)^(m - k)` with `c_0 = -e`,
`c_1 = e`, and `c_k = 0` for `k >= 2` satisfies `|c_k| <= e` for all `k` yet has exact derivative
`E'(0) = e_1 - m * e_0 = (m + 1) * e` at `u = 0`, refuting any universal `O(e^2)` rounding-sensitivity
hypothesis on cleared Wronskians. -/
theorem raw_bernstein_deriv_zero_sharp (m : ℕ) (hm : 1 ≤ m) (e : ℝ) (he : 0 ≤ e) :
    let c : ℕ → ℝ := fun k => if k = 0 then -e else if k = 1 then e else 0
    let E : ℝ → ℝ := fun u => ∑ k ∈ Finset.range (m + 1), c k * u ^ k * (1 - u) ^ (m - k)
    (∀ k, |c k| ≤ e) ∧
      HasDerivAt E (c 1 - (m : ℝ) * c 0) 0 ∧
      (|deriv E 0| = ((m : ℝ) + 1) * e) := by
  intro c E
  have hE_eq : ∀ u : ℝ, E u = (-e) * (1 - u) ^ m + e * u * (1 - u) ^ (m - 1) := by
    intro u
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    dsimp only [E, c]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest :
        ∑ x ∈ Finset.range n,
            (if x + 1 + 1 = 0 then -e else if x + 1 + 1 = 1 then e else 0) *
              u ^ (x + 1 + 1) * (1 - u) ^ (n + 1 - (x + 1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      simp
    rw [hrest, zero_add]
    simp only [Nat.reduceEqDiff, ↓reduceIte, pow_zero, mul_one, Nat.sub_zero,
      Nat.add_sub_cancel]
    ring
  have h1mu : HasDerivAt (fun u : ℝ => 1 - u) (-1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
  have hpowm : HasDerivAt (fun u : ℝ => (1 - u) ^ m) (-(m : ℝ)) 0 := by
    simpa [sub_zero, one_pow] using h1mu.fun_pow m
  have hterm0 : HasDerivAt (fun u : ℝ => (-e) * (1 - u) ^ m) (e * (m : ℝ)) 0 := by
    simpa [mul_neg, neg_mul] using hpowm.const_mul (-e)
  have hpowm1 : HasDerivAt (fun u : ℝ => (1 - u) ^ (m - 1)) (-((m - 1 : ℕ) : ℝ)) 0 := by
    simpa [sub_zero, one_pow] using h1mu.fun_pow (m - 1)
  have hterm1 : HasDerivAt (fun u : ℝ => e * u * (1 - u) ^ (m - 1)) e 0 := by
    simpa [sub_zero, one_pow] using ((hasDerivAt_id (0 : ℝ)).const_mul e).fun_mul hpowm1
  have hE : HasDerivAt E (c 1 - (m : ℝ) * c 0) 0 := by
    have hfun : E = fun u : ℝ => (-e) * (1 - u) ^ m + e * u * (1 - u) ^ (m - 1) :=
      funext hE_eq
    have hval : c 1 - (m : ℝ) * c 0 = e * (m : ℝ) + e := by
      dsimp only [c]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      ring
    rw [hfun, hval]
    exact hterm0.fun_add hterm1
  refine ⟨?_, hE, ?_⟩
  · intro k
    dsimp only [c]
    split_ifs
    · rw [abs_neg, abs_of_nonneg he]
    · rw [abs_of_nonneg he]
    · simpa using he
  · rw [hE.deriv]
    dsimp only [c]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    have hrew : e - (m : ℝ) * (-e) = ((m : ℝ) + 1) * e := by ring
    rw [hrew, abs_of_nonneg (mul_nonneg (by positivity) he)]

/-- Projective integer-gauge equivalence: scaling `(D, M, N, A)` uniformly by `lam > 0`
(e.g. `lam = 2^B`) leaves every physical quotient invariant and multiplies the cleared
Wronskian B2* state obligation `F_v` by `lam^2 > 0`, preserving exact sign equivalence. -/
theorem projective_integer_gauge_equivalence
    {lam D D' M M' A A' N S h m x : ℝ}
    (hlam : 0 < lam) (hD : D ≠ 0) :
    ((lam * M) / (lam * D) = M / D)
      ∧ ((lam * N) / (lam * D) = N / D)
      ∧ ((lam * A) / (lam * D) = A / D)
      ∧ (((lam * A') * (lam * D) - (lam * A) * (lam * D'))
            - ((lam * M') * (lam * D) - (lam * M) * (lam * D')) * x
            - h * m * S * (lam * N) ^ 2
          = lam ^ 2 * ((A' * D - A * D') - (M' * D - M * D') * x - h * m * S * N ^ 2))
      ∧ (0 ≤ (A' * D - A * D') - (M' * D - M * D') * x - h * m * S * N ^ 2 ↔
          0 ≤ lam ^ 2 * ((A' * D - A * D') - (M' * D - M * D') * x - h * m * S * N ^ 2)) := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
  refine ⟨?_, ?_, ?_, by ring, ?_⟩
  · field_simp [hlam_ne, hD]
  · field_simp [hlam_ne, hD]
  · field_simp [hlam_ne, hD]
  · constructor
    · intro hnn
      exact mul_nonneg (le_of_lt hlam2_pos) hnn
    · intro hscaled
      exact nonneg_of_mul_nonneg_right hscaled hlam2_pos

end Navier.RationalSynthesisHypotheses
