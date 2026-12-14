import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Formal Competing Hypotheses and Counterexamples

Machine-checked separation theorems and counterexamples across five load-bearing
frontiers of exact polynomial action verification and coupled Navier-Stokes
small-gain continuation:

1. **Interior State-Dependent Dual Degree Obstruction (H1a vs H1b)**:
   No non-constant polynomial dual `(P, z)` with `P = 2 * S * z` can satisfy
   exact interior state stationarity `P' = -d * b * S * z^2` when `d, S, b ≠ 0`.
2. **Normal-Cone First-Order Leakage (H2a vs H2b)**:
   Eliminating the rate residual (`E_cone = 0`) does not yield `O(η^2)` total
   gap; an explicit guarded family attains `E_cone = 0`, `E_jump = 0`,
   `E_quad = η^2 / 3`, and `E_env = η * (τ^2 + (1 - τ)^2) ≥ η / 2`.
3. **Wide-Arithmetic Limb Headroom under `I256` Inputs (H3a vs H3b)**:
   Full `u64` Horner refutation at degree 32 overflows 35 limbs (`2^2240 - 1`)
   by 69 bits; soundness holds at 37 limbs (`2^2368 - 1`) or at 35 limbs with
   `UnitPoint` denominator capped at `2^60`.
4. **Coupled 2x2 Nonnormal Small-Gain Characterization (H4a vs H4b)**:
   A nonnegative 2x2 gain matrix admits a strict positive supersolution iff
   `z11 < 1`, `z22 < 1`, and `(1 - z11) * (1 - z22) > z12 * z21`; diagonal
   contraction is insufficient, and symmetric boxes strictly lose completeness.
5. **Irrational-Zero Bernstein Obstruction & Vandermonde/Chebyshev Inflation (H5a vs H5b)**:
   `(2 u^2 - 1)^2` admits no strictly positive Bernstein control representation
   at any finite degree `m`, while exact degree-6 Bernstein convolution obeys
   Vandermonde's sharp `924` bound (not `2800`) and `T_6(2u - 1)^2` exhibits
   `48305 / 33 > 1463` raw control-polygon inflation over unit supremum.
-/

namespace Navier.HypothesisFalsification

set_option autoImplicit false
set_option exponentiation.threshold 2500

open Polynomial

/-! ## 1. Interior State-Dependent Dual Degree Obstruction (H1a vs H1b) -/

/-- **H1b (Refutes H1a)**: On any state-dependent-mass interior moving arc
(`d ≠ 0`, `S ≠ 0`, `b ≠ 0`), no non-constant polynomial `z` (`1 ≤ z.natDegree`)
can satisfy both exact rate complementarity `P = 2 * S * z` and exact interior
state stationarity `P' = -d * b * S * z^2`. -/
theorem degree_obstruction_interior_moving_arc
    {d S b : ℝ} (hd : d ≠ 0) (hS : S ≠ 0) (hb : b ≠ 0)
    {z : ℝ[X]} (hz : 1 ≤ z.natDegree) :
    Polynomial.derivative (C (2 * S) * z) ≠ -C (d * b * S) * (z * z) := by
  intro heq
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hz
    omega
  have hc : -(d * b * S) ≠ 0 := by
    intro h
    have hmul : d * b * S = 0 := neg_eq_zero.mp h
    rcases mul_eq_zero.mp hmul with hdb | hS0
    · rcases mul_eq_zero.mp hdb with hd0 | hb0
      · exact hd hd0
      · exact hb hb0
    · exact hS hS0
  have hrhs_deg : (-C (d * b * S) * (z * z)).natDegree = 2 * z.natDegree := by
    have hrewrite : -C (d * b * S) * (z * z) = C (-(d * b * S)) * (z * z) := by
      simp [map_neg]
    rw [hrewrite, natDegree_C_mul hc, natDegree_mul hz0 hz0]
    omega
  have hlhs_deg : (Polynomial.derivative (C (2 * S) * z)).natDegree ≤ z.natDegree - 1 := by
    have h1 : (Polynomial.derivative (C (2 * S) * z)).natDegree ≤ (C (2 * S) * z).natDegree - 1 :=
      natDegree_derivative_le _
    have h2 : (C (2 * S) * z).natDegree ≤ z.natDegree := natDegree_C_mul_le _ _
    omega
  have hdeg_eq : (Polynomial.derivative (C (2 * S) * z)).natDegree =
      (-C (d * b * S) * (z * z)).natDegree := congrArg Polynomial.natDegree heq
  omega

/-- Constant `z = 0` escapes the degree obstruction on every state-dependent arc. -/
theorem constant_zero_escapes_degree_obstruction (d S b : ℝ) :
    Polynomial.derivative (C (2 * S) * (0 : ℝ[X])) = -C (d * b * S) * ((0 : ℝ[X]) * 0) := by
  simp

/-! ## 2. Normal-Cone First-Order Leakage (H2a vs H2b) -/

/-- Outward normal-cone inequality: if `q0` lies in the outward normal cone of `K`
at `r` (so `∑ i, q0 i * (w i - r i) ≤ 0`), then linear leakage against `q` is
bounded solely by the difference `q - q0`. -/
theorem normal_cone_pointwise_domination {d : ℕ}
    (q q0 r w : Fin d → ℝ)
    (hnormal : (∑ i : Fin d, q0 i * (w i - r i)) ≤ 0) :
    (∑ i : Fin d, q i * (w i - r i)) ≤ ∑ i : Fin d, (q i - q0 i) * (w i - r i) := by
  have hsplit :
      (∑ i : Fin d, q i * (w i - r i)) =
        (∑ i : Fin d, (q i - q0 i) * (w i - r i)) + ∑ i : Fin d, q0 i * (w i - r i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  linarith

/-- **H2b (Refutes H2a)**: Explicit two-piece guarded polynomial witness on `[0, 1]` split
at `τ ∈ [0, 1]` for the active boundary cone `K = (-∞, 0]` (`r = 0`, `q0 = 1 ∈ N_K(0)`):
- feasible left/right pieces `wL(u) = -2 η (τ - u) ≤ 0` on `[0, τ]` and
  `wR(u) = -2 η (u - τ) ≤ 0` on `[τ, 1]`,
- constant dual potential `pL = pR = 0` with unit forcing `f = 1`,
- derived cone rate residuals `pL' + q0 - f = 0` and `pR' + q0 - f = 0` (`E_cone = 0`),
- derived interface jump residuals `wR(τ) - wL(τ) = 0` and `pR(τ) - pL(τ) = 0` (`E_jump = 0`),
- derived integrated quadratic excess `E_quad = ∫_0^1 (η u)^2 du = η^2 / 3` (via exact
  polynomial antiderivative `G' = (η X)^2`),
- derived integrated normal-cone envelope leakage
  `E_env = ∫_0^τ (-q0 * wL) + ∫_τ^1 (-q0 * wR) = η (τ^2 + (1 - τ)^2) ≥ η / 2`
  (via exact polynomial antiderivatives `FL' = -q0 * wL`, `FR' = -q0 * wR`). -/
theorem normal_cone_first_order_leakage_counterexample
    {η τ : ℝ} (hη : 0 < η) :
    let wL : Polynomial ℝ := C (-2 * η) * (C τ - X)
    let wR : Polynomial ℝ := C (-2 * η) * (X - C τ)
    let pL : Polynomial ℝ := 0
    let pR : Polynomial ℝ := 0
    let q0 : Polynomial ℝ := C 1
    let f : Polynomial ℝ := C 1
    let z : Polynomial ℝ := C η * X
    let FL : Polynomial ℝ := C (-η) * (C τ - X) ^ 2
    let FR : Polynomial ℝ := C η * (X - C τ) ^ 2
    let G : Polynomial ℝ := C (η ^ 2 / 3) * X ^ 3
    (∀ u, u ≤ τ → eval u wL ≤ 0) ∧
      (∀ u, τ ≤ u → eval u wR ≤ 0) ∧
      (derivative pL + q0 - f = 0 ∧ derivative pR + q0 - f = 0) ∧
      (eval τ wR - eval τ wL = 0 ∧ eval τ pR - eval τ pL = 0) ∧
      (derivative G = z ^ 2 ∧ eval 1 G - eval 0 G = η ^ 2 / 3) ∧
      (derivative FL = -(q0 * wL) ∧ derivative FR = -(q0 * wR) ∧
        (eval τ FL - eval 0 FL) + (eval 1 FR - eval τ FR) = η * (τ ^ 2 + (1 - τ) ^ 2) ∧
        η / 2 ≤ (eval τ FL - eval 0 FL) + (eval 1 FR - eval τ FR)) := by
  intro wL wR pL pR q0 f z FL FR G
  have hFL : derivative FL = -(q0 * wL) := by
    dsimp only [FL, q0, wL]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow,
      derivative_sub, derivative_X, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    simp only [C_neg, C_mul, C_ofNat, map_one]
    ring
  have hFR : derivative FR = -(q0 * wR) := by
    dsimp only [FR, q0, wR]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow,
      derivative_sub, derivative_X, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      C_neg, C_mul, C_ofNat, map_one]
    ring
  have hG : derivative G = z ^ 2 := by
    dsimp only [G, z]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow,
      derivative_X, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one]
    rw [mul_pow, ← C_pow]
    have h3 : (C (η ^ 2 / 3) : Polynomial ℝ) * 3 = C (η ^ 2) := by
      rw [← C_ofNat, ← C_mul]
      congr 1
      ring
    calc
      C (η ^ 2 / 3) * (3 * X ^ 2) = (C (η ^ 2 / 3) * 3) * X ^ 2 := by ring
      _ = C (η ^ 2) * X ^ 2 := by rw [h3]
  have hEenv : (eval τ FL - eval 0 FL) + (eval 1 FR - eval τ FR) = η * (τ ^ 2 + (1 - τ) ^ 2) := by
    dsimp only [FL, FR]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    ring
  have hsq : (1 : ℝ) / 2 ≤ τ ^ 2 + (1 - τ) ^ 2 := by
    nlinarith [sq_nonneg (2 * τ - 1)]
  refine ⟨?_, ?_, ?_, ?_, ⟨hG, ?_⟩, ⟨hFL, hFR, hEenv, ?_⟩⟩
  · intro u hu
    dsimp only [wL]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    nlinarith
  · intro u hu
    dsimp only [wR]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    nlinarith
  · dsimp only [pL, pR, q0, f]
    simp
  · dsimp only [wL, wR, pL, pR]
    simp
  · dsimp only [G]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    ring
  · rw [hEenv]
    nlinarith

/-! ## 3. Wide-Arithmetic Limb Headroom under `I256` Inputs (H3a vs H3b) -/

/-- Signed-magnitude word bound for 35 limbs (2240 magnitude bits). -/
abbrev bound35Limbs : ℤ := 2 ^ 2240 - 1

/-- Signed-magnitude word bound for 37 limbs (2368 magnitude bits). -/
abbrev bound37Limbs : ℤ := 2 ^ 2368 - 1

/-- **H3b part 1 (Refutes H3a)**: A concrete `I256` degree-32 monomial
`p(u) = 2^254 * u^32` evaluated at `UnitPoint` `x = 2^63 + 1, y = 2^64 - 1`
exceeds the 35-limb bound `2^2240 - 1`. -/
theorem i256_horner_overflows_35_limbs :
    bound35Limbs < (2 : ℤ) ^ 254 * ((2 : ℤ) ^ 63 + 1) ^ 32 := by
  have hbase : (2 : ℤ) ^ 63 < (2 : ℤ) ^ 63 + 1 := by norm_num
  have hpow : ((2 : ℤ) ^ 63) ^ 32 < ((2 : ℤ) ^ 63 + 1) ^ 32 :=
    pow_lt_pow_left₀ hbase (by norm_num) (by norm_num)
  have h254 : (0 : ℤ) < 2 ^ 254 := by norm_num
  have hprod : (2 : ℤ) ^ 254 * ((2 : ℤ) ^ 63) ^ 32 < (2 : ℤ) ^ 254 * ((2 : ℤ) ^ 63 + 1) ^ 32 :=
    mul_lt_mul_of_pos_left hpow h254
  have hlower : bound35Limbs < (2 : ℤ) ^ 254 * ((2 : ℤ) ^ 63) ^ 32 := by
    unfold bound35Limbs
    norm_num
  exact hlower.trans hprod

/-- **H3b part 2**: Widening the homogeneous kernel to 37 limbs (`2^2368 - 1`)
strictly covers the worst-case signed-magnitude `I256` (`|c| ≤ 2^256 - 1 < 2^256`)
degree-32 Horner evaluation for arbitrary `u64` coordinates (`|x|, |y| ≤ 2^64`). -/
theorem i256_horner_fits_37_limbs {n : ℕ} (hn : n ≤ 32) :
    ((n : ℤ) + 1) * (2 : ℤ) ^ 256 * ((2 : ℤ) ^ 64) ^ n ≤ bound37Limbs := by
  have h1 : (n : ℤ) + 1 ≤ 33 := by
    have : (n : ℤ) ≤ 32 := by exact_mod_cast hn
    linarith
  have h2 : ((2 : ℤ) ^ 64) ^ n ≤ (2 : ℤ) ^ 2048 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold bound37Limbs
  calc ((n : ℤ) + 1) * (2 : ℤ) ^ 256 * ((2 : ℤ) ^ 64) ^ n
      ≤ 33 * (2 : ℤ) ^ 256 * (2 : ℤ) ^ 2048 := by gcongr
    _ ≤ (2 : ℤ) ^ 2368 - 1 := by norm_num

/-- **H3b part 3**: Keeping 35 limbs (`2^2240 - 1`) remains sound for signed-magnitude
`I256` (`|c| ≤ 2^256 - 1 < 2^256`) degree-32 Horner evaluation if `UnitPoint`
coordinates are capped at `2^60`. -/
theorem i256_horner_fits_35_limbs_at_den_60 {n : ℕ} (hn : n ≤ 32) :
    ((n : ℤ) + 1) * (2 : ℤ) ^ 256 * ((2 : ℤ) ^ 60) ^ n ≤ bound35Limbs := by
  have h1 : (n : ℤ) + 1 ≤ 33 := by
    have : (n : ℤ) ≤ 32 := by exact_mod_cast hn
    linarith
  have h2 : ((2 : ℤ) ^ 60) ^ n ≤ (2 : ℤ) ^ 1920 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold bound35Limbs
  calc ((n : ℤ) + 1) * (2 : ℤ) ^ 256 * ((2 : ℤ) ^ 60) ^ n
      ≤ 33 * (2 : ℤ) ^ 256 * (2 : ℤ) ^ 1920 := by gcongr
    _ ≤ (2 : ℤ) ^ 2240 - 1 := by norm_num

/-! ## 4. Coupled 2x2 Nonnormal Small-Gain Characterization (H4a vs H4b) -/

/-- **H4b (Exact Perron-Frobenius / Small-Gain Characterization)**: A nonnegative
2x2 gain matrix `Z` admits a strict positive supersolution `Z η < η` (`η > 0`)
if and only if `z11 < 1`, `z22 < 1`, and `(1 - z11) * (1 - z22) > z12 * z21`. -/
theorem small_gain_iff_positive_supersolution
    {z11 z12 z21 z22 : ℝ}
    (h12 : 0 ≤ z12) (h21 : 0 ≤ z21) :
    (∃ η1 η2 : ℝ, 0 < η1 ∧ 0 < η2 ∧
        z11 * η1 + z12 * η2 < η1 ∧ z21 * η1 + z22 * η2 < η2) ↔
      (z11 < 1 ∧ z22 < 1 ∧ z12 * z21 < (1 - z11) * (1 - z22)) := by
  constructor
  · rintro ⟨η1, η2, hη1, hη2, r1, r2⟩
    have ha : 0 < (1 - z11) * η1 := by nlinarith
    have hb : 0 < (1 - z22) * η2 := by nlinarith
    have hz11 : z11 < 1 := by nlinarith
    have hz22 : z22 < 1 := by nlinarith
    have hprod : (z12 * η2) * (z21 * η1) < ((1 - z11) * η1) * ((1 - z22) * η2) := by
      have h1 : z12 * η2 < (1 - z11) * η1 := by linarith
      have h2 : z21 * η1 < (1 - z22) * η2 := by linarith
      have h1_nn : 0 ≤ z12 * η2 := mul_nonneg h12 hη2.le
      have h2_nn : 0 ≤ z21 * η1 := mul_nonneg h21 hη1.le
      nlinarith
    have hη12 : 0 < η1 * η2 := mul_pos hη1 hη2
    have hdet : z12 * z21 < (1 - z11) * (1 - z22) := by nlinarith
    exact ⟨hz11, hz22, hdet⟩
  · rintro ⟨hz11, hz22, hdet⟩
    have h1 : 0 < 1 - z11 := by linarith
    have h2 : 0 < 1 - z22 := by linarith
    by_cases h12z : z12 = 0
    · refine ⟨1, (z21 + 1) / (1 - z22), by norm_num, div_pos (by linarith) h2, ?_, ?_⟩
      · simp [h12z, hz11]
      · have hcancel : (1 - z22) * ((z21 + 1) / (1 - z22)) = z21 + 1 :=
          mul_div_cancel₀ _ (ne_of_gt h2)
        nlinarith
    · have h12p : 0 < z12 := lt_of_le_of_ne h12 (Ne.symm h12z)
      let lo : ℝ := z21 / (1 - z22)
      let hi : ℝ := (1 - z11) / z12
      have hlohi : lo < hi := by
        dsimp only [lo, hi]
        rw [div_lt_div_iff₀ h2 h12p]
        linarith
      let r : ℝ := (lo + hi) / 2
      have hlo_nn : 0 ≤ lo := div_nonneg h21 h2.le
      have hr_pos : 0 < r := by dsimp only [r]; linarith
      have hlo_lt : lo < r := by dsimp only [r]; linarith
      have hr_lt : r < hi := by dsimp only [r]; linarith
      refine ⟨1, r, by norm_num, hr_pos, ?_, ?_⟩
      · have hmul : z12 * r < z12 * hi := mul_lt_mul_of_pos_left hr_lt h12p
        have hhi : z12 * hi = 1 - z11 := mul_div_cancel₀ _ (ne_of_gt h12p)
        linarith
      · have hmul : (1 - z22) * lo < (1 - z22) * r := mul_lt_mul_of_pos_left hlo_lt h2
        have hlo_eq : (1 - z22) * lo = z21 := mul_div_cancel₀ _ (ne_of_gt h2)
        linarith

/-- **Refutes H4a (diagonal-only small-gain)**: `Z = ((0, 2), (1, 0))` has zero
diagonal (`0 < 1`) yet admits no positive supersolution. -/
theorem diagonal_small_gain_counterexample :
    ¬ ∃ η1 η2 : ℝ, 0 < η1 ∧ 0 < η2 ∧
        0 * η1 + 2 * η2 < η1 ∧ 1 * η1 + 0 * η2 < η2 := by
  rw [small_gain_iff_positive_supersolution (by norm_num) (by norm_num)]
  norm_num

/-- **Refutes H4a (symmetric-box completeness)**: `Z = ((0, 1/100), (50, 0))`
fails every symmetric box `η1 = η2 > 0`, yet contracts strictly with asymmetric
weights `(η1, η2) = (1, 70)`. -/
theorem symmetric_box_strictly_weaker :
    (¬ ∃ η : ℝ, 0 < η ∧ (0 : ℝ) * η + (1 / 100) * η < η ∧ 50 * η + 0 * η < η) ∧
    (∃ η1 η2 : ℝ, 0 < η1 ∧ 0 < η2 ∧
        (0 : ℝ) * η1 + (1 / 100) * η2 < η1 ∧ 50 * η1 + 0 * η2 < η2) := by
  constructor
  · rintro ⟨η, hη, _, hbad⟩
    linarith
  · refine ⟨1, 70, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## 5. Irrational-Zero Bernstein Obstruction & Vandermonde/Chebyshev Inflation (H5a vs H5b) -/

/-- **H5b part 1 (Refutes H5a)**: Any finite-degree Bernstein polynomial with
strictly positive controls is strictly positive at `u = 1 / √2 ∈ (0, 1)`, so
`(2 u^2 - 1)^2` (which vanishes at `1 / √2`) cannot be certified by strictly
positive Bernstein controls at any finite degree `m`. -/
theorem irrational_root_blocks_positive_bernstein_controls
    (m : ℕ) (c : Fin (m + 1) → ℝ) (hpos : ∀ k : Fin (m + 1), 0 < c k) :
    let u : ℝ := 1 / Real.sqrt 2
    (2 * u ^ 2 - 1) ^ 2 = 0 ∧
      0 < ∑ k : Fin (m + 1), c k * u ^ (k : ℕ) * (1 - u) ^ (m - (k : ℕ)) := by
  intro u
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu_pos : 0 < u := div_pos (by norm_num) hsqrt_pos
  have hu_lt_one : u < 1 := by
    have hgt : (1 : ℝ) < Real.sqrt 2 := by
      have h1 : (1 : ℝ) = Real.sqrt 1 := by simp
      rw [h1]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact (div_lt_one hsqrt_pos).mpr hgt
  have h1mu_pos : 0 < 1 - u := by linarith
  constructor
  · have hu2 : u ^ 2 = 1 / 2 := by
      dsimp only [u]
      rw [div_pow, one_pow, hsqrt_sq]
    rw [hu2]
    norm_num
  · refine Finset.sum_pos ?_ Finset.univ_nonempty
    intro k _
    have hterm1 : 0 < u ^ (k : ℕ) := pow_pos hu_pos _
    have hterm2 : 0 < (1 - u) ^ (m - (k : ℕ)) := pow_pos h1mu_pos _
    exact mul_pos (mul_pos (hpos k) hterm1) hterm2

/-- Exact degree-12 Bernstein controls of `T_6(2u - 1)^2` on `[0, 1]`. -/
def cheb6SqBernstein : Fin 13 → ℚ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -11
  | ⟨2, _⟩ => 81
  | ⟨3, _⟩ => -1527 / 5
  | ⟨4, _⟩ => 3717 / 5
  | ⟨5, _⟩ => -3713 / 3
  | ⟨6, _⟩ => 48305 / 33
  | ⟨7, _⟩ => -3713 / 3
  | ⟨8, _⟩ => 3717 / 5
  | ⟨9, _⟩ => -1527 / 5
  | ⟨10, _⟩ => 81
  | ⟨11, _⟩ => -11
  | ⟨12, _⟩ => 1

/-- **H5b part 2**: Sharp Vandermonde degree-6 Bernstein convolution weight sum
is `924` (not `2800`), `T_6(2u - 1)^2` has exact degree-12 Bernstein controls
`cheb6SqBernstein` whose maximum is `48305 / 33 > 1463` (attained at `k = 6`),
and `0 <= T_6(2u - 1)^2 <= 1` on `[0, 1]` with `T_6(1)^2 = 1`. -/
theorem vandermonde_sharp_924_and_chebyshev_inflation :
    (∑ k ∈ Finset.range 7, Nat.choose 6 k * Nat.choose 6 (6 - k) = 924) ∧
    (924 * 3 < 2800) ∧
    (∀ u : ℝ,
      (32 * (2 * u - 1) ^ 6 - 48 * (2 * u - 1) ^ 4 + 18 * (2 * u - 1) ^ 2 - 1) ^ 2 =
        ∑ k : Fin 13,
          (cheb6SqBernstein k : ℝ) * (Nat.choose 12 k : ℝ) * u ^ (k : ℕ) * (1 - u) ^ (12 - (k : ℕ))) ∧
    (∀ k : Fin 13, cheb6SqBernstein k ≤ cheb6SqBernstein ⟨6, by decide⟩) ∧
    (cheb6SqBernstein ⟨6, by decide⟩ = 48305 / 33) ∧
    ((1463 : ℚ) < 48305 / 33) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (32 * (2 * u - 1) ^ 6 - 48 * (2 * u - 1) ^ 4 + 18 * (2 * u - 1) ^ 2 - 1) ^ 2 ≤ 1) := by
  refine ⟨by decide, by decide, ?_, ?_, by rfl, by norm_num, ?_⟩
  · intro u
    simp [Fin.sum_univ_succ, cheb6SqBernstein, Nat.choose]
    ring
  · intro k
    fin_cases k <;> norm_num [cheb6SqBernstein]
  · intro u hu0 hu1
    have hrem :
        1 - (32 * (2 * u - 1) ^ 6 - 48 * (2 * u - 1) ^ 4 + 18 * (2 * u - 1) ^ 2 - 1) ^ 2 =
          4 * u * (1 - u) *
            (32 * (2 * u - 1) ^ 5 - 32 * (2 * u - 1) ^ 3 + 6 * (2 * u - 1)) ^ 2 := by
      ring
    have hnonneg :
        0 ≤ 4 * u * (1 - u) *
          (32 * (2 * u - 1) ^ 5 - 32 * (2 * u - 1) ^ 3 + 6 * (2 * u - 1)) ^ 2 := by
      have h1 : 0 ≤ 4 * u * (1 - u) := by nlinarith
      exact mul_nonneg h1 (sq_nonneg _)
    linarith

end Navier.HypothesisFalsification
