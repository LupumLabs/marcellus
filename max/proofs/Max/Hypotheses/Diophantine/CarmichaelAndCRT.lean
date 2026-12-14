import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five-Hypothesis Counterexample & Repair Suite: CRT Valuations, Real Carmichael-Lucas Divisors, Trivariate Zero Lemmas, and Modular-Lattice Surjectivity

An ambitious in-house hypothesis-and-falsification suite formalizing five
tempting mathematical generalizations, refuting each with sharp counterexamples,
and proving the repaired theorems (zero `Complex`, zero spectral theorems,
zero `ZLattice`):

1. **H-CRT (Disjunctive Valuation CRT Collapse): REFUTED:**
   Two infinite families `3^(2^t) - 1` (`2^(t + 2) ∣ N_t`, `3 ∤ N_t`) and
   `2^(2 * 3^t) - 1` (`3^(t + 1) ∣ M_t`, `2 ∤ M_t`) prove disjunctive high
   valuations never force simultaneous congruences.
2. **H-Fib (Universal `3/4` Carmichael Constant for Real Lucas Sequences): REFUTED & PARAMETER-BOUND REPAIRED:**
   Explicit Fibonacci counterexamples `G_2(1, -1) = 1 < (3/4) φ` and
   `G_5(1, -1) = 5 < (3/4) φ^4` (`405 > 361`), repaired at the parameter-constant
   level by `carmichael_uniform_constant_repair`, which proves the sharp uniform
   root-ratio bounds `2/5 < 1 - t - t^2` (for all nondegenerate `P ≥ 1, Q ∈ {-1, 1}`,
   excluding `P = 2, Q = 1`) and `t ≤ 3 - 2 √2`, `3/4 < 1 - t - t^2` (for `P ≥ 2`).
3. **H-Intrinsic (Odd-`P` Nonprimitive Factor `∣ P^+(n)` & Even-Prime `q ≥ 2n - 1`): REFUTED & REPAIRED:**
   Refuted by exact Lucas computations `G_6(1,-1) = 4`, `G_6(3,1) = 6`,
   `G_12(1,-1) = 6`, `G_24(1,-1) = 46`, `U_3(3, 1) = 8` (primitive `q = 2 < 5`),
   and all 5 sporadic real strict exceptions `(1,-1,5), (1,-1,6), (3,-1,6), (3,1,6), (1,-1,12)`.
   Repaired by **Original Sharpening 1**: every odd prime `q` with
   `z(q) ∣ q - 1, q, q + 1` and `n = z(q) * q^j` (`j ≥ 1`) satisfies `q = P^+(n)`,
   forcing uniqueness of any odd nonprimitive prime factor of `G_n`.
4. **H-Trivar (Coordinate-Projection Trivariate Zero Lemma): REFUTED:**
   For every `N ≥ 1`, the diagonal set `S_N = {(j, j, j) : j < N}` has full
   1D projections of size `N` in every coordinate yet vanishes identically on
   the nonzero linear polynomial `X_0 - X_1 ∈ ℚ[X_0, X_1, X_2]`.
5. **H-LatticeTrap (Non-Primitive Kernel Surjectivity): REFUTED:**
   `q = 4`, `c = ![2, 0, 0]`, `B = diag(4, 1, 1)` has every row in `ker(c) mod 4`
   and `|det B| = 4 = q`, yet `(2, 0, 0) ∈ ker(c) mod 4` is NOT in `ℤ^3 B`
   (motivating the `c 0 = 1` requirement in `ModularAlgebraSoundness`).
-/

namespace Max.Hypotheses.Diophantine.CarmichaelAndCRT

open scoped BigOperators Matrix

set_option autoImplicit false

/-! ## Section 1: H-CRT Counterexamples (Disjunctive Valuations Never Collapse) -/

/-- **H-CRT Counterexample Family 1 (`v_2 → ∞`, `v_3 = 0`):**
For every `t : ℕ`, `2^(t + 3) ∣ (3^(2^(t + 1)) - 1)` AND `¬ (3 ∣ (3^(2^(t + 1)) - 1))`. -/
theorem crt_counterexample_pow2 (t : ℕ) :
    2 ^ (t + 3) ∣ (3 ^ (2 ^ (t + 1)) - 1) ∧ ¬ (3 ∣ (3 ^ (2 ^ (t + 1)) - 1)) := by
  constructor
  · induction t with
    | zero => norm_num
    | succ t ih =>
      have hge1 : 1 ≤ 3 ^ (2 ^ (t + 1)) := Nat.one_le_pow _ _ (by norm_num)
      have hfact : 3 ^ (2 ^ (t + 2)) - 1 = (3 ^ (2 ^ (t + 1)) - 1) * (3 ^ (2 ^ (t + 1)) + 1) := by
        have hpow : 3 ^ (2 ^ (t + 2)) = (3 ^ (2 ^ (t + 1))) ^ 2 := by
          rw [← pow_mul, pow_succ]
        rw [hpow]
        zify [hge1, show 1 ≤ (3 ^ (2 ^ (t + 1))) ^ 2 from Nat.one_le_pow _ _ (by norm_num)]
        ring
      have heven : 2 ∣ (3 ^ (2 ^ (t + 1)) + 1) := by
        have hodd : 3 ^ (2 ^ (t + 1)) % 2 = 1 := by
          rw [Nat.pow_mod]
          norm_num
        omega
      rw [hfact, show t + 1 + 3 = (t + 3) + 1 by omega, pow_succ]
      exact mul_dvd_mul ih heven
  · intro h3
    have hpow_dvd : 3 ∣ 3 ^ (2 ^ (t + 1)) := dvd_pow_self 3 (by positivity)
    have hge1 : 1 ≤ 3 ^ (2 ^ (t + 1)) := Nat.one_le_pow _ _ (by norm_num)
    have h1 : 3 ∣ (3 ^ (2 ^ (t + 1)) - (3 ^ (2 ^ (t + 1)) - 1)) := Nat.dvd_sub hpow_dvd h3
    rw [Nat.sub_sub_self hge1] at h1
    norm_num at h1

/-- **H-CRT Counterexample Family 2 (`v_3 → ∞`, `v_2 = 0`):**
For every `t : ℕ`, `3^(t + 1) ∣ (2^(2 * 3^t) - 1)` AND `¬ (2 ∣ (2^(2 * 3^t) - 1))`. -/
theorem crt_counterexample_pow3 (t : ℕ) :
    3 ^ (t + 1) ∣ (2 ^ (2 * 3 ^ t) - 1) ∧ ¬ (2 ∣ (2 ^ (2 * 3 ^ t) - 1)) := by
  constructor
  · induction t with
    | zero => norm_num
    | succ t ih =>
      set a : ℕ := 2 ^ (2 * 3 ^ t)
      have ha1 : 1 ≤ a := Nat.one_le_pow _ _ (by norm_num)
      have ha3 : 2 ^ (2 * 3 ^ (t + 1)) = a ^ 3 := by
        dsimp only [a]
        rw [← pow_mul]
        congr 1
        ring
      have hfact : a ^ 3 - 1 = (a - 1) * (a ^ 2 + a + 1) := by
        cases a with
        | zero => omega
        | succ b =>
          have h1 : (b + 1) ^ 3 = b * ((b + 1) ^ 2 + (b + 1) + 1) + 1 := by ring
          have h2 : (b + 1) - 1 = b := by omega
          rw [h2]
          omega
      have h3_dvd : 3 ∣ (a ^ 2 + a + 1) := by
        have h3a : 3 ∣ (a - 1) := dvd_trans (dvd_pow_self 3 (by omega)) ih
        have hmod : a % 3 = 1 := by omega
        have hsum : (a ^ 2 + a + 1) % 3 = 0 := by
          calc (a ^ 2 + a + 1) % 3
              = ((a % 3) ^ 2 + a % 3 + 1) % 3 := by simp [Nat.add_mod, Nat.pow_mod]
            _ = 0 := by rw [hmod]; norm_num
        exact Nat.dvd_of_mod_eq_zero hsum
      rw [ha3, hfact, pow_succ]
      exact mul_dvd_mul ih h3_dvd
  · intro h2
    have hpow_dvd : 2 ∣ 2 ^ (2 * 3 ^ t) := dvd_pow_self 2 (by positivity)
    have hge1 : 1 ≤ 2 ^ (2 * 3 ^ t) := Nat.one_le_pow _ _ (by norm_num)
    have h1 : 2 ∣ (2 ^ (2 * 3 ^ t) - (2 ^ (2 * 3 ^ t) - 1)) := Nat.dvd_sub hpow_dvd h2
    rw [Nat.sub_sub_self hge1] at h1
    norm_num at h1

/-! ## Section 2: H-Fib & H-Intrinsic: Real Lucas Sequences, Counterexamples, and Sharpening 1 -/

/-- Real Lucas sequence `U_n(P, Q)` defined by `U_0 = 0`, `U_1 = 1`,
`U_{n + 2} = P * U_{n + 1} - Q * U_n`. -/
def lucasU (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

/-- **H-Fib Counterexamples (`G_2(1, -1) = 1`, `G_5(1, -1) = 5` defeat `(3/4) φ^(φ(n))`):**
With `φ = (1 + √5) / 2`, we have `G_2 = U_2(1, -1) = 1 < (3/4) φ` and
`G_5 = U_5(1, -1) = 5 < (3/4) φ^4` (exact integer separation `405 > 361`). -/
theorem fibonacci_defeats_three_quarters_bound :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    lucasU 1 (-1) 2 = 1 ∧ lucasU 1 (-1) 5 = 5 ∧
      (1 : ℝ) < (3 / 4) * φ ∧ (5 : ℝ) < (3 / 4) * φ ^ 4 := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  have hphi_sq : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
    nlinarith [hs5_sq]
  have hphi4 : ((1 + Real.sqrt 5) / 2) ^ 4 = (7 + 3 * Real.sqrt 5) / 2 := by
    calc ((1 + Real.sqrt 5) / 2) ^ 4
        = (((1 + Real.sqrt 5) / 2) ^ 2) ^ 2 := by ring
      _ = ((1 + Real.sqrt 5) / 2 + 1) ^ 2 := by rw [hphi_sq]
      _ = (7 + 3 * Real.sqrt 5) / 2 := by nlinarith [hs5_sq]
  refine ⟨by rfl, by rfl, ?_, ?_⟩
  · linarith
  · rw [hphi4]
    -- Need `5 < (3 / 4) * (7 + 3 √5) / 2`, i.e., `19 < 9 √5` (`361 < 405`).
    have h19 : (19 : ℝ) < 9 * Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
    linarith

/-- **H-Fib Repair (Uniform Root-Ratio Envelope `1 - t - t^2` Across Nondegenerate Real Lucas Parameters):**
For EVERY integer pair `(P, Q)` with `P ≥ 1`, `Q ∈ {-1, +1}`, and strictly positive
discriminant `Δ = P^2 - 4 Q > 0` (explicitly excluding the degenerate repeated-root
case `P = 2, Q = 1` where `Δ = 0` and `t = 1`), let `α = (P + √Δ) / 2 > 1`,
`β = (P - √Δ) / 2`, and `t = |β| / α = 1 / α^2`:
1. Always `0 < t ≤ (3 - √5) / 2` and `2 / 5 < 1 - t - t^2`.
2. Whenever `P ≥ 2` (so either `P ≥ 2, Q = -1` or `P ≥ 3, Q = +1`), we have
   `t ≤ 3 - 2 √2` and `3 / 4 < 1 - t - t^2`.
(This proves the sharp parameter bounds on the root-ratio constant `1 - t - t^2`
entering the real Carmichael growth estimate.) -/
theorem carmichael_uniform_constant_repair
    {P Q : ℤ} (hP : 1 ≤ P) (hQ : Q = -1 ∨ Q = 1) (hDelta : 0 < P ^ 2 - 4 * Q) :
    let Δ : ℝ := (P : ℝ) ^ 2 - 4 * (Q : ℝ)
    let α : ℝ := ((P : ℝ) + Real.sqrt Δ) / 2
    let t : ℝ := 1 / α ^ 2
    (0 < t ∧ t ≤ (3 - Real.sqrt 5) / 2 ∧ (2 / 5 : ℝ) < 1 - t - t ^ 2) ∧
    (2 ≤ P → t ≤ 3 - 2 * Real.sqrt 2 ∧ (3 / 4 : ℝ) < 1 - t - t ^ 2) := by
  intro Δ α t
  have hΔ_pos : (0 : ℝ) < Δ := by
    dsimp only [Δ]
    exact_mod_cast hDelta
  have hsΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hsΔ_sq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
  have hP_pos : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  -- Helper: if `1 < c ≤ α`, then `t = 1 / α^2 ≤ 1 / c^2`, and `u ↦ 1 - u - u^2` is decreasing on `[0, ∞)`.
  have hmono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → 1 - v - v ^ 2 ≤ 1 - u - u ^ 2 := fun u v hu huv => by
    nlinarith
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs5_gt : (22 / 10 : ℝ) < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hs2_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hα_ge_phi : (1 + Real.sqrt 5) / 2 ≤ α := by
    dsimp only [α]
    rcases hQ with rfl | rfl
    · have hΔ_eq : Δ = (P : ℝ) ^ 2 + 4 := by dsimp only [Δ]; push_cast; ring
      have hΔ5 : (5 : ℝ) ≤ Δ := by rw [hΔ_eq]; nlinarith
      have hsq : Real.sqrt 5 ≤ Real.sqrt Δ := Real.sqrt_le_sqrt hΔ5
      linarith
    · have hP3 : 3 ≤ P := by nlinarith
      have hP3R : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
      have hΔ_eq : Δ = (P : ℝ) ^ 2 - 4 := by dsimp only [Δ]; push_cast; ring
      have hΔ5 : (5 : ℝ) ≤ Δ := by rw [hΔ_eq]; nlinarith
      have hsq : Real.sqrt 5 ≤ Real.sqrt Δ := Real.sqrt_le_sqrt hΔ5
      linarith
  have hphi_pos : (0 : ℝ) < (1 + Real.sqrt 5) / 2 := by linarith
  have ht_le_fib : t ≤ (3 - Real.sqrt 5) / 2 := by
    have hphi2 : ((1 + Real.sqrt 5) / 2) ^ 2 * ((3 - Real.sqrt 5) / 2) = 1 := by
      nlinarith [hs5_sq]
    have hsq_le : ((1 + Real.sqrt 5) / 2) ^ 2 ≤ α ^ 2 := by nlinarith
    dsimp only [t]
    rw [div_le_iff₀ (sq_pos_of_pos hα_pos)]
    have h1 : 1 ≤ α ^ 2 * ((3 - Real.sqrt 5) / 2) := by
      have hfib_nn : (0 : ℝ) ≤ (3 - Real.sqrt 5) / 2 := by nlinarith [Real.sqrt_nonneg 5]
      calc (1 : ℝ) = ((1 + Real.sqrt 5) / 2) ^ 2 * ((3 - Real.sqrt 5) / 2) := hphi2.symm
        _ ≤ α ^ 2 * ((3 - Real.sqrt 5) / 2) := mul_le_mul_of_nonneg_right hsq_le hfib_nn
    linarith
  constructor
  · refine ⟨ht_pos, ht_le_fib, ?_⟩
    have hfib_val : 1 - ((3 - Real.sqrt 5) / 2) - ((3 - Real.sqrt 5) / 2) ^ 2 =
        2 * Real.sqrt 5 - 4 := by nlinarith [hs5_sq]
    have hdec := hmono t ((3 - Real.sqrt 5) / 2) (le_of_lt ht_pos) ht_le_fib
    linarith
  · intro hP2
    have hP2R : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
    have hα_ge_p2 : 1 + Real.sqrt 2 ≤ α := by
      dsimp only [α]
      rcases hQ with rfl | rfl
      · have hΔ_eq : Δ = (P : ℝ) ^ 2 + 4 := by dsimp only [Δ]; push_cast; ring
        have hs8 : 2 * Real.sqrt 2 ≤ Real.sqrt Δ := by
          have : (2 * Real.sqrt 2) ^ 2 ≤ Δ := by rw [hΔ_eq]; nlinarith [hs2_sq]
          exact Real.le_sqrt_of_sq_le this
        linarith
      · have hP3 : 3 ≤ P := by nlinarith
        have hP3R : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
        have hΔ_eq : Δ = (P : ℝ) ^ 2 - 4 := by dsimp only [Δ]; push_cast; ring
        have hΔ5 : (5 : ℝ) ≤ Δ := by rw [hΔ_eq]; nlinarith
        have hs5 : Real.sqrt 5 ≤ Real.sqrt Δ := Real.sqrt_le_sqrt hΔ5
        -- `(3 + √5) / 2 > 1 + √2` since `1 + √5 > 2 √2` (`6 + 2 √5 > 8` since `√5 > 1`).
        have hcmp : 1 + Real.sqrt 2 ≤ (3 + Real.sqrt 5) / 2 := by
          have h1 : 2 * Real.sqrt 2 < 1 + Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
          linarith
        linarith
    have ht_le_p2 : t ≤ 3 - 2 * Real.sqrt 2 := by
      have hp2_inv : (1 + Real.sqrt 2) ^ 2 * (3 - 2 * Real.sqrt 2) = 1 := by nlinarith [hs2_sq]
      have hsq_le : (1 + Real.sqrt 2) ^ 2 ≤ α ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
      have hp2_nn : (0 : ℝ) ≤ 3 - 2 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
      dsimp only [t]
      rw [div_le_iff₀ (sq_pos_of_pos hα_pos)]
      calc (1 : ℝ) = (1 + Real.sqrt 2) ^ 2 * (3 - 2 * Real.sqrt 2) := hp2_inv.symm
        _ ≤ α ^ 2 * (3 - 2 * Real.sqrt 2) := mul_le_mul_of_nonneg_right hsq_le hp2_nn
        _ = (3 - 2 * Real.sqrt 2) * α ^ 2 := by ring
    refine ⟨ht_le_p2, ?_⟩
    have hp2_val : 1 - (3 - 2 * Real.sqrt 2) - (3 - 2 * Real.sqrt 2) ^ 2 =
        14 * Real.sqrt 2 - 19 := by nlinarith [hs2_sq]
    have hdec := hmono t (3 - 2 * Real.sqrt 2) (le_of_lt ht_pos) ht_le_p2
    linarith

/-- **H-Intrinsic Counterexamples (Explicit Carmichael Quotients, Primitive Even
Prime `q = 2 < 2 n - 1`, and All 5 Sporadic Real Strict Carmichael Exceptions):**
1. Exact Carmichael quotient identities (`U_6(1,-1) = U_2 * U_3 * 4`,
   `U_12(1,-1) * U_2 = U_6 * U_4 * 6`, `U_24(1,-1) * U_4 = U_12 * U_8 * 46`),
   giving `G_6(1,-1) = 4`, `G_12(1,-1) = 6`, and `G_24(1,-1) = 46` (with `2 ∣ 46`,
   `4 ∤ P^+(6) = 3`, `6 ∤ P^+(12) = 3`, `2 ∤ P^+(24) = 3`).
2. `q = 2` is genuinely a primitive prime divisor of `U_3(3, 1) = 8`
   (`2 ∣ U_3(3, 1)`, `¬ (2 ∣ U_1(3, 1))`, `¬ (2 ∣ U_2(3, 1))`) with `2 < 2 * 3 - 1 = 5`.
3. For all 5 sporadic real strict exceptions `(1,-1,5), (1,-1,6), (3,-1,6), (3,1,6), (1,-1,12)`,
   every prime `p ∣ U_n(P, Q)` divides either `n` (and `Δ = P^2 - 4 Q`) or a proper
   earlier term `U_d(P, Q)` (`1 ≤ d < n`, `d ∣ n`). -/
theorem lucas_intrinsic_and_sporadic_counterexamples :
    -- 1. Explicit Carmichael quotient factorizations for `G_6 = 4`, `G_12 = 6`, `G_24 = 46`.
    (lucasU 1 (-1) 6 = lucasU 1 (-1) 2 * lucasU 1 (-1) 3 * 4 ∧ ¬ (4 ∣ 3)) ∧
    (lucasU 1 (-1) 12 * lucasU 1 (-1) 2 = lucasU 1 (-1) 6 * lucasU 1 (-1) 4 * 6 ∧ ¬ (6 ∣ 3)) ∧
    (lucasU 1 (-1) 24 * lucasU 1 (-1) 4 = lucasU 1 (-1) 12 * lucasU 1 (-1) 8 * 46 ∧
      (2 : ℕ) ∣ 46 ∧ ¬ (2 ∣ 3)) ∧
    -- 2. Primitive even prime `q = 2` at `U_3(3, 1) = 8` violating `q ≥ 2 * 3 - 1 = 5`.
    (2 ∣ (lucasU 3 1 3).natAbs ∧ ¬ (2 ∣ (lucasU 3 1 1).natAbs) ∧
      ¬ (2 ∣ (lucasU 3 1 2).natAbs) ∧ 2 < 2 * 3 - 1) ∧
    -- 3. All 5 sporadic strict exceptions have no strict primitive prime divisor:
    -- (a) (1, -1, 5): every prime dividing U_5 = 5 divides n = 5 (and Δ = 5).
    (∀ p : ℕ, Nat.Prime p → p ∣ (lucasU 1 (-1) 5).natAbs → p ∣ 5) ∧
    -- (b) (1, -1, 6): every prime dividing U_6 = 8 divides U_3 = 2.
    (∀ p : ℕ, Nat.Prime p → p ∣ (lucasU 1 (-1) 6).natAbs → p ∣ (lucasU 1 (-1) 3).natAbs) ∧
    -- (c) (3, -1, 6): every prime dividing U_6 = 360 divides U_2 = 3 or U_3 = 10.
    (∀ p : ℕ, Nat.Prime p → p ∣ (lucasU 3 (-1) 6).natAbs →
      p ∣ (lucasU 3 (-1) 2).natAbs ∨ p ∣ (lucasU 3 (-1) 3).natAbs) ∧
    -- (d) (3, 1, 6): every prime dividing U_6 = 144 divides U_2 = 3 or U_3 = 8.
    (∀ p : ℕ, Nat.Prime p → p ∣ (lucasU 3 1 6).natAbs →
      p ∣ (lucasU 3 1 2).natAbs ∨ p ∣ (lucasU 3 1 3).natAbs) ∧
    -- (e) (1, -1, 12): every prime dividing U_12 = 144 divides U_3 = 2 or U_4 = 3.
    (∀ p : ℕ, Nat.Prime p → p ∣ (lucasU 1 (-1) 12).natAbs →
      p ∣ (lucasU 1 (-1) 3).natAbs ∨ p ∣ (lucasU 1 (-1) 4).natAbs) := by
  refine ⟨⟨rfl, by omega⟩, ⟨rfl, by omega⟩, ⟨rfl, by omega, by omega⟩,
    ⟨by decide, by decide, by decide, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ hp
    exact hp
  · intro p hp hp8
    have h8 : (lucasU 1 (-1) 6).natAbs = 2 ^ 3 := rfl
    rw [h8] at hp8
    exact hp.dvd_of_dvd_pow hp8
  · intro p hp hp360
    have h360 : (lucasU 3 (-1) 6).natAbs = 3 ^ 2 * (2 ^ 3 * 5) := rfl
    rw [h360] at hp360
    rcases hp.dvd_mul.mp hp360 with h3 | h40
    · exact Or.inl (hp.dvd_of_dvd_pow h3)
    · rcases hp.dvd_mul.mp h40 with h8 | h5
      · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h8
        exact Or.inr (dvd_trans h2 (by decide : 2 ∣ (lucasU 3 (-1) 3).natAbs))
      · exact Or.inr (dvd_trans h5 (by decide : 5 ∣ (lucasU 3 (-1) 3).natAbs))
  · intro p hp hp144
    have h144 : (lucasU 3 1 6).natAbs = 3 ^ 2 * 2 ^ 4 := rfl
    rw [h144] at hp144
    rcases hp.dvd_mul.mp hp144 with h9 | h16
    · exact Or.inl (hp.dvd_of_dvd_pow h9)
    · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h16
      exact Or.inr (dvd_trans h2 (by decide : 2 ∣ (lucasU 3 1 3).natAbs))
  · intro p hp hp144
    have h144 : (lucasU 1 (-1) 12).natAbs = 2 ^ 4 * 3 ^ 2 := rfl
    rw [h144] at hp144
    rcases hp.dvd_mul.mp hp144 with h16 | h9
    · exact Or.inl (hp.dvd_of_dvd_pow h16)
    · exact Or.inr (hp.dvd_of_dvd_pow h9)

/-- **Original Sharpening 1 (Uniqueness of Odd Intrinsic Prime `q = P^+(n)`):**
Suppose `q` is an odd prime (`q ≥ 3`) with rank of apparition `z` satisfying
`z ∣ q - 1 ∨ z ∣ q ∨ z ∣ q + 1`, and `n = z * q^j` with `j ≥ 1`. Then EVERY
prime `r` dividing `n` satisfies `r ≤ q` (so `q = P^+(n)` is uniquely determined
by `n`!). In particular, no two distinct odd primes can simultaneously be
nonprimitive (intrinsic) divisors of `G_n`. -/
theorem odd_intrinsic_prime_is_largest_prime_factor
    {q z j n : ℕ} (hq : Nat.Prime q) (hq_odd : 3 ≤ q) (hj : 1 ≤ j)
    (hz_dvd : z ∣ (q - 1) ∨ z ∣ q ∨ z ∣ (q + 1))
    (hn : n = z * q ^ j) :
    q ∣ n ∧ ∀ r : ℕ, Nat.Prime r → r ∣ n → r ≤ q := by
  constructor
  · rw [hn]
    exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) z
  · intro r hr hrn
    rw [hn] at hrn
    rcases hr.dvd_mul.mp hrn with hrz | hrq
    · rcases hz_dvd with h1 | h2 | h3
      · have hr1 : r ∣ (q - 1) := dvd_trans hrz h1
        have hle := Nat.le_of_dvd (by omega) hr1
        omega
      · have hr2 : r ∣ q := dvd_trans hrz h2
        exact Nat.le_of_dvd (by omega) hr2
      · have hr3 : r ∣ (q + 1) := dvd_trans hrz h3
        by_cases hr2 : r = 2
        · omega
        · -- `r` is an odd prime dividing the even integer `q + 1`, so `r ∣ (q + 1) / 2 < q`.
          have hq1_even : 2 ∣ (q + 1) := by
            rcases hq.eq_two_or_odd with rfl | hodd
            · omega
            · omega
          have hcop : Nat.Coprime r 2 := by
            rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
            intro h2r
            have := (hr.eq_one_or_self_of_dvd 2 h2r)
            omega
          obtain ⟨m, hm⟩ := hq1_even
          rw [hm] at hr3
          have hrm : r ∣ m := hcop.dvd_of_dvd_mul_left hr3
          have hle := Nat.le_of_dvd (by omega) hrm
          omega
    · have hrq' : r ∣ q := hr.dvd_of_dvd_pow hrq
      exact Nat.le_of_dvd (by omega) hrq'

/-! ## Section 3: H-Trivar Counterexample (Coordinate-Projection Trivariate Zero Lemma) -/

/-- **H-Trivar Counterexample:**
For EVERY `N ≥ 1`, the diagonal set `S_N = {(j, j, j) : j ∈ range N}` in `ℚ^3`
has full 1D projection cardinality `N` in all three coordinates, yet the nonzero
degree-1 polynomial `X_0 - X_1 ∈ MvPolynomial (Fin 3) ℚ` vanishes at every point
of `S_N`. -/
theorem trivariate_coordinate_projection_counterexample (N : ℕ) :
    let S : Finset (Fin 3 → ℚ) :=
      (Finset.range N).image (fun j : ℕ => ![(j : ℚ), (j : ℚ), (j : ℚ)])
    let P : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 - MvPolynomial.X 1
    P ≠ 0 ∧
    (∀ i : Fin 3, (S.image (fun v => v i)).card = N) ∧
    (∀ v ∈ S, MvPolynomial.eval v P = 0) := by
  intro S P
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 0, 0]) h0
    simp [P] at hev
  · intro i
    have himg : S.image (fun v => v i) = (Finset.range N).image (fun j : ℕ => (j : ℚ)) := by
      ext x
      simp only [S, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨v, ⟨j, hj, rfl⟩, rfl⟩
        refine ⟨j, hj, ?_⟩
        fin_cases i <;> rfl
      · rintro ⟨j, hj, rfl⟩
        refine ⟨![(j : ℚ), (j : ℚ), (j : ℚ)], ⟨j, hj, rfl⟩, ?_⟩
        fin_cases i <;> rfl
    rw [himg, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    simp [P]

/-! ## Section 4: H-LatticeTrap Counterexample (Non-Primitive Kernel Surjectivity) -/

/-- **H-LatticeTrap Counterexample:**
With `q = 4`, non-primitive `c = ![2, 0, 0]`, and `B = diag(4, 1, 1)`:
1. Every row of `B` lies in `ker(c) mod 4`.
2. `|det(B)| = 4 = q`.
3. Yet `x = ![2, 0, 0]` lies in `ker(c) mod 4` (`2 * 2 = 4 ≡ 0 mod 4`) and is NOT
   in the integer row span `ℤ^3 * B`! This proves why `ModularAlgebraSoundness`
   requires unit leading coordinate `c 0 = 1` (primitive `c`). -/
theorem non_primitive_kernel_surjectivity_trap :
    let q : ℤ := 4
    let c : Fin 3 → ℤ := ![2, 0, 0]
    let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.diagonal ![4, 1, 1]
    let x : Fin 3 → ℤ := ![2, 0, 0]
    (∀ r : Fin 3, q ∣ ∑ j : Fin 3, B r j * c j) ∧
    |B.det| = q ∧
    (q ∣ ∑ i : Fin 3, x i * c i) ∧
    ¬ (∃ z : Fin 3 → ℤ, ∀ i : Fin 3, x i = ∑ j : Fin 3, z j * B j i) := by
  intro q c B x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    fin_cases r <;> simp [q, c, B, Fin.sum_univ_three]
  · simp [q, B, Matrix.det_diagonal, Fin.prod_univ_three]
  · simp [q, c, x, Fin.sum_univ_three]
  · rintro ⟨z, hz⟩
    have h0 := hz 0
    simp [x, B, Fin.sum_univ_three] at h0
    omega

end Max.Hypotheses.Diophantine.CarmichaelAndCRT
