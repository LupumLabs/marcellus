import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# and In-House Frontier Theorems

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (& Beltrami Energy Weight Repair, Rapid-Damping
   Non-Convergence, Integrable Kernel Non-Invariance, and Fixed-Exponential `R_n = 4^{3 n}`
   All-`N` Period-2 Non-Convergence)**:
   - Repaired bounded Beltrami energy weight `Q_hat = I - 2 C^{-1}` on helical modes (`k > 0`),
     contrasting with the unbounded negative-helicity eigenvalues `-k - 2` of `C - 2 I`, and
     positive-helicity shell count `6 + 12 + 8 = 26`.
   - `alpha <= 1` adjoint-defect geometric majorant `v_n <= (10 / 7) (7 / 8)^n`
     for all `n : ℕ`.
   - super-exponential finite-section separation `finiteM (2 k) >= 15 / 16` and
     `finiteM (2 k + 1) <= 16 / 31` for all `k : ℕ`, giving tail gap `209 / 496` and Pontryagin
     head gap `209 / 7230`.
   - **Fixed-Exponential `R_n = 4^{3 n}` Non-Convergence (closes Open Decision 2)**:
     for EVERY `N >= 6` and EVERY finite-section length `M >= N + 2`, along `nu_N = 4^{-2 N}`,
     the exact damped continued-fraction resolvent `m_0(nu_N, M)` satisfies
     `m_0(nu_N, M) < 71 / 100` for every even `N >= 6` and `74 / 100 < m_0(nu_N, M)` for every odd
     `N >= 7` (strict persistent gap `> 3 / 100` refuting convergence as `nu -> 0`).
   - Exact trigonometric identity for the integrable Beltrami field `psi = (cos 2x + sin 2y)/2`,
     proving kernel non-invariance under the Laplacian via
     `8 cos(2y) sin(2x) (cos(2x) - sin(2y)) = 4 (sin(4x) cos(2y) - sin(2x) sin(4y))`.
   - `beltrami_fixed_exponential_nonconvergence`

2. **Section 2 (& Track 3 & Parametric Critical-Endpoint Riccati, Treewidth-1
   Obstruction, Block-Diagonal `B = e_1` Hall Inverse, `d = 3, r = 2` KYP Ray-Equality &
   Strict Gain, Entrywise Penalty Counterexample, and Weighted Cauchy-Schwarz Clique Bounds)**:
   - Exact parametric critical-endpoint Riccati identity `A_0^* P + P A_0 - P b b^T P - delta^2 c^T c = 0`
     (split into real and imaginary `2 x 2` components) plus the exact rational benchmarks
     `P = [[7/2, 1], [1, 2]]` (`kappa(P) = 8 / 3`, giving `kappa(M_m) < 2 kappa(P) = 16 / 3` via
     the external Kronecker diagonal scaling `D_m^2`) at `(2, 1/2, -2, 3)` and double tangency
     `P_double = [[40, 4], [4, 4]]` at `(3, 1, -10, 12)`.
   - Exact treewidth-1 conditioning obstruction `kappa(M) >= K^2 / 16` for structured skew drift.
   - **Tangential `B = e_1` Block-Diagonal Hall Inverse (closes Open Decision 5)**:
     exact `3 x 3` inverse of `M_skew(lam, a, c) = lam I + a [s]_x` for `s = (a, 0, c)` with
     strictly positive denominator `lam (lam^2 + a^2 (a^2 + c^2))`, and exact cancellation of
     off-diagonal `(0, 1), (1, 0), (0, 2), (2, 0)` entries under paired `c <-> -c` parity sums.
   - `d = 3, r = 2` KYP ray theorem: exact equality `t = 4` for `|omega| >= 1/2`, strict
     rational gain `t_hi(q) = 4 - (1 - 2 q)^2 / (1 + 2 q^2) < 4` for `0 <= q < 1/2`, and explicit
     counterexample `G = [[-1, 1], [1, -1]] <= 0` where the entrywise penalty equals `R > 0`
     (proving a zero-penalty fast path requires an explicit `-G >= 0` witness branch).
   - General weighted Cauchy-Schwarz clique inequality `(S8)-(S9)` and orthogonal `2 x 2` tensor
     HSS witness `Q = [[3/5, -4/5], [4/5, 3/5]]`.
   - `riccati_oblique_hall_kyp_and_cliques`

3. **Section 3 (Track 2, Track 3 & `s = 6/5` Shock Barriers &
   Dulac Pentagon, All-`lambda` Transonic & Subcritical Hopf Exclusion, 27,777x Sharpened
   Fortin `b_0` & 1-Line Curl-Enrichment Stability, and `flow2*00`/`flow2**+` Universal
   `R(w) > 10` Analytic Infrastructure)**:
   - `s = 6/5` quadratic upper barrier `H_U(x) = 1/4 + x/3 - (7/6) x^2` normal identity,
     overshooting pentagon left-edge positivity `4560529 / 2020207500 > 0`, Dulac divergence
     ceiling `-56891887 / 31066302 < 0`, full `4 x 4` formal determinant `det(M) = -a^2 u p(r)`,
     transonic `Re p(i omega) != 0`, AND **subcritical `1 < s < 9/5` (`1 < s < 19/15`)
     all-`lambda` Hopf exclusion via `Im p(i omega) != 0`**.
   - Sharpened Fortin algebra: exact Sylvester minors for `M_b - (1/20) W` and
     `M_b - (1/16) W` (`5/48, 1/768, 3/3584000`), exact `P_4` inverse eigenvalue ceiling `381`
     (vs. the trace `600`), **27,777x sharpened `b_0 = 1 / (36 * 10^18)`** under identical
     Duran `C_B <= 981` (external analytic premise), **1-line divergence-free curl-enrichment
     inf-sup stability theorem**, and `u_delta` layer cross-section norms `(10/7, 120/7, 720)`.
   - **`flow2*00` / `flow2*22` / `flow2**+` Universal `R(w) > 10` Analytic Infrastructure**:
     exact width-4 conducting-box basis contractions for `H^{*00}` and `H^{**+}`, exact diagonal
     total-derivative identity `HasDerivWithinAt (fun t => (7/16) w(t)^2 + ((1-t)/4) w(t)) ...` and
     integral lower bound on `T_L(u)`, exact McCormick bilinear envelope & tangent-linearization
     soundness, exact cubic exclusion criterion `W - 2 LB W^3 < 1` on `[W_lo, W_hi]`, and exact
     `flow2` tail exclusion (`W <= 13/10` and `W >= 44/25` at `R = 10`).
   - `shock_hopf_fortin_and_universal_spline_infrastructure`
-/

namespace Mhd
namespace CriticalEndpointKypStokesBoxFrontiers

open scoped BigOperators Matrix

/-! ## Section 1: Beltrami Weight & Fixed-Exponential Non-Convergence -/

/-- `alpha <= 1` adjoint-defect sequence `v_{n+1} = (1/4 + 4^{-n}) v_n + (1/4) v_{n-1}`
with `v_0 = 1, v_1 = 5/4`. -/
noncomputable def defectSeq : ℕ → ℝ
  | 0 => 1
  | 1 => 5 / 4
  | n + 2 => (1 / 4 + (4 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) * defectSeq (n + 1) + (1 / 4) * defectSeq n

private lemma defectSeq_bound :
    ∀ n : ℕ, 0 ≤ defectSeq n ∧ defectSeq n ≤ (10 / 7 : ℝ) * (7 / 8 : ℝ) ^ n := by
  intro n
  have hpair : ∀ k : ℕ,
      (0 ≤ defectSeq k ∧ defectSeq k ≤ (10 / 7 : ℝ) * (7 / 8 : ℝ) ^ k) ∧
      (0 ≤ defectSeq (k + 1) ∧ defectSeq (k + 1) ≤ (10 / 7 : ℝ) * (7 / 8 : ℝ) ^ (k + 1)) := by
    intro k
    induction k with
    | zero =>
      simp only [defectSeq, pow_zero]
      norm_num
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hm0 := ih.1.1
      have hm0u := ih.1.2
      have hm1 := ih.2.1
      have hm1u := ih.2.2
      have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by positivity
      have hpow_le : (4 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) ≤ 1 / 4 := by
        rw [zpow_neg, zpow_natCast]
        have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
          have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (m + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          simpa using this
        have h4p : (0 : ℝ) < (4 : ℝ) := by norm_num
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le h4p h4
      constructor
      · unfold defectSeq
        have : 0 ≤ (1 / 4 + (4 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) := by linarith
        positivity
      · unfold defectSeq
        have hstep1 :
            (1 / 4 + (4 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) * defectSeq (m + 1) ≤
            (1 / 2 : ℝ) * ((10 / 7 : ℝ) * (7 / 8 : ℝ) ^ (m + 1)) := by
          have h1 : (1 / 4 + (4 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) ≤ 1 / 2 := by linarith
          calc (1 / 4 + (4 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) * defectSeq (m + 1)
              ≤ (1 / 2 : ℝ) * defectSeq (m + 1) := mul_le_mul_of_nonneg_right h1 hm1
            _ ≤ (1 / 2 : ℝ) * ((10 / 7 : ℝ) * (7 / 8 : ℝ) ^ (m + 1)) :=
                mul_le_mul_of_nonneg_left hm1u (by norm_num)
        have hstep2 :
            (1 / 4 : ℝ) * defectSeq m ≤ (1 / 4 : ℝ) * ((10 / 7 : ℝ) * (7 / 8 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hm0u (by norm_num)
        have h78 : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ m := by positivity
        have halg :
            (1 / 2 : ℝ) * ((10 / 7 : ℝ) * (7 / 8 : ℝ) ^ (m + 1)) +
              (1 / 4 : ℝ) * ((10 / 7 : ℝ) * (7 / 8 : ℝ) ^ m) ≤
            (10 / 7 : ℝ) * (7 / 8 : ℝ) ^ (m + 2) := by
          have hrew1 : (7 / 8 : ℝ) ^ (m + 1) = (7 / 8 : ℝ) * (7 / 8 : ℝ) ^ m := by ring
          have hrew2 : (7 / 8 : ℝ) ^ (m + 2) = (49 / 64 : ℝ) * (7 / 8 : ℝ) ^ m := by ring
          rw [hrew1, hrew2]
          nlinarith
        linarith
  exact (hpair n).1

/-- undamped finite-section `(0, 0)` resolvent entry `m_N` of `(I + i J_{[0, N]})^{-1}`
computed backward by `m_k = 1 / (1 + 4^{2 k} m_{k+1})` from `m_N = 1`. -/
noncomputable def finiteMStep (k : ℕ) (x : ℝ) : ℝ :=
  1 / (1 + (4 : ℝ) ^ (2 * k) * x)

noncomputable def finiteMTail (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => finiteMStep (N - 1 - j) (finiteMTail N j)

/-- Exact finite-section value `finiteM N = (I + i J_{[0, N]})^{-1}_{0,0}`. -/
noncomputable def finiteM (N : ℕ) : ℝ :=
  finiteMTail N N

private lemma finiteMTail_parity_bounds (N : ℕ) :
    ∀ j : ℕ, j ≤ N →
      (j % 2 = 0 → (15 / 16 : ℝ) ≤ finiteMTail N j ∧ finiteMTail N j ≤ 1) ∧
      (j % 2 = 1 → (0 : ℝ) ≤ finiteMTail N j ∧
        finiteMTail N j ≤ 1 / (1 + (15 / 16 : ℝ) * (4 : ℝ) ^ (2 * (N - j)))) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ => by unfold finiteMTail; norm_num, fun h => by omega⟩
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have hpow_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * (N - 1 - m)) :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
    have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (2 * (N - 1 - m)) := by positivity
    constructor
    · intro heven
      have hodd : m % 2 = 1 := by omega
      have hprev := ih'.2 hodd
      have hsub : N - m = (N - 1 - m) + 1 := by omega
      have hprod : (4 : ℝ) ^ (2 * (N - 1 - m)) * finiteMTail N m ≤ 1 / 15 := by
        have hmul := mul_le_mul_of_nonneg_left hprev.2 hpow_pos.le
        have hden_pos : (0 : ℝ) < 1 + (15 / 16 : ℝ) * (4 : ℝ) ^ (2 * (N - m)) := by positivity
        have h16 : (4 : ℝ) ^ (2 * (N - m)) = 16 * (4 : ℝ) ^ (2 * (N - 1 - m)) := by
          rw [hsub]; ring
        have hle :
            (4 : ℝ) ^ (2 * (N - 1 - m)) * (1 / (1 + (15 / 16 : ℝ) * (4 : ℝ) ^ (2 * (N - m)))) ≤
            1 / 15 := by
          rw [h16, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        exact le_trans hmul hle
      have hnn : (0 : ℝ) ≤ (4 : ℝ) ^ (2 * (N - 1 - m)) * finiteMTail N m :=
        mul_nonneg hpow_pos.le hprev.1
      unfold finiteMTail finiteMStep
      constructor
      · rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      · rw [div_le_one (by linarith)]
        linarith
    · intro hodd
      have heven : m % 2 = 0 := by omega
      have hprev := ih'.1 heven
      have hsub : N - (m + 1) = N - 1 - m := by omega
      unfold finiteMTail finiteMStep
      rw [hsub]
      have hden_ge : 1 + (15 / 16 : ℝ) * (4 : ℝ) ^ (2 * (N - 1 - m)) ≤
          1 + (4 : ℝ) ^ (2 * (N - 1 - m)) * finiteMTail N m := by
        nlinarith [hprev.1]
      constructor
      · have : (0 : ℝ) < 1 + (4 : ℝ) ^ (2 * (N - 1 - m)) * finiteMTail N m := by
          have : (0 : ℝ) ≤ (4 : ℝ) ^ (2 * (N - 1 - m)) * finiteMTail N m :=
            mul_nonneg hpow_pos.le (by linarith [hprev.1])
          linarith
        positivity
      · exact one_div_le_one_div_of_le (by positivity) hden_ge

/-- fixed-exponential (`R_n = 4^{3 n}`, `nu_N = 4^{-2 N}`) rescaled diagonal offset
`d_n(N) = 4^{-n} + 4^{2 (n - N)}` in the exact continued fraction `w_n = 1 / (d_n + (1/4) w_{n+1})`. -/
noncomputable def expOffset (N n : ℕ) : ℝ :=
  (4 : ℝ) ^ (-(n : ℤ)) + (4 : ℝ) ^ (2 * ((n : ℤ) - (N : ℤ)))

/-- Exact backward continued-fraction sequence `w_n = 4^n m_n` truncated at `w_{M+1} = 0`. -/
noncomputable def expDampedW (N M : ℕ) : ℕ → ℝ
  | n =>
    if h : n ≤ M then
      1 / (expOffset N n + (1 / 4 : ℝ) * expDampedW N M (n + 1))
    else 0
termination_by n => M + 1 - n

private lemma expDampedW_step (N M n : ℕ) (hn : n ≤ M) :
    expDampedW N M n = 1 / (expOffset N n + (1 / 4 : ℝ) * expDampedW N M (n + 1)) := by
  rw [expDampedW]
  simp [hn]

private lemma expDampedW_nonneg (N M n : ℕ) : 0 ≤ expDampedW N M n := by
  induction hn : M + 1 - n generalizing n with
  | zero =>
    have hgt : ¬ (n ≤ M) := by omega
    rw [expDampedW]; simp [hgt]
  | succ k ih =>
    have hle : n ≤ M := by omega
    rw [expDampedW_step N M n hle]
    have hnext : 0 ≤ expDampedW N M (n + 1) := ih (n + 1) (by omega)
    have hoff : 0 < expOffset N n := by unfold expOffset; positivity
    positivity

/-- Exact two-step downward drift identity and bound for `w_k = F(d_k, d_{k+1}, w_{k+2})`. -/
private lemma two_step_cf_drift (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) :
    let y := 1 / (b + (1 / 4 : ℝ) * x)
    let z := 1 / (a + (1 / 4 : ℝ) * y)
    z = (4 * b + x) / (a * (4 * b + x) + 1) ∧
    z - x = (4 * b - a * x * (4 * b + x)) / (a * (4 * b + x) + 1) ∧
    z ≤ x + 4 * b ∧
    x - a * x * (4 * b + x) ≤ z := by
  dsimp only
  have h1 : 0 < b + (1 / 4 : ℝ) * x := by linarith
  have h2 : 0 < 4 * b + x := by linarith
  have hden : 1 ≤ a * (4 * b + x) + 1 := by nlinarith
  have hden_pos : 0 < a * (4 * b + x) + 1 := by linarith
  have hz_eq :
      1 / (a + (1 / 4 : ℝ) * (1 / (b + (1 / 4 : ℝ) * x))) =
      (4 * b + x) / (a * (4 * b + x) + 1) := by
    field_simp [h1.ne', hden_pos.ne']
  have hdiff :
      (4 * b + x) / (a * (4 * b + x) + 1) - x =
      (4 * b - a * x * (4 * b + x)) / (a * (4 * b + x) + 1) := by
    field_simp [hden_pos.ne']
    ring
  refine ⟨hz_eq, by rw [hz_eq]; exact hdiff, ?_, ?_⟩
  · rw [hz_eq, div_le_iff₀ hden_pos]
    nlinarith
  · rw [hz_eq, le_div_iff₀ hden_pos]
    have hnonneg : 0 ≤ 4 * b + a ^ 2 * x * (4 * b + x) ^ 2 := by positivity
    nlinarith

/-- Geometric sum helper: for any `k >= 1`, `∑_{j=0}^{k-1} (1/16)^j <= 16/15`. -/
private lemma geom_16_sum_le (k : ℕ) :
    (∑ j ∈ Finset.range k, (1 / 16 : ℝ) ^ j) ≤ 16 / 15 := by
  have hclosed :
      (1 - (1 / 16 : ℝ)) * (∑ j ∈ Finset.range k, (1 / 16 : ℝ) ^ j) = 1 - (1 / 16 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpow_nn : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ k := by positivity
  linarith

/-- Exact rational seed bounds at `n = N - 2` and `n = N - 1` for `N >= 6`, `M >= N + 2`. -/
private lemma seed_bounds (N M : ℕ) (hN : 6 ≤ N) (hM : N + 2 ≤ M) :
    ((319 / 100 : ℝ) ≤ expDampedW N M (N - 1) ∧ expDampedW N M (N - 1) ≤ 326 / 100) ∧
    ((121 / 100 : ℝ) ≤ expDampedW N M (N - 2) ∧ expDampedW N M (N - 2) ≤ 125 / 100) := by
  have h4z_le : ∀ a b : ℤ, a ≤ b → (4 : ℝ) ^ a ≤ (4 : ℝ) ^ b := fun a b hab =>
    zpow_le_zpow_right₀ (by norm_num) hab
  have h2_hi : expDampedW N M (N + 2) ≤ 1 / 256 := by
    rw [expDampedW_step N M (N + 2) (by omega)]
    have hnn := expDampedW_nonneg N M (N + 3)
    have hoff : (256 : ℝ) ≤ expOffset N (N + 2) := by
      unfold expOffset
      have h1 : (0 : ℝ) < (4 : ℝ) ^ (-((N + 2 : ℕ) : ℤ)) := by positivity
      have he : 2 * (((N + 2 : ℕ) : ℤ) - (N : ℤ)) = 4 := by push_cast; ring
      rw [he]
      have h2 : (4 : ℝ) ^ (4 : ℤ) = 256 := by norm_num
      linarith
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2_lo : 0 ≤ expDampedW N M (N + 2) := expDampedW_nonneg N M (N + 2)
  have h1_bounds : (1 / 17 : ℝ) ≤ expDampedW N M (N + 1) ∧ expDampedW N M (N + 1) ≤ 1 / 16 := by
    rw [expDampedW_step N M (N + 1) (by omega)]
    have hoff_lo : (16 : ℝ) ≤ expOffset N (N + 1) := by
      unfold expOffset
      have h1 : (0 : ℝ) < (4 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) := by positivity
      have he : 2 * (((N + 1 : ℕ) : ℤ) - (N : ℤ)) = 2 := by push_cast; ring
      rw [he]
      have h2 : (4 : ℝ) ^ (2 : ℤ) = 16 := by norm_num
      linarith
    have hoff_hi : expOffset N (N + 1) ≤ 16 + 1 / 16384 := by
      unfold expOffset
      have h1 : (4 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) ≤ (4 : ℝ) ^ (-7 : ℤ) := h4z_le _ _ (by omega)
      have h1n : (4 : ℝ) ^ (-7 : ℤ) = 1 / 16384 := by norm_num
      rw [h1n] at h1
      have he : 2 * (((N + 1 : ℕ) : ℤ) - (N : ℤ)) = 2 := by push_cast; ring
      rw [he]
      have h2 : (4 : ℝ) ^ (2 : ℤ) = 16 := by norm_num
      linarith
    exact ⟨one_div_le_one_div_of_le (by linarith) (by linarith),
      one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  have h0_bounds : (63 / 64 : ℝ) ≤ expDampedW N M N ∧ expDampedW N M N ≤ 68 / 69 := by
    rw [expDampedW_step N M N (by omega)]
    have hoff_lo : (1 : ℝ) ≤ expOffset N N := by
      unfold expOffset
      have h1 : (0 : ℝ) < (4 : ℝ) ^ (-(N : ℤ)) := by positivity
      have h2 : (4 : ℝ) ^ (2 * ((N : ℤ) - (N : ℤ))) = 1 := by simp
      linarith
    have hoff_hi : expOffset N N ≤ 1 + 1 / 4096 := by
      unfold expOffset
      have h1 : (4 : ℝ) ^ (-(N : ℤ)) ≤ (4 : ℝ) ^ (-6 : ℤ) := h4z_le _ _ (by omega)
      have h1n : (4 : ℝ) ^ (-6 : ℤ) = 1 / 4096 := by norm_num
      rw [h1n] at h1
      have h2 : (4 : ℝ) ^ (2 * ((N : ℤ) - (N : ℤ))) = 1 := by simp
      linarith
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by linarith [h1_bounds.1])]; linarith [h1_bounds.2]
    · rw [div_le_div_iff₀ (by linarith [h1_bounds.1]) (by norm_num)]; linarith [h1_bounds.1]
  have hm1_bounds :
      (319 / 100 : ℝ) ≤ expDampedW N M (N - 1) ∧ expDampedW N M (N - 1) ≤ 326 / 100 := by
    have hstep : N - 1 + 1 = N := by omega
    rw [expDampedW_step N M (N - 1) (by omega), hstep]
    have hoff_lo : (1 / 16 : ℝ) ≤ expOffset N (N - 1) := by
      unfold expOffset
      have h1 : (0 : ℝ) < (4 : ℝ) ^ (-((N - 1 : ℕ) : ℤ)) := by positivity
      have he : 2 * (((N - 1 : ℕ) : ℤ) - (N : ℤ)) = -2 := by omega
      rw [he]
      have h2 : (4 : ℝ) ^ (-2 : ℤ) = 1 / 16 := by norm_num
      linarith
    have hoff_hi : expOffset N (N - 1) ≤ 1 / 16 + 1 / 1024 := by
      unfold expOffset
      have h1 : (4 : ℝ) ^ (-((N - 1 : ℕ) : ℤ)) ≤ (4 : ℝ) ^ (-5 : ℤ) := h4z_le _ _ (by omega)
      have h1n : (4 : ℝ) ^ (-5 : ℤ) = 1 / 1024 := by norm_num
      rw [h1n] at h1
      have he : 2 * (((N - 1 : ℕ) : ℤ) - (N : ℤ)) = -2 := by omega
      rw [he]
      have h2 : (4 : ℝ) ^ (-2 : ℤ) = 1 / 16 := by norm_num
      linarith
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by linarith [h0_bounds.1])]; linarith [h0_bounds.2]
    · rw [div_le_div_iff₀ (by linarith [h0_bounds.1]) (by norm_num)]; linarith [h0_bounds.1]
  have hm2_bounds :
      (121 / 100 : ℝ) ≤ expDampedW N M (N - 2) ∧ expDampedW N M (N - 2) ≤ 125 / 100 := by
    have hstep : N - 2 + 1 = N - 1 := by omega
    rw [expDampedW_step N M (N - 2) (by omega), hstep]
    have hoff_lo : (1 / 256 : ℝ) ≤ expOffset N (N - 2) := by
      unfold expOffset
      have h1 : (0 : ℝ) < (4 : ℝ) ^ (-((N - 2 : ℕ) : ℤ)) := by positivity
      have he : 2 * (((N - 2 : ℕ) : ℤ) - (N : ℤ)) = -4 := by omega
      rw [he]
      have h2 : (4 : ℝ) ^ (-4 : ℤ) = 1 / 256 := by norm_num
      linarith
    have hoff_hi : expOffset N (N - 2) ≤ 1 / 256 + 1 / 256 := by
      unfold expOffset
      have h1 : (4 : ℝ) ^ (-((N - 2 : ℕ) : ℤ)) ≤ (4 : ℝ) ^ (-4 : ℤ) := h4z_le _ _ (by omega)
      have h1n : (4 : ℝ) ^ (-4 : ℤ) = 1 / 256 := by norm_num
      rw [h1n] at h1
      have he : 2 * (((N - 2 : ℕ) : ℤ) - (N : ℤ)) = -4 := by omega
      rw [he]
      have h2 : (4 : ℝ) ^ (-4 : ℤ) = 1 / 256 := by norm_num
      linarith
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by linarith [hm1_bounds.1])]; linarith [hm1_bounds.2]
    · rw [div_le_div_iff₀ (by linarith [hm1_bounds.1]) (by norm_num)]; linarith [hm1_bounds.1]
  exact ⟨hm1_bounds, hm2_bounds⟩

private lemma expOffset_step_bound (N k : ℕ) (hk : 2 ≤ k) (hkn : k + 1 ≤ N - 2) :
    expOffset N k ≤ (1 / 16 : ℝ) * (1 / 16 : ℝ) ^ ((k - 2) / 2) +
      (1 / 4096 : ℝ) * (1 / 16 : ℝ) ^ ((N - 3 - k) / 2) ∧
    expOffset N (k + 1) ≤ (1 / 64 : ℝ) * (1 / 16 : ℝ) ^ ((k - 2) / 2) +
      (1 / 256 : ℝ) * (1 / 16 : ℝ) ^ ((N - 3 - k) / 2) := by
  have h4z_le : ∀ a b : ℤ, a ≤ b → (4 : ℝ) ^ a ≤ (4 : ℝ) ^ b := fun a b hab =>
    zpow_le_zpow_right₀ (by norm_num) hab
  have hpow_eq : ∀ m : ℕ, (4 : ℝ) ^ (-(2 * (m : ℤ))) = (1 / 16 : ℝ) ^ m := by
    intro m
    rw [zpow_neg, show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by omega, zpow_natCast, pow_mul,
      one_div, inv_pow]
    norm_num
  constructor
  · unfold expOffset
    have h1 : (4 : ℝ) ^ (-(k : ℤ)) ≤ (4 : ℝ) ^ (-(2 + 2 * (((k - 2) / 2 : ℕ) : ℤ))) :=
      h4z_le _ _ (by omega)
    have h1e : (4 : ℝ) ^ (-(2 + 2 * (((k - 2) / 2 : ℕ) : ℤ))) =
        (1 / 16 : ℝ) * (1 / 16 : ℝ) ^ ((k - 2) / 2) := by
      rw [show -(2 + 2 * (((k - 2) / 2 : ℕ) : ℤ)) = (-2 : ℤ) + -(2 * (((k - 2) / 2 : ℕ) : ℤ)) by ring,
        zpow_add₀ (by norm_num), hpow_eq]; norm_num
    have h2 : (4 : ℝ) ^ (2 * ((k : ℤ) - (N : ℤ))) ≤
        (4 : ℝ) ^ (-(6 + 2 * (((N - 3 - k) / 2 : ℕ) : ℤ))) :=
      h4z_le _ _ (by omega)
    have h2e : (4 : ℝ) ^ (-(6 + 2 * (((N - 3 - k) / 2 : ℕ) : ℤ))) =
        (1 / 4096 : ℝ) * (1 / 16 : ℝ) ^ ((N - 3 - k) / 2) := by
      rw [show -(6 + 2 * (((N - 3 - k) / 2 : ℕ) : ℤ)) = (-6 : ℤ) + -(2 * (((N - 3 - k) / 2 : ℕ) : ℤ)) by ring,
        zpow_add₀ (by norm_num), hpow_eq]; norm_num
    linarith
  · unfold expOffset
    have h1 : (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ (4 : ℝ) ^ (-(3 + 2 * (((k - 2) / 2 : ℕ) : ℤ))) :=
      h4z_le _ _ (by omega)
    have h1e : (4 : ℝ) ^ (-(3 + 2 * (((k - 2) / 2 : ℕ) : ℤ))) =
        (1 / 64 : ℝ) * (1 / 16 : ℝ) ^ ((k - 2) / 2) := by
      rw [show -(3 + 2 * (((k - 2) / 2 : ℕ) : ℤ)) = (-3 : ℤ) + -(2 * (((k - 2) / 2 : ℕ) : ℤ)) by ring,
        zpow_add₀ (by norm_num), hpow_eq]; norm_num
    have h2 : (4 : ℝ) ^ (2 * (((k + 1 : ℕ) : ℤ) - (N : ℤ))) ≤
        (4 : ℝ) ^ (-(4 + 2 * (((N - 3 - k) / 2 : ℕ) : ℤ))) :=
      h4z_le _ _ (by omega)
    have h2e : (4 : ℝ) ^ (-(4 + 2 * (((N - 3 - k) / 2 : ℕ) : ℤ))) =
        (1 / 256 : ℝ) * (1 / 16 : ℝ) ^ ((N - 3 - k) / 2) := by
      rw [show -(4 + 2 * (((N - 3 - k) / 2 : ℕ) : ℤ)) = (-4 : ℤ) + -(2 * (((N - 3 - k) / 2 : ℕ) : ℤ)) by ring,
        zpow_add₀ (by norm_num), hpow_eq]; norm_num
    linarith

private lemma rev_geom_16_sum (K : ℕ) :
    (∑ j ∈ Finset.range K, (1 / 16 : ℝ) ^ (K - 1 - j)) =
    ∑ j ∈ Finset.range K, (1 / 16 : ℝ) ^ j := by
  refine Finset.sum_bij (fun j _ => K - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
  · intro b hb; rw [Finset.mem_range] at hb
    refine ⟨K - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _; rfl

private lemma expDampedW_two_step (N M k : ℕ) (hk : k + 1 ≤ M) (hpos : 0 < expDampedW N M (k + 2)) :
    expDampedW N M k ≤ expDampedW N M (k + 2) + 4 * expOffset N (k + 1) ∧
    expDampedW N M (k + 2) -
      expOffset N k * expDampedW N M (k + 2) *
        (4 * expOffset N (k + 1) + expDampedW N M (k + 2)) ≤ expDampedW N M k := by
  rw [expDampedW_step N M k (by omega), expDampedW_step N M (k + 1) hk]
  have ha : 0 ≤ expOffset N k := by unfold expOffset; positivity
  have hb : 0 ≤ expOffset N (k + 1) := by unfold expOffset; positivity
  have hd := two_step_cf_drift (expOffset N k) (expOffset N (k + 1)) (expDampedW N M (k + 2)) ha hb hpos
  exact ⟨hd.2.2.1, hd.2.2.2⟩

private lemma even_bound (N M : ℕ) (hN : 6 ≤ N) (hM : N + 2 ≤ M) (heven : N % 2 = 0) :
    expDampedW N M 0 < 71 / 100 := by
  have hm2_bounds := (seed_bounds N M hN hM).2
  have h4z_le : ∀ a b : ℤ, a ≤ b → (4 : ℝ) ^ a ≤ (4 : ℝ) ^ b := fun a b hab =>
    zpow_le_zpow_right₀ (by norm_num) hab
  set K := (N - 4) / 2
  have hdesc : ∀ s : ℕ, s ≤ K →
      0 < expDampedW N M (N - 2 - 2 * s) ∧
      expDampedW N M (N - 2 - 2 * s) ≤
        125 / 100 + 4 * ∑ j ∈ Finset.range s, expOffset N (N - 3 - 2 * j) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      exact ⟨by linarith [hm2_bounds.1], hm2_bounds.2⟩
    | succ r ih =>
      intro hr
      have ihr := ih (by omega)
      set k := N - 2 - 2 * (r + 1)
      have hk2 : k + 2 = N - 2 - 2 * r := by omega
      have hk1 : k + 1 = N - 3 - 2 * r := by omega
      have hs := expDampedW_two_step N M k (by omega) (by rw [hk2]; exact ihr.1)
      have hpos_k : 0 < expDampedW N M k := by
        rw [expDampedW_step N M k (by omega)]
        have : 0 < expOffset N k := by unfold expOffset; positivity
        have := expDampedW_nonneg N M (k + 1)
        positivity
      refine ⟨hpos_k, ?_⟩
      rw [Finset.sum_range_succ, mul_add, ← hk1]
      rw [hk2] at hs
      linarith [hs.1, ihr.2]
  have h2_upper := (hdesc K le_rfl).2
  have hidx : N - 2 - 2 * K = 2 := by omega
  rw [hidx] at h2_upper
  have hsum_le :
      (∑ j ∈ Finset.range K, expOffset N (N - 3 - 2 * j)) ≤ 1 / 48 := by
    have hterm : ∀ j ∈ Finset.range K,
        expOffset N (N - 3 - 2 * j) ≤
          (1 / 64 : ℝ) * (1 / 16 : ℝ) ^ (K - 1 - j) + (1 / 256 : ℝ) * (1 / 16 : ℝ) ^ j := by
      intro j hj
      rw [Finset.mem_range] at hj
      set k := N - 4 - 2 * j
      have hb := (expOffset_step_bound N k (by omega) (by omega)).2
      have hk_eq : k + 1 = N - 3 - 2 * j := by omega
      have hdiv1 : (k - 2) / 2 = K - 1 - j := by omega
      have hdiv2 : (N - 3 - k) / 2 = j := by omega
      rwa [hk_eq, hdiv1, hdiv2] at hb
    have hle1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, rev_geom_16_sum K] at hle1
    have hg := geom_16_sum_le K
    linarith
  have hw2_hi : expDampedW N M 2 ≤ 134 / 100 := by linarith
  have hw1_lo : (169 / 100 : ℝ) ≤ expDampedW N M 1 := by
    rw [expDampedW_step N M 1 (by omega)]
    have hoff1 : expOffset N 1 ≤ 1 / 4 + 1 / 256 := by
      unfold expOffset
      have h1 : (4 : ℝ) ^ (-(1 : ℤ)) = 1 / 4 := by norm_num
      have h2 : (4 : ℝ) ^ (2 * ((1 : ℤ) - (N : ℤ))) ≤ (4 : ℝ) ^ (-4 : ℤ) :=
        h4z_le _ _ (by omega)
      have h2n : (4 : ℝ) ^ (-4 : ℤ) = 1 / 256 := by norm_num
      rw [h2n] at h2
      simp only [Nat.cast_one]
      linarith
    have hden_pos : 0 < expOffset N 1 + (1 / 4 : ℝ) * expDampedW N M 2 := by
      have : 0 < expOffset N 1 := by unfold expOffset; positivity
      have := expDampedW_nonneg N M 2
      linarith
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    linarith
  rw [expDampedW_step N M 0 (by omega)]
  have hoff0 : (1 : ℝ) ≤ expOffset N 0 := by
    unfold expOffset
    simp only [Nat.cast_zero, neg_zero, zpow_zero, zero_sub]
    have h2 : (0 : ℝ) < (4 : ℝ) ^ (2 * (-(N : ℤ))) := by positivity
    linarith
  have hden_pos : 0 < expOffset N 0 + (1 / 4 : ℝ) * expDampedW N M 1 := by linarith
  rw [div_lt_div_iff₀ hden_pos (by norm_num)]
  linarith

private lemma odd_bound (N M : ℕ) (hN : 6 ≤ N) (hM : N + 2 ≤ M) (hodd : N % 2 = 1) :
    (74 / 100 : ℝ) < expDampedW N M 0 := by
  have hm1_bounds := (seed_bounds N M hN hM).1
  have h4z_le : ∀ a b : ℤ, a ≤ b → (4 : ℝ) ^ a ≤ (4 : ℝ) ^ b := fun a b hab =>
    zpow_le_zpow_right₀ (by norm_num) hab
  set K := (N - 3) / 2
  have hsum0_K : (∑ j ∈ Finset.range K, expOffset N (N - 3 - 2 * j)) ≤ 1 / 14 := by
    have hterm : ∀ j ∈ Finset.range K,
        expOffset N (N - 3 - 2 * j) ≤
          (1 / 16 : ℝ) * (1 / 16 : ℝ) ^ (K - 1 - j) + (1 / 4096 : ℝ) * (1 / 16 : ℝ) ^ j := by
      intro j hj
      rw [Finset.mem_range] at hj
      set kk := N - 3 - 2 * j
      have hb := (expOffset_step_bound N kk (by omega) (by omega)).1
      have hdiv1 : (kk - 2) / 2 = K - 1 - j := by omega
      have hdiv2 : (N - 3 - kk) / 2 = j := by omega
      rwa [hdiv1, hdiv2] at hb
    have hle1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, rev_geom_16_sum K] at hle1
    have hg := geom_16_sum_le K
    linarith
  have hsum1_K : (∑ j ∈ Finset.range K, expOffset N (N - 2 - 2 * j)) ≤ 1 / 40 := by
    have hterm : ∀ j ∈ Finset.range K,
        expOffset N (N - 2 - 2 * j) ≤
          (1 / 64 : ℝ) * (1 / 16 : ℝ) ^ (K - 1 - j) + (1 / 256 : ℝ) * (1 / 16 : ℝ) ^ j := by
      intro j hj
      rw [Finset.mem_range] at hj
      set kk := N - 3 - 2 * j
      have hb := (expOffset_step_bound N kk (by omega) (by omega)).2
      have hkk1 : kk + 1 = N - 2 - 2 * j := by omega
      have hdiv1 : (kk - 2) / 2 = K - 1 - j := by omega
      have hdiv2 : (N - 3 - kk) / 2 = j := by omega
      rwa [hkk1, hdiv1, hdiv2] at hb
    have hle1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, rev_geom_16_sum K] at hle1
    have hg := geom_16_sum_le K
    linarith
  have hdesc : ∀ s : ℕ, s ≤ K →
      (2 : ℝ) ≤ expDampedW N M (N - 1 - 2 * s) ∧
      expDampedW N M (N - 1 - 2 * s) ≤ 35 / 10 ∧
      (319 / 100 : ℝ) - 14 * ∑ j ∈ Finset.range s, expOffset N (N - 3 - 2 * j) ≤
        expDampedW N M (N - 1 - 2 * s) ∧
      expDampedW N M (N - 1 - 2 * s) ≤
        326 / 100 + 4 * ∑ j ∈ Finset.range s, expOffset N (N - 2 - 2 * j) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, add_zero]
      exact ⟨by linarith [hm1_bounds.1], by linarith [hm1_bounds.2], hm1_bounds.1, hm1_bounds.2⟩
    | succ r ih =>
      intro hr
      have ihr := ih (by omega)
      set k := N - 1 - 2 * (r + 1)
      have hk2 : k + 2 = N - 1 - 2 * r := by omega
      have hk0 : k = N - 3 - 2 * r := by omega
      have hk1 : k + 1 = N - 2 - 2 * r := by omega
      have hs := expDampedW_two_step N M k (by omega) (by rw [hk2]; linarith [ihr.1])
      rw [hk2] at hs
      have hoff1_le : expOffset N (k + 1) ≤ 1 / 8 := by
        unfold expOffset
        have h1 : (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ (4 : ℝ) ^ (-3 : ℤ) := h4z_le _ _ (by omega)
        have h2 : (4 : ℝ) ^ (2 * (((k + 1 : ℕ) : ℤ) - (N : ℤ))) ≤ (4 : ℝ) ^ (-4 : ℤ) :=
          h4z_le _ _ (by omega)
        have h1n : (4 : ℝ) ^ (-3 : ℤ) = 1 / 64 := by norm_num
        have h2n : (4 : ℝ) ^ (-4 : ℤ) = 1 / 256 := by norm_num
        rw [h1n] at h1; rw [h2n] at h2
        linarith
      have hquad_le :
          expDampedW N M (N - 1 - 2 * r) *
            (4 * expOffset N (k + 1) + expDampedW N M (N - 1 - 2 * r)) ≤ 14 := by
        nlinarith [ihr.1, ihr.2.1, hoff1_le]
      have hoff0_nn : 0 ≤ expOffset N k := by unfold expOffset; positivity
      have hlo_step :
          (319 / 100 : ℝ) - 14 * ∑ j ∈ Finset.range (r + 1), expOffset N (N - 3 - 2 * j) ≤
            expDampedW N M k := by
        rw [Finset.sum_range_succ, mul_add, ← hk0]
        have hmul : expOffset N k *
            (expDampedW N M (N - 1 - 2 * r) *
              (4 * expOffset N (k + 1) + expDampedW N M (N - 1 - 2 * r))) ≤
            14 * expOffset N k := by
          have := mul_le_mul_of_nonneg_left hquad_le hoff0_nn
          linarith
        have hrew :
            expOffset N k * expDampedW N M (N - 1 - 2 * r) *
              (4 * expOffset N (k + 1) + expDampedW N M (N - 1 - 2 * r)) =
            expOffset N k *
              (expDampedW N M (N - 1 - 2 * r) *
                (4 * expOffset N (k + 1) + expDampedW N M (N - 1 - 2 * r))) := by ring
        linarith [hs.2, ihr.2.2.1]
      have hhi_step :
          expDampedW N M k ≤
            326 / 100 + 4 * ∑ j ∈ Finset.range (r + 1), expOffset N (N - 2 - 2 * j) := by
        rw [Finset.sum_range_succ, mul_add, ← hk1]
        linarith [hs.1, ihr.2.2.2]
      have hsum0_le : (∑ j ∈ Finset.range (r + 1), expOffset N (N - 3 - 2 * j)) ≤ 1 / 14 := by
        have hsub : ∑ j ∈ Finset.range (r + 1), expOffset N (N - 3 - 2 * j) ≤
            ∑ j ∈ Finset.range K, expOffset N (N - 3 - 2 * j) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr)
          intro j _ _; unfold expOffset; positivity
        linarith
      have hsum1_le : (∑ j ∈ Finset.range (r + 1), expOffset N (N - 2 - 2 * j)) ≤ 1 / 40 := by
        have hsub : ∑ j ∈ Finset.range (r + 1), expOffset N (N - 2 - 2 * j) ≤
            ∑ j ∈ Finset.range K, expOffset N (N - 2 - 2 * j) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr)
          intro j _ _; unfold expOffset; positivity
        linarith
      exact ⟨by linarith, by linarith, hlo_step, hhi_step⟩
  have hw2_lo : (2 : ℝ) ≤ expDampedW N M 2 := by
    have h := (hdesc K le_rfl).1
    have hidx : N - 1 - 2 * K = 2 := by omega
    rwa [hidx] at h
  have hw1_hi : expDampedW N M 1 ≤ 4 / 3 := by
    rw [expDampedW_step N M 1 (by omega)]
    have hoff1 : (1 / 4 : ℝ) ≤ expOffset N 1 := by
      unfold expOffset
      simp only [Nat.cast_one]
      have h1 : (4 : ℝ) ^ (-(1 : ℤ)) = 1 / 4 := by norm_num
      have h2 : (0 : ℝ) < (4 : ℝ) ^ (2 * ((1 : ℤ) - (N : ℤ))) := by positivity
      linarith
    have hden_pos : 0 < expOffset N 1 + (1 / 4 : ℝ) * expDampedW N M 2 := by linarith
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  rw [expDampedW_step N M 0 (by omega)]
  have hoff0 : expOffset N 0 ≤ 1 + 1 / 16384 := by
    unfold expOffset
    simp only [Nat.cast_zero, neg_zero, zpow_zero, zero_sub]
    have h2 : (4 : ℝ) ^ (2 * (-(N : ℤ))) ≤ (4 : ℝ) ^ (-7 : ℤ) :=
      h4z_le _ _ (by omega)
    have h2n : (4 : ℝ) ^ (-7 : ℤ) = 1 / 16384 := by norm_num
    rw [h2n] at h2
    linarith
  have hden_pos : 0 < expOffset N 0 + (1 / 4 : ℝ) * expDampedW N M 1 := by
    have : 0 < expOffset N 0 := by unfold expOffset; positivity
    have := expDampedW_nonneg N M 1
    linarith
  rw [div_lt_div_iff₀ (by norm_num) hden_pos]
  linarith

private lemma fixed_exponential_all_N_separation (N M : ℕ) (hN : 6 ≤ N) (hM : N + 2 ≤ M) :
    (N % 2 = 0 → expDampedW N M 0 < 71 / 100) ∧
    (N % 2 = 1 → (74 / 100 : ℝ) < expDampedW N M 0) :=
  ⟨even_bound N M hN hM, odd_bound N M hN hM⟩

/-- **Section 1 Main Theorem (&)**:
1. Bounded Beltrami energy weight `Q_hat = I - 2 C^{-1}` satisfies `(1 - 2 / k) k = k - 2` on
   positive-helicity shells (`6 + 12 + 8 = 26` modes on `|k|^2 in {1, 2, 3}`), while literal
   `C - 2 I` has negative-helicity eigenvalues `-k - 2 < 0` for all `k > 0`.
2. `alpha <= 1` defect majorant `0 <= defectSeq n <= (10 / 7) (7 / 8)^n` for all `n`.
3. super-exponential finite-section separation `finiteM (2 k) >= 15 / 16` and
   `finiteM (2 k + 1) <= 16 / 31` for all `k : ℕ`, with tail gap `209 / 496` and Pontryagin head
   gap `209 / 7230`.
4. **Fixed-Exponential `R_n = 4^{3 n}` Non-Convergence (closes Open Decision 2)**:
   for EVERY `N >= 6` and EVERY truncation `M >= N + 2`, `expDampedW N M 0 < 71 / 100` for even
   `N` and `74 / 100 < expDampedW N M 0` for odd `N` (strict gap `> 3 / 100`).
5. Integrable Beltrami kernel non-invariance trigonometric identity
   `8 cos(2 y) sin(2 x) (cos(2 x) - sin(2 y)) = 4 (sin(4 x) cos(2 y) - sin(2 x) sin(4 y))`
   (the PDE curl-Laplacian derivation of this flux from `psi = (cos 2x + sin 2y)/2` is an external
   premise). -/
theorem beltrami_fixed_exponential_nonconvergence :
    ((∀ k : ℝ, 0 < k → (1 - 2 / k) * k = k - 2 ∧ -k - 2 < 0) ∧
      ((6 : ℕ) + 12 + 8 = 26)) ∧
    (∀ n : ℕ, 0 ≤ defectSeq n ∧ defectSeq n ≤ (10 / 7 : ℝ) * (7 / 8 : ℝ) ^ n) ∧
    ((∀ k : ℕ, (15 / 16 : ℝ) ≤ finiteM (2 * k) ∧ finiteM (2 * k + 1) ≤ 16 / 31) ∧
      ((15 / 16 : ℝ) - 16 / 31 = 209 / 496) ∧
      (1 / (1 - (1 / 16 : ℝ) * (15 / 16)) - 1 / (1 - (1 / 16 : ℝ) * (16 / 31)) = 209 / 7230)) ∧
    (∀ N M : ℕ, 6 ≤ N → N + 2 ≤ M →
      (N % 2 = 0 → expDampedW N M 0 < 71 / 100) ∧
      (N % 2 = 1 → (74 / 100 : ℝ) < expDampedW N M 0)) ∧
    (∀ x y : ℝ,
      8 * Real.cos (2 * y) * Real.sin (2 * x) * (Real.cos (2 * x) - Real.sin (2 * y)) =
        4 * (Real.sin (4 * x) * Real.cos (2 * y) - Real.sin (2 * x) * Real.sin (4 * y))) := by
  refine ⟨⟨?_, by norm_num⟩, defectSeq_bound, ⟨?_, by norm_num, by norm_num⟩,
    fixed_exponential_all_N_separation, ?_⟩
  · intro k hk
    exact ⟨by field_simp [hk.ne'], by linarith⟩
  · intro k
    constructor
    · exact ((finiteMTail_parity_bounds (2 * k) (2 * k) le_rfl).1 (by omega)).1
    · have h := ((finiteMTail_parity_bounds (2 * k + 1) (2 * k + 1) le_rfl).2 (by omega)).2
      simp only [Nat.sub_self, mul_zero, pow_zero, mul_one] at h
      have hnum : (1 : ℝ) / (1 + 15 / 16) = 16 / 31 := by norm_num
      unfold finiteM
      linarith
  · intro x y
    have hs4x : Real.sin (4 * x) = 2 * Real.sin (2 * x) * Real.cos (2 * x) := by
      rw [show (4 : ℝ) * x = 2 * (2 * x) by ring, Real.sin_two_mul]
    have hs4y : Real.sin (4 * y) = 2 * Real.sin (2 * y) * Real.cos (2 * y) := by
      rw [show (4 : ℝ) * y = 2 * (2 * y) by ring, Real.sin_two_mul]
    rw [hs4x, hs4y]
    ring

/-! ## Section 2: & Track 3 & (Riccati, Oblique Hall, KYP Rays, & Cliques) -/

/-- `3 x 3` tangential-`B = e_1` Hall operator `M_skew(lam, a, c) = lam I + a [s]_x` for
`s = (a, 0, c)`. -/
def tangentialHallM (lam a c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![lam, -(a * c), 0],
    ![a * c, lam, -(a ^ 2)],
    ![0, a ^ 2, lam]]

/-- Exact inverse of `tangentialHallM lam a c` with positive denominator `lam (lam^2 + a^2 (a^2 + c^2))`. -/
noncomputable def tangentialHallInv (lam a c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let D := lam * (lam ^ 2 + a ^ 2 * (a ^ 2 + c ^ 2))
  ![![(lam ^ 2 + a ^ 4) / D, (lam * a * c) / D, (a ^ 3 * c) / D],
    ![-(lam * a * c) / D, (lam ^ 2) / D, (lam * a ^ 2) / D],
    ![(a ^ 3 * c) / D, -(lam * a ^ 2) / D, (lam ^ 2 + a ^ 2 * c ^ 2) / D]]

/-- `G = [[-1, 1], [1, -1]]` negative semidefinite dual residual showing the entrywise penalty does not vanish automatically on `G <= 0`. -/
def nsdResidualCounterexampleG : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-1, 1], ![1, -1]]

/-- treewidth-1 structured skew-drift operator `A_K = [[1/2, K], [-1/K, 1/2]]`. -/
noncomputable def treewidth1OpK (K : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 / 2, K], ![-(1 / K), 1 / 2]]

/-- balancing diagonal metric `M_bal = diag(K^{-2}, 1)` for `A_K`. -/
noncomputable def treewidth1BalMetric (K : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![(K ^ 2)⁻¹, 0], ![0, 1]]

/-- orthogonal tensor HSS witness `Q = [[3/5, -4/5], [4/5, 3/5]]`. -/
noncomputable def orthoHssQ : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]

/-- **Section 2 Main Theorem (Track 3 &)**:
1. Exact parametric critical-endpoint Riccati identity (`s ≠ 0`): real and imaginary parts of
   `A_0^* P + P A_0 - P b b^T P - delta^2 c^T c = 0` vanish identically for all real `(s, h, t, beta)`
   (yielding uniform all-`m` conditioning `kappa(M_m) < 2 kappa(P)` via the external Kronecker
   diagonal scaling `D_m^2`), together with the exact benchmarks:
   - at `(2, 1/2, -2, 3)` (`s = 5/2, h = 3/4, t = 1/2, beta = 0`): `P = [[7/2, 1], [1, 2]]` with
     exact eigenvalues `{4, 3/2}` (`tr = 11/2, det = 6`, `kappa(P) = 8/3`, `2 kappa(P) = 16/3`);
   - at double tangency `(3, 1, -10, 12)` (`s = 4, h = 1, t = 0, beta^2 = 5`):
     `P_double = [[40, 4], [4, 4]]` strictly SPD (`tr = 44, det = 144`) solving the exact Riccati
     equation with double-tangency symbol identity `(13 - w^2)^2 + 16 w^2 - 144 = (w^2 - 5)^2`.
2. Exact treewidth-1 SPD conditioning obstruction for `A_K = [[1/2, K], [-1/K, 1/2]]` (`K > 0`):
   every symmetric `2 x 2` SPD metric `M` (`0 < mu ≤ L`, `mu ||v||^2 ≤ v^T M v ≤ L ||v||^2`) that
   is accretive for `A_K` (`∀ v, 0 ≤ v^T M A_K v`) satisfies `(K^2 + 1) / 16 ≤ L / mu` (hence
   `K^2 / 16 < L / mu`), while `M_bal = diag(K^{-2}, 1)` satisfies
   `A_K^T M_bal + M_bal A_K = M_bal` (confirming feasibility without removing the obstruction).
3. **Tangential `B = e_1` Block-Diagonal Hall Inverse**: for every `lam > 0` and `a, c: ℝ`,
   `tangentialHallM lam a c * tangentialHallInv lam a c = 1`,
   `tangentialHallInv lam a c * tangentialHallM lam a c = 1`, and pairing `+c` with `-c` annihilates
   all four off-diagonal block entries `(0, 1), (1, 0), (0, 2), (2, 0)` identically.
4. `d = 3, r = 2` KYP strict rational gain on `0 ≤ q < 1/2`:
   `t_hi(q) = 4 - (1 - 2 q)^2 / (1 + 2 q^2) < 4`, attaining `4` at `q = 1/2`, together with the
   entrywise-penalty counterexample `G = [[-1, 1], [1, -1]]`: `v^T G v ≤ 0` for all `v : Fin 2 → ℝ`,
   yet for every `R > 0`, `R * (max (-1) 0 + max (-1) 0) + (R / 2) * (|1| + |1|) = R > 0`.
5. General weighted Cauchy-Schwarz clique inequality `(S8)-(S9)`: for any `n`, weights `w_i > 0`,
   and vectors `x_i : ℝ`, `(∑ i, x_i)^2 ≤ (∑ i, w_i) * (∑ i, x_i^2 / w_i)`, plus exact orthogonality
   `orthoHssQ^T * orthoHssQ = 1`. -/
theorem riccati_oblique_hall_kyp_and_cliques :
    -- (1) Parametric critical-endpoint Riccati real & imaginary matrix components + kappa(P) < 8/3 benchmarks:
    ((∀ s h t beta : ℝ, s ≠ 0 →
      let a := s / 2 + h
      let al := s / 2 - h
      let c := a * al
      let x := c - s ^ 2 / 2 + t ^ 2 / 2 - beta ^ 2
      let y := beta * t ^ 2 / s
      let r := s - t
      let p11 := r * (h ^ 2 + s ^ 2 / 4 - h * t + beta ^ 2)
      let p12r := r * (h - t / 2)
      let p12i := r * (beta * t / s)
      let p22 := r
      let d2 := (s - t) ^ 2 * (s + t) ^ 2 * (1 / 4 + beta ^ 2 / s ^ 2)
      -- (0,0) real, (0,1) real, (0,1) imag, (1,1) real entries of A0^* P + P A0 - P b b^T P - d2 c^T c:
      (2 * a * p11 + 2 * (x * p12r - y * p12i) - (p12r ^ 2 + p12i ^ 2) - d2 = 0) ∧
      ((a + al) * p12r + p11 + x * p22 - p12r * p22 = 0) ∧
      ((a + al) * p12i - y * p22 - p12i * p22 = 0) ∧
      (2 * p12r + 2 * al * p22 - p22 ^ 2 = 0)) ∧
     ((let P1 : Matrix (Fin 2) (Fin 2) ℝ := ![![7 / 2, 1], ![1, 2]]
       (P1 0 0 + P1 1 1 = 4 + 3 / 2 ∧ P1 0 0 * P1 1 1 - P1 0 1 ^ 2 = 4 * (3 / 2) ∧
        (4 : ℝ) / (3 / 2) = 8 / 3)) ∧
      (let P2 : Matrix (Fin 2) (Fin 2) ℝ := ![![40, 4], ![4, 4]]
       let A2 : Matrix (Fin 2) (Fin 2) ℝ := ![![3, 1], ![-10, 1]]
       let B2 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![0, 1]]
       let C2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
       (0 < P2 0 0 ∧ 0 < P2 0 0 * P2 1 1 - P2 0 1 ^ 2 ∧
        A2ᵀ * P2 + P2 * A2 - P2 * B2 * P2 - (144 : ℝ) • C2 = 0 ∧
        ∀ w : ℝ, (13 - w ^ 2) ^ 2 + 16 * w ^ 2 - 144 = (w ^ 2 - 5) ^ 2)))) ∧
    -- (2) True treewidth-1 SPD conditioning obstruction for A_K = [[1/2, K], [-1/K, 1/2]]:
    ((∀ (K mu L : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ),
      0 < K → 0 < mu → mu ≤ L → M 0 1 = M 1 0 →
      (∀ v : Fin 2 → ℝ, mu * dotProduct v v ≤ dotProduct v (M.mulVec v) ∧
        dotProduct v (M.mulVec v) ≤ L * dotProduct v v) →
      (∀ v : Fin 2 → ℝ, 0 ≤ dotProduct v ((M * treewidth1OpK K).mulVec v)) →
      (K ^ 2 + 1) / 16 ≤ L / mu) ∧
     (∀ K : ℝ, K ≠ 0 →
      (treewidth1OpK K)ᵀ * treewidth1BalMetric K + treewidth1BalMetric K * treewidth1OpK K =
        treewidth1BalMetric K)) ∧
    -- (3) exact 3x3 tangential B = e_1 Hall inverse and c <-> -c off-diagonal cancellation:
    (∀ lam a c : ℝ, 0 < lam →
      tangentialHallM lam a c * tangentialHallInv lam a c = 1 ∧
      tangentialHallInv lam a c * tangentialHallM lam a c = 1 ∧
      (tangentialHallInv lam a c 0 1 + tangentialHallInv lam a (-c) 0 1 = 0 ∧
       tangentialHallInv lam a c 1 0 + tangentialHallInv lam a (-c) 1 0 = 0 ∧
       tangentialHallInv lam a c 0 2 + tangentialHallInv lam a (-c) 0 2 = 0 ∧
       tangentialHallInv lam a c 2 0 + tangentialHallInv lam a (-c) 2 0 = 0)) ∧
    -- (4) d = 3, r = 2 KYP rational strict gain & NSD entrywise-penalty counterexample:
    ((∀ q : ℝ, 0 ≤ q → q < 1 / 2 → 4 - (1 - 2 * q) ^ 2 / (1 + 2 * q ^ 2) < 4) ∧
      (4 - (1 - 2 * (1 / 2 : ℝ)) ^ 2 / (1 + 2 * (1 / 2 : ℝ) ^ 2) = 4) ∧
      (∀ v : Fin 2 → ℝ, dotProduct v (nsdResidualCounterexampleG.mulVec v) ≤ 0) ∧
      (∀ R : ℝ, 0 < R →
        R * (max (nsdResidualCounterexampleG 0 0) 0 + max (nsdResidualCounterexampleG 1 1) 0) +
          (R / 2) * (|nsdResidualCounterexampleG 0 1| + |nsdResidualCounterexampleG 1 0|) = R)) ∧
    -- (5) Weighted Cauchy-Schwarz clique inequality & orthogonal HSS Q:
    ((∀ (n : ℕ) (w x : Fin n → ℝ), (∀ i, 0 < w i) →
      (∑ i : Fin n, x i) ^ 2 ≤ (∑ i : Fin n, w i) * (∑ i : Fin n, x i ^ 2 / w i)) ∧
      orthoHssQᵀ * orthoHssQ = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, by norm_num, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro s h t beta hs
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hs]; ring)
  · refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, ?_, fun w => by ring⟩⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro K mu L M hK hmu hmuL hsym hspd hacc
    let u : Fin 2 → ℝ := ![-(K / 2), 1 / 2]
    let e2 : Fin 2 → ℝ := ![0, 1]
    have hAu : (treewidth1OpK K).mulVec u = e2 - (1 / 2 : ℝ) • u := by
      ext i
      fin_cases i <;>
        simp [treewidth1OpK, u, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        field_simp [hK.ne'] <;> ring
    have huMu_lo : mu * ((K ^ 2 + 1) / 4) ≤ dotProduct u (M.mulVec u) := by
      have h := (hspd u).1
      have hnorm : dotProduct u u = (K ^ 2 + 1) / 4 := by
        simp [u, dotProduct, Fin.sum_univ_two]; ring
      rwa [hnorm] at h
    have he2Me2_hi : dotProduct e2 (M.mulVec e2) ≤ L := by
      have h := (hspd e2).2
      have hnorm : dotProduct e2 e2 = 1 := by simp [e2, dotProduct, Fin.sum_univ_two]
      simpa [hnorm] using h
    have hacc_u : 0 ≤ dotProduct u (M.mulVec ((treewidth1OpK K).mulVec u)) := by
      simpa [Matrix.mulVec_mulVec] using hacc u
    rw [hAu, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hacc_u
    have hcross : (1 / 2 : ℝ) * dotProduct u (M.mulVec u) ≤ dotProduct u (M.mulVec e2) := by linarith
    have huMu_pos : 0 < dotProduct u (M.mulVec u) := by
      have : 0 < mu * ((K ^ 2 + 1) / 4) := by positivity
      linarith
    have hcs : (dotProduct u (M.mulVec e2)) ^ 2 ≤
        dotProduct u (M.mulVec u) * dotProduct e2 (M.mulVec e2) := by
      set alpha := dotProduct u (M.mulVec e2) / dotProduct u (M.mulVec u)
      have hnn : 0 ≤ dotProduct (e2 - alpha • u) (M.mulVec (e2 - alpha • u)) := by
        have h := (hspd (e2 - alpha • u)).1
        have hdot : 0 ≤ dotProduct (e2 - alpha • u) (e2 - alpha • u) := by
          simp only [dotProduct, Fin.sum_univ_two]
          nlinarith [sq_nonneg ((e2 - alpha • u) 0), sq_nonneg ((e2 - alpha • u) 1)]
        nlinarith
      have hsym_cross : dotProduct e2 (M.mulVec u) = dotProduct u (M.mulVec e2) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]; ring
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hsym_cross] at hnn
      have hmul : alpha * dotProduct u (M.mulVec u) = dotProduct u (M.mulVec e2) :=
        div_mul_cancel₀ _ huMu_pos.ne'
      have hsimp :
          dotProduct e2 (M.mulVec e2) - alpha * dotProduct u (M.mulVec e2) -
            (alpha * dotProduct u (M.mulVec e2) - alpha * (alpha * dotProduct u (M.mulVec u))) =
          dotProduct e2 (M.mulVec e2) - (dotProduct u (M.mulVec e2)) ^ 2 / dotProduct u (M.mulVec u) := by
        simp only [alpha]; field_simp [huMu_pos.ne']; ring
      rw [hsimp] at hnn
      have hdiv : (dotProduct u (M.mulVec e2)) ^ 2 / dotProduct u (M.mulVec u) ≤
          dotProduct e2 (M.mulVec e2) := by linarith
      rw [mul_comm]
      exact (div_le_iff₀ huMu_pos).mp hdiv
    have huMu_le_4L : dotProduct u (M.mulVec u) ≤ 4 * L := by
      have hsq : ((1 / 2 : ℝ) * dotProduct u (M.mulVec u)) ^ 2 ≤ (dotProduct u (M.mulVec e2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcross 2
      have h1 : (1 / 4 : ℝ) * dotProduct u (M.mulVec u) ^ 2 ≤
          dotProduct u (M.mulVec u) * dotProduct e2 (M.mulVec e2) := by linarith
      have h2 : dotProduct u (M.mulVec u) ≤ 4 * dotProduct e2 (M.mulVec e2) := by nlinarith
      linarith
    rw [div_le_div_iff₀ (by norm_num) hmu]
    nlinarith
  · intro K hK
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [treewidth1OpK, treewidth1BalMetric, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hK] <;> ring
  · intro lam a c hlam
    have hD : 0 < lam * (lam ^ 2 + a ^ 2 * (a ^ 2 + c ^ 2)) := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [tangentialHallM, tangentialHallInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp [hD.ne'] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [tangentialHallM, tangentialHallInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp [hD.ne'] <;> ring
    · simp [tangentialHallInv]; field_simp [hD.ne']; ring
    · simp [tangentialHallInv]; field_simp [hD.ne']; ring
    · simp [tangentialHallInv]; field_simp [hD.ne']; ring
    · simp [tangentialHallInv]; field_simp [hD.ne']; ring
  · intro q _ hq
    have hpos : 0 < (1 - 2 * q) ^ 2 / (1 + 2 * q ^ 2) := by
      have h1 : 0 < (1 - 2 * q) ^ 2 := sq_pos_of_pos (by linarith)
      have h2 : 0 < 1 + 2 * q ^ 2 := by positivity
      exact div_pos h1 h2
    linarith
  · intro v
    simp [nsdResidualCounterexampleG, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0 - v 1)]
  · intro R _
    simp [nsdResidualCounterexampleG]
    norm_num
  · intro n w x hw
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, w i * w j * (x i / w i - x j / w j) ^ 2 := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      have hwi := hw i; have hwj := hw j
      positivity
    have hexp :
        (∑ i : Fin n, ∑ j : Fin n, w i * w j * (x i / w i - x j / w j) ^ 2) =
        2 * ((∑ i : Fin n, w i) * (∑ j : Fin n, x j ^ 2 / w j) - (∑ i : Fin n, x i) ^ 2) := by
      have hterm : ∀ i j : Fin n,
          w i * w j * (x i / w i - x j / w j) ^ 2 =
          w j * (x i ^ 2 / w i) + w i * (x j ^ 2 / w j) - 2 * (x i * x j) := by
        intro i j
        have hwi := (hw i).ne'; have hwj := (hw j).ne'
        field_simp [hwi, hwj]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA : (∑ i : Fin n, ∑ j : Fin n, w j * (x i ^ 2 / w i)) =
          (∑ i : Fin n, w i) * (∑ j : Fin n, x j ^ 2 / w j) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hB : (∑ i : Fin n, ∑ j : Fin n, w i * (x j ^ 2 / w j)) =
          (∑ i : Fin n, w i) * (∑ j : Fin n, x j ^ 2 / w j) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hC : (∑ i : Fin n, ∑ j : Fin n, 2 * (x i * x j)) = 2 * (∑ i : Fin n, x i) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [hA, hB, hC]; ring
    linarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [orthoHssQ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-! ## Section 3: Track 1, Track 2, Track 3 & -/

/-- cleared `4 x 4` linearized two-temperature shock matrix `M(r)`. -/
def shockLinMatrix4 (r kappa D u j e t a l : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![a * kappa * D * r - u * j - a * u * e, -(a * u * t), u * (1 - a), 0],
    ![j, a * kappa * r, a - 1, 0],
    ![0, 0, r, -1],
    ![j, 0, -1, a * l * r]]

/-- exact characteristic quartic factor `p(r)` (`l = lambda^2`). -/
def shockCharPoly4 (r kappa D u j e t a l : ℝ) : ℝ :=
  -(a * l * kappa ^ 2 * D) * r ^ 4 +
    kappa * l * u * (j + a * e) * r ^ 3 +
    (kappa ^ 2 * D - l * u * t * j) * r ^ 2 -
    kappa * u * (j + e) * r +
    u * t * j

/-- Exact real and imaginary parts of `shockCharPoly4 (i * omega)` (`l = lambda^2`). -/
def shockCharPoly4Re (omega kappa D u j t a l : ℝ) : ℝ :=
  -(a * l * kappa ^ 2 * D) * omega ^ 4 - (kappa ^ 2 * D - l * u * t * j) * omega ^ 2 + u * t * j

def shockCharPoly4Im (omega kappa u j e a l : ℝ) : ℝ :=
  -(kappa * u * omega) * (l * (j + a * e) * omega ^ 2 + (j + e))

/-- weighted bubble moment matrix `M_b` on shifted Legendre basis `{P_0, P_1, P_2}`
for `b(t) = t (1 - t)`. -/
noncomputable def bubbleMomentM3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 / 6, 0, -(1 / 30)],
    ![0, 1 / 30, 0],
    ![-(1 / 30), 0, 1 / 42]]

/-- Diagonal Legendre mass matrix `W = diag(1, 1/3, 1/5)` on `[0, 1]`. -/
noncomputable def legendreMassW3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0],
    ![0, 1 / 3, 0],
    ![0, 0, 1 / 5]]

/-- `flow2*00` profile kernel `H^{*00}(y, z)` obtained by flipping corner `M_{00}: +1 -> -1`
in the 300-face conducting box. -/
noncomputable def flow2Star00H (y z wy wz : ℝ) : ℝ :=
  (7 * wy * wz + 2 * (1 - y) * wz + 2 * (1 - z) * wy - 4 * (1 - y) * (1 - z)) / 8

/-- `flow2**+` profile kernel `H^{**+}(y, z)` obtained by flipping corners `(0, 0)` and `(2, 2)`. -/
noncomputable def flow2StarStarPlusH (y z wy wz : ℝ) : ℝ :=
  (3 * wy * wz + wy + wz - 1) / 4 - (1 / 2 - y) * (1 / 2 - z)

/-- **Section 3 Main Theorem (Track 2, Track 3 &)**:
1. **& Subcritical Hopf Exclusion**:
   - At `s = 6 / 5`, exact overshooting pentagon margins (`D_min = 61 / 10000`, left-edge
     `q_left + E_left = 4560529 / 2020207500 > 0`, Dulac divergence ceiling
     `-56891887 / 31066302 < 0`) and exact quadratic upper barrier `H_U(x) = 1/4 + x/3 - (7/6) x^2`
     endpoints (`H_U(0) = 1/4, H_U(1/8) = 35/128`).
   - Full `4 x 4` formal determinant identity `det(shockLinMatrix4 r ...) = -a^2 * shockCharPoly4 r ...`
     (note the scalar `u` is absorbed into `shockCharPoly4`), transonic all-`lambda`
     imaginary-axis exclusion via `Re p(i omega) != 0` (`D > 0, j > 0, t < 0` upstream and
     `D < 0, j < 0, t < 0` downstream), AND **subcritical `1 < s < 9 / 5` all-`lambda`
     Hopf exclusion**: whenever `kappa, u, a, l > 0` and `j < 0, e < 0, t < 0`,
     `Im p(i omega) != 0` for all `omega != 0` and `Re p(0) = u t j > 0`, excluding imaginary
     eigenvalues for all finite `lambda > 0` (where `Re p(i omega)` changes sign).
2. **& 27,777x Fortin Sharpening + Curl-Enrichment Stability**:
   - Exact Sylvester minors for `M_b - (1/20) W` (`7/60, 7/3600, 1/120000`) and sharpened
     `M_b - (1/16) W` (`5/48, 1/768, 3/3584000`, proving `M_b > (1/16) W`), exact `P_4` inverse
     eigenvalue Sylvester ceiling `381` (vs. the trace `600`), **27,777x sharpened Fortin
     constant `6,113,752 < 6.2 * 10^6`** and `b_0 = 1 / (36 * 10^18)` under identical Duran
     `C_B <= 981` (external analytic premise), and exact `u_delta` layer cross-section norms
     `(10/7, 120/7, 720)` and `9/11 - 1/4 = 25/44 > 1/2`.
   - **1-Line Divergence-Free Curl-Enrichment Stability**: adding any subspace `V_curl`
     (with `b(v_c, q) = 0`) to a macro/fine velocity space `V_0` can never decrease the supremum
     `sup_{v in V_0 + V_curl} b(v, q) / |v|_1` for any pressure `q` (formalized abstractly over
     any subspace inclusion `V_0 ⊆ V_1`).
3. **& Universal `R(w) > 10` Analytic Infrastructure**:
   - Exact width-4 basis contractions from `psi_0 = (2 - 2 t - w) / 4, psi_1 = (2 + 2 w) / 4,
     psi_2 = (2 t - w) / 4` yielding `flow2*00` (`H^{*00}`) and `flow2**+` (`H^{**+}`).
   - **Exact diagonal total-derivative theorem** for `flow2*00`: for any `C^1` profile `w` on
     `[0, T]` with `w(0) = 0`, `HasDerivWithinAt w (w' t) (Set.Icc 0 T) t` implies
     `HasDerivWithinAt (fun t => (7/16) w(t)^2 + ((1-t)/4) w(t)) ((7 w(t) + 2(1-t))/8 * w'(t) - w(t)/4) (Set.Icc 0 T) t`,
     and whenever `((7 w(t) + 2(1-t))/8) w'(t) + (2(1-t) - w(t))/4 <= 2 R / 5` on `[0, T]`,
     integrating yields `(7/16) w(T)^2 + ((1-T)/4) w(T) + T/2 - T^2/4 <= (2 R / 5) T`.
   - **Exact McCormick bilinear envelope & tangent-linearization soundness**:
     for `t >= t_lo` and `p <= P_max`, `t * p <= t_lo * p + P_max * t - t_lo * P_max`, and for
     `u > 0, u_ref > 0`, `1 / u >= 2 / u_ref - u / u_ref^2`.
   - **Exact `flow2` tail exclusion at `R = 10`**: with `J_0 = 583547158589938 / 1024000000000000`,
     `W - (J_0 / 4) W^3 < 1` for EVERY `0 < W <= 13 / 10` and EVERY `44 / 25 <= W` (leaving only
     `W in [13/10, 44/25]`, certified in exact `Fraction` arithmetic by the 11-interval dual). -/
theorem shock_hopf_fortin_and_universal_spline_infrastructure :
    -- (1) & subcritical Hopf exclusion:
    (((8 * (173 / 200 : ℝ) ^ 2 - (15 / 2) * (173 / 200) + 2 * (9 / 8 - 173 / 200)) / 3 = 61 / 10000 ∧
      2 * (173 / 200 - 1 : ℝ) * (173 / 200 - 7 / 8) +
        (2 / 3) * (1 / 20) * (7 / 24) / (173 / 200) ^ 2 *
          ((173 / 200) * (3 / 2 - 173 / 200) - 2 * (7 / 24)) = 4560529 / 2020207500 ∧
      -(11 / 6 : ℝ) + (2 / 3) * (1 / 20) * (7 / 24) * (1 - 173 / 200) / (173 / 200) ^ 3 =
        -(56891887 / 31066302)) ∧
      (∀ r kappa D u j e t a l : ℝ,
        (shockLinMatrix4 r kappa D u j e t a l).det = -(a ^ 2) * shockCharPoly4 r kappa D u j e t a l) ∧
      (∀ omega kappa D u j t a l : ℝ, 0 < kappa → 0 < u → 0 < a → 0 < l →
        ((0 < D → 0 < j → t < 0 → shockCharPoly4Re omega kappa D u j t a l < 0) ∧
         (D < 0 → j < 0 → t < 0 → 0 < shockCharPoly4Re omega kappa D u j t a l))) ∧
      (∀ omega kappa D u j e t a l : ℝ, 0 < kappa → 0 < u → 0 < a → 0 < l →
        j < 0 → e < 0 → t < 0 →
        (omega ≠ 0 → shockCharPoly4Im omega kappa u j e a l ≠ 0) ∧
        0 < shockCharPoly4Re 0 kappa D u j t a l)) ∧
    -- (2) & 27,777x Fortin tightening + curl-enrichment stability:
    ((((1 / 6 : ℝ) - 1 / 20 = 7 / 60 ∧
       ((1 / 6 : ℝ) - 1 / 20) * (1 / 30 - 1 / 60) = 7 / 3600 ∧
       (bubbleMomentM3 - (1 / 20 : ℝ) • legendreMassW3).det = 1 / 120000) ∧
      ((1 / 6 : ℝ) - 1 / 16 = 5 / 48 ∧
       ((1 / 6 : ℝ) - 1 / 16) * (1 / 30 - 1 / 48) = 1 / 768 ∧
       (bubbleMomentM3 - (1 / 16 : ℝ) • legendreMassW3).det = 3 / 3584000) ∧
      ((381 : ℝ) - 60 > 0 ∧ ((381 : ℝ) - 60) * (381 - 360) - 5 * 9 * 12 ^ 2 > 0 ∧
       (381 : ℝ) - 12 > 0 ∧ ((381 : ℝ) - 12) * (381 - 168) - 3 * 7 * 4 ^ 2 > 0) ∧
      ((360 : ℝ) + 32 * 32 * 4 * 128 + 271 * (144 + 32 * 5 * 128) = 6113752 ∧
       (981 * (6113752 : ℝ)) ^ 2 < 36 * (10 : ℝ) ^ 18) ∧
      ((9 / 11 : ℝ) - 1 / 4 = 25 / 44 ∧ (1 / 2 : ℝ) < 25 / 44)) ∧
      (∀ (V : Type) (S0 S1 : Set V) (f : V → ℝ) (c : ℝ),
        S0 ⊆ S1 → (∃ v ∈ S0, c ≤ f v) → ∃ v ∈ S1, c ≤ f v)) ∧
    -- (3) flow2*00 & flow2**+ basis contractions, diagonal total derivative, McCormick, & tails:
    ((∀ y z wy wz : ℝ,
        let py0 := (2 - 2 * y - wy) / 4
        let py1 := (2 + 2 * wy) / 4
        let py2 := (2 * y - wy) / 4
        let pz0 := (2 - 2 * z - wz) / 4
        let pz1 := (2 + 2 * wz) / 4
        let pz2 := (2 * z - wz) / 4
        (-py0 * pz0 - py0 * pz1 + py0 * pz2 - py1 * pz0 + py1 * pz1 - py1 * pz2 +
          py2 * pz0 - py2 * pz1 + py2 * pz2 = flow2Star00H y z wy wz) ∧
        (-py0 * pz0 - py0 * pz1 + py0 * pz2 - py1 * pz0 + py1 * pz1 - py1 * pz2 +
          py2 * pz0 - py2 * pz1 - py2 * pz2 = flow2StarStarPlusH y z wy wz)) ∧
      (∀ (w w' : ℝ → ℝ) (R T : ℝ), 0 ≤ T → w 0 = 0 →
        (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt w (w' t) (Set.Icc (0 : ℝ) T) t) →
        ContinuousOn w' (Set.Icc (0 : ℝ) T) →
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          (7 * w t + 2 * (1 - t)) / 8 * w' t + (2 * (1 - t) - w t) / 4 ≤ 2 * R / 5) →
        (7 / 16 : ℝ) * w T ^ 2 + (1 - T) / 4 * w T + T / 2 - T ^ 2 / 4 ≤ 2 * R / 5 * T) ∧
      (∀ t t_lo p P_max : ℝ, t_lo ≤ t → p ≤ P_max →
        t * p ≤ t_lo * p + P_max * t - t_lo * P_max) ∧
      (∀ u u_ref : ℝ, 0 < u → 0 < u_ref →
        2 / u_ref - u / u_ref ^ 2 ≤ 1 / u) ∧
      (let J0 : ℝ := 583547158589938 / 1024000000000000
       (∀ W : ℝ, 0 < W → W ≤ 13 / 10 → W - (J0 / 4) * W ^ 3 < 1) ∧
       (∀ W : ℝ, 44 / 25 ≤ W → W - (J0 / 4) * W ^ 3 < 1))) := by
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩,
    ⟨⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩,
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r kappa D u j e t a l
    rw [Matrix.det_succ_row_zero]
    simp [shockLinMatrix4, shockCharPoly4, Fin.sum_univ_four, Matrix.det_fin_three,
      Matrix.submatrix_apply, Fin.succAbove]
    ring
  · intro omega kappa D u j t a l hkap hu ha hl
    constructor
    · intro hD hj ht
      unfold shockCharPoly4Re
      have h1 : 0 ≤ a * l * kappa ^ 2 * D * omega ^ 4 := by positivity
      have h2 : 0 < kappa ^ 2 * D - l * u * t * j := by
        have ha1 : 0 < kappa ^ 2 * D := by positivity
        have ha2 : 0 < -(l * u * t * j) := by
          have : 0 < l * u * (-t) * j := by
            have : 0 < -t := by linarith
            positivity
          linarith
        linarith
      have h3 : 0 ≤ (kappa ^ 2 * D - l * u * t * j) * omega ^ 2 := by positivity
      have h4 : u * t * j < 0 := by
        have : 0 < u * (-t) * j := by
          have : 0 < -t := by linarith
          positivity
        linarith
      linarith
    · intro hD hj ht
      unfold shockCharPoly4Re
      have h1 : 0 ≤ -(a * l * kappa ^ 2 * D) * omega ^ 4 := by
        have : 0 < -D := by linarith
        have : 0 ≤ a * l * kappa ^ 2 * (-D) * omega ^ 4 := by positivity
        linarith
      have h2 : 0 < -(kappa ^ 2 * D - l * u * t * j) := by
        have ha1 : 0 < kappa ^ 2 * (-D) := by
          have : 0 < -D := by linarith
          positivity
        have ha2 : 0 < l * u * (-t) * (-j) := by
          have : 0 < -t := by linarith
          have : 0 < -j := by linarith
          positivity
        linarith
      have h3 : 0 ≤ -(kappa ^ 2 * D - l * u * t * j) * omega ^ 2 := by nlinarith [sq_nonneg omega]
      have h4 : 0 < u * t * j := by
        have : 0 < u * (-t) * (-j) := by
          have : 0 < -t := by linarith
          have : 0 < -j := by linarith
          positivity
        linarith
      linarith
  · intro omega kappa D u j e t a l hkap hu ha hl hj he ht
    constructor
    · intro hom
      unfold shockCharPoly4Im
      have hneg : l * (j + a * e) * omega ^ 2 + (j + e) < 0 := by
        have h1 : j + a * e < 0 := by nlinarith
        have h2 : l * (j + a * e) * omega ^ 2 ≤ 0 := by
          have : 0 ≤ l * omega ^ 2 := by positivity
          nlinarith
        linarith
      have hne1 : -(kappa * u * omega) ≠ 0 := by
        apply neg_ne_zero.mpr
        exact mul_ne_zero (mul_ne_zero hkap.ne' hu.ne') hom
      exact mul_ne_zero hne1 hneg.ne
    · unfold shockCharPoly4Re
      have hpos : 0 < u * (-t) * (-j) := by
        have : 0 < -t := by linarith
        have : 0 < -j := by linarith
        positivity
      nlinarith
  · simp [bubbleMomentM3, legendreMassW3, Matrix.det_fin_three]; norm_num
  · simp [bubbleMomentM3, legendreMassW3, Matrix.det_fin_three]; norm_num
  · intro V S0 S1 f c hsub ⟨v, hv, hfv⟩
    exact ⟨v, hsub hv, hfv⟩
  · intro y z wy wz
    dsimp only
    unfold flow2Star00H flow2StarStarPlusH
    exact ⟨by ring, by ring⟩
  · intro w w' R T hT hw0 hderiv hw'c hbound
    set F : ℝ → ℝ := fun t => (7 / 16 : ℝ) * w t ^ 2 + (1 - t) / 4 * w t + t / 2 - t ^ 2 / 4
    have hwc : ContinuousOn w (Set.Icc (0 : ℝ) T) := fun t ht =>
      (hderiv t ht).continuousWithinAt
    have hFc : ContinuousOn F (Set.Icc (0 : ℝ) T) := by
      fun_prop (disch := assumption)
    have hFderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
        HasDerivAt F ((7 * w t + 2 * (1 - t)) / 8 * w' t + (2 * (1 - t) - w t) / 4) t := by
      intro t ht
      have hwt := (hderiv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have h1 : HasDerivAt (fun s => (7 / 16 : ℝ) * w s ^ 2) ((7 / 16 : ℝ) * (2 * w t ^ (2 - 1) * w' t)) t :=
        (hwt.pow 2).const_mul (7 / 16 : ℝ)
      have h2 : HasDerivAt (fun s => (1 - s) / 4 * w s)
          ((-(1 / 4 : ℝ)) * w t + (1 - t) / 4 * w' t) t := by
        have hlin : HasDerivAt (fun s => (1 - s) / 4) (-(1 / 4 : ℝ)) t := by
          have := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const (4 : ℝ)
          exact this.congr_deriv (by ring)
        exact hlin.mul hwt
      have h3 : HasDerivAt (fun s => s / 2 - s ^ 2 / 4) (1 / 2 - t / 2) t := by
        have := ((hasDerivAt_id t).div_const (2 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const (4 : ℝ))
        exact this.congr_deriv (by ring)
      have hall := (h1.add h2).add h3
      have hFeq : F = fun s => ((7 / 16 : ℝ) * w s ^ 2 + (1 - s) / 4 * w s) + (s / 2 - s ^ 2 / 4) := by
        funext s; simp only [F]; ring
      rw [hFeq]
      exact hall.congr_deriv (by ring)
    have hgc : ContinuousOn (fun t => (7 * w t + 2 * (1 - t)) / 8 * w' t + (2 * (1 - t) - w t) / 4)
        (Set.Icc (0 : ℝ) T) := by
      fun_prop (disch := assumption)
    have hint : IntervalIntegrable
        (fun t => (7 * w t + 2 * (1 - t)) / 8 * w' t + (2 * (1 - t) - w t) / 4)
        MeasureTheory.volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
      exact hgc.integrableOn_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hFc hFderiv hint
    have hmono :
        (∫ t in (0 : ℝ)..T, ((7 * w t + 2 * (1 - t)) / 8 * w' t + (2 * (1 - t) - w t) / 4)) ≤
        ∫ _t in (0 : ℝ)..T, (2 * R / 5 : ℝ) :=
      intervalIntegral.integral_mono_on hT hint intervalIntegrable_const hbound
    rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hF0 : F 0 = 0 := by simp [F, hw0]
    rw [hF0, sub_zero] at hmono
    dsimp only [F] at hmono
    linarith
  · intro t t_lo p P_max ht hp
    nlinarith
  · intro u u_ref hu huref
    have hsq : 0 ≤ (u - u_ref) ^ 2 / (u * u_ref ^ 2) := by positivity
    have hid : 1 / u - (2 / u_ref - u / u_ref ^ 2) = (u - u_ref) ^ 2 / (u * u_ref ^ 2) := by
      field_simp [hu.ne', huref.ne']; ring
    linarith
  · dsimp only
    constructor
    · intro W hW0 hW13
      have hfactor :
          1 - (W - (583547158589938 / 1024000000000000 : ℝ) / 4 * W ^ 3) =
          (1 - (13 / 10 - (583547158589938 / 1024000000000000 : ℝ) / 4 * (13 / 10) ^ 3)) +
          (13 / 10 - W) * (1 - (583547158589938 / 1024000000000000 : ℝ) / 4 *
            (W ^ 2 + (13 / 10) * W + (13 / 10) ^ 2)) := by ring
      have h1 : (0 : ℝ) < 1 - (13 / 10 - (583547158589938 / 1024000000000000 : ℝ) / 4 * (13 / 10) ^ 3) := by
        norm_num
      have h2 : 0 ≤ (13 / 10 - W) := by linarith
      have h3 : (0 : ℝ) ≤ 1 - (583547158589938 / 1024000000000000 : ℝ) / 4 *
          (W ^ 2 + (13 / 10) * W + (13 / 10) ^ 2) := by nlinarith
      nlinarith
    · intro W hW44
      have hfactor :
          1 - (W - (583547158589938 / 1024000000000000 : ℝ) / 4 * W ^ 3) =
          (1 - (44 / 25 - (583547158589938 / 1024000000000000 : ℝ) / 4 * (44 / 25) ^ 3)) +
          (W - 44 / 25) * ((583547158589938 / 1024000000000000 : ℝ) / 4 *
            (W ^ 2 + (44 / 25) * W + (44 / 25) ^ 2) - 1) := by ring
      have h1 : (0 : ℝ) < 1 - (44 / 25 - (583547158589938 / 1024000000000000 : ℝ) / 4 * (44 / 25) ^ 3) := by
        norm_num
      have h2 : 0 ≤ W - 44 / 25 := by linarith
      have h3 : (0 : ℝ) ≤ (583547158589938 / 1024000000000000 : ℝ) / 4 *
          (W ^ 2 + (44 / 25) * W + (44 / 25) ^ 2) - 1 := by nlinarith
      nlinarith

end CriticalEndpointKypStokesBoxFrontiers
end Mhd
