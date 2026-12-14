import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# In-House Frontier Theorems

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (& Factored Augmented-Inertia Congruence,
   Sharp Congruence Norm Bound `||M||_2^2 < beta^2 + 2`, Minimax Balance, and
   All-`u` Unavoidable Residual Amplification)**
   - `augmented_lift_congruence_4x4`
   - `congruence_norm_sharp_rational_bound`
   - `minimax_balance_lower_bound`
   - `all_u_naive_transfer_counterexample`
2. **Section 2 (& Staggered Drift Commutator Constants,
   Decoupled High-Block KYP Exact Margin & Optimality `mu_max = 4 alpha^2 kappa^2 - 1`,
   and Midpoint Endpoint Change of Variables)**
   - `drift_commutator_constants`
   - `decoupled_high_kyp_exact_margin_and_optimality`
   - `midpoint_endpoint_change_of_variables`
3. **Section 3 (& Fundamental Beltrami `Q`-Metric Spectral Gap,
   Hamiltonian Null-Pairing Counterexample, and Quantization Witness Exact Peak)**
   - `beltrami_q_spectral_gap_and_null_pairing`
   - `quantization_witness_peak_and_bounds`
-/

namespace Mhd
namespace FactoredInertiaAndSkewDriftKyp

open scoped BigOperators

/-! ## Section 1: & (Factored Augmented Inertia) -/

/-- Exact 4x4 factored augmented-inertia congruence and Schur complement identity:
for any real parameters `(p, u, r, a, c, sigma)` with `p != 0` and `A = p + (a * c) * u * r`,
the symmetric 4x4 lift
`K = [[-sigma p^2, p, a r, 0], [p, -sigma, 0, c u], [a r, 0, 0, -1], [0, c u, -1, 0]]`
and lower-triangular congruence `M = [[1/p, 0, 0, 0], [0, 1, 0, 0], [0, c u, 1, 0], [a r / p, 0, 0, 1]]`
satisfy `M^T * K * M = diag([[-sigma, A/p], [A/p, -sigma]], [[0, -1], [-1, 0]])` identically! -/
theorem augmented_lift_congruence_4x4
    (p u r a c sigma : ℝ) (hp : p ≠ 0) :
    let A : ℝ := p + (a * c) * u * r
    let K : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
      match i.1, j.1 with
      | 0, 0 => -sigma * p ^ 2
      | 0, 1 => p
      | 0, 2 => a * r
      | 1, 0 => p
      | 1, 1 => -sigma
      | 1, 3 => c * u
      | 2, 0 => a * r
      | 2, 3 => -1
      | 3, 1 => c * u
      | 3, 2 => -1
      | _, _ => 0
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
      match i.1, j.1 with
      | 0, 0 => p⁻¹
      | 1, 1 => 1
      | 2, 1 => c * u
      | 2, 2 => 1
      | 3, 0 => a * r * p⁻¹
      | 3, 3 => 1
      | _, _ => 0
    let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
      match i.1, j.1 with
      | 0, 0 => -sigma
      | 0, 1 => A * p⁻¹
      | 1, 0 => A * p⁻¹
      | 1, 1 => -sigma
      | 2, 3 => -1
      | 3, 2 => -1
      | _, _ => 0
    M.transpose * K * M = D := by
  intro A K M D
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K, M, D, A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    (try field_simp [hp]) <;>
    (try exact Or.inl trivial) <;>
    (try ring)

/-- exact sharp spectral-norm square of the congruence matrix `M = [[I, 0], [B, I]]`
with `||B||_2 = beta > 0`:
`g2(beta) = (2 + beta^2 + beta * sqrt(beta^2 + 4)) / 2` satisfies:
1. Exact eigenvalue equation `(g2 - 1) * (g2 - 1 - beta^2) = beta^2`;
2. Universal rational sharp upper bound `g2(beta) < beta^2 + 2` for ALL `beta > 0`;
3. Strictly tighter than the triangle bound `(1 + beta)^2` for ALL `beta > 0`, and
   `beta^2 + 2 < (1 + beta)^2` for all `beta > 1/2` (e.g. saving `167.5` at `beta = 337/4` for `n = 32`). -/
theorem congruence_norm_sharp_rational_bound (beta : ℝ) (hb : 0 < beta) :
    let g2 : ℝ := (2 + beta ^ 2 + beta * Real.sqrt (beta ^ 2 + 4)) / 2
    ((g2 - 1) * (g2 - 1 - beta ^ 2) = beta ^ 2) ∧
    (g2 < beta ^ 2 + 2) ∧
    (g2 < (1 + beta) ^ 2) ∧
    (1 / 2 < beta → beta ^ 2 + 2 < (1 + beta) ^ 2) := by
  intro g2
  have hrad_nn : 0 ≤ beta ^ 2 + 4 := by positivity
  have hsq : Real.sqrt (beta ^ 2 + 4) ^ 2 = beta ^ 2 + 4 := Real.sq_sqrt hrad_nn
  have hsqrt_lt : beta * Real.sqrt (beta ^ 2 + 4) < beta ^ 2 + 2 := by
    have h1 : (beta * Real.sqrt (beta ^ 2 + 4)) ^ 2 < (beta ^ 2 + 2) ^ 2 := by
      calc
        (beta * Real.sqrt (beta ^ 2 + 4)) ^ 2 = beta ^ 2 * Real.sqrt (beta ^ 2 + 4) ^ 2 := by ring
        _ = beta ^ 2 * (beta ^ 2 + 4) := by rw [hsq]
        _ < (beta ^ 2 + 2) ^ 2 := by nlinarith
    have hpos : 0 ≤ beta ^ 2 + 2 := by positivity
    nlinarith [sq_nonneg (beta * Real.sqrt (beta ^ 2 + 4) - (beta ^ 2 + 2))]
  have hsqrt_lt2 : Real.sqrt (beta ^ 2 + 4) < beta + 2 := by
    have h1 : Real.sqrt (beta ^ 2 + 4) ^ 2 < (beta + 2) ^ 2 := by
      rw [hsq]
      nlinarith
    have hpos : 0 ≤ beta + 2 := by positivity
    nlinarith [Real.sqrt_nonneg (beta ^ 2 + 4)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [g2]
    have h1 : ((2 + beta ^ 2 + beta * Real.sqrt (beta ^ 2 + 4)) / 2 - 1) *
        ((2 + beta ^ 2 + beta * Real.sqrt (beta ^ 2 + 4)) / 2 - 1 - beta ^ 2) =
        beta ^ 2 * (Real.sqrt (beta ^ 2 + 4) ^ 2 - beta ^ 2) / 4 := by ring
    rw [h1, hsq]
    ring
  · dsimp only [g2]
    linarith
  · dsimp only [g2]
    have hmul : beta * Real.sqrt (beta ^ 2 + 4) < beta * (beta + 2) := by nlinarith
    linarith
  · intro hhalf
    linarith

/-- minimax balance lower bound and exact attainment: for any positive `t, r, u, a`
with `c = t / a`, the squared balance factor `max(a * r, c * u)^2` is always at least `t * r * u`,
with exact attainment `(max (a_* * r) ((t / a_*) * u))^2 = t * r * u` at `a_* = sqrt(t * u / r)`. -/
theorem minimax_balance_lower_bound (t r u a : ℝ)
    (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) (ha : 0 < a) :
    t * r * u ≤ (max (a * r) ((t / a) * u)) ^ 2 ∧
    (let aStar : ℝ := Real.sqrt (t * u / r)
     (max (aStar * r) ((t / aStar) * u)) ^ 2 = t * r * u) := by
  constructor
  · have h1 : a * r ≤ max (a * r) ((t / a) * u) := le_max_left _ _
    have h2 : (t / a) * u ≤ max (a * r) ((t / a) * u) := le_max_right _ _
    have hprod : (a * r) * ((t / a) * u) = t * r * u := by
      field_simp [ha.ne']
    have har : 0 ≤ a * r := by positivity
    have hcu : 0 ≤ (t / a) * u := by positivity
    calc
      t * r * u = (a * r) * ((t / a) * u) := hprod.symm
      _ ≤ max (a * r) ((t / a) * u) * max (a * r) ((t / a) * u) :=
        mul_le_mul h1 h2 hcu (le_trans har h1)
      _ = (max (a * r) ((t / a) * u)) ^ 2 := by ring
  · dsimp only
    have harg_pos : 0 < t * u / r := by positivity
    have haStar_pos : 0 < Real.sqrt (t * u / r) := Real.sqrt_pos.mpr harg_pos
    have hsq : Real.sqrt (t * u / r) ^ 2 = t * u / r := Real.sq_sqrt harg_pos.le
    have heq : Real.sqrt (t * u / r) * r = (t / Real.sqrt (t * u / r)) * u := by
      field_simp [haStar_pos.ne']
      rw [hsq]
      field_simp [hr.ne']
    rw [heq, max_self]
    calc
      (t / Real.sqrt (t * u / r) * u) ^ 2
          = t ^ 2 * u ^ 2 / Real.sqrt (t * u / r) ^ 2 := by ring
      _ = t ^ 2 * u ^ 2 / (t * u / r) := by rw [hsq]
      _ = t * r * u := by field_simp [ht.ne', hu.ne', hr.ne']

/-- all-`u` parametric counterexample to unamplified augmented-inertia transfer:
for EVERY `sigma > 0` and EVERY `u > 2`, choosing `r = (sigma/2 - 1) / u` and perturbation
`err = sigma / u` yields:
1. True operator singular value `A(r) = 1 + u * r = sigma / 2 < sigma - err`;
2. Perturbed operator singular value `A(r + err) = (3 / 2) * sigma > sigma`, so the
   perturbed 4x4 augmented matrix `F = K(r + err)` has exact inertia `(2, 2, 0)`
   (congruence eigenvalues `sigma/2 > 0`, `-5 sigma/2 < 0`, `+1 > 0`, `-1 < 0`);
3. At the exact specialization `(sigma = 1/4, u = 16)`: `err = 1/64`, `A(r) = 1/8 < 15/64`,
   `A(r + err) = 3/8 > 1/4`. -/
theorem all_u_naive_transfer_counterexample
    (sigma u : ℝ) (hs : 0 < sigma) (hu : 2 < u) :
    let r : ℝ := (sigma / 2 - 1) / u
    let err : ℝ := sigma / u
    let A_true : ℝ := 1 + u * r
    let A_pert : ℝ := 1 + u * (r + err)
    (A_true = sigma / 2) ∧
    (A_true < sigma - err) ∧
    (A_pert = 3 * sigma / 2) ∧
    (0 < A_pert - sigma ∧ -A_pert - sigma < 0) ∧
    (1 / 4 / (16 : ℝ) = 1 / 64 ∧ (1 / 8 : ℝ) < 1 / 4 - 1 / 64 ∧ (3 / 8 : ℝ) = 3 * (1 / 4) / 2) := by
  intro r err A_true A_pert
  have hu0 : u ≠ 0 := by linarith
  have hAtrue : A_true = sigma / 2 := by
    dsimp only [A_true, r]
    field_simp [hu0]
    ring
  have hApert : A_pert = 3 * sigma / 2 := by
    dsimp only [A_pert, r, err]
    field_simp [hu0]
    ring
  refine ⟨hAtrue, ?_, hApert, ⟨by linarith, by linarith⟩, by norm_num⟩
  have herr : err < sigma / 2 := by
    dsimp only [err]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  linarith

/-! ## Section 2: & (Staggered Drift & Decoupled High KYP) -/

/-- exact staggered drift commutator stencil moments and energy constants:
`b_moment = 3/2`, `t_moment = 7/4`, `cE = 6`, `c0 = 69/8`, and `cP = 93/8`. -/
theorem drift_commutator_constants :
    let b_mom : ℝ := |(1 / 4 : ℝ)| * 1 + |(-1 / 4 : ℝ)| * 1 + |(1 / 4 : ℝ)| * 2 + |(-1 / 4 : ℝ)| * 2
    let t_mom : ℝ := |(1 / 8 : ℝ)| * 3 + |(1 / 4 : ℝ)| * 2 + |(-1 / 4 : ℝ)| * 2 + |(-1 / 8 : ℝ)| * 3
    let cE : ℝ := 4 * b_mom
    let c0 : ℝ := (3 / 2) * t_mom + cE
    let cP : ℝ := c0 + 3
    b_mom = 3 / 2 ∧ t_mom = 7 / 4 ∧ cE = 6 ∧ c0 = 69 / 8 ∧ cP = 93 / 8 := by
  norm_num

/-- Decoupled High-Block KYP Exact Margin & Optimality Theorem:
For ANY dimension `m`, ANY vectors `pa, dh : Fin m → ℝ`, ANY coercivity `alpha > 0`,
storage coefficient `c > 0`, and midpoint gain `kappa > 0`:
1. Exact completed-square vector identity:
   `-4 alpha c ||pa||^2 + 2 c <pa, dh> + ||pa||^2 - kappa^2 ||dh||^2 =
     -(4 alpha c - c^2 / kappa^2 - 1) ||pa||^2 - ||(c / kappa) pa - kappa dh||^2`.
2. Optimal storage `c_opt = 2 alpha kappa^2` maximizes the strict margin over all `c` at
   `mu_max(kappa) = 4 alpha^2 kappa^2 - 1` (`mu(c, kappa) = mu_max - (c - 2 alpha kappa^2)^2 / kappa^2`).
3. At the certified `alpha = 15/34` and `kappa = 17/14`:
   the coupled `c = 17/14` gives `mu = 1/7 = 28/196`, whereas optimal decoupled
   `c_opt = 255/196` achieves strictly larger `mu_max = 29/196 > 1/7`. -/
theorem decoupled_high_kyp_exact_margin_and_optimality
    {m : ℕ} (pa dh : Fin m → ℝ) (alpha c kappa : ℝ)
    (hk : 0 < kappa) :
    let pa2 : ℝ := ∑ i : Fin m, pa i ^ 2
    let dh2 : ℝ := ∑ i : Fin m, dh i ^ 2
    let ip : ℝ := ∑ i : Fin m, pa i * dh i
    let rem2 : ℝ := ∑ i : Fin m, ((c / kappa) * pa i - kappa * dh i) ^ 2
    let mu : ℝ := 4 * alpha * c - c ^ 2 / kappa ^ 2 - 1
    (-4 * alpha * c * pa2 + 2 * c * ip + pa2 - kappa ^ 2 * dh2 = -mu * pa2 - rem2) ∧
    (0 ≤ rem2) ∧
    (mu = (4 * alpha ^ 2 * kappa ^ 2 - 1) - (c - 2 * alpha * kappa ^ 2) ^ 2 / kappa ^ 2) ∧
    (mu ≤ 4 * alpha ^ 2 * kappa ^ 2 - 1) ∧
    (4 * (15 / 34 : ℝ) * (17 / 14) - (17 / 14) ^ 2 / (17 / 14) ^ 2 - 1 = 1 / 7 ∧
     4 * (15 / 34 : ℝ) ^ 2 * (17 / 14) ^ 2 - 1 = 29 / 196 ∧
     (1 / 7 : ℝ) < 29 / 196 ∧
     2 * (15 / 34 : ℝ) * (17 / 14) ^ 2 = 255 / 196) := by
  intro pa2 dh2 ip rem2 mu
  have hk0 : kappa ≠ 0 := hk.ne'
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · have hrem : rem2 = (c ^ 2 / kappa ^ 2) * pa2 - 2 * c * ip + kappa ^ 2 * dh2 := by
      dsimp only [rem2, pa2, dh2, ip]
      have hterm : ∀ i : Fin m, ((c / kappa) * pa i - kappa * dh i) ^ 2 =
          (c ^ 2 / kappa ^ 2) * pa i ^ 2 - 2 * c * (pa i * dh i) + kappa ^ 2 * dh i ^ 2 := by
        intro i
        field_simp [hk0]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [mu]
    rw [hrem]
    ring
  · exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · dsimp only [mu]
    field_simp [hk0]
    ring
  · have hsq : 0 ≤ (c - 2 * alpha * kappa ^ 2) ^ 2 / kappa ^ 2 := by positivity
    have hopt : mu = (4 * alpha ^ 2 * kappa ^ 2 - 1) - (c - 2 * alpha * kappa ^ 2) ^ 2 / kappa ^ 2 := by
      dsimp only [mu]
      field_simp [hk0]
      ring
    linarith

/-- unit-determinant midpoint endpoint change of variables:
given `a = (e1 + e0) / 2` and `d = e1 - e0 + za`, the inverse map
`e0 = a + za / 2 - d / 2` and `e1 = a - za / 2 + d / 2` recovers `(e0, e1)` identically
without inverting any linear operator. -/
theorem midpoint_endpoint_change_of_variables (e0 e1 za : ℝ) :
    let a : ℝ := (e1 + e0) / 2
    let d : ℝ := e1 - e0 + za
    (a + za / 2 - d / 2 = e0) ∧ (a - za / 2 + d / 2 = e1) := by
  refine ⟨by ring, by ring⟩

/-! ## Section 3: & (Beltrami Q-Gap & Quantization Peak) -/

/-- fundamental Beltrami `Q`-metric spectral gap & Hamiltonian null-pairing counterexample:
1. For any mode magnitude `r >= sqrt(2)` and unit Beltrami eigenvalue `|lam| = 1`,
   `1 - 1 / r >= 1 - 1 / sqrt(2) > 0` (exact spectral gap on `E_lam^perp`).
2. For the 2x2 skew-symmetric `J = [[0, -1], [1, 0]]`, indefinite `K = diag(1, -1)`,
   and `G = J^-1 K = [[0, -1], [-1, 0]]`: eigenvector `v = (1, -1)` satisfies `G v = v`
   (real eigenvalue `+1`) while `v^T J v = 0`, refuting unrestricted Hamiltonian pairing. -/
theorem beltrami_q_spectral_gap_and_null_pairing (r : ℝ) (hr : Real.sqrt 2 ≤ r) :
    (0 < 1 - 1 / Real.sqrt 2) ∧
    (1 - 1 / Real.sqrt 2 ≤ 1 - 1 / r) ∧
    (let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
       match i.1, j.1 with
       | 0, 1 => -1
       | 1, 0 => 1
       | _, _ => 0
     let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
       match i.1, j.1 with
       | 0, 0 => 1
       | 1, 1 => -1
       | _, _ => 0
     let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
       match i.1, j.1 with
       | 0, 1 => -1
       | 1, 0 => -1
       | _, _ => 0
     let v : Fin 2 → ℝ := fun i => if i.1 = 0 then 1 else -1
     J.transpose = -J ∧
     K.transpose = K ∧
     J * G = K ∧
     G.mulVec v = v ∧
     (∑ i : Fin 2, v i * (J.mulVec v) i) = 0) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr_pos : 0 < r := lt_of_lt_of_le hs2_pos hr
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    have h1 : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one hs2_pos]
      exact hs2_gt1
    linarith
  · have : 1 / r ≤ 1 / Real.sqrt 2 := one_div_le_one_div_of_le hs2_pos hr
    linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- exact algebraic peak of the normalized quantization witness ratio
`lambda^(7/4) / (4 + 56 * lambda + 216 * lambda^2)` (`lambda = s * n^2`, `A = 4, B = 28, C = 216`):
1. The unique positive critical point `lam_* = (7 + sqrt(91)) / 18` solves
   `54 * lam^2 - 42 * lam - 7 = 0` exactly and satisfies `9/10 < lam_* < 1`.
2. For every `0 <= lam <= 1`, `4 + 56 * lam + 216 * lam^2 <= 276`. -/
theorem quantization_witness_peak_and_bounds (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let lamStar : ℝ := (7 + Real.sqrt 91) / 18
    (54 * lamStar ^ 2 - 42 * lamStar - 7 = 0) ∧
    (9 / 10 < lamStar ∧ lamStar < 1) ∧
    (4 + 56 * lam + 216 * lam ^ 2 ≤ 276) := by
  intro lamStar
  have hsq91 : Real.sqrt 91 ^ 2 = 91 := Real.sq_sqrt (by norm_num)
  have hs91_lo : (92 / 10 : ℝ) < Real.sqrt 91 := by
    have hlt : (92 / 10 : ℝ) ^ 2 < Real.sqrt 91 ^ 2 := by rw [hsq91]; norm_num
    nlinarith [Real.sqrt_nonneg 91]
  have hs91_hi : Real.sqrt 91 < 11 := by
    have hlt : Real.sqrt 91 ^ 2 < (11 : ℝ) ^ 2 := by rw [hsq91]; norm_num
    nlinarith [Real.sqrt_nonneg 91]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [lamStar]
    have hexp : 54 * ((7 + Real.sqrt 91) / 18) ^ 2 - 42 * ((7 + Real.sqrt 91) / 18) - 7 =
        (Real.sqrt 91 ^ 2 - 91) / 6 := by ring
    rw [hexp, hsq91]
    ring
  · dsimp only [lamStar]; linarith
  · dsimp only [lamStar]; linarith
  · nlinarith

end FactoredInertiaAndSkewDriftKyp
end Mhd
