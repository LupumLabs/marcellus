import Mathlib

/-!
# Steady Bifurcations, Certified Spectral Instability, and Nonlinear Escape Hypotheses

Formal hypothesis suite with sharp positive bridges and explicit counterexamples covering:

- **H1 (Sharp Leray `l^1` Column Norm & Pure-Stokes Cutoff-Independent Obstruction)**:
  Proves the exact universal `l^1` column norm upper bound `(1 + sqrt 3) / 2 < 3 / 2` for the 3D
  Leray projector `P_k = I - k k^T / |k|^2` across all nonzero wavevectors `k in R^3`, proves
  attainment at `x = sqrt((3 - sqrt 3) / 6)`, and proves the cutoff-independent pure-Stokes
  radii-polynomial obstruction `eps < (1 / 2) (128 / 129)^3`.
- **H2 (PLU Determinant-Sign Homotopy, Two-Sided Schur Complement, ABC Traceless-Strain Coercivity,
  Operator-Sign Refutation, Jordan Bordered Singularity & Equal-ABC Tail Obstructions)**:
  Proves `n x n` matrix PLU determinant-sign homotopy (`||I - C B||_inf <= 1/4` and
  `||C||_inf ||P L V - B||_inf <= 1/4` imply `sgn(det B) = sgn(det (P L V))`), two-sided Hilbert
  Schur-complement defect identity and continuous determinant-zero bracketing, sharp 3x3 traceless-strain
  coercivity `|v^T S v| <= sqrt(2 / 3) ||S||_F |v|^2` (via traceless rank-1 Frobenius
  Cauchy-Schwarz, attained at `diag(1, 1, -2)`), operator-sign decay refutation, 2x2 Jordan-chain
  bordered-eigenpair singularity, and both exact equal-ABC Euclidean diagonal-tail ratios exceeding 1.
- **H3 (Nonlinear Spectral-to-Lyapunov Escape & Grenier Order-2 Resonance Counterexample)**:
  Proves the abstract normed-space discrete-time nonlinear escape theorem: ANY unstable eigenvector
  `A e = mu e` (`|mu| = r > 1`) of `Phi(v) = A v + R(v)` with quadratic remainder `||R(v)|| <= C ||v||^2`
  and `||A^k|| <= M_A b^k` (`1 < r <= b < r^2`) forces uniform Lyapunov escape
  `||Phi^j(eps e)|| > eta / (4 r)` for every small `eps > 0` without exact spectral-abscissa
  dominance (`b = r`) or non-resonance certificates (requiring only the loose growth gap `b < r^2`);
  also proves the exact Grenier order-2 resonance blowup on
  `x' = sigma x, y' = 2 sigma y + x^2` and its dyadic recurrence `y_N = N / 4`.
- **H4 & H5 (Space-Time Harmonic-Mixing Split-`l^1` Column Lower Bound `1450 / 2013`, Asymmetric Schur Test & Freivalds Refutation)**:
  Proves the `p = (2, 0, 0)` column lower bound `Z_1(a) >= (1450 / 2013) |a|` in the split
  real-and-imaginary `l^1` operator norm obstructing block-diagonal contraction for
  `|a| >= 2013 / 1450`, the general
  rectangular matrix asymmetric Schur test `||E v||_2^2 <= ||E||_inf ||E||_1 ||v||_2^2`, and
  deterministic non-spanning Freivalds rank-1 annihilator refutation.
-/

namespace Navier.SteadyBifurcationSpectralInstabilityHypotheses

-- ============================================================================
-- H1: Sharp Leray `l^1` Column Norm & Pure-Stokes Obstruction
-- ============================================================================

/-- Positive Bridge H1a (Sharp 3D Leray `l^1` Column Norm `<= (1 + sqrt 3) / 2 < 3 / 2`):
For every nonzero real wavevector `k = (k_0, k_1, k_2)` with `|k|^2 > 0`, the `l^1` norm of the
first column of `P_k = I - k k^T / |k|^2`, namely
  `(k_1^2 + k_2^2 + |k_0| (|k_1| + |k_2|)) / |k|^2`,
is bounded universally by `(1 + sqrt 3) / 2 < 3 / 2`, and the upper bound `(1 + sqrt 3) / 2` is
strictly attained along the symmetric cone `|k_1| = |k_2| = sqrt((3 + sqrt 3) / 12)`,
`|k_0| = sqrt((3 - sqrt 3) / 6)`. -/
theorem leray_l1_column_norm_sharp :
    (∀ k0 k1 k2 : ℝ, 0 < k0 ^ 2 + k1 ^ 2 + k2 ^ 2 →
      (k1 ^ 2 + k2 ^ 2 + |k0| * (|k1| + |k2|)) / (k0 ^ 2 + k1 ^ 2 + k2 ^ 2) ≤
        (1 + Real.sqrt 3) / 2) ∧
    ((1 + Real.sqrt 3) / 2 < (3 / 2 : ℝ)) ∧
    (let k0 : ℝ := Real.sqrt ((3 - Real.sqrt 3) / 6)
     let k1 : ℝ := Real.sqrt ((3 + Real.sqrt 3) / 12)
     0 < k0 ^ 2 + k1 ^ 2 + k1 ^ 2 ∧
     (k1 ^ 2 + k1 ^ 2 + |k0| * (|k1| + |k1|)) / (k0 ^ 2 + k1 ^ 2 + k1 ^ 2) =
       (1 + Real.sqrt 3) / 2) := by
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lt2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, by linarith, ?_⟩
  · intro k0 k1 k2 hpos
    rw [div_le_iff₀ hpos]
    set s : ℝ := Real.sqrt (k1 ^ 2 + k2 ^ 2)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = k1 ^ 2 + k2 ^ 2 := Real.sq_sqrt (by positivity)
    -- Step 1: `|k1| + |k2| <= sqrt 2 * s`.
    have hcs : |k1| + |k2| ≤ Real.sqrt 2 * s := by
      have hsq : (|k1| + |k2|) ^ 2 ≤ (Real.sqrt 2 * s) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hs_sq]
        have h1 : |k1| ^ 2 = k1 ^ 2 := sq_abs k1
        have h2 : |k2| ^ 2 = k2 ^ 2 := sq_abs k2
        nlinarith [sq_nonneg (|k1| - |k2|)]
      have hl_nn : 0 ≤ |k1| + |k2| := by positivity
      have hr_nn : 0 ≤ Real.sqrt 2 * s := by positivity
      nlinarith
    -- Step 2: `s^2 + sqrt 2 * |k0| * s <= ((1 + sqrt 3) / 2) * (k0^2 + s^2)`
    -- follows from the exact SOS identity
    -- `((1 + sqrt 3) / 2) (k0^2 + s^2) - (s^2 + sqrt 2 |k0| s)
    --    = ((1 + sqrt 3) / 2) * (|k0| - (sqrt 2 / (1 + sqrt 3)) * s)^2`!
    have hdenom_pos : 0 < 1 + Real.sqrt 3 := by linarith
    have hsos :
        s ^ 2 + Real.sqrt 2 * |k0| * s ≤ ((1 + Real.sqrt 3) / 2) * (k0 ^ 2 + s ^ 2) := by
      have hscaled : 0 ≤ (1 + Real.sqrt 3) *
          (((1 + Real.sqrt 3) / 2) * (k0 ^ 2 + s ^ 2) - (s ^ 2 + Real.sqrt 2 * |k0| * s)) := by
        have hid2 : 2 * (1 + Real.sqrt 3) *
            (((1 + Real.sqrt 3) / 2) * (k0 ^ 2 + s ^ 2) - (s ^ 2 + Real.sqrt 2 * |k0| * s)) =
            ((1 + Real.sqrt 3) * |k0| - Real.sqrt 2 * s) ^ 2 := by
          have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hka : |k0| ^ 2 = k0 ^ 2 := sq_abs k0
          linear_combination ((1 + Real.sqrt 3) ^ 2) * (-hka) +
            s ^ 2 * hs3_sq - s ^ 2 * hs2
        have hnn2 : 0 ≤ 2 * (1 + Real.sqrt 3) *
            (((1 + Real.sqrt 3) / 2) * (k0 ^ 2 + s ^ 2) - (s ^ 2 + Real.sqrt 2 * |k0| * s)) := by
          rw [hid2]; exact sq_nonneg _
        linarith
      have hres := nonneg_of_mul_nonneg_right hscaled hdenom_pos
      linarith
    have hmul : |k0| * (|k1| + |k2|) ≤ Real.sqrt 2 * |k0| * s := by
      have := mul_le_mul_of_nonneg_left hcs (abs_nonneg k0)
      linarith
    rw [show k0 ^ 2 + k1 ^ 2 + k2 ^ 2 = k0 ^ 2 + s ^ 2 by rw [hs_sq]; ring, ← hs_sq]
    linarith
  · dsimp only
    have h0_nn : 0 ≤ (3 - Real.sqrt 3) / 6 := by linarith
    have h1_nn : 0 ≤ (3 + Real.sqrt 3) / 12 := by linarith
    have hk0_sq : (Real.sqrt ((3 - Real.sqrt 3) / 6)) ^ 2 = (3 - Real.sqrt 3) / 6 :=
      Real.sq_sqrt h0_nn
    have hk1_sq : (Real.sqrt ((3 + Real.sqrt 3) / 12)) ^ 2 = (3 + Real.sqrt 3) / 12 :=
      Real.sq_sqrt h1_nn
    have hsum1 : (Real.sqrt ((3 - Real.sqrt 3) / 6)) ^ 2 +
        (Real.sqrt ((3 + Real.sqrt 3) / 12)) ^ 2 +
        (Real.sqrt ((3 + Real.sqrt 3) / 12)) ^ 2 = 1 := by
      rw [hk0_sq, hk1_sq]; ring
    refine ⟨by linarith, ?_⟩
    rw [hsum1, div_one, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hprod : Real.sqrt ((3 - Real.sqrt 3) / 6) * Real.sqrt ((3 + Real.sqrt 3) / 12) =
        Real.sqrt 3 / 6 := by
      rw [← Real.sqrt_mul h0_nn]
      have hrad : (3 - Real.sqrt 3) / 6 * ((3 + Real.sqrt 3) / 12) = 1 / 12 := by
        linear_combination -(1 / 72 : ℝ) * hs3_sq
      rw [hrad]
      have hsq_eq : (Real.sqrt (1 / 12 : ℝ)) ^ 2 = (Real.sqrt 3 / 6) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), div_pow, hs3_sq]; norm_num
      have hnn1 : 0 ≤ Real.sqrt (1 / 12 : ℝ) := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ Real.sqrt 3 / 6 := by positivity
      nlinarith
    rw [hk1_sq]
    linear_combination 2 * hprod

/-- Refutation H1b (Cutoff-Independent Pure-Stokes Preconditioner Obstruction):
If a stationary radii-polynomial certificate uses the analytic Stokes inverse (`C = I`) with
`Z_1 = 2 c b_norm`, `Z_2 = c > 0`, `r > 0`, `Z_1 + 2 Z_2 r < 1`, and the solution `w` in the
ball of radius `r` about `b` satisfies `eps_g <= (b_norm + r) + c (b_norm + r)^2`, then
`eps_g < 3 / (4 c)` independently of truncation cutoff `N`. In particular, for `c = 3 / 4` and
`eps_g = 2 eps (129 / 128)^3`, EVERY `eps >= (1 / 2) (128 / 129)^3` is strictly impossible! -/
theorem pure_stokes_cutoff_independent_obstruction {c b_norm r eps_g : ℝ}
    (hc : 0 < c) (hb : 0 ≤ b_norm) (hr : 0 < r)
    (hcontr : 2 * c * b_norm + 2 * c * r < 1)
    (hforce : eps_g ≤ (b_norm + r) + c * (b_norm + r) ^ 2) :
    eps_g < 3 / (4 * c) ∧
    (c = 3 / 4 → ∀ eps : ℝ, eps_g = 2 * eps * (129 / 128 : ℝ) ^ 3 →
      eps < (1 / 2 : ℝ) * (128 / 129 : ℝ) ^ 3) := by
  have hw_lt : b_norm + r < 1 / (2 * c) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hw_nn : 0 ≤ b_norm + r := by linarith
  have hsq_lt : (b_norm + r) ^ 2 < (1 / (2 * c)) ^ 2 := by
    nlinarith [div_pos one_pos (show 0 < 2 * c by positivity)]
  have hbound : eps_g < 3 / (4 * c) := by
    have hcalc : 1 / (2 * c) + c * (1 / (2 * c)) ^ 2 = 3 / (4 * c) := by
      field_simp [ne_of_gt hc]; ring
    nlinarith
  refine ⟨hbound, ?_⟩
  intro hc34 eps heps
  have hlt1 : eps_g < 1 := by rw [hc34] at hbound; norm_num at hbound; exact hbound
  rw [heps] at hlt1
  have hpos : (0 : ℝ) < (129 / 128 : ℝ) ^ 3 := by positivity
  have hinv : (129 / 128 : ℝ) ^ 3 * (128 / 129 : ℝ) ^ 3 = 1 := by norm_num
  nlinarith

-- ============================================================================
-- H2: PLU Determinant-Sign Homotopy, Two-Sided Schur Complement, ABC Coercivity,
--     Operator-Sign Refutation, Jordan Singularity & Equal-ABC Tail Obstructions
-- ============================================================================

/-- Row-sum infinity norm `||M||_inf = max_i sum_j |M_{ij}|` for `n x n` real matrices. -/
noncomputable def matInfNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
      fun i => ∑ j : Fin n, |M i j|
  else 0

/-- Helper: every entry row sum `sum_j |M_{ij}|` is bounded by `matInfNorm M`. -/
theorem row_sum_le_matInfNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (∑ j : Fin n, |M i j|) ≤ matInfNorm M := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (Fin.pos i |>.ne')
  simp only [matInfNorm, dif_pos hpos]
  exact Finset.le_sup' (fun r : Fin n => ∑ j : Fin n, |M r j|) (Finset.mem_univ i)

/-- Helper: submultiplicativity `matInfNorm (A * B) <= matInfNorm A * matInfNorm B`. -/
theorem matInfNorm_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matInfNorm (A * B) ≤ matInfNorm A * matInfNorm B := by
  by_cases hpos : 0 < n
  · simp only [matInfNorm, dif_pos hpos]
    refine Finset.sup'_le _ _ fun i _ => ?_
    have htri : ∀ j : Fin n, |(A * B) i j| ≤ ∑ k : Fin n, |A i k| * |B k j| := fun j => by
      rw [Matrix.mul_apply]
      calc |∑ k : Fin n, A i k * B k j|
          ≤ ∑ k : Fin n, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin n, |A i k| * |B k j| := by simp_rw [abs_mul]
    calc ∑ j : Fin n, |(A * B) i j|
        ≤ ∑ j : Fin n, ∑ k : Fin n, |A i k| * |B k j| := Finset.sum_le_sum fun j _ => htri j
      _ = ∑ k : Fin n, ∑ j : Fin n, |A i k| * |B k j| := Finset.sum_comm
      _ = ∑ k : Fin n, |A i k| * (∑ j : Fin n, |B k j|) := by
            simp_rw [← Finset.mul_sum]
      _ ≤ ∑ k : Fin n, |A i k| *
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hpos))
              fun r => ∑ j : Fin n, |B r j|) := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact Finset.le_sup' (fun r : Fin n => ∑ j : Fin n, |B r j|) (Finset.mem_univ k)
      _ = (∑ k : Fin n, |A i k|) *
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hpos))
              fun r => ∑ j : Fin n, |B r j|) := by
            rw [← Finset.sum_mul]
      _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right
              (Finset.le_sup' (fun r : Fin n => ∑ k : Fin n, |A r k|) (Finset.mem_univ i)) ?_
            have hk0 : Fin n := ⟨0, hpos⟩
            exact le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.le_sup' (fun r : Fin n => ∑ j : Fin n, |B r j|) (Finset.mem_univ hk0))
  · simp [matInfNorm, dif_neg hpos]

/-- Helper: triangle inequality `matInfNorm (A + B) <= matInfNorm A + matInfNorm B`. -/
theorem matInfNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matInfNorm (A + B) ≤ matInfNorm A + matInfNorm B := by
  by_cases hpos : 0 < n
  · simp only [matInfNorm, dif_pos hpos]
    refine Finset.sup'_le _ _ fun i _ => ?_
    calc ∑ j : Fin n, |(A + B) i j|
        ≤ ∑ j : Fin n, (|A i j| + |B i j|) :=
          Finset.sum_le_sum fun j _ => abs_add_le (A i j) (B i j)
      _ = (∑ j : Fin n, |A i j|) + (∑ j : Fin n, |B i j|) := Finset.sum_add_distrib
      _ ≤ _ := add_le_add
          (Finset.le_sup' (fun r : Fin n => ∑ j : Fin n, |A r j|) (Finset.mem_univ i))
          (Finset.le_sup' (fun r : Fin n => ∑ j : Fin n, |B r j|) (Finset.mem_univ i))
  · simp [matInfNorm, dif_neg hpos]

/-- Helper: scalar scaling `matInfNorm (c • A) <= |c| * matInfNorm A`. -/
theorem matInfNorm_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matInfNorm (c • A) ≤ |c| * matInfNorm A := by
  by_cases hpos : 0 < n
  · simp only [matInfNorm, dif_pos hpos]
    refine Finset.sup'_le _ _ fun i _ => ?_
    have hrew : ∑ j : Fin n, |(c • A) i j| = |c| * ∑ j : Fin n, |A i j| := by
      simp_rw [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun r : Fin n => ∑ j : Fin n, |A r j|) (Finset.mem_univ i))
      (abs_nonneg c)
  · simp [matInfNorm, dif_neg hpos]

/-- Helper: Neumann nonsingularity in `matInfNorm`: if `matInfNorm (1 - M) < 1`, then
`M.det != 0`. -/
theorem det_ne_zero_of_matInfNorm_one_sub_lt_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hsmall : matInfNorm (1 - M) < 1) :
    M.det ≠ 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  intro hdet
  -- If `det M = 0`, there exists a nonzero vector `v` with `M.mulVec v = 0`, so `(1 - M).mulVec v = v`.
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  -- Pick index `i0` maximizing `|v i|`.
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hpos)
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hne
  have hv_i0_pos : 0 < |v i0| := by
    by_contra hle
    have h0 : |v i0| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    apply hv_ne
    funext i
    have hi0 : |v i| ≤ 0 := h0 ▸ hi0_max i (Finset.mem_univ i)
    exact abs_eq_zero.mp (le_antisymm hi0 (abs_nonneg _))
  have hEq : ((1 - M).mulVec v) i0 = v i0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_ker, Pi.sub_apply, Pi.zero_apply, sub_zero]
  have hbound : |v i0| ≤ matInfNorm (1 - M) * |v i0| := by
    calc |v i0|
        = |((1 - M).mulVec v) i0| := by rw [hEq]
      _ = |∑ j : Fin n, (1 - M) i0 j * v j| := by rfl
      _ ≤ ∑ j : Fin n, |(1 - M) i0 j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |(1 - M) i0 j| * |v j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin n, |(1 - M) i0 j| * |v i0| :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hi0_max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : Fin n, |(1 - M) i0 j|) * |v i0| := by rw [← Finset.sum_mul]
      _ ≤ matInfNorm (1 - M) * |v i0| :=
          mul_le_mul_of_nonneg_right (row_sum_le_matInfNorm (1 - M) i0) (abs_nonneg _)
  nlinarith

/-- Positive Bridge H2a (Exact `n x n` Matrix PLU Determinant-Sign Homotopy):
If `B, C, P, L, V : Matrix (Fin n) (Fin n) R` satisfy
  `||I - C B||_inf <= 1 / 4` and `||C||_inf * ||P L V - B||_inf <= 1 / 4`,
then along the straight-line homotopy `M(t) = (1 - t) (P L V) + t B` (`t in [0, 1]`):
1. `||I - C M(t)||_inf <= 1 / 2 < 1`, so `det (M t) != 0` for every `t in [0, 1]`;
2. `0 < det B * det (P * L * V)` (`B` and `P * L * V` have the EXACT same nonzero determinant sign,
   and `det (P * L * V) = det P * det L * det V`). -/
theorem plu_homotopy_det_sign_eq {n : ℕ} (B C P L V : Matrix (Fin n) (Fin n) ℝ)
    (hCB : matInfNorm (1 - C * B) ≤ 1 / 4)
    (hPLV : matInfNorm C * matInfNorm (P * L * V - B) ≤ 1 / 4) :
    let F : Matrix (Fin n) (Fin n) ℝ := P * L * V
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • F + t • B).det) ≠ 0) ∧
    0 < B.det * (P.det * L.det * V.det) := by
  intro F
  have hdetF : F.det = P.det * L.det * V.det := by
    dsimp only [F]; rw [Matrix.det_mul, Matrix.det_mul]
  have hne_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • F + t • B).det) ≠ 0 := by
    intro t ht
    let M : Matrix (Fin n) (Fin n) ℝ := (1 - t) • F + t • B
    have hsplit : (1 : Matrix (Fin n) (Fin n) ℝ) - C * M =
        (1 - C * B) + (-(1 - t)) • (C * (F - B)) := by
      have hM : M = B + (1 - t) • (F - B) := by
        dsimp only [M]
        rw [smul_sub]
        module
      rw [hM, mul_add, Matrix.mul_smul, sub_add_eq_sub_sub, neg_smul, sub_eq_add_neg]
    have hnorm_lt : matInfNorm (1 - C * M) < 1 := by
      have h1 : matInfNorm (1 - C * M) ≤
          matInfNorm (1 - C * B) + matInfNorm ((-(1 - t)) • (C * (F - B))) := by
        rw [hsplit]; exact matInfNorm_add_le _ _
      have h2 : matInfNorm ((-(1 - t)) • (C * (F - B))) ≤
          |-(1 - t)| * matInfNorm (C * (F - B)) := matInfNorm_smul _ _
      have habs : |-(1 - t)| ≤ 1 := by
        rw [abs_neg, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
      have h3 : matInfNorm (C * (F - B)) ≤ matInfNorm C * matInfNorm (F - B) :=
        matInfNorm_mul_le C (F - B)
      have hnn : 0 ≤ matInfNorm (C * (F - B)) := by
        by_cases hpos : 0 < n
        · have hk0 : Fin n := ⟨0, hpos⟩
          exact le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (row_sum_le_matInfNorm (C * (F - B)) hk0)
        · simp [matInfNorm, dif_neg hpos]
      have h4 : |-(1 - t)| * matInfNorm (C * (F - B)) ≤ 1 * (matInfNorm C * matInfNorm (F - B)) :=
        mul_le_mul habs h3 hnn (by norm_num)
      linarith
    have hCM_ne : (C * M).det ≠ 0 := det_ne_zero_of_matInfNorm_one_sub_lt_one (C * M) hnorm_lt
    rw [Matrix.det_mul] at hCM_ne
    exact right_ne_zero_of_mul hCM_ne
  refine ⟨hne_all, ?_⟩
  rw [← hdetF]
  -- Continuity of `g(t) = det ((1 - t) • F + t • B)` on `[0, 1]` + IVT forces same strict sign.
  let g : ℝ → ℝ := fun t => ((1 - t) • F + t • B).det
  have hg_cont : Continuous g := by
    have hmat_cont : Continuous (fun t : ℝ => (1 - t) • F + t • B) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact hmat_cont.matrix_det
  have hg0 : g 0 = F.det := by simp [g]
  have hg1 : g 1 = B.det := by simp [g]
  by_contra hle
  have hnp : B.det * F.det ≤ 0 := not_lt.mp hle
  have hF_ne : F.det ≠ 0 := by simpa [g] using hne_all 0 ⟨le_rfl, zero_le_one⟩
  have hB_ne : B.det ≠ 0 := by simpa [g] using hne_all 1 ⟨zero_le_one, le_rfl⟩
  have hneg : B.det * F.det < 0 := lt_of_le_of_ne hnp (mul_ne_zero hB_ne hF_ne)
  rcases lt_or_gt_of_ne hF_ne with hF_lt | hF_gt
  · have hB_gt : 0 < B.det := by nlinarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := by rw [hg0, hg1]; exact ⟨le_of_lt hF_lt, le_of_lt hB_gt⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn h0_mem
    exact hne_all t ht hgt
  · have hB_lt : B.det < 0 := by nlinarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := by rw [hg0, hg1]; exact ⟨le_of_lt hB_lt, le_of_lt hF_gt⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn h0_mem
    exact hne_all t ht hgt

/-- Positive Bridge H2b (Two-Sided Schur-Complement Defect Identity & Determinant-Zero Bracketing):
1. In any ring `R` (including `Matrix (Fin n) (Fin n) R` or bounded operators), if
   `S = S_0 - H * E_r - E_l * D_z_inv * E_r`, then
   `1 - B * S = (1 - B * S_0) + B * H * E_r + B * E_l * D_z_inv * E_r`;
2. If `detS : R -> R` is continuous on `[z_0, z_1]` (`z_0 <= z_1`) and two preconditioners satisfy
   `detB0 < 0 < detB1` with `0 < detB0 * detS z_0` and `0 < detB1 * detS z_1` (e.g. from
   `||I - B_k S(z_k)|| < 1`), then there exists a determinant zero `z in [z_0, z_1]` with
   `detS z = 0` (concluding a real operator eigenvalue further requires `detS` to be the exact
   Schur-complement determinant with an invertible tail block `D(z)` at the root). -/
theorem two_sided_schur_defect_and_eigenvalue_bracket :
    (∀ {R : Type*} [Ring R] (B S S0 H Er El DzInv : R),
      S = S0 - H * Er - El * DzInv * Er →
      1 - B * S = (1 - B * S0) + B * H * Er + B * El * DzInv * Er) ∧
    (∀ (detS : ℝ → ℝ) (z0 z1 detB0 detB1 : ℝ),
      z0 ≤ z1 → ContinuousOn detS (Set.Icc z0 z1) →
      detB0 < 0 → 0 < detB1 →
      0 < detB0 * detS z0 → 0 < detB1 * detS z1 →
      ∃ z ∈ Set.Icc z0 z1, detS z = 0) := by
  constructor
  · intro R _ B S S0 H Er El DzInv hS
    rw [hS, mul_sub, mul_sub]
    simp only [mul_assoc]
    abel
  · intro detS z0 z1 detB0 detB1 hz hcont hB0 hB1 hprod0 hprod1
    have hS0_neg : detS z0 < 0 := by nlinarith
    have hS1_pos : 0 < detS z1 := by nlinarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (detS z0) (detS z1) := ⟨le_of_lt hS0_neg, le_of_lt hS1_pos⟩
    exact intermediate_value_Icc hz hcont h0_mem

/-- Positive Bridge H2c (Sharp 3x3 Traceless-Strain Coercivity & Half-ABC Bound):
For ANY real symmetric 3x3 traceless strain matrix `S` (`s00 + s11 + s22 = 0`, off-diagonals
`s01, s02, s12`), applying Cauchy-Schwarz against the traceless rank-1 tensor
`W = v v^T - (|v|^2 / 3) I` proves:
  `-(sqrt (2 / 3) * sqrt F2) * |v|^2 <= v^T S v <= (sqrt (2 / 3) * sqrt F2) * |v|^2`
where `F2 = s00^2 + s11^2 + s22^2 + 2 (s01^2 + s02^2 + s12^2) = ||S||_F^2`, with exact attainment
at `S = diag(1, 1, -2)`, `v = (0, 0, 1)`; whenever a pointwise strain upper bound `F2 <= 9 / 4`
holds (a separate prerequisite for the half-ABC `(1, 1, 1/2)` application), this yields
`sqrt (2 / 3) * sqrt F2 <= sqrt (2 / 3) * sqrt (9 / 4) = sqrt (3 / 2) < 49 / 40`. -/
theorem abc_traceless_strain_coercivity_sharp :
    (∀ s00 s11 s22 s01 s02 s12 v0 v1 v2 : ℝ,
      s00 + s11 + s22 = 0 →
      let q : ℝ := s00 * v0 ^ 2 + s11 * v1 ^ 2 + s22 * v2 ^ 2 +
        2 * (s01 * v0 * v1 + s02 * v0 * v2 + s12 * v1 * v2)
      let f2 : ℝ := s00 ^ 2 + s11 ^ 2 + s22 ^ 2 + 2 * (s01 ^ 2 + s02 ^ 2 + s12 ^ 2)
      let v2norm : ℝ := v0 ^ 2 + v1 ^ 2 + v2 ^ 2
      q ^ 2 ≤ (2 / 3 : ℝ) * f2 * v2norm ^ 2) ∧
    (let q : ℝ := (1 : ℝ) * 0 ^ 2 + 1 * 0 ^ 2 + (-2) * 1 ^ 2
     let f2 : ℝ := (1 : ℝ) ^ 2 + 1 ^ 2 + (-2) ^ 2
     q ^ 2 = (2 / 3 : ℝ) * f2 * (0 ^ 2 + 0 ^ 2 + 1 ^ 2) ^ 2) ∧
    (Real.sqrt (2 / 3 : ℝ) * Real.sqrt (9 / 4 : ℝ) = Real.sqrt (3 / 2 : ℝ) ∧
     Real.sqrt (3 / 2 : ℝ) < 49 / 40) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro s00 s11 s22 s01 s02 s12 v0 v1 v2 htr
    dsimp only
    set v2norm : ℝ := v0 ^ 2 + v1 ^ 2 + v2 ^ 2
    -- Traceless tensor `W = v v^T - (v2norm / 3) I` satisfies `<S, W>_F = q` and `||W||_F^2 = (2/3) v2norm^2`.
    let w00 : ℝ := v0 ^ 2 - v2norm / 3
    let w11 : ℝ := v1 ^ 2 - v2norm / 3
    let w22 : ℝ := v2 ^ 2 - v2norm / 3
    let w01 : ℝ := v0 * v1
    let w02 : ℝ := v0 * v2
    let w12 : ℝ := v1 * v2
    have hinner : s00 * w00 + s11 * w11 + s22 * w22 + 2 * (s01 * w01 + s02 * w02 + s12 * w12) =
        s00 * v0 ^ 2 + s11 * v1 ^ 2 + s22 * v2 ^ 2 +
          2 * (s01 * v0 * v1 + s02 * v0 * v2 + s12 * v1 * v2) := by
      dsimp only [w00, w11, w22, w01, w02, w12]
      linear_combination -(v2norm / 3) * htr
    have hwnorm : w00 ^ 2 + w11 ^ 2 + w22 ^ 2 + 2 * (w01 ^ 2 + w02 ^ 2 + w12 ^ 2) =
        (2 / 3 : ℝ) * v2norm ^ 2 := by
      dsimp only [w00, w11, w22, w01, w02, w12, v2norm]; ring
    -- Standard 9-entry Frobenius Cauchy-Schwarz `(sum a_i b_i)^2 <= (sum a_i^2)(sum b_i^2)`.
    have hcs : (s00 * w00 + s11 * w11 + s22 * w22 +
          (s01 * w01 + s01 * w01 + s02 * w02 + s02 * w02 + s12 * w12 + s12 * w12)) ^ 2 ≤
        (s00 ^ 2 + s11 ^ 2 + s22 ^ 2 +
          (s01 ^ 2 + s01 ^ 2 + s02 ^ 2 + s02 ^ 2 + s12 ^ 2 + s12 ^ 2)) *
        (w00 ^ 2 + w11 ^ 2 + w22 ^ 2 +
          (w01 ^ 2 + w01 ^ 2 + w02 ^ 2 + w02 ^ 2 + w12 ^ 2 + w12 ^ 2)) := by
      let a : Fin 9 → ℝ := ![s00, s11, s22, s01, s01, s02, s02, s12, s12]
      let b : Fin 9 → ℝ := ![w00, w11, w22, w01, w01, w02, w02, w12, w12]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, a, b,
        Matrix.cons_val_zero, Matrix.cons_val_succ] at h
      linarith
    have h1 : s00 * w00 + s11 * w11 + s22 * w22 +
          (s01 * w01 + s01 * w01 + s02 * w02 + s02 * w02 + s12 * w12 + s12 * w12) =
        s00 * v0 ^ 2 + s11 * v1 ^ 2 + s22 * v2 ^ 2 +
          2 * (s01 * v0 * v1 + s02 * v0 * v2 + s12 * v1 * v2) := by
      linarith [hinner]
    rw [h1] at hcs
    have h2 : s00 ^ 2 + s11 ^ 2 + s22 ^ 2 +
        (s01 ^ 2 + s01 ^ 2 + s02 ^ 2 + s02 ^ 2 + s12 ^ 2 + s12 ^ 2) =
        s00 ^ 2 + s11 ^ 2 + s22 ^ 2 + 2 * (s01 ^ 2 + s02 ^ 2 + s12 ^ 2) := by ring
    have h3 : w00 ^ 2 + w11 ^ 2 + w22 ^ 2 +
        (w01 ^ 2 + w01 ^ 2 + w02 ^ 2 + w02 ^ 2 + w12 ^ 2 + w12 ^ 2) =
        (2 / 3 : ℝ) * v2norm ^ 2 := by
      linarith [hwnorm]
    rw [h2, h3] at hcs
    linarith
  · constructor
    · rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49 / 40)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Exact equal-ABC Euclidean diagonal-tail obstruction ratio on the signed 8-point orbit at
`(m, 2, 0)` for Reynolds number `R` and cutoff radius `m >= 5`:
  `equalAbcTailRatio R m = (R * m) / (m^2 + 9 + R / 2) + (R * m) / (m^2 + 5 + R / 2) * (1 - 2 / (m^2 + 5))`. -/
noncomputable def equalAbcTailRatio (R m : ℝ) : ℝ :=
  (R * m) / (m ^ 2 + 9 + R / 2) +
    (R * m) / (m ^ 2 + 5 + R / 2) * (1 - 2 / (m ^ 2 + 5))

/-- Refutation H2d (Operator-Sign Decay, Jordan Bordered Singularity & Equal-ABC Tail Obstructions):
1. Positive eigenvalue `lam > 0` of `L_U = -nu Delta + C_U` gives `w'(t) = -lam w(t)`, whose
   solution `w(t) = w_0 exp(-lam t)` satisfies `HasDerivAt w (-lam * w t) t` and decays strictly
   monotonically (`|w(t2)| < |w(t1)|` for `t1 < t2`, hence `|w(t)| < |w_0|` for `t > 0`), refuting
   the claim that `Re lam > 0` of `L_U` implies instability;
2. On a 2x2 Jordan block `J = [[lam, 1], [0, lam]]` with geometric multiplicity 1 and eigenvector
   `phi = (1, 0)`, the 3x3 bordered eigenpair Jacobian `[[0, 1, -1], [0, 0, 0], [1, c_1, 0]]` has
   identically zero determinant for EVERY normalization `c = (1, c_1)`;
3. Evaluating the exact equal-ABC Euclidean diagonal-tail formula `equalAbcTailRatio R m` at
   `(R = 15, m = 29)` and `(R = 20, m = 39)` yields exact fractions `83855878 / 82555641 > 1`
   and `544479 / 537152 > 1`. -/
theorem operator_sign_jordan_and_equal_abc_tail_refutations :
    (∀ lam w0 : ℝ, 0 < lam → w0 ≠ 0 →
      (∀ t : ℝ, HasDerivAt (fun s => w0 * Real.exp (-(lam * s)))
          (-lam * (w0 * Real.exp (-(lam * t)))) t) ∧
      (∀ t1 t2 : ℝ, t1 < t2 →
        |w0 * Real.exp (-(lam * t2))| < |w0 * Real.exp (-(lam * t1))|)) ∧
    (∀ c1 : ℝ,
      (Matrix.of ![![(0 : ℝ), 1, -1], ![0, 0, 0], ![1, c1, 0]]).det = 0) ∧
    (equalAbcTailRatio 15 29 = 83855878 / 82555641 ∧ 1 < equalAbcTailRatio 15 29 ∧
     equalAbcTailRatio 20 39 = 544479 / 537152 ∧ 1 < equalAbcTailRatio 20 39) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam w0 hlam hw0
    constructor
    · intro t
      have hd1 : HasDerivAt (fun s => -(lam * s)) (-lam) t := by
        have h := ((hasDerivAt_id t).const_mul lam).neg
        refine h.congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun s => Real.exp (-(lam * s)))
          (Real.exp (-(lam * t)) * (-lam)) t := hd1.exp
      have hd3 := hd2.const_mul w0
      refine hd3.congr_deriv ?_; ring
    · intro t1 t2 hlt
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      have hexp_lt : Real.exp (-(lam * t2)) < Real.exp (-(lam * t1)) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      have habs_pos : 0 < |w0| := abs_pos.mpr hw0
      exact mul_lt_mul_of_pos_left hexp_lt habs_pos
  · intro c1
    simp [Matrix.det_fin_three]
  · dsimp only [equalAbcTailRatio]
    norm_num

-- ============================================================================
-- H3: Compact Time-h Map Spectral-to-Nonlinear Escape & Grenier Resonance Refutation
-- ============================================================================

/-- Positive Bridge H3a (Abstract Discrete-Time Spectral-to-Nonlinear Lyapunov Escape):
Let `E` be any normed real vector space, `A : E ->L[R] E` a bounded linear map with unstable
unit eigenvector `A e = mu • e` (`||e|| = 1`, `r = |mu| > 1`), `||A^k|| <= M_A * b^k` with
`M_A >= 1` and `1 < r <= b < r^2`, and `Phi(v) = A v + R(v)` with quadratic remainder
`||R(v)|| <= C * ||v||^2` on `||v|| <= delta` (`C > 0, delta > 0`).
Set `E_const := 4 * M_A * C / (r^2 - b)` and `eta := min delta (1 / (2 * E_const))`.
Then for EVERY initial perturbation size `0 < eps <= eta / 2`, the nonlinear orbit
`v_{j+1} = Phi(v_j)` starting at `v_0 = eps • e` MUST escape the uniform ball of radius
`eta / (4 * r) > 0`: there exists `j : Nat` with `eta / (4 * r) < ||v_j||`!
No exact spectral-abscissa dominance (`b = r`) and no non-resonance condition are required
(only the loose growth gap `b < r^2`). -/
theorem spectral_to_nonlinear_lyapunov_escape
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (R : E → E) (e : E) (μ r b M_A C δ : ℝ)
    (he_norm : ‖e‖ = 1)
    (he_eig : A e = μ • e)
    (hr_eq : r = |μ|)
    (hr_gt1 : 1 < r)
    (hr_le_b : r ≤ b)
    (hb_lt_r2 : b < r ^ 2)
    (hMA : 1 ≤ M_A)
    (hC : 0 < C)
    (hδ : 0 < δ)
    (hApow : ∀ (k : ℕ) (x : E), ‖(A ^ k) x‖ ≤ M_A * b ^ k * ‖x‖)
    (hR_quad : ∀ x : E, ‖x‖ ≤ δ → ‖R x‖ ≤ C * ‖x‖ ^ 2) :
    let E_const : ℝ := 4 * M_A * C / (r ^ 2 - b)
    let η : ℝ := min δ (1 / (2 * E_const))
    0 < η / (4 * r) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ η / 2 →
      let orb : ℕ → E := fun j => Nat.rec (ε • e) (fun _ x => A x + R x) j
      ∃ j : ℕ, η / (4 * r) < ‖orb j‖ := by
  intro E_const η
  have hr_pos : 0 < r := by linarith
  have hb_pos : 0 < b := by linarith
  have hden_pos : 0 < r ^ 2 - b := sub_pos.mpr hb_lt_r2
  have hE_pos : 0 < E_const := div_pos (by positivity) hden_pos
  have hη_pos : 0 < η := lt_min hδ (by positivity)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_le_inv : η ≤ 1 / (2 * E_const) := min_le_right _ _
  refine ⟨div_pos hη_pos (by positivity), ?_⟩
  intro ε hε_pos hε_le orb
  -- Linear trajectory `lin j = (ε * μ^j) • e`, defect `w j = orb j - lin j`.
  let lin : ℕ → E := fun j => (ε * μ ^ j) • e
  let w : ℕ → E := fun j => orb j - lin j
  have hlin_norm : ∀ j : ℕ, ‖lin j‖ = ε * r ^ j := fun j => by
    dsimp only [lin]
    rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos, abs_pow, ← hr_eq]
  have hAlin : ∀ j : ℕ, A (lin j) = lin (j + 1) := fun j => by
    dsimp only [lin]
    rw [map_smul, he_eig, smul_smul, pow_succ]
    congr 1; ring
  have hw_step : ∀ j : ℕ, w (j + 1) = A (w j) + R (orb j) := fun j => by
    dsimp only [w, orb]
    rw [map_sub, hAlin j]
    abel
  -- Closed-form Duhamel expansion: `w j = sum_{k=0}^{j-1} A^(j - 1 - k) (R (orb k))`.
  have hw_duhamel : ∀ j : ℕ, w j = ∑ k ∈ Finset.range j, (A ^ (j - 1 - k)) (R (orb k)) := by
    intro j
    induction j with
    | zero => simp [w, orb, lin]
    | succ j ih =>
      rw [hw_step j, ih, map_sum, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k < j := Finset.mem_range.mp hk
        have hidx : j + 1 - 1 - k = (j - 1 - k) + 1 := by omega
        rw [hidx, pow_succ']
        rfl
      · simp
  -- Core inductive bound: as long as `2 * ε * r^j <= η`, we have
  -- `‖w j‖ <= E_const * ε^2 * r^(2 j)` and `‖orb j‖ <= 2 * ε * r^j`.
  have hind : ∀ j : ℕ, 2 * ε * r ^ j ≤ η →
      ‖w j‖ ≤ E_const * ε ^ 2 * r ^ (2 * j) ∧ ‖orb j‖ ≤ 2 * ε * r ^ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hsmall
      have hgeom_all : ∀ N : ℕ,
          (∑ k ∈ Finset.range N, b ^ (N - 1 - k) * (r ^ 2) ^ k) * (r ^ 2 - b) =
            (r ^ 2) ^ N - b ^ N := by
        intro N
        induction N with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, add_mul]
          have hshift : ∑ k ∈ Finset.range m, b ^ (m + 1 - 1 - k) * (r ^ 2) ^ k =
              b * ∑ k ∈ Finset.range m, b ^ (m - 1 - k) * (r ^ 2) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkm : k < m := Finset.mem_range.mp hk
            have hidx : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
            rw [hidx, pow_succ']; ring
          rw [hshift, mul_assoc, ihm]
          simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
          rw [pow_succ (r ^ 2) m, pow_succ b m]
          ring
      have hgeom := hgeom_all j
      have hgeom_le : ∑ k ∈ Finset.range j, b ^ (j - 1 - k) * r ^ (2 * k) ≤
          r ^ (2 * j) / (r ^ 2 - b) := by
        have hrew : ∀ k : ℕ, r ^ (2 * k) = (r ^ 2) ^ k := fun k => by rw [pow_mul]
        simp_rw [hrew]
        rw [le_div_iff₀ hden_pos, hgeom]
        have hb_nn : 0 ≤ b ^ j := by positivity
        linarith
      have hw_le : ‖w j‖ ≤ E_const * ε ^ 2 * r ^ (2 * j) := by
        rw [hw_duhamel j]
        calc ‖∑ k ∈ Finset.range j, (A ^ (j - 1 - k)) (R (orb k))‖
            ≤ ∑ k ∈ Finset.range j, ‖(A ^ (j - 1 - k)) (R (orb k))‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range j, M_A * b ^ (j - 1 - k) * ‖R (orb k)‖ :=
              Finset.sum_le_sum fun k _ => hApow (j - 1 - k) (R (orb k))
          _ ≤ ∑ k ∈ Finset.range j, M_A * b ^ (j - 1 - k) * (C * (2 * ε * r ^ k) ^ 2) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkj : k < j := Finset.mem_range.mp hk
              have hrk_le : r ^ k ≤ r ^ j := pow_le_pow_right₀ (le_of_lt hr_gt1) (le_of_lt hkj)
              have hk_small : 2 * ε * r ^ k ≤ η := by nlinarith
              have horb_k : ‖orb k‖ ≤ 2 * ε * r ^ k := (ih k hkj hk_small).2
              have horb_δ : ‖orb k‖ ≤ δ := le_trans horb_k (le_trans hk_small hη_le_δ)
              have hRk : ‖R (orb k)‖ ≤ C * (2 * ε * r ^ k) ^ 2 := by
                have h1 := hR_quad (orb k) horb_δ
                have h2 : ‖orb k‖ ^ 2 ≤ (2 * ε * r ^ k) ^ 2 := by
                  nlinarith [norm_nonneg (orb k)]
                nlinarith
              exact mul_le_mul_of_nonneg_left hRk (by positivity)
          _ = 4 * M_A * C * ε ^ 2 * ∑ k ∈ Finset.range j, b ^ (j - 1 - k) * r ^ (2 * k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [show (2 * ε * r ^ k) ^ 2 = 4 * ε ^ 2 * r ^ (2 * k) by
                rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2]; ring]
              ring
          _ ≤ 4 * M_A * C * ε ^ 2 * (r ^ (2 * j) / (r ^ 2 - b)) :=
              mul_le_mul_of_nonneg_left hgeom_le (by positivity)
          _ = E_const * ε ^ 2 * r ^ (2 * j) := by
              dsimp only [E_const]; ring
      -- Now `E_const * (ε * r^j) <= E_const * (η / 2) <= 1 / 4 < 1 / 2`, so `‖w j‖ <= (1 / 2) * ε * r^j`.
      have hE_mul : E_const * (ε * r ^ j) ≤ 1 / 4 := by
        have h1 : E_const * η ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left hη_le_inv (le_of_lt hE_pos)
          have hsimp : E_const * (1 / (2 * E_const)) = 1 / 2 := by
            field_simp [ne_of_gt hE_pos]
          linarith
        nlinarith
      have hw_half : ‖w j‖ ≤ (1 / 2 : ℝ) * (ε * r ^ j) := by
        have hpow2 : r ^ (2 * j) = (r ^ j) ^ 2 := by rw [mul_comm, pow_mul]
        rw [hpow2] at hw_le
        have hfac : E_const * ε ^ 2 * (r ^ j) ^ 2 = (E_const * (ε * r ^ j)) * (ε * r ^ j) := by ring
        rw [hfac] at hw_le
        have hnn : 0 ≤ ε * r ^ j := by positivity
        nlinarith
      have horb_le : ‖orb j‖ ≤ 2 * ε * r ^ j := by
        have htri : ‖orb j‖ ≤ ‖lin j‖ + ‖w j‖ := by
          have : orb j = lin j + w j := by dsimp only [w]; abel
          rw [this]; exact norm_add_le _ _
        rw [hlin_norm j] at htri
        have hnn : 0 ≤ ε * r ^ j := by positivity
        linarith
      exact ⟨hw_le, horb_le⟩
  -- Pick the maximal index `j` with `2 * ε * r^j <= η` (exists since `2 * ε <= η` and `r^k -> inf`).
  have hex_gt : ∃ k : ℕ, η < 2 * ε * r ^ k := by
    have htend := (tendsto_pow_atTop_atTop_of_one_lt hr_gt1).eventually_gt_atTop (η / (2 * ε))
    obtain ⟨k, hk⟩ := htend.exists
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  let k_first : ℕ := Nat.find hex_gt
  have hk_first_gt : η < 2 * ε * r ^ k_first := Nat.find_spec hex_gt
  have hk_first_pos : 0 < k_first := by
    by_contra h0
    have hk0 : k_first = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, pow_zero, mul_one] at hk_first_gt
    linarith
  let j : ℕ := k_first - 1
  have hj_lt : j < k_first := Nat.sub_lt hk_first_pos one_pos
  have hj_le : 2 * ε * r ^ j ≤ η := not_lt.mp (Nat.find_min hex_gt hj_lt)
  have hj_succ_gt : η < 2 * ε * r ^ (j + 1) := by
    have : j + 1 = k_first := Nat.sub_add_cancel hk_first_pos
    rwa [this]
  have hw_j : ‖w j‖ ≤ E_const * ε ^ 2 * r ^ (2 * j) := (hind j hj_le).1
  have hE_mul : E_const * (ε * r ^ j) ≤ 1 / 4 := by
    have h1 : E_const * η ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hη_le_inv (le_of_lt hE_pos)
      have hsimp : E_const * (1 / (2 * E_const)) = 1 / 2 := by
        field_simp [ne_of_gt hE_pos]
      linarith
    nlinarith
  have hw_half : ‖w j‖ ≤ (1 / 2 : ℝ) * (ε * r ^ j) := by
    have hpow2 : r ^ (2 * j) = (r ^ j) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hpow2] at hw_j
    have hfac : E_const * ε ^ 2 * (r ^ j) ^ 2 = (E_const * (ε * r ^ j)) * (ε * r ^ j) := by ring
    rw [hfac] at hw_j
    have hnn : 0 ≤ ε * r ^ j := by positivity
    nlinarith
  have horb_lb : (1 / 2 : ℝ) * (ε * r ^ j) ≤ ‖orb j‖ := by
    have htri : ‖lin j‖ ≤ ‖orb j‖ + ‖w j‖ := by
      have : lin j = orb j - w j := by dsimp only [w]; abel
      rw [this]; exact norm_sub_le _ _
    rw [hlin_norm j] at htri
    linarith
  have h_eps_rj : η / (2 * r) < ε * r ^ j := by
    rw [div_lt_iff₀ (by positivity)]
    rw [pow_succ] at hj_succ_gt
    linarith
  refine ⟨j, ?_⟩
  have hstep : η / (4 * r) = (1 / 2 : ℝ) * (η / (2 * r)) := by ring
  linarith

/-- Refutation H3b (Grenier Order-2 Resonance Secular Blowup & Dyadic Recurrence):
1. On the exact resonant system `x' = sigma x`, `y' = 2 sigma y + x^2`, the solution
   `x(t) = eps exp(sigma t)`, `y(t) = eps^2 t exp(2 sigma t)` satisfies the ODE identically and
   violates any uniform `y(t) <= K x(t)^2` bound once `t > K`;
2. On the dyadic discrete analogue `x_{n+1} = 2 x_n`, `y_{n+1} = 4 y_n + x_n^2` starting from
   `(2^(-N), 0)`, closed-form induction yields `x_n = 2^n / 2^N` and `y_n = (n / 4) * 4^n / 4^N`,
   so at the order-1 time `n = N` (`x_N = 1`), `y_N = N / 4` grows unboundedly with `N`! -/
theorem grenier_order2_resonance_refutation (σ ε : ℝ) :
    let x : ℝ → ℝ := fun t => ε * Real.exp (σ * t)
    let y : ℝ → ℝ := fun t => ε ^ 2 * t * Real.exp (2 * σ * t)
    (∀ t : ℝ, HasDerivAt x (σ * x t) t ∧ HasDerivAt y (2 * σ * y t + (x t) ^ 2) t) ∧
    (∀ t : ℝ, ε ≠ 0 → y t / (x t) ^ 2 = t) ∧
    (∀ N n : ℕ,
      let step : ℕ → ℝ × ℝ := fun k =>
        Nat.rec ((1 / (2 : ℝ) ^ N), (0 : ℝ)) (fun _ p => (2 * p.1, 4 * p.2 + p.1 ^ 2)) k
      (step n).1 = (2 : ℝ) ^ n / (2 : ℝ) ^ N ∧
      (step n).2 = ((n : ℝ) / 4) * (4 : ℝ) ^ n / (4 : ℝ) ^ N) := by
  intro x y
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hx_d : HasDerivAt x (σ * x t) t := by
      have hlin : HasDerivAt (fun s => σ * s) σ t := by simpa using (hasDerivAt_id t).const_mul σ
      have h1 := hlin.exp.const_mul ε
      refine h1.congr_deriv ?_; dsimp only [x]; ring
    have hy_d : HasDerivAt y (2 * σ * y t + (x t) ^ 2) t := by
      have hlin2 : HasDerivAt (fun s => 2 * σ * s) (2 * σ) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * σ)
      have h1 : HasDerivAt (fun s => ε ^ 2 * s) (ε ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul (ε ^ 2)
      have h2 := h1.fun_mul hlin2.exp
      refine h2.congr_deriv ?_
      dsimp only [x, y]
      have hexp2 : Real.exp (2 * σ * t) = (Real.exp (σ * t)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp2]; ring
    exact ⟨hx_d, hy_d⟩
  · intro t hε
    dsimp only [x, y]
    have hexp2 : Real.exp (2 * σ * t) = (Real.exp (σ * t)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hne : Real.exp (σ * t) ≠ 0 := ne_of_gt (Real.exp_pos _)
    rw [hexp2]
    field_simp [hε, hne]
  · intro N n step
    have hstep0 : step 0 = (1 / (2 : ℝ) ^ N, 0) := rfl
    have hstepS : ∀ k : ℕ, step (k + 1) = (2 * (step k).1, 4 * (step k).2 + (step k).1 ^ 2) :=
      fun _ => rfl
    induction n with
    | zero => rw [hstep0]; simp
    | succ k ih =>
      rcases ih with ⟨ih1, ih2⟩
      rw [hstepS k]
      constructor
      · dsimp only
        rw [ih1, pow_succ]; ring
      · dsimp only
        rw [ih1, ih2, Nat.cast_add, Nat.cast_one, pow_succ (4 : ℝ) k]
        have h4 : ((2 : ℝ) ^ N) ^ 2 = (4 : ℝ) ^ N := by
          rw [← pow_mul, mul_comm N 2, pow_mul]; norm_num
        have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
        have hne : (4 : ℝ) ^ N ≠ 0 := by positivity
        rw [div_pow, h4, h4k]
        field_simp [hne]

-- ============================================================================
-- H4 & H5: Harmonic-Mixing Wall `1450 / 2013`, Asymmetric Schur Test & Freivalds Refutation
-- ============================================================================

/-- Refutation H4 (Space-Time Harmonic-Mixing Split-`l^1` Column Obstruction `1450 / 2013`):
Using the split real-and-imaginary `l^1` coefficient norm (`|x + i y|_{1} = |x| + |y|` on `C = R^2`,
under which the real 2x2 inverse of `|k|^2 + i n` has exact induced `l^1` column norm
`(|k|^2 + |n|) / (|k|^4 + n^2)`), on the periodic-orbit block-diagonal Stokes preconditioner
`D^(-1)` (`nu = Omega = 1`) with real input mode `p = (2, 0, 0)`, unit solenoidal polarization
`v = (0, 1, 0)`, and time index `m = 0`, summing the induced `l^1` operator column
  `sum_{s in {-1, 1}^3} sum_{n in {-1, 1}} ||P_{p + s} (((p + s) . b_s) v + ((p + s) . v) b_s)||_1 / 16 * (|p + s|^2 + |n|) / (|p + s|^4 + n^2)`
(with `b_s = (-s_1, s_2, 0)`) evaluates to `2 / 3 + 36 / 671 = 1450 / 2013`. This single column
gives a strict lower bound `Z_1(a) >= (1450 / 2013) * |a|` on the split-`l^1` induced operator
norm, obstructing block-diagonal contraction in that norm for all `|a| >= 2013 / 1450 < 1.39`
(other columns can obstruct even smaller amplitudes). -/
theorem harmonic_mixing_wall_1450_over_2013 (a : ℝ) :
    let signVal : Bool → ℝ := fun b => if b then 1 else -1
    let term : Bool → Bool → Bool → Bool → ℝ := fun b1 b2 b3 bn =>
      let s1 := signVal b1
      let s2 := signVal b2
      let s3 := signVal b3
      let k0 : ℝ := 2 + s1
      let k1 : ℝ := s2
      let k2 : ℝ := s3
      let ksq : ℝ := k0 ^ 2 + k1 ^ 2 + k2 ^ 2
      let kdotb : ℝ := k0 * (-s1) + k1 * s2
      let kdotv : ℝ := k1
      let w0 : ℝ := kdotv * (-s1)
      let w1 : ℝ := kdotb + kdotv * s2
      let w2 : ℝ := 0
      let kdotw : ℝ := k0 * w0 + k1 * w1 + k2 * w2
      let p0 : ℝ := w0 - (kdotw / ksq) * k0
      let p1 : ℝ := w1 - (kdotw / ksq) * k1
      let p2 : ℝ := w2 - (kdotw / ksq) * k2
      let nabs : ℝ := |signVal bn|
      (|p0| + |p1| + |p2|) / 16 * ((ksq + nabs) / (ksq ^ 2 + nabs ^ 2))
    (∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ bn : Bool, term b1 b2 b3 bn) = 1450 / 2013 ∧
    ((1450 / 2013 : ℝ) * |a| < 1 ↔ |a| < 2013 / 1450) ∧
    (2013 / 1450 : ℝ) < (139 / 100 : ℝ) := by
  intro signVal term
  refine ⟨?_, ?_, by norm_num⟩
  · simp [term, signVal]
    norm_num
  · constructor
    · intro h; linarith
    · intro h; linarith

/-- Positive Bridge H5a (General Rectangular Asymmetric Schur Test `||E v||_2^2 <= ||E||_inf ||E||_1 ||v||_2^2`):
For ANY rectangular `m x n` real matrix `E` and any `v : Fin n -> R`,
  `sum_i (sum_j E_{ij} v_j)^2 <= R_max * C_max * (sum_j v_j^2)`
whenever `0 <= R_max`, `0 <= C_max`, `sum_j |E_{ij}| <= R_max` for all `i`, and
`sum_i |E_{ij}| <= C_max` for all `j`. -/
theorem asymmetric_schur_test_l2_bound {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ)
    (R_max C_max : ℝ) (hR_nn : 0 ≤ R_max) (hC_nn : 0 ≤ C_max)
    (hR : ∀ i : Fin m, (∑ j : Fin n, |E i j|) ≤ R_max)
    (hC : ∀ j : Fin n, (∑ i : Fin m, |E i j|) ≤ C_max) (v : Fin n → ℝ) :
    (∑ i : Fin m, (∑ j : Fin n, E i j * v j) ^ 2) ≤
      R_max * C_max * (∑ j : Fin n, (v j) ^ 2) := by
  have hrow : ∀ i : Fin m, (∑ j : Fin n, E i j * v j) ^ 2 ≤
      R_max * (∑ j : Fin n, |E i j| * (v j) ^ 2) := fun i => by
    have htri : |∑ j : Fin n, E i j * v j| ≤ ∑ j : Fin n, |E i j| * |v j| := by
      calc |∑ j : Fin n, E i j * v j|
          ≤ ∑ j : Fin n, |E i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |E i j| * |v j| := by simp_rw [abs_mul]
    have hsq1 : (∑ j : Fin n, E i j * v j) ^ 2 ≤ (∑ j : Fin n, |E i j| * |v j|) ^ 2 := by
      rw [← sq_abs (∑ j : Fin n, E i j * v j)]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun j => Real.sqrt |E i j|) (fun j => Real.sqrt |E i j| * |v j|)
    have hsimp_l : ∑ j : Fin n, Real.sqrt |E i j| * (Real.sqrt |E i j| * |v j|) =
        ∑ j : Fin n, |E i j| * |v j| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hsimp_r1 : ∑ j : Fin n, (Real.sqrt |E i j|) ^ 2 = ∑ j : Fin n, |E i j| :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (abs_nonneg _)
    have hsimp_r2 : ∑ j : Fin n, (Real.sqrt |E i j| * |v j|) ^ 2 =
        ∑ j : Fin n, |E i j| * (v j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [hsimp_l, hsimp_r1, hsimp_r2] at hcs
    calc (∑ j : Fin n, E i j * v j) ^ 2
        ≤ (∑ j : Fin n, |E i j| * |v j|) ^ 2 := hsq1
      _ ≤ (∑ j : Fin n, |E i j|) * (∑ j : Fin n, |E i j| * (v j) ^ 2) := hcs
      _ ≤ R_max * (∑ j : Fin n, |E i j| * (v j) ^ 2) :=
          mul_le_mul_of_nonneg_right (hR i)
            (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  by_cases hm : m = 0
  · subst hm
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg hR_nn hC_nn) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · calc ∑ i : Fin m, (∑ j : Fin n, E i j * v j) ^ 2
        ≤ ∑ i : Fin m, R_max * (∑ j : Fin n, |E i j| * (v j) ^ 2) :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = R_max * ∑ i : Fin m, ∑ j : Fin n, |E i j| * (v j) ^ 2 := by rw [← Finset.mul_sum]
      _ = R_max * ∑ j : Fin n, (∑ i : Fin m, |E i j|) * (v j) ^ 2 := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
      _ ≤ R_max * ∑ j : Fin n, C_max * (v j) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hR_nn
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hC j) (sq_nonneg _)
      _ = R_max * C_max * (∑ j : Fin n, (v j) ^ 2) := by
          rw [← Finset.mul_sum, mul_assoc]

/-- Refutation H5b (Deterministic Non-Spanning Freivalds Rank-1 Annihilator Failure):
For ANY collection of `k` deterministic probe vectors `probes : Fin k -> (Fin n -> R)` and any
nonzero vector `w != 0` orthogonal to every probe (`dot w (probes r) = 0`), the rank-1 error
matrix `E = u w^T` (with any nonzero `u != 0`) is strictly nonzero (`E != 0`) yet passes EVERY
deterministic Freivalds probe identically (`E * (probes r) = 0`). -/
theorem deterministic_subspace_freivalds_refutation {k n : ℕ}
    (probes : Fin k → (Fin n → ℝ)) (u w : Fin n → ℝ)
    (hu : u ≠ 0) (hw : w ≠ 0)
    (horth : ∀ r : Fin k, (∑ j : Fin n, w j * probes r j) = 0) :
    let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => u i * w j
    E ≠ 0 ∧ ∀ r : Fin k, E.mulVec (probes r) = 0 := by
  intro E
  constructor
  · intro hE0
    have ⟨i0, hi0⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
    have ⟨j0, hj0⟩ : ∃ j, w j ≠ 0 := Function.ne_iff.mp hw
    have h0 : E i0 j0 = 0 := congrFun (congrFun hE0 i0) j0
    exact mul_ne_zero hi0 hj0 h0
  · intro r
    funext i
    simp only [E, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have hfac : ∑ j : Fin n, u i * w j * probes r j = u i * ∑ j : Fin n, w j * probes r j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, horth r, mul_zero]

end Navier.SteadyBifurcationSpectralInstabilityHypotheses
