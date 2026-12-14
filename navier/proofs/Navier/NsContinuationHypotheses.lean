import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Competing Hypotheses and Counterexamples for 3D Periodic Navier-Stokes Continuation

Formalizes and tests six sharp competing hypotheses for breaking the exponential
Gronwall barrier in 3D periodic Navier-Stokes terminal-traction certification:

1. **H1 (Trace-free enstrophy strain vs. unconstrained gradient):**
   Proves the sharp pointwise algebraic bound `Q_S(H)^2 <= (2/3) ||S||_F^2 ||H||_F^4`
   for trace-free `3 x 3` matrices `S, H`, exhibits exact diagonal and off-diagonal
   attainment witnesses, and refutes the bound by a strict factor of `2` when
   `tr(H) != 0` (proving divergence-freeness `div w = 0` is essential).
2. **H2 (Singular-Volterra Gronwall refutation):**
   Proves symbolically (using `pi > 3 > 2`) that the two-step Picard lower bound
   `1 + 2 c sqrt(t) + pi c^2 t` for `y(t) <= 1 + c int_0^t (t - r)^(-1/2) y(r) dr`
   strictly exceeds `exp(2 c sqrt(t))` at `c = 1, t = 1/100`, refuting the tempting
   `exp(2 c sqrt(t))` singular-Volterra inequality.
3. **H3 (Small-`H^1` viscous absorption kills cubic `H^2` blowup):**
   Proves that under Sobolev interpolation `r_2^2 <= r_1 r_3` and `r_1 <= R_1 < nu / (3 C_sigma)`,
   the nonlinear self-advection `3 C_sigma r_2^2 r_3` is absorbed into viscous dissipation
   `nu r_3^2`, eliminating cubic blowup; contrasts this with unbounded cubic dominance
   when `R_1` control is discarded.
4. **H4 (Scalar-ball short-slab reset inflation on nonnormal dynamics):**
   Proves on the exact `2 x 2` nilpotent nonnormal generator `G = [[0, 25/4], [0, 0]]`
   that `exp(t G) = I + t G` grows only linearly (`<= 27/2` at `T = 2`), whereas
   resetting to Euclidean scalar balls every `h = T / k` inflates the bound above
   `100` already at `k = 8` (converging toward `exp(25 T / 8) ~ 518`).
5. **H5 (Nondiagonal tail Schur truncation refutation vs. diagonal tail soundness):**
   Exhibits a `3 x 3` symmetric matrix whose tail `2 x 2` block `W_H` and truncated
   boundary-shell `2 x 2` Schur block are both strictly positive definite while the
   full `3 x 3` matrix is strictly indefinite, alongside the positive soundness theorem
   for strictly diagonal `W_H`.
6. **H6 (Mixed-norm terminal dual vs. pure `H^2` dual, and shear-mode Poincare saturation):**
   Proves Cauchy-Schwarz soundness of the mixed-norm terminal dual `(alpha_0, alpha_1, alpha_2)`,
   exhibits a 2-mode witness where mixed pricing strictly beats pure `H^2` pricing when
   `R_1 << R_2`, and proves exact shear-mode Poincare saturation `X_2 = X_1 = X_0`.
-/

namespace Navier.NsContinuationHypotheses

set_option autoImplicit false

/-! ## H1: Sharp Trace-Free Enstrophy Strain Bound and Divergence-Free Necessity -/

/-- Diagonalized enstrophy strain quadratic form
`Q_S(H) = - sum_{i,j} (lam_i + lam_j) H_{i,j}^2`. -/
def enstrophyForm
    (l0 l1 l2 : ℝ)
    (h00 h11 h22 h01 h10 h02 h20 h12 h21 : ℝ) : ℝ :=
  -(2 * l0 * h00 ^ 2 + 2 * l1 * h11 ^ 2 + 2 * l2 * h22 ^ 2
    + (l0 + l1) * (h01 ^ 2 + h10 ^ 2)
    + (l0 + l2) * (h02 ^ 2 + h20 ^ 2)
    + (l1 + l2) * (h12 ^ 2 + h21 ^ 2))

/-- Exact polynomial SOS identity for the diagonal compression of a trace-free
`3 x 3` symmetric strain matrix onto trace-free diagonal gradients. -/
theorem trace_free_diag_strain_sos
    (l0 l1 l2 h00 h11 h22 : ℝ)
    (hSl : l0 + l1 + l2 = 0)
    (hHl : h00 + h11 + h22 = 0) :
    (2 * (l0 * h00 ^ 2 + l1 * h11 ^ 2 + l2 * h22 ^ 2)) ^ 2
      ≤ (2 / 3 : ℝ) * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2) * (h00 ^ 2 + h11 ^ 2 + h22 ^ 2) ^ 2 := by
  have hl2 : l2 = -(l0 + l1) := by linarith
  have hh2 : h22 = -(h00 + h11) := by linarith
  rw [hl2, hh2]
  have hid :
      (2 / 3 : ℝ) * (l0 ^ 2 + l1 ^ 2 + (-(l0 + l1)) ^ 2)
          * (h00 ^ 2 + h11 ^ 2 + (-(h00 + h11)) ^ 2) ^ 2
        - (2 * (l0 * h00 ^ 2 + l1 * h11 ^ 2 + -(l0 + l1) * (-(h00 + h11)) ^ 2)) ^ 2
      = (4 / 3 : ℝ)
          * (l0 * (2 * h00 ^ 2 + 2 * h00 * h11 - h11 ^ 2)
            + l1 * (h00 ^ 2 - 2 * h00 * h11 - 2 * h11 ^ 2)) ^ 2 := by
    ring
  have hnn : 0 ≤ (4 / 3 : ℝ)
      * (l0 * (2 * h00 ^ 2 + 2 * h00 * h11 - h11 ^ 2)
        + l1 * (h00 ^ 2 - 2 * h00 * h11 - 2 * h11 ^ 2)) ^ 2 := by
    positivity
  linarith

/-- Every eigenvalue `l_k` of a trace-free `3 x 3` symmetric matrix obeys
`l_k^2 <= (2/3) (l0^2 + l1^2 + l2^2)`. -/
theorem trace_free_eig_sq_le
    (l0 l1 l2 : ℝ) (hSl : l0 + l1 + l2 = 0) :
    l0 ^ 2 ≤ (2 / 3 : ℝ) * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2)
    ∧ l1 ^ 2 ≤ (2 / 3 : ℝ) * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2)
    ∧ l2 ^ 2 ≤ (2 / 3 : ℝ) * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : l0 = -(l1 + l2) := by linarith
    rw [h0]; nlinarith [sq_nonneg (l1 - l2)]
  · have h1 : l1 = -(l0 + l2) := by linarith
    rw [h1]; nlinarith [sq_nonneg (l0 - l2)]
  · have h2 : l2 = -(l0 + l1) := by linarith
    rw [h2]; nlinarith [sq_nonneg (l0 - l1)]

/-- **H1 Positive Bridge (Sharp trace-free enstrophy strain):**
For any trace-free `3 x 3` symmetric strain eigenvalues `(l0, l1, l2)` and any
trace-free `3 x 3` gradient `H`, `Q_S(H)^2 <= (2/3) ||S||_F^2 ||H||_F^4`. -/
theorem trace_free_enstrophy_strain_sharp
    (l0 l1 l2 h00 h11 h22 h01 h10 h02 h20 h12 h21 : ℝ)
    (hSl : l0 + l1 + l2 = 0)
    (hHl : h00 + h11 + h22 = 0) :
    (enstrophyForm l0 l1 l2 h00 h11 h22 h01 h10 h02 h20 h12 h21) ^ 2
      ≤ (2 / 3 : ℝ) * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2)
        * (h00 ^ 2 + h11 ^ 2 + h22 ^ 2
            + h01 ^ 2 + h10 ^ 2 + h02 ^ 2 + h20 ^ 2 + h12 ^ 2 + h21 ^ 2) ^ 2 := by
  set S2 : ℝ := l0 ^ 2 + l1 ^ 2 + l2 ^ 2
  set D2 : ℝ := h00 ^ 2 + h11 ^ 2 + h22 ^ 2
  set O2 : ℝ := h01 ^ 2 + h10 ^ 2 + h02 ^ 2 + h20 ^ 2 + h12 ^ 2 + h21 ^ 2
  set M : ℝ := Real.sqrt ((2 / 3 : ℝ) * S2)
  have hS2 : 0 ≤ S2 := by positivity
  have hD2 : 0 ≤ D2 := by positivity
  have hO2 : 0 ≤ O2 := by positivity
  have hM_sq : M ^ 2 = (2 / 3 : ℝ) * S2 := Real.sq_sqrt (by positivity)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hdiag_sq := trace_free_diag_strain_sos l0 l1 l2 h00 h11 h22 hSl hHl
  have hdiag_abs : |2 * (l0 * h00 ^ 2 + l1 * h11 ^ 2 + l2 * h22 ^ 2)| ≤ M * D2 := by
    have hsq : |2 * (l0 * h00 ^ 2 + l1 * h11 ^ 2 + l2 * h22 ^ 2)| ^ 2 ≤ (M * D2) ^ 2 := by
      rw [sq_abs]
      calc
        (2 * (l0 * h00 ^ 2 + l1 * h11 ^ 2 + l2 * h22 ^ 2)) ^ 2
            ≤ (2 / 3 : ℝ) * S2 * D2 ^ 2 := hdiag_sq
        _ = M ^ 2 * D2 ^ 2 := by rw [hM_sq]
        _ = (M * D2) ^ 2 := by ring
    nlinarith [abs_nonneg (2 * (l0 * h00 ^ 2 + l1 * h11 ^ 2 + l2 * h22 ^ 2)), mul_nonneg hM_nn hD2]
  have ⟨he0, he1, he2⟩ := trace_free_eig_sq_le l0 l1 l2 hSl
  have ha0 : |l0| ≤ M := by
    have : |l0| ^ 2 ≤ M ^ 2 := by rw [sq_abs, hM_sq]; exact he0
    nlinarith [abs_nonneg l0]
  have ha1 : |l1| ≤ M := by
    have : |l1| ^ 2 ≤ M ^ 2 := by rw [sq_abs, hM_sq]; exact he1
    nlinarith [abs_nonneg l1]
  have ha2 : |l2| ≤ M := by
    have : |l2| ^ 2 ≤ M ^ 2 := by rw [sq_abs, hM_sq]; exact he2
    nlinarith [abs_nonneg l2]
  have hsplit :
      enstrophyForm l0 l1 l2 h00 h11 h22 h01 h10 h02 h20 h12 h21
        = -(2 * (l0 * h00 ^ 2 + l1 * h11 ^ 2 + l2 * h22 ^ 2))
          + l2 * (h01 ^ 2 + h10 ^ 2)
          + l1 * (h02 ^ 2 + h20 ^ 2)
          + l0 * (h12 ^ 2 + h21 ^ 2) := by
    unfold enstrophyForm
    have h01' : l0 + l1 = -l2 := by linarith
    have h02' : l0 + l2 = -l1 := by linarith
    have h12' : l1 + l2 = -l0 := by linarith
    rw [h01', h02', h12']
    ring
  have habs_total :
      |enstrophyForm l0 l1 l2 h00 h11 h22 h01 h10 h02 h20 h12 h21| ≤ M * (D2 + O2) := by
    rw [hsplit]
    have h1 := abs_add_le
      (-(2 * (l0 * h00 ^ 2 + l1 * h11 ^ 2 + l2 * h22 ^ 2))
        + l2 * (h01 ^ 2 + h10 ^ 2)
        + l1 * (h02 ^ 2 + h20 ^ 2))
      (l0 * (h12 ^ 2 + h21 ^ 2))
    have h2 := abs_add_le
      (-(2 * (l0 * h00 ^ 2 + l1 * h11 ^ 2 + l2 * h22 ^ 2)) + l2 * (h01 ^ 2 + h10 ^ 2))
      (l1 * (h02 ^ 2 + h20 ^ 2))
    have h3 := abs_add_le
      (-(2 * (l0 * h00 ^ 2 + l1 * h11 ^ 2 + l2 * h22 ^ 2)))
      (l2 * (h01 ^ 2 + h10 ^ 2))
    have hnn0 : 0 ≤ h12 ^ 2 + h21 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnn1 : 0 ≤ h02 ^ 2 + h20 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnn2 : 0 ≤ h01 ^ 2 + h10 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have ht0 : |l0 * (h12 ^ 2 + h21 ^ 2)| ≤ M * (h12 ^ 2 + h21 ^ 2) := by
      rw [abs_mul, abs_of_nonneg hnn0]
      exact mul_le_mul_of_nonneg_right ha0 hnn0
    have ht1 : |l1 * (h02 ^ 2 + h20 ^ 2)| ≤ M * (h02 ^ 2 + h20 ^ 2) := by
      rw [abs_mul, abs_of_nonneg hnn1]
      exact mul_le_mul_of_nonneg_right ha1 hnn1
    have ht2 : |l2 * (h01 ^ 2 + h10 ^ 2)| ≤ M * (h01 ^ 2 + h10 ^ 2) := by
      rw [abs_mul, abs_of_nonneg hnn2]
      exact mul_le_mul_of_nonneg_right ha2 hnn2
    have hneg : |-(2 * (l0 * h00 ^ 2 + l1 * h11 ^ 2 + l2 * h22 ^ 2))| ≤ M * D2 := by
      rw [abs_neg]; exact hdiag_abs
    have hsum_O2 :
        M * D2 + M * (h01 ^ 2 + h10 ^ 2) + M * (h02 ^ 2 + h20 ^ 2) + M * (h12 ^ 2 + h21 ^ 2)
          = M * (D2 + O2) := by
      dsimp only [O2]; ring
    linarith
  have hsq_final :
      (enstrophyForm l0 l1 l2 h00 h11 h22 h01 h10 h02 h20 h12 h21) ^ 2
        ≤ (M * (D2 + O2)) ^ 2 := by
    have h1 : |enstrophyForm l0 l1 l2 h00 h11 h22 h01 h10 h02 h20 h12 h21| ^ 2
        ≤ (M * (D2 + O2)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs_total 2
    rwa [sq_abs] at h1
  calc
    (enstrophyForm l0 l1 l2 h00 h11 h22 h01 h10 h02 h20 h12 h21) ^ 2
        ≤ (M * (D2 + O2)) ^ 2 := hsq_final
    _ = M ^ 2 * (D2 + O2) ^ 2 := by ring
    _ = (2 / 3 : ℝ) * S2 * (D2 + O2) ^ 2 := by rw [hM_sq]
    _ = (2 / 3 : ℝ) * (l0 ^ 2 + l1 ^ 2 + l2 ^ 2)
          * (h00 ^ 2 + h11 ^ 2 + h22 ^ 2
              + h01 ^ 2 + h10 ^ 2 + h02 ^ 2 + h20 ^ 2 + h12 ^ 2 + h21 ^ 2) ^ 2 := by
      dsimp only [S2, D2, O2]; ring

/-- **H1 Exact Attainment (Diagonal and Off-Diagonal):**
Both `S = diag(-2, 1, 1), H = diag(2, -1, -1)` and `S = diag(2, -1, -1), H = e_1 e_2^T`
achieve exact equality in `trace_free_enstrophy_strain_sharp`. -/
theorem trace_free_enstrophy_attainment :
    (enstrophyForm (-2) 1 1 2 (-1) (-1) 0 0 0 0 0 0) ^ 2
      = (2 / 3 : ℝ) * ((-2) ^ 2 + 1 ^ 2 + 1 ^ 2) * (2 ^ 2 + (-1) ^ 2 + (-1) ^ 2) ^ 2
    ∧ (enstrophyForm 2 (-1) (-1) 0 0 0 0 0 0 0 1 0) ^ 2
      = (2 / 3 : ℝ) * (2 ^ 2 + (-1) ^ 2 + (-1) ^ 2) * (1 ^ 2) ^ 2 := by
  unfold enstrophyForm
  norm_num

/-- **H1 Counterexample (Divergence-freeness is strictly necessary):**
For non-trace-free `H = e_0 e_0^T` (`tr H = 1 != 0`) and `S = diag(-2, 1, 1)`,
`Q_S(H) = 4`, violating `sqrt(2/3) ||S||_F ||H||_F^2 = 2` by an exact factor of `2`. -/
theorem non_trace_free_enstrophy_refutation :
    (enstrophyForm (-2) 1 1 1 0 0 0 0 0 0 0 0) ^ 2
      = 4 * ((2 / 3 : ℝ) * ((-2) ^ 2 + 1 ^ 2 + 1 ^ 2) * (1 ^ 2) ^ 2)
    ∧ (2 / 3 : ℝ) * ((-2) ^ 2 + 1 ^ 2 + 1 ^ 2) * (1 ^ 2) ^ 2
      < (enstrophyForm (-2) 1 1 1 0 0 0 0 0 0 0 0) ^ 2 := by
  unfold enstrophyForm
  norm_num

/-! ## H2: Singular-Volterra Gronwall Refutation (`exp(2 c sqrt(t))` is False) -/

/-- **H2 Refutation (Singular-Volterra Picard Counterexample):**
For `y(t) = 1 + c int_0^t (t - r)^(-1/2) y(r) dr`, two Picard iterates give the exact
lower bound `y(t) >= 1 + 2 c sqrt(t) + pi c^2 t`. At `c = 1, t = 1/100` (`2 c sqrt(t) = 1/5`),
this strictly exceeds `exp(2 c sqrt(t)) = exp(1/5)` because `pi > 3 > 2`. -/
theorem singular_volterra_gronwall_refutation :
    Real.exp (1 / 5 : ℝ) < 1 + 2 * (1 : ℝ) * (1 / 10 : ℝ) + Real.pi * (1 : ℝ) ^ 2 * (1 / 100 : ℝ) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp := Real.exp_bound (x := (1 / 5 : ℝ)) (n := 3) (by norm_num) (by norm_num)
  have hsum :
      (∑ m ∈ Finset.range 3, ((1 / 5 : ℝ) ^ m / (m.factorial : ℝ))) = 122 / 100 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hsum] at hexp
  have hupper : Real.exp (1 / 5 : ℝ) ≤ 122 / 100 + |(1 / 5 : ℝ)| ^ 3 * ((3 + 1 : ℕ) / ((3 : ℕ).factorial * (3 : ℕ))) := by
    have := (abs_sub_le_iff.mp hexp).1
    linarith
  have hnum : (122 / 100 : ℝ) + |(1 / 5 : ℝ)| ^ 3 * ((3 + 1 : ℕ) / ((3 : ℕ).factorial * (3 : ℕ))) < 123 / 100 := by
    norm_num [Nat.factorial]
  linarith

/-! ## H3: Small-`H^1` Viscous Absorption Kills Cubic `H^2` Blowup -/

/-- **H3 Positive Bridge (Small-`H^1` Viscous Absorption):**
Under Sobolev interpolation `r_2^2 <= r_1 r_3` and small-`H^1` cap `r_1 <= R_1 < nu / (3 C_sigma)`,
the self-advection term `3 C_sigma r_2^2 r_3` is strictly dominated by viscous dissipation `nu r_3^2`. -/
theorem small_h1_viscous_absorption_eliminates_cubic_blowup
    (r1 r2 r3 R1 nu c_sigma : ℝ)
    (hr3 : 0 ≤ r3) (hcs : 0 ≤ c_sigma)
    (hinterp : r2 ^ 2 ≤ r1 * r3)
    (hcap : r1 ≤ R1)
    (hsmall : 3 * c_sigma * R1 ≤ nu) :
    3 * c_sigma * r2 ^ 2 * r3 ≤ nu * r3 ^ 2 := by
  have h1 : r2 ^ 2 * r3 ≤ r1 * r3 ^ 2 := by
    have := mul_le_mul_of_nonneg_right hinterp hr3
    nlinarith
  have h2 : r1 * r3 ^ 2 ≤ R1 * r3 ^ 2 :=
    mul_le_mul_of_nonneg_right hcap (sq_nonneg r3)
  have h3 : 3 * c_sigma * (r2 ^ 2 * r3) ≤ 3 * c_sigma * (R1 * r3 ^ 2) :=
    mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity)
  have h4 : (3 * c_sigma * R1) * r3 ^ 2 ≤ nu * r3 ^ 2 :=
    mul_le_mul_of_nonneg_right hsmall (sq_nonneg r3)
  nlinarith

/-- **H3 Contrast (Unabsorbed Cubic Blowup):**
Without small-`H^1` absorption, any positive cubic coefficient `c3 > 0` dominates every
linear rate `M` once `r_2 > sqrt(M / c3)`. -/
theorem unabsorbed_cubic_dominates_linear
    (c3 M r2 : ℝ) (hr2 : 0 < r2) (hbig : M < c3 * r2 ^ 2) :
    M * r2 < c3 * r2 ^ 3 := by
  nlinarith

/-! ## H4: Scalar-Ball Short-Slab Reset Inflation on Nonnormal Dynamics -/

/-- **H4 Refutation (Scalar-Ball Short-Slab Reset Inflation):**
For the `2 x 2` nonnormal generator `G = [[0, 25/4], [0, 0]]`, `exp(t G) = I + t G` satisfies
`||exp(2 G) v||_2^2 <= (27/2)^2 ||v||_2^2` (linear growth `<= 13.5` at `T = 2`), whereas
each sub-step `h = 2/8 = 1/4` has operator norm strictly exceeding `1 + (25/4)(1/4)/2 = 57/32`
(witnessed on `v = (1, 1)`), so 8 scalar-ball resets inflate the bound past `100`
(`(57/32)^8 > 100 > 27/2`). -/
theorem scalar_reset_nonnormal_inflation_refutation :
    (∀ x y : ℝ, (x + (25 / 2 : ℝ) * y) ^ 2 + y ^ 2 ≤ (27 / 2 : ℝ) ^ 2 * (x ^ 2 + y ^ 2))
    ∧ ((1 + (25 / 16 : ℝ) * 1) ^ 2 + (1 : ℝ) ^ 2 > (57 / 32 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 + 1 ^ 2))
    ∧ ((100 : ℝ) < (57 / 32 : ℝ) ^ 8) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    nlinarith [sq_nonneg (x - y), sq_nonneg (12 * x - y), sq_nonneg (x + y)]
  · norm_num
  · norm_num

/-! ## H5: Nondiagonal Tail Schur-Truncation Refutation vs. Diagonal Tail Soundness -/

/-- **H5 Refutation (Truncating a Nondiagonal Tail Witness `W_H` is Unsound):**
For the `3 x 3` symmetric matrix `M = [[3/4, 1, 0], [1, 2, 1], [0, 1, 1]]`:
(1) the tail `2 x 2` block `W_H = [[2, 1], [1, 1]]` is strictly positive definite,
(2) the truncated boundary-shell `2 x 2` block `[[3/4, 1], [1, 2]]` is strictly positive definite,
yet (3) the full `3 x 3` quadratic form evaluates to `-1/4 < 0` at `v = (1, -1, 1)`. -/
theorem nondiagonal_tail_schur_truncation_refutation :
    (∀ y z : ℝ, (y ≠ 0 ∨ z ≠ 0) → 0 < 2 * y ^ 2 + 2 * y * z + z ^ 2)
    ∧ (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < (3 / 4 : ℝ) * x ^ 2 + 2 * x * y + 2 * y ^ 2)
    ∧ ((3 / 4 : ℝ) * (1 : ℝ) ^ 2 + 2 * 1 * (-1) + 2 * (-1 : ℝ) ^ 2 + 2 * (-1) * 1 + (1 : ℝ) ^ 2 < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y z hne
    have hsum : 2 * y ^ 2 + 2 * y * z + z ^ 2 = y ^ 2 + (y + z) ^ 2 := by ring
    rw [hsum]
    rcases hne with hy | hz
    · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      linarith [sq_nonneg (y + z)]
    · by_cases hy : y = 0
      · subst hy; simpa using sq_pos_of_ne_zero hz
      · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy
        linarith [sq_nonneg (y + z)]
  · intro x y hne
    have hsum : (3 / 4 : ℝ) * x ^ 2 + 2 * x * y + 2 * y ^ 2 = (1 / 4 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * (x + 2 * y) ^ 2 := by ring
    rw [hsum]
    rcases hne with hx | hy
    · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      linarith [sq_nonneg (x + 2 * y)]
    · by_cases hx : x = 0
      · subst hx; have : 0 < y ^ 2 := sq_pos_of_ne_zero hy; linarith
      · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
        linarith [sq_nonneg (x + 2 * y)]
  · norm_num

/-- **H5 Positive Bridge (Diagonal Tail Witness `W_H` Soundness):**
When `W_H = diag(w_b, w_far)` is strictly diagonal (`w_b >= 0`, `w_far >= 0`), PSD of the
finite boundary-shell Schur block `[[q, f], [f, w_b]]` implies PSD of the full augmented form. -/
theorem diagonal_tail_schur_sound
    (q f w_b w_far x y z : ℝ)
    (hwf : 0 ≤ w_far)
    (hblock : ∀ u v : ℝ, 0 ≤ q * u ^ 2 + 2 * f * u * v + w_b * v ^ 2) :
    0 ≤ q * x ^ 2 + 2 * f * x * y + w_b * y ^ 2 + w_far * z ^ 2 := by
  have hb := hblock x y
  have hf : 0 ≤ w_far * z ^ 2 := mul_nonneg hwf (sq_nonneg z)
  linarith

/-! ## H6: Mixed-Norm Terminal Dual vs. Pure `H^2` Dual, and Shear-Mode Poincare Saturation -/

/-- **H6 Positive Bridge (Mixed-Norm Terminal Dual Soundness, 2-mode form):**
For positive weights `w1, w2 > 0`, Cauchy-Schwarz yields
`(l1 w1 + l2 w2)^2 <= (l1^2 / d1 + l2^2 / d2) * (d1 w1^2 + d2 w2^2)`. -/
theorem mixed_dual_cauchy_schwarz
    (l1 l2 u1 u2 d1 d2 : ℝ) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    (l1 * u1 + l2 * u2) ^ 2
      ≤ (l1 ^ 2 / d1 + l2 ^ 2 / d2) * (d1 * u1 ^ 2 + d2 * u2 ^ 2) := by
  have hdiff :
      (l1 ^ 2 / d1 + l2 ^ 2 / d2) * (d1 * u1 ^ 2 + d2 * u2 ^ 2) - (l1 * u1 + l2 * u2) ^ 2
        = (l1 * u2 * d2 - l2 * u1 * d1) ^ 2 / (d1 * d2) := by
    field_simp
    ring
  have hnn : 0 ≤ (l1 * u2 * d2 - l2 * u1 * d1) ^ 2 / (d1 * d2) := by positivity
  linarith

/-- **H6 Strict Separation:**
When `R_1 = 1` and `R_2 = 100` (terminal `H^2` radius 100x larger than `H^1` radius) on a
2-mode row `(l_1, l_2) = (1, 1)` at wavevector radii `k_1 = 1, k_2 = 10`, the mixed dual
with `(alpha_1, alpha_2) = (100, 1)` strictly beats the pure `H^2` dual `(0, 1)`. -/
theorem mixed_dual_strictly_beats_pure_h2 :
    ((1 : ℝ) ^ 2 / (100 * 1 ^ 2 + 1 * 1 ^ 4) + 1 ^ 2 / (100 * 10 ^ 2 + 1 * 10 ^ 4))
        * (100 * 1 ^ 2 + 1 * 100 ^ 2)
      < ((1 : ℝ) ^ 2 / (1 ^ 4) + 1 ^ 2 / (10 ^ 4)) * (100 ^ 2) := by
  norm_num

/-- **H6 Refutation of Universal Integrated-Dissipation Gain (Exact Shear Mode):**
For a single wavevector shell `|k| = 1`, `X_2^2 = X_1^2 = X_0^2` identically, so
retaining integrated dissipation `nu int X_{s+1}^2 dt` saturates the Poincare lower bound
`nu int X_s^2 dt` with zero slack. -/
theorem shear_mode_poincare_saturation (amp : ℝ) :
    (1 : ℝ) ^ 4 * amp ^ 2 = (1 : ℝ) ^ 2 * amp ^ 2
    ∧ (1 : ℝ) ^ 2 * amp ^ 2 = amp ^ 2 := by
  constructor <;> ring

end Navier.NsContinuationHypotheses
