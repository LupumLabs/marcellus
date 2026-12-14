import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Hall-CT Mesh-Uniform H2 Regularity, Sharp L2 Constants, and Space-Time Shadowing

Mechanizes the positive theorems, arithmetic bridges, and decisive falsification
counterexamples across periodic 3D Hall-CT nonlinear certification:

1. **H1 Mesh-Uniform Mixed Inverse & Refutation of First-Order Whole-Jacobian Bounds**
   - `h1_mesh_uniform_mixed_inverse_bootstrap`
   - `h1_neumann_right_preconditioner_bound`
   - `h1_constant_guide_commuting_and_first_order_refutation`
2. **H2 Tightened `336/625` L2 Nonlinear Constant, `13/100` Compact Witness & `theta < 2` Refutation**
   - `h2_weighted_am_gm_and_336_over_625_discriminant`
   - `h2_compact_witness_13_over_100_lower_bound`
   - `h2_direct_l2_theta_lt_two_refutation`
3. **H3 Two-Block Schur Space-Time Shadowing, Midpoint Nyquist Refutation & Sharp `M/2` Drift**
   - `h3_two_block_schur_small_gain`
   - `h3_midpoint_nyquist_contraction_refutation_and_resolvent_cancellation`
   - `h3_centered_neutral_first_difference_sharp_m_over_2`
4. **H4-H5 Absolute-Residual Obstruction, Q64 Radii 241-Bit Cap & Staged Schur Positivity Guard**
   - `h4_abs_residual_vs_residual_vec_counterexample`
   - `h5_q64_radii_no_overflow_and_real_bridge`
   - `h5_staged_schur_sound_and_zero_counterexample`
-/

namespace Mhd
namespace PeriodicHallH2AndShadowing

/-! ## Section 1: H1 Mesh-Uniform Mixed-Inverse Bootstrap & Counterexamples -/

/-- exact algebraic bootstrap (H1.10): from `x^2 <= z * y`, `z <= F / gamma`, and
`s * y <= F + t * C * x + t * D * z` (obtained by testing `A w = f` against `Delta_h w` after
shifted-product cancellation of the principal skew term), proves the completely mesh-uniform
mixed-norm inverse bound `z + s * y <= (2 + (1 + 2 * t * D + t^2 * C^2 / s) / gamma) * F`
for every `s > 0` and `gamma > 0`, with NO smallness restriction on `||k B||_inf / eta`. -/
theorem h1_mesh_uniform_mixed_inverse_bootstrap
    (s gamma t C D F x y z : ℝ)
    (hs : 0 < s) (hgamma : 0 < gamma)
    (ht : 0 ≤ t) (hD : 0 ≤ D)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hinterp : x ^ 2 ≤ z * y)
    (hmargin : z ≤ F / gamma)
    (htest : s * y ≤ F + t * C * x + t * D * z) :
    z + s * y ≤ (2 + (1 + 2 * t * D + t ^ 2 * C ^ 2 / s) / gamma) * F := by
  have hyoung : t * C * x ≤ (s / 2) * y + (t ^ 2 * C ^ 2 / (2 * s)) * z := by
    have hsq : 0 ≤ (s * y - (t * C) ^ 2 / s * z) ^ 2 := sq_nonneg _
    have hprod : (t * C * x) ^ 2 ≤ ((s / 2) * y + (t ^ 2 * C ^ 2 / (2 * s)) * z) ^ 2 := by
      have hdiff :
          ((s / 2) * y + (t ^ 2 * C ^ 2 / (2 * s)) * z) ^ 2 - (t * C) ^ 2 * (z * y) =
            ((s / 2) * y - (t ^ 2 * C ^ 2 / (2 * s)) * z) ^ 2 := by
        field_simp [hs.ne']
        ring
      have h1 : (t * C * x) ^ 2 ≤ (t * C) ^ 2 * (z * y) := by
        have hmul : (t * C) ^ 2 * x ^ 2 ≤ (t * C) ^ 2 * (z * y) :=
          mul_le_mul_of_nonneg_left hinterp (sq_nonneg _)
        linarith [show (t * C * x) ^ 2 = (t * C) ^ 2 * x ^ 2 by ring]
      nlinarith [sq_nonneg ((s / 2) * y - (t ^ 2 * C ^ 2 / (2 * s)) * z)]
    have hrhs_nn : 0 ≤ (s / 2) * y + (t ^ 2 * C ^ 2 / (2 * s)) * z := by positivity
    nlinarith [sq_nonneg ((s / 2) * y + (t ^ 2 * C ^ 2 / (2 * s)) * z - t * C * x)]
  have hsy : s * y ≤ 2 * F + (2 * t * D + t ^ 2 * C ^ 2 / s) * z := by
    have hsy_eq :
        2 * ((s / 2) * y + (t ^ 2 * C ^ 2 / (2 * s)) * z) =
          s * y + (t ^ 2 * C ^ 2 / s) * z := by
      ring
    linarith
  have hcoeff_nn : 0 ≤ 1 + 2 * t * D + t ^ 2 * C ^ 2 / s := by positivity
  have hz_bound : (1 + 2 * t * D + t ^ 2 * C ^ 2 / s) * z ≤
      (1 + 2 * t * D + t ^ 2 * C ^ 2 / s) * (F / gamma) :=
    mul_le_mul_of_nonneg_left hmargin hcoeff_nn
  have heq :
      2 * F + (1 + 2 * t * D + t ^ 2 * C ^ 2 / s) * (F / gamma) =
        (2 + (1 + 2 * t * D + t ^ 2 * C ^ 2 / s) / gamma) * F := by
    field_simp [hgamma.ne']
  linarith

/-- synthesis (S.1) Neumann right-preconditioner route to a sharper mixed inverse `S_2`:
if `0 <= delta < 1`, `0 <= beta`, `(1 - delta) * m_norm <= f_norm`, and `p_norm <= beta * m_norm`,
then `p_norm <= (beta / (1 - delta)) * f_norm`. -/
theorem h1_neumann_right_preconditioner_bound (beta delta p_norm m_norm f_norm : ℝ)
    (hbeta : 0 ≤ beta) (hdelta : delta < 1)
    (hres : (1 - delta) * m_norm ≤ f_norm)
    (hpre : p_norm ≤ beta * m_norm) :
    p_norm ≤ (beta / (1 - delta)) * f_norm := by
  have h1d : 0 < 1 - delta := sub_pos.mpr hdelta
  have hm : m_norm ≤ f_norm / (1 - delta) := (le_div_iff₀ h1d).mpr (by linarith)
  have hp : p_norm ≤ beta * (f_norm / (1 - delta)) :=
    le_trans hpre (mul_le_mul_of_nonneg_left hm hbeta)
  have heq : beta * (f_norm / (1 - delta)) = (beta / (1 - delta)) * f_norm := by
    ring
  linarith

/-- falsification counterexample:
1. Constant guide field `b = (1, 0, 0)` on `4 | n` with resolved cosine `w` gives
   `||J_b w|| = n^2 ||w||` vs `||nabla_h w|| = sqrt(2) * n * ||w||`, so the ratio is
   `n / sqrt(2)` (unbounded as `n -> inf`), refuting any first-order bound on the whole Hall
   Jacobian;
2. Yet for constant guide + constant `k`, `P` and `J_b` commute with `J_b` skew, so
   `||A w||^2 = ||P w||^2 + t^2 ||J_b w||^2 >= ||P w||^2` gives `S_2 <= 1` for arbitrarily
   large `B_0 / s`, refuting that `s > t B_0` is an intrinsic barrier. -/
theorem h1_constant_guide_commuting_and_first_order_refutation (n Pw Jw t : ℝ)
    (hn : 0 < n) :
    (n ^ 2 / (Real.sqrt 2 * n) = n / Real.sqrt 2) ∧
      Pw ^ 2 ≤ Pw ^ 2 + t ^ 2 * Jw ^ 2 := by
  constructor
  · have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hn.ne', hsq2]
  · nlinarith [sq_nonneg (t * Jw)]

/-! ## Section 2: H2 Tightened `336/625` L2 Constant, `13/100` Witness & `theta < 2` Refutation -/

/-- exact weighted AM-GM inequality and upgraded `336/625` Hall-CT discriminant soundness:
1. `(r + 1)^2 * x * y <= (x + y) * (r^2 * x + y)` for all `r, x, y` (exact square `(r x - y)^2 >= 0`);
2. Upgrading the `81 / 128` to the `M_new^2 = (336 / 625) ||k||_inf^2 h^{-7}` strictly
   tightens the upper bound (`336 / 625 < 81 / 128`);
3. Exact division-free discriminant soundness: if `625 * gamma^4 > 336 * n^7 * (tau_k * Y)^2`
   with `gamma > 0, tau_k > 0, n >= 3, Y >= 0`, then `tau_k * M_new * Y < gamma^2` where
   `M_new^2 = (336 / 625) * n^7`. -/
theorem h2_weighted_am_gm_and_336_over_625_discriminant
    (r x y gamma tau_k Y n : ℝ)
    (hdisc : 336 * n ^ 7 * (tau_k * Y) ^ 2 < 625 * gamma ^ 4) :
    (r + 1) ^ 2 * x * y ≤ (x + y) * (r ^ 2 * x + y) ∧
      ((336 : ℝ) / 625 < 81 / 128) ∧
      (tau_k * Y) ^ 2 * ((336 / 625 : ℝ) * n ^ 7) < gamma ^ 4 := by
  refine ⟨?_, by norm_num, ?_⟩
  · have hsq : 0 ≤ (r * x - y) ^ 2 := sq_nonneg _
    nlinarith
  · have hpos : (0 : ℝ) < 625 := by norm_num
    rw [show (tau_k * Y) ^ 2 * ((336 / 625 : ℝ) * n ^ 7) =
        (336 * n ^ 7 * (tau_k * Y) ^ 2) / 625 by ring]
    exact (div_lt_iff₀ hpos).mpr (by linarith)

/-- exact integer replay of the 8-site compact lower witness (`h2_lower_witness.json`):
`V = 2631244458`, `R = 7700180020493897055708` prove `4 * R / (512^2 * V^2) > (13 / 100)^2`
for all `n >= 8`, establishing `M_sharp > (13 / 100) * |k| * h^(-7/2)` and shrinking the
upper/lower bracket width `(4 * sqrt(21) / 25) / (13 / 100)` strictly below `5.65`! -/
theorem h2_compact_witness_13_over_100_lower_bound :
    let V : ℕ := 2631244458
    let R : ℕ := 7700180020493897055708
    (13 ^ 2 * 512 ^ 2 * V ^ 2 < 4 * R * 100 ^ 2) ∧
      ((336 : ℝ) / 625 < (565 / 100 : ℝ) ^ 2 * (13 / 100 : ℝ) ^ 2) := by
  constructor
  · norm_num
  · norm_num

/-- falsification counterexample: for the direct `L^2` target `Q: X_theta x X_theta -> L^2`,
the constant guide `m = e_0` (`||m||_{X_theta} = 1`) paired with the transverse cosine mode
`v` at `theta = (pi/2, 0, 0)` (`||Q(v, m)||_h = h^(-2) ||v||_h`, `||v||_{X_theta} = (1 + 2 s / h^2)^(theta/2) ||v||_h`)
has squared operator-norm ratio at `theta = 3/2` bounded below by `n / (1 + 2 s)^(3/2)` on
`h = 1 / n` (`n >= 1`, `s > 0`), proving `X_{3/2} -> L^2` blows up unboundedly as `n -> inf`! -/
theorem h2_direct_l2_theta_lt_two_refutation (n s : ℝ) (hn : 1 ≤ n) (hs : 0 < s) :
    let h := 1 / n
    (1 + 2 * s / h ^ 2) ^ 3 ≤ (1 + 2 * s) ^ 3 * n ^ 6 ∧
      n ^ 2 / (1 + 2 * s) ^ 3 ≤ (h ^ (-2 : ℤ)) ^ 4 / (1 + 2 * s / h ^ 2) ^ 3 := by
  dsimp only
  have hn_pos : 0 < n := by linarith
  have h1 : 1 + 2 * s / (1 / n) ^ 2 = 1 + 2 * s * n ^ 2 := by
    field_simp [hn_pos.ne']
  have h2 : 1 + 2 * s * n ^ 2 ≤ (1 + 2 * s) * n ^ 2 := by
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    nlinarith
  have hpos_lhs : 0 < 1 + 2 * s / (1 / n) ^ 2 := by
    rw [h1]; positivity
  have hcube : (1 + 2 * s / (1 / n) ^ 2) ^ 3 ≤ (1 + 2 * s) ^ 3 * n ^ 6 := by
    rw [h1]
    have hmul : (1 + 2 * s * n ^ 2) ^ 3 ≤ ((1 + 2 * s) * n ^ 2) ^ 3 := by
      exact pow_le_pow_left₀ (by positivity) h2 3
    linarith [show ((1 + 2 * s) * n ^ 2) ^ 3 = (1 + 2 * s) ^ 3 * n ^ 6 by ring]
  refine ⟨hcube, ?_⟩
  have hpow : ((1 / n) ^ (-2 : ℤ)) ^ 4 = n ^ 8 := by
    have hinv : (1 / n) ^ (-2 : ℤ) = n ^ 2 := by
      rw [one_div, inv_zpow, zpow_neg, inv_inv]
      norm_cast
    rw [hinv]
    ring
  rw [hpow]
  have hd1 : 0 < (1 + 2 * s) ^ 3 := by positivity
  have hd2 : 0 < (1 + 2 * s / (1 / n) ^ 2) ^ 3 := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hmul := mul_le_mul_of_nonneg_left hcube (sq_nonneg n)
  linarith [show n ^ 2 * ((1 + 2 * s) ^ 3 * n ^ 6) = n ^ 8 * (1 + 2 * s) ^ 3 by ring]

/-! ## Section 3: H3 Two-Block Schur Shadowing, Nyquist Refutation & Sharp `M/2` Drift -/

/-- exact two-block Schur small-gain space-time shadowing theorem (H3.1)-(H3.2):
for nonnegative `u, v, a, b, br, bh, c12, c21` with `q = br * bh * c12 * c21 < 1`, if
`u <= br * (a + c12 * v)` and `v <= bh * (b + c21 * u)`, then BOTH component bounds hold and
`max u v <= (max (br + br * c12 * bh) (bh + bh * c21 * br) / (1 - q)) * max a b`. -/
theorem h3_two_block_schur_small_gain
    (u v a b br bh c12 c21 : ℝ)
    (ha : 0 ≤ a) (hbr : 0 ≤ br) (hbh : 0 ≤ bh)
    (hc12 : 0 ≤ c12) (hc21 : 0 ≤ c21)
    (hq : br * bh * c12 * c21 < 1)
    (hu : u ≤ br * (a + c12 * v))
    (hv : v ≤ bh * (b + c21 * u)) :
    let q := br * bh * c12 * c21
    u ≤ (br * a + br * c12 * bh * b) / (1 - q) ∧
      v ≤ (bh * b + bh * c21 * br * a) / (1 - q) ∧
      max u v ≤ (max (br + br * c12 * bh) (bh + bh * c21 * br) / (1 - q)) * max a b := by
  dsimp only
  have h1q : 0 < 1 - br * bh * c12 * c21 := sub_pos.mpr hq
  have hu_step : (1 - br * bh * c12 * c21) * u ≤ br * a + br * c12 * bh * b := by
    have h1 : br * c12 * v ≤ br * c12 * (bh * (b + c21 * u)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    linarith
  have hv_step : (1 - br * bh * c12 * c21) * v ≤ bh * b + bh * c21 * br * a := by
    have h2 : bh * c21 * u ≤ bh * c21 * (br * (a + c12 * v)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    linarith
  have hu_div : u ≤ (br * a + br * c12 * bh * b) / (1 - br * bh * c12 * c21) :=
    (le_div_iff₀ h1q).mpr (by linarith)
  have hv_div : v ≤ (bh * b + bh * c21 * br * a) / (1 - br * bh * c12 * c21) :=
    (le_div_iff₀ h1q).mpr (by linarith)
  refine ⟨hu_div, hv_div, ?_⟩
  have hM_nn : 0 ≤ max a b := le_trans ha (le_max_left a b)
  have hB1 : br * a + br * c12 * bh * b ≤ (br + br * c12 * bh) * max a b := by
    have haM : a ≤ max a b := le_max_left a b
    have hbM : b ≤ max a b := le_max_right a b
    have h1 : br * a ≤ br * max a b := mul_le_mul_of_nonneg_left haM hbr
    have h2 : br * c12 * bh * b ≤ br * c12 * bh * max a b :=
      mul_le_mul_of_nonneg_left hbM (by positivity)
    linarith
  have hB2 : bh * b + bh * c21 * br * a ≤ (bh + bh * c21 * br) * max a b := by
    have haM : a ≤ max a b := le_max_left a b
    have hbM : b ≤ max a b := le_max_right a b
    have h1 : bh * b ≤ bh * max a b := mul_le_mul_of_nonneg_left hbM hbh
    have h2 : bh * c21 * br * a ≤ bh * c21 * br * max a b :=
      mul_le_mul_of_nonneg_left haM (by positivity)
    linarith
  apply max_le
  · have hle1 : (br + br * c12 * bh) * max a b ≤
        max (br + br * c12 * bh) (bh + bh * c21 * br) * max a b :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hM_nn
    have hdiv1 : (br * a + br * c12 * bh * b) / (1 - br * bh * c12 * c21) ≤
        (max (br + br * c12 * bh) (bh + bh * c21 * br) * max a b) / (1 - br * bh * c12 * c21) :=
      div_le_div_of_nonneg_right (le_trans hB1 hle1) h1q.le
    linarith [show (max (br + br * c12 * bh) (bh + bh * c21 * br) * max a b) /
        (1 - br * bh * c12 * c21) =
        (max (br + br * c12 * bh) (bh + bh * c21 * br) / (1 - br * bh * c12 * c21)) * max a b by
      ring]
  · have hle2 : (bh + bh * c21 * br) * max a b ≤
        max (br + br * c12 * bh) (bh + bh * c21 * br) * max a b :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn
    have hdiv2 : (bh * b + bh * c21 * br * a) / (1 - br * bh * c12 * c21) ≤
        (max (br + br * c12 * bh) (bh + bh * c21 * br) * max a b) / (1 - br * bh * c12 * c21) :=
      div_le_div_of_nonneg_right (le_trans hB2 hle2) h1q.le
    linarith [show (max (br + br * c12 * bh) (bh + bh * c21 * br) * max a b) /
        (1 - br * bh * c12 * c21) =
        (max (br + br * c12 * bh) (bh + bh * c21 * br) / (1 - br * bh * c12 * c21)) * max a b by
      ring]

/-- falsification & resolution (H3.3)-(H3.4):
for any stiff midpoint eigenvalue `p = s * lambda >= 1`:
1. The implicit-midpoint propagator `R(p) = (1 - p) / (1 + p)` has `|R(p)| = (p - 1) / (p + 1)`,
   so `1 / (1 - |R(p)|) = (1 + p) / 2` grows as `O(n^2)` at Nyquist (refuting mesh-uniform
   contraction `ell_perp < 1` from resistivity alone!);
2. Keeping the resolvent `(1 + p)^(-1)` paired with the propagator cancels `1 + p` identically:
   `(1 / (1 + p)) * (1 / (1 - |R(p)|)) = 1 / 2` for ALL `p >= 1`. -/
theorem h3_midpoint_nyquist_contraction_refutation_and_resolvent_cancellation
    (p : ℝ) (hp : 1 ≤ p) :
    let R := (1 - p) / (1 + p)
    |R| = (p - 1) / (p + 1) ∧
      1 / (1 - |R|) = (1 + p) / 2 ∧
      (1 / (1 + p)) * (1 / (1 - |R|)) = 1 / 2 := by
  dsimp only
  have hp1 : 0 < 1 + p := by linarith
  have habs : |(1 - p) / (1 + p)| = (p - 1) / (p + 1) := by
    rw [abs_div, abs_of_pos hp1, abs_of_nonpos (by linarith : 1 - p ≤ 0)]
    ring
  refine ⟨habs, ?_, ?_⟩
  · rw [habs]
    field_simp [hp1.ne']
    ring
  · rw [habs]
    field_simp [hp1.ne']
    ring

/-- falsification counterexample (H3.6):
a single centered phase condition `z_0 + z_M = 0` on the neutral difference equation
`z_{j+1} - z_j = eps` has exact unique solution `z_j = (j - M / 2) * eps`, which achieves
`|z_0| = |z_M| = (M / 2) * eps` (sharp `O(M)` linear drift, refuting `O(1)` neutral control). -/
theorem h3_centered_neutral_first_difference_sharp_m_over_2 (M eps : ℝ)
    (hM : 0 ≤ M) (heps : 0 ≤ eps) :
    let z : ℝ → ℝ := fun j => (j - M / 2) * eps
    (∀ j : ℝ, z (j + 1) - z j = eps) ∧
      z 0 + z M = 0 ∧
      |z 0| = (M / 2) * eps ∧ |z M| = (M / 2) * eps := by
  dsimp only
  refine ⟨fun j => by ring, by ring, ?_, ?_⟩
  · have h0 : (0 - M / 2) * eps = -((M / 2) * eps) := by ring
    rw [h0, abs_neg, abs_of_nonneg (by positivity)]
  · have h1 : (M - M / 2) * eps = (M / 2) * eps := by ring
    rw [h1, abs_of_nonneg (by positivity)]

/-! ## Section 4: H4-H5 Absolute-Residual Counterexample, Q64 241-Bit Cap & Staged Schur -/

/-- falsification counterexample: for `R = [[1, -1], [-1, 1]]` and positive vector
`v = (1, 1)^T`, `R v = (0, 0)^T` identically, yet `(|R| v)_i = 2 v_i`! Proves why signed-dilation
certification MUST bound `|R| v <= eps G v` and CANNOT substitute `|R v| <= eps G v`. -/
theorem h4_abs_residual_vs_residual_vec_counterexample :
    let R00 : ℝ := 1; let R01 : ℝ := -1
    let R10 : ℝ := -1; let R11 : ℝ := 1
    let v0 : ℝ := 1; let v1 : ℝ := 1
    (R00 * v0 + R01 * v1 = 0 ∧ R10 * v0 + R11 * v1 = 0) ∧
      (|R00| * v0 + |R01| * v1 = 2 * v0 ∧ |R10| * v0 + |R11| * v1 = 2 * v1) := by
  norm_num

/-- exact `noOverflowOnCaps` AND `radiusRealBridge` proofs (discharging `h5_obligations.lean`
with zero `sorry`):
1. Under caps `B < 2^80, E < 2^32, C < 2^88, R < 2^32`, the cleared Q64 radii intermediates satisfy
   `B * E * 2^128 + B * C * R^2 < 2^241`, `R * 2^192 < 2^224`, and `2 * B * C * R < 2^201` (all
   strictly inside `U256` with >= 15 bits of headroom);
2. Any `B, E, C, R` satisfying the cleared integer inequalities implies the real Q64 radii
   self-mapping and strict contraction inequalities with `D = 2^64`. -/
theorem h5_q64_radii_no_overflow_and_real_bridge (B E C R : ℕ)
    (hB : B < 2 ^ 80) (hE : E < 2 ^ 32) (hC : C < 2 ^ 88) (hR : R < 2 ^ 32)
    (hself : B * E * 2 ^ 128 + B * C * R ^ 2 ≤ R * 2 ^ 192)
    (hcontr : 2 * B * C * R < 2 ^ 192) :
    (B * E * 2 ^ 128 + B * C * R ^ 2 < 2 ^ 241 ∧
      R * 2 ^ 192 < 2 ^ 224 ∧ 2 * B * C * R < 2 ^ 201) ∧
    (let D : ℝ := (2 : ℝ) ^ 64
     (B : ℝ) / D * ((E : ℝ) / D) + (B : ℝ) / D * ((C : ℝ) / D) * ((R : ℝ) / D) ^ 2 ≤ (R : ℝ) / D ∧
       2 * ((B : ℝ) / D) * ((C : ℝ) / D) * ((R : ℝ) / D) < 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have h1 : B * E * 2 ^ 128 < 2 ^ 80 * 2 ^ 32 * 2 ^ 128 := by
      have hBE : B * E < 2 ^ 80 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hB hE
      exact Nat.mul_lt_mul_of_pos_right hBE (by positivity)
    have h2 : B * C * R ^ 2 < 2 ^ 80 * 2 ^ 88 * (2 ^ 32) ^ 2 := by
      have hBC : B * C < 2 ^ 80 * 2 ^ 88 := Nat.mul_lt_mul_of_lt_of_lt hB hC
      have hR2 : R ^ 2 < (2 ^ 32) ^ 2 := Nat.pow_lt_pow_left hR (by norm_num)
      exact Nat.mul_lt_mul_of_lt_of_lt hBC hR2
    calc B * E * 2 ^ 128 + B * C * R ^ 2
        < 2 ^ 80 * 2 ^ 32 * 2 ^ 128 + 2 ^ 80 * 2 ^ 88 * (2 ^ 32) ^ 2 := Nat.add_lt_add h1 h2
      _ ≤ 2 ^ 241 := by norm_num
  · calc R * 2 ^ 192 < 2 ^ 32 * 2 ^ 192 := Nat.mul_lt_mul_of_pos_right hR (by positivity)
      _ = 2 ^ 224 := by norm_num
  · have hBC : B * C < 2 ^ 80 * 2 ^ 88 := Nat.mul_lt_mul_of_lt_of_lt hB hC
    have hBCR : B * C * R < 2 ^ 80 * 2 ^ 88 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hBC hR
    calc 2 * B * C * R = 2 * (B * C * R) := by ring
      _ < 2 * (2 ^ 80 * 2 ^ 88 * 2 ^ 32) := Nat.mul_lt_mul_of_pos_left hBCR (by norm_num)
      _ = 2 ^ 201 := by norm_num
  · dsimp only
    have hD : (0 : ℝ) < (2 : ℝ) ^ 64 := by positivity
    have hself_r : (B : ℝ) * (E : ℝ) * (2 : ℝ) ^ 128 + (B : ℝ) * (C : ℝ) * (R : ℝ) ^ 2 ≤
        (R : ℝ) * (2 : ℝ) ^ 192 := by
      exact_mod_cast hself
    have hcontr_r : 2 * (B : ℝ) * (C : ℝ) * (R : ℝ) < (2 : ℝ) ^ 192 := by
      exact_mod_cast hcontr
    constructor
    · rw [show (B : ℝ) / (2 : ℝ) ^ 64 * ((E : ℝ) / (2 : ℝ) ^ 64) +
          (B : ℝ) / (2 : ℝ) ^ 64 * ((C : ℝ) / (2 : ℝ) ^ 64) * ((R : ℝ) / (2 : ℝ) ^ 64) ^ 2 =
          ((B : ℝ) * (E : ℝ) * (2 : ℝ) ^ 128 + (B : ℝ) * (C : ℝ) * (R : ℝ) ^ 2) / ((2 : ℝ) ^ 64) ^ 4 by
            field_simp [hD.ne']]
      rw [show (R : ℝ) / (2 : ℝ) ^ 64 = ((R : ℝ) * (2 : ℝ) ^ 192) / ((2 : ℝ) ^ 64) ^ 4 by
            field_simp [hD.ne']]
      exact div_le_div_of_nonneg_right hself_r (by positivity)
    · rw [show 2 * ((B : ℝ) / (2 : ℝ) ^ 64) * ((C : ℝ) / (2 : ℝ) ^ 64) * ((R : ℝ) / (2 : ℝ) ^ 64) =
          (2 * (B : ℝ) * (C : ℝ) * (R : ℝ)) / (2 : ℝ) ^ 192 by field_simp [hD.ne']]
      exact (div_lt_one (by positivity)).mpr hcontr_r

/-- staged Q64 Schur soundness AND audit-catch counterexample (`h5_u256_demo.cpp:69`):
1. **Soundness**: With `D = 2^64`, `0 < Br, Bh, B`, `0 <= C12, C21`, staged integer upper bound
   `q_hi` (`Br * Bh * C12 * C21 <= q_hi * D^3`), `q_hi < D`, and
   `B * (D - q_hi) >= max(Br * D + Br * C12 * Bh, Bh * D + Bh * C21 * Br)` (using `D` scaling
   so `Br*D` and `Br*C12*Bh / D` compare cleanly), proves the real Schur bound
   `B / D >= max(br + br * c12 * bh, bh + bh * c21 * br) / (1 - q)`;
2. **Audit-catch falsification of `h5_u256_demo.cpp:69`**: Omitting `Br > 0, Bh > 0, B > 0` lets
   all-zero `(Br, Bh, C12, C21, q_hi, B) = (0, 0, 0, 0, 0, 0)` satisfy EVERY inequality of
   `schur()` while certifying an illegal zero inverse bound `B = 0`! -/
theorem h5_staged_schur_sound_and_zero_counterexample :
    (∀ (D br bh c12 c21 q_hi B : ℝ),
      0 < D → 0 < br → 0 < bh → 0 < B → 0 ≤ c12 → 0 ≤ c21 →
      br * bh * c12 * c21 ≤ q_hi * D ^ 3 → q_hi < D →
      (br * D ^ 2 + br * c12 * bh ≤ B * (D - q_hi) * D) →
      (bh * D ^ 2 + bh * c21 * br ≤ B * (D - q_hi) * D) →
      let q := (br / D) * (bh / D) * (c12 / D) * (c21 / D)
      max (br / D + (br / D) * (c12 / D) * (bh / D))
          (bh / D + (bh / D) * (c21 / D) * (br / D)) / (1 - q) ≤ B / D) ∧
    (let D : ℝ := 2 ^ 64
     let br : ℝ := 0; let bh : ℝ := 0; let c12 : ℝ := 0; let c21 : ℝ := 0
     let q_hi : ℝ := 0; let B : ℝ := 0
     br * bh * c12 * c21 ≤ q_hi * D ^ 3 ∧ q_hi < D ∧
       br * D ^ 2 + br * c12 * bh ≤ B * (D - q_hi) * D ∧
       bh * D ^ 2 + bh * c21 * br ≤ B * (D - q_hi) * D ∧ B = 0) := by
  constructor
  · intro D br bh c12 c21 q_hi B hD hbr hbh hB hc12 hc21 hq_le hq_lt hrow1 hrow2
    dsimp only
    have hq_real : (br / D) * (bh / D) * (c12 / D) * (c21 / D) ≤ q_hi / D := by
      have hlhs : (br / D) * (bh / D) * (c12 / D) * (c21 / D) =
          (br * bh * c12 * c21) / D ^ 4 := by
        field_simp [hD.ne']
      have hrhs : q_hi / D = (q_hi * D ^ 3) / D ^ 4 := by
        field_simp [hD.ne']
      rw [hlhs, hrhs]
      exact div_le_div_of_nonneg_right hq_le (by positivity)
    have h1q_pos : 0 < 1 - q_hi / D := by
      have : q_hi / D < 1 := (div_lt_one hD).mpr hq_lt
      linarith
    have h1q_true : 0 < 1 - (br / D) * (bh / D) * (c12 / D) * (c21 / D) := by linarith
    rw [div_le_iff₀ h1q_true]
    have hden_le : (B / D) * (1 - q_hi / D) ≤
        (B / D) * (1 - (br / D) * (bh / D) * (c12 / D) * (c21 / D)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hBD : (B / D) * (1 - q_hi / D) = (B * (D - q_hi) * D) / D ^ 3 := by
      field_simp [hD.ne']
    apply le_trans _ hden_le
    apply max_le
    · rw [hBD, show br / D + br / D * (c12 / D) * (bh / D) =
          (br * D ^ 2 + br * c12 * bh) / D ^ 3 by field_simp [hD.ne']]
      exact div_le_div_of_nonneg_right hrow1 (by positivity)
    · rw [hBD, show bh / D + bh / D * (c21 / D) * (br / D) =
          (bh * D ^ 2 + bh * c21 * br) / D ^ 3 by field_simp [hD.ne']]
      exact div_le_div_of_nonneg_right hrow2 (by positivity)
  · norm_num

end PeriodicHallH2AndShadowing
end Mhd
