import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ZetaValues
import Navier.HomPolyCapture.Types
import Navier.HomPolyCapture.Soundness
import Navier.HomPolyCapture.Refinement

/-!
# Competing-Hypotheses Formalization for the Continuum 3D Periodic Navier-Stokes Bridge,
# Lattice-Sum Tail Bounds, and Fixed-Width Refinement Seam (Lean 4)

Formalizes five sharp competing hypotheses and powerful counterexamples governing the
continuum-to-discrete verification seam on `T_1^3 = (R / Z)^3`, paired with positive
mechanized theorems using only Lean's standard three axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **H1 (Asymmetric Galerkin `H^{-1}` `O(kappa_N^{-4})` Tail Gain & Time-Dependent Escaping-Mode
   `C_t H^2` Obstruction):**
   - Refutation 1 (`galerkin_l2_tail_refutes_fourth_order`): `L^2`-only tail scaling loses two
     powers of `kappa_N` (`kappa_N^{-2} > kappa_N^{-4}` for every `kappa_N > 1`).
   - Refutation 2 (`escaping_field_refutes_h2_continuity_from_l2`): explicit time-dependent
     escaping-mode field `w(t)` built from disjoint tent bumps on `(1 - 2^{-n}, 1 - 2^{-(n+1)})`
     with peak amplitude `(2 pi (n+1))^{-2}` and `w(1) = 0` satisfies `||w(t)||_{H^2}^2 <= 1`
     uniformly in `t`, `||w(t) - w(1)||_{L^2}^2 -> 0` as `t -> 1`, yet `||w(m_n) - w(1)||_{H^2}^2 = 1`
     at midpoints `m_n -> 1^-`, proving `L^infty_t H^2 \cap C_t L^2` does NOT imply `C_t H^2`.
   - Positive bridges (`galerkin_h_minus_one_tail_gain`, `galerkin_cauchy_young_dissipation`):
     exact `O(kappa_N^{-4})` negative-norm projection-tail bound and exact Young-dissipation step
     spending `nu / 2` twice out of `2 nu ||nabla delta||^2`.

2. **H2 (Sharpness of Tangential Stress Trace `s = 3/2` & Classical PDE `s = 7/2` Thresholds vs.
   `s > 1/2` Plane Trace):**
   - Refutation 1 (`dyadic_shear_h32_trace_sharpness`): explicit dyadic-block 1D real
     solenoidal shear Fourier field `u = (0, u_2(x_1), 0)` (`k . w_hat = 0`, Hermitian
     `w_hat(-k) = conj(w_hat(k))`, normal-normal stress `du_1/dx_1 = 0`), with derived
     `H^{3/2}` squared Fourier norm `<= 1` uniformly in `M` and `HasDerivAt` tangential
     viscous shear-stress derivative at `x_1 = 0` growing at least as `(1/4) H_M -> +infty`.
   - Refutation 2 (`dyadic_cone_h72_classical_sharpness`): explicit 3D real solenoidal
     Hermitian dyadic-cube Fourier field on `Q_j = [2^j, 2^{j+1})^3` (`k . w_hat = 0`,
     `w_hat(-k) = w_hat(k)`), with derived `H^{7/2}` squared Fourier norm `<= 47 / 4`
     uniformly in `M` and `HasDerivAt` second partial derivative `-d^2 u_1 / dx_1^2(0, 0, 0)`
     (scaled by `1 / (2 pi)^2`) growing at least as `(1/64) H_M -> +infty`.
   - Positive bridge (`plane_trace_1d_fiber_cauchy_schwarz`): exact 1D fiber Cauchy-Schwarz
     plane-trace bound with uniform finite-sum weight bound `sum_{n=1}^N 1/(1 + n^2) <= 3/2`.

3. **H3 (Explicit 24-Mode Proper-Patch Per-Area Refutation, Legacy `1/2`-Factor Seam Hazard,
   & Taylor-Green Control):**
   - Refutation 1 (`half_square_per_area_refutes_full_plane`): explicit 24-mode `B = 1`
     solenoidal Hermitian Fourier trial field `w_hat(h) = i (h_3, 0, -h_1) / |h|^6` on
     `[-1, 1]^3 \ {0}`, verified solenoidal and Hermitian by kernel `decide`, yields exact
     half-square per-area pressure ratios strictly exceeding both full-plane constants
     (`385296 / 10^9` for `r_2^2` and `298380 / 10^8` for `r_1 r_2`).
   - Refutation 2 (`legacy_half_factor_seam_hazard_refuted`): feeding the per-area constant
     `385296 / 10^9` directly into a legacy `(A / 2) * p_coeff` slot yields `192648 / 10^9`,
     strictly violated by the explicit 6-mode solenoidal witness (`9 / (256 pi^4)`).
   - Positive bridge (`taylor_green_exact_traction_control`): exact `HasDerivAt` solenoidality
     and Euler pressure balance `nabla p = -(u . nabla) u` plus iterated `intervalIntegral`
     derivation of the stationary Taylor-Green normal traction `-p + 2 nu du_1/dx_1` over
     `x_1 = 0, [0, 1/4] x [0, 1/2]` equaling `nu - 1/32`.

4. **H4 (Exact `HasDerivAt` Peano 4th-Derivative Shell Bounds, `O_h` Cube-Box Bijection,
   Derived `R = 4` vs. `R = 8` Head+Tail Clearance, & Agmon Rounding Trap):**
   - Refutation 1 (`agmon_rounding_order_trap_refuted`): exact integer proof `2 * 418322^2 > 3 * 341558^2`.
   - Positive bridges (`hasDerivAt_peanoF_xxxx`, `hasDerivAt_peanoF_xxyy`,
     `peano_f_fourth_deriv_bounds`, `head_covers_cube_box`, `head8_oh_folded_bound`,
     `peano_I_bracket`): genuine `HasDerivAt` 4th partial derivatives of `f(x, y) = (1 + x^2 + y^2)^{-2}`
     with `|f_xxxx| <= 72` and `|f_xxyy| <= 24` on `[0, 1]^2`, exact `O_h`-folding bijection to the
     full lattice cube `[-R, R]^3 \ {0}` for arbitrary `R`, alternating-series integral bracket for
     `I = int_0^1 (2 + t^2)^{-1} dt`, and kernel `decide` certificates for `R = 4` and `R = 8`.
   - Refutation 2 (`radius_four_fails_literal_cw2_while_radius_eight_clears`): derived directly
     from `head4Upper + tailUpper 4` vs. `head8Upper + tailUpper 8` (no hardcoded decimal head/tail),
     proving the chosen head+tail upper bound fails to clear `C_W2 = 107996 / 2^20` at `R = 4`
     whereas it clears both `C_W2` and `C_inf2_sol = 88179 / 2^20` at `R = 8`.

5. **H5 (Fixed-Width Multi-Limb Refinement Hazards: Non-Canonical `-0` & 4-Product `u128` Overflow):**
   - Refutation 1 (`noncanonical_neg_zero_breaks_raw_sign_check`): explicit extracted `I256`
     negative zero has `i256Val = 0 = i256Val I256_ZERO` yet raw `.negative = true` and fails
     `i256Canonical`, breaking raw sign-bit checks such as `hom_controls_nonneg` (whereas
     `i256_cmp` explicitly normalizes zero via `i256_mag_is_zero`).
   - Refutation 2 (`four_product_column_overflows_u128`): `4 * (2^64 - 1)^2 >= 2^128`, proving
     4-product single-column `u128` accumulation overflows, whereas row-wise `mac_fits` fits.
-/

namespace Navier.ContinuumBridgeHypotheses

set_option autoImplicit false

open NavierHomPolyCapture Navier.HomPolyCapture.Soundness Navier.HomPolyCapture.Refinement

/-! ## H1: Asymmetric Galerkin `H^{-1}` Tail Gain & Escaping-Mode `C_t H^2` Obstruction -/

/-- Positive bridge 1 for H1: on any finite high-frequency mode set `S` with
`0 < kappa <= omega k`, the `H^{-1}` squared tail norm gains four powers of `kappa`
relative to the `H^1` squared norm:
`sum_{k in S} (omega k)^{-2} h_k^2 <= kappa^{-4} sum_{k in S} (omega k)^2 h_k^2`. -/
theorem galerkin_h_minus_one_tail_gain {ι : Type*} (S : Finset ι)
    (omega h : ι → ℝ) {kappa : ℝ} (hk_pos : 0 < kappa)
    (hfreq : ∀ k ∈ S, kappa ≤ omega k) :
    ∑ k ∈ S, (omega k)⁻¹ ^ 2 * (h k) ^ 2 ≤
      kappa⁻¹ ^ 4 * ∑ k ∈ S, (omega k) ^ 2 * (h k) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro k hk
  have hwk : kappa ≤ omega k := hfreq k hk
  have hw_pos : 0 < omega k := lt_of_lt_of_le hk_pos hwk
  have hpow4 : kappa ^ 4 ≤ (omega k) ^ 4 := by gcongr
  have hcoeff : (omega k)⁻¹ ^ 2 ≤ kappa⁻¹ ^ 4 * (omega k) ^ 2 := by
    have h1 : (omega k)⁻¹ ^ 2 = (omega k) ^ 2 / (omega k) ^ 4 := by
      field_simp
    have h2 : kappa⁻¹ ^ 4 * (omega k) ^ 2 = (omega k) ^ 2 / kappa ^ 4 := by
      field_simp
    rw [h1, h2]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hpow4
  have hsq : 0 ≤ (h k) ^ 2 := sq_nonneg _
  calc
    (omega k)⁻¹ ^ 2 * (h k) ^ 2 ≤ (kappa⁻¹ ^ 4 * (omega k) ^ 2) * (h k) ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff hsq
    _ = kappa⁻¹ ^ 4 * ((omega k) ^ 2 * (h k) ^ 2) := by ring

/-- Refutation 1 of H1: for any proposed constant `C` and natural-number cutoff threshold `N0`,
choosing a periodic Galerkin cutoff `N >= N0` with first omitted torus mode frequency
`kappa = 2 * pi * (N + 1)` yields a single-mode tail whose exact squared `L^2`-to-`H^1` ratio
is `kappa^{-2}`, strictly exceeding `C * kappa^{-4}` once `kappa > sqrt(max C 0)`, refuting any
uniform `O(kappa^{-4})` bound on periodic torus cutoffs without the `H^{-1}` projection. -/
theorem galerkin_l2_tail_refutes_fourth_order (C : ℝ) (N0 : ℕ) :
    ∃ (N : ℕ) (omega u : Fin 1 → ℝ),
      N0 ≤ N ∧
        let kappa : ℝ := 2 * Real.pi * ((N : ℝ) + 1)
        (∀ k : Fin 1, kappa ≤ omega k) ∧
        0 < ∑ k : Fin 1, (omega k) ^ 2 * (u k) ^ 2 ∧
        (∑ k : Fin 1, (u k) ^ 2) / (∑ k : Fin 1, (omega k) ^ 2 * (u k) ^ 2) = kappa⁻¹ ^ 2 ∧
        C * kappa⁻¹ ^ 4 * (∑ k : Fin 1, (omega k) ^ 2 * (u k) ^ 2) <
          ∑ k : Fin 1, (u k) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.sqrt (max C 0) / (2 * Real.pi))
  let N : ℕ := max N0 M
  let kappa : ℝ := 2 * Real.pi * ((N : ℝ) + 1)
  have hN0 : N0 ≤ N := le_max_left N0 M
  have hMN : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right N0 M)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hk_pos : 0 < kappa := by positivity
  have hk_gt_sqrt : Real.sqrt (max C 0) < kappa := by
    have h1 : Real.sqrt (max C 0) < 2 * Real.pi * (M : ℝ) := by
      have := (div_lt_iff₀ h2pi_pos).mp hM
      linarith
    have h2 : 2 * Real.pi * (M : ℝ) < kappa := by
      dsimp only [kappa]
      nlinarith
    exact lt_trans h1 h2
  have hsq_gt : max C 0 < kappa ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (max C 0) := Real.sqrt_nonneg _
    have hmul : Real.sqrt (max C 0) ^ 2 < kappa ^ 2 := by nlinarith
    rw [Real.sq_sqrt (le_max_right C 0)] at hmul
    exact hmul
  have hC_lt : C < kappa ^ 2 := lt_of_le_of_lt (le_max_left C 0) hsq_gt
  refine ⟨N, fun _ => kappa, fun _ => 1, hN0, fun _ => le_rfl, ?_, ?_, ?_⟩
  · simp [sq_pos_of_pos hk_pos]
  · simp only [Fin.sum_univ_one, one_pow, mul_one, one_div, inv_pow]
    rfl
  · simp only [Fin.sum_univ_one, one_pow, mul_one]
    have hrew : C * kappa⁻¹ ^ 4 * kappa ^ 2 = C / kappa ^ 2 := by
      field_simp [ne_of_gt hk_pos]
    rw [hrew, div_lt_one (sq_pos_of_pos hk_pos)]
    exact hC_lt

section EscapingModeField

/-- Angular frequency of mode `n` in the escaping-mode counterexample. -/
noncomputable def escapingOmega (n : ℕ) : ℝ := 2 * Real.pi * ((n : ℝ) + 1)

/-- Half-width `2^{-(n+2)}` of the `n`-th dyadic tent interval `(1 - 2^{-n}, 1 - 2^{-(n+1)})`. -/
noncomputable def escapingRad (n : ℕ) : ℝ := ((2 : ℝ) ^ (n + 2))⁻¹

/-- Midpoint `1 - 3 * 2^{-(n+2)}` of the `n`-th dyadic tent interval. -/
noncomputable def escapingMid (n : ℕ) : ℝ := 1 - 3 * escapingRad n

/-- Continuous unit-height tent bump supported on `(1 - 2^{-n}, 1 - 2^{-(n+1)})`. -/
noncomputable def escapingTent (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - |t - escapingMid n| / escapingRad n)

/-- Mode-`n` Fourier amplitude of the time-dependent escaping-mode field `w(t)`. -/
noncomputable def escapingMode (t : ℝ) (n : ℕ) : ℝ :=
  escapingTent n t * (escapingOmega n)⁻¹ ^ 2

/-- Total `L^2` squared norm of `w(t)` across all modes `n : N`. -/
noncomputable def escapingL2Sq (t : ℝ) : ℝ :=
  ∑' n : ℕ, (escapingMode t n) ^ 2

/-- Total `H^2` squared norm of `w(t)` across all modes `n : N`. -/
noncomputable def escapingH2Sq (t : ℝ) : ℝ :=
  ∑' n : ℕ, (escapingOmega n) ^ 4 * (escapingMode t n) ^ 2

private theorem escapingOmega_pos (n : ℕ) : 0 < escapingOmega n := by
  unfold escapingOmega
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  positivity

private theorem escapingRad_pos (n : ℕ) : 0 < escapingRad n := by
  unfold escapingRad
  positivity

private theorem escapingTent_nonneg (n : ℕ) (t : ℝ) : 0 ≤ escapingTent n t :=
  le_max_left _ _

private theorem escapingTent_le_one (n : ℕ) (t : ℝ) : escapingTent n t ≤ 1 := by
  unfold escapingTent
  refine max_le (by norm_num) ?_
  have hdiv : 0 ≤ |t - escapingMid n| / escapingRad n :=
    div_nonneg (abs_nonneg _) (le_of_lt (escapingRad_pos n))
  linarith

private theorem escapingTent_at_mid (n : ℕ) : escapingTent n (escapingMid n) = 1 := by
  unfold escapingTent
  simp

private theorem escapingTent_pos_iff (n : ℕ) (t : ℝ) :
    0 < escapingTent n t ↔
      1 - ((2 : ℝ) ^ n)⁻¹ < t ∧ t < 1 - ((2 : ℝ) ^ (n + 1))⁻¹ := by
  unfold escapingTent escapingMid escapingRad
  have hr : 0 < ((2 : ℝ) ^ (n + 2))⁻¹ := by positivity
  have h4 : 4 * ((2 : ℝ) ^ (n + 2))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
    rw [show n + 2 = n + 1 + 1 by omega, pow_succ, pow_succ]
    field_simp
    ring
  have h2 : 2 * ((2 : ℝ) ^ (n + 2))⁻¹ = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    field_simp
  rw [lt_max_iff]
  simp only [lt_self_iff_false, false_or, sub_pos, div_lt_one hr, abs_lt]
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    constructor <;> linarith

private theorem escapingTent_disjoint {n m : ℕ} {t : ℝ}
    (hn : 0 < escapingTent n t) (hm : 0 < escapingTent m t) : n = m := by
  rw [escapingTent_pos_iff] at hn hm
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : n + 1 ≤ m := hlt
    have hpow : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m := by
      exact pow_le_pow_right₀ (by norm_num) hle
    have hinv : ((2 : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ :=
      inv_anti₀ (by positivity) hpow
    linarith
  · have hle : m + 1 ≤ n := hgt
    have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n := by
      exact pow_le_pow_right₀ (by norm_num) hle
    have hinv : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ (m + 1))⁻¹ :=
      inv_anti₀ (by positivity) hpow
    linarith

private theorem escapingTent_eq_zero_of_other_pos {n m : ℕ} {t : ℝ}
    (hn : 0 < escapingTent n t) (hne : m ≠ n) : escapingTent m t = 0 := by
  have hnn := escapingTent_nonneg m t
  by_contra hnz
  have hm : 0 < escapingTent m t := lt_of_le_of_ne hnn (Ne.symm hnz)
  exact hne (escapingTent_disjoint hm hn)

private theorem escapingTent_at_one (n : ℕ) : escapingTent n 1 = 0 := by
  have hnn := escapingTent_nonneg n 1
  by_contra hnz
  have hpos : 0 < escapingTent n 1 := lt_of_le_of_ne hnn (Ne.symm hnz)
  rw [escapingTent_pos_iff] at hpos
  have hinv : (0 : ℝ) < ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
  linarith

private theorem escapingMode_at_one (n : ℕ) : escapingMode 1 n = 0 := by
  simp [escapingMode, escapingTent_at_one]

private theorem escapingH2Sq_at_single {n : ℕ} {t : ℝ} (hn : 0 < escapingTent n t) :
    escapingH2Sq t = (escapingTent n t) ^ 2 := by
  unfold escapingH2Sq
  rw [tsum_eq_single n]
  · unfold escapingMode
    have hw : escapingOmega n ≠ 0 := (escapingOmega_pos n).ne'
    field_simp
  · intro m hne
    simp [escapingMode, escapingTent_eq_zero_of_other_pos hn hne]

private theorem escapingL2Sq_at_single {n : ℕ} {t : ℝ} (hn : 0 < escapingTent n t) :
    escapingL2Sq t = (escapingTent n t) ^ 2 * (escapingOmega n)⁻¹ ^ 4 := by
  unfold escapingL2Sq
  rw [tsum_eq_single n]
  · unfold escapingMode
    ring
  · intro m hne
    simp [escapingMode, escapingTent_eq_zero_of_other_pos hn hne]

private theorem escapingL2Sq_of_all_zero {t : ℝ} (hz : ∀ n, escapingTent n t = 0) :
    escapingL2Sq t = 0 := by
  unfold escapingL2Sq
  simp [escapingMode, hz]

private theorem escapingH2Sq_of_all_zero {t : ℝ} (hz : ∀ n, escapingTent n t = 0) :
    escapingH2Sq t = 0 := by
  unfold escapingH2Sq
  simp [escapingMode, hz]

private theorem nat_add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

/-- Refutation 2 of H1 (time-dependent escaping-mode field): the explicit field `w(t)`
(`escapingMode t n`) is identically `0` at `t = 1`, has uniformly bounded `H^2` norm
`||w(t)||_{H^2}^2 <= 1` for EVERY `t : R`, is continuous in `L^2` at EVERY `t0 : R`
(in particular on the full interval `[0, 1]`), yet fails `H^2` continuity at `t = 1`
(`||w(t) - w(1)||_{H^2}^2 = 1` arbitrarily close to `t = 1`), proving
`L^infty_t H^2 \cap C_t L^2` does NOT imply `C_t H^2`. -/
theorem escaping_field_refutes_h2_continuity_from_l2 :
    (∀ t : ℝ, escapingH2Sq t ≤ 1)
    ∧ (∀ t0 : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t - t0| < δ →
        ∑' n : ℕ, (escapingMode t n - escapingMode t0 n) ^ 2 < ε)
    ∧ (∀ δ : ℝ, 0 < δ → ∃ t : ℝ, |t - 1| < δ ∧ t < 1 ∧
        ∑' n : ℕ, (escapingOmega n) ^ 4 * (escapingMode t n - escapingMode 1 n) ^ 2 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    by_cases hex : ∃ n : ℕ, 0 < escapingTent n t
    · rcases hex with ⟨n, hn⟩
      rw [escapingH2Sq_at_single hn]
      have hnn := escapingTent_nonneg n t
      have hle := escapingTent_le_one n t
      nlinarith
    · push Not at hex
      have hz : ∀ n, escapingTent n t = 0 := fun n =>
        le_antisymm (hex n) (escapingTent_nonneg n t)
      rw [escapingH2Sq_of_all_zero hz]
      norm_num
  · intro t0 ε hε
    rcases lt_trichotomy t0 1 with ht0_lt | rfl | ht0_gt
    · -- Case `t0 < 1`: locally near `t0`, only finitely many tents `< K` can be nonzero.
      set δ0 : ℝ := (1 - t0) / 2
      have hδ0 : 0 < δ0 := by dsimp only [δ0]; linarith
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ0)
      have hpowK : 1 / δ0 < (2 : ℝ) ^ K :=
        lt_of_lt_of_le hK (le_trans (by linarith : (K : ℝ) ≤ (K : ℝ) + 1) (nat_add_one_le_two_pow K))
      have hinvK : ((2 : ℝ) ^ K)⁻¹ < δ0 := by
        rw [one_div] at hpowK
        have h := inv_strictAnti₀ (inv_pos.mpr hδ0) hpowK
        simpa [inv_inv] using h
      have hzero_ge : ∀ t : ℝ, t < t0 + δ0 → ∀ n : ℕ, K ≤ n → escapingMode t n = 0 := by
        intro t ht n hn
        have htent0 : escapingTent n t = 0 := by
          have hnn := escapingTent_nonneg n t
          by_contra hnz
          have hpos : 0 < escapingTent n t := lt_of_le_of_ne hnn (Ne.symm hnz)
          have hlo := ((escapingTent_pos_iff n t).mp hpos).1
          have hpow_le : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
          have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ K)⁻¹ := inv_anti₀ (by positivity) hpow_le
          dsimp only [δ0] at ht hinvK
          linarith
        simp [escapingMode, htent0]
      let F : ℝ → ℝ := fun t =>
        ∑ n ∈ Finset.range K, (escapingMode t n - escapingMode t0 n) ^ 2
      have hF_cont : Continuous F := by
        unfold F escapingMode escapingTent
        fun_prop
      have hF0 : F t0 = 0 := by
        simp [F]
      obtain ⟨δ1, hδ1, hball⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt ε hε
      refine ⟨min δ0 δ1, lt_min hδ0 hδ1, ?_⟩
      intro t ht
      have ht0_lt_bound : t < t0 + δ0 := by
        have := (abs_lt.mp (lt_of_lt_of_le ht (min_le_left _ _))).2
        linarith
      have ht_fin : (∑' n : ℕ, (escapingMode t n - escapingMode t0 n) ^ 2) = F t := by
        rw [tsum_eq_sum (s := Finset.range K)]
        intro n hn
        have hKn : K ≤ n := by
          simpa [Finset.mem_range] using hn
        rw [hzero_ge t ht0_lt_bound n hKn, hzero_ge t0 (by linarith) n hKn]
        norm_num
      rw [ht_fin]
      have hdist : dist t t0 < δ1 := by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le ht (min_le_right _ _)
      have hFlt := hball hdist
      rw [hF0, Real.dist_eq, sub_zero] at hFlt
      exact lt_of_le_of_lt (le_abs_self (F t)) hFlt
    · -- Case `t0 = 1`: uniform tail decay in `L^2`.
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨((2 : ℝ) ^ N)⁻¹, by positivity, ?_⟩
      intro t ht
      have heq : (∑' n : ℕ, (escapingMode t n - escapingMode 1 n) ^ 2) = escapingL2Sq t := by
        simp [escapingL2Sq, escapingMode_at_one]
      rw [heq]
      by_cases hex : ∃ n : ℕ, 0 < escapingTent n t
      · rcases hex with ⟨n, hn⟩
        rw [escapingL2Sq_at_single hn]
        have hpos := (escapingTent_pos_iff n t).mp hn
        have ht_lo : 1 - ((2 : ℝ) ^ N)⁻¹ < t := by
          have h1 := (abs_lt.mp ht).1
          linarith
        have hinv_lt : ((2 : ℝ) ^ (n + 1))⁻¹ < ((2 : ℝ) ^ N)⁻¹ := by linarith [hpos.2]
        have hpow_lt : (2 : ℝ) ^ N < (2 : ℝ) ^ (n + 1) := by
          by_contra hle
          push Not at hle
          have := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1)) hle
          linarith
        have hN_le : N ≤ n := by
          by_contra hlt
          push Not at hlt
          have hle : n + 1 ≤ N := hlt
          have : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hle
          linarith
        have htent_sq : (escapingTent n t) ^ 2 ≤ 1 := by
          have hnn := escapingTent_nonneg n t
          have hle := escapingTent_le_one n t
          nlinarith
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hn1_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have homega_gt : (n : ℝ) + 1 < escapingOmega n := by
          unfold escapingOmega; nlinarith
        have hinv_omega : (escapingOmega n)⁻¹ < ((n : ℝ) + 1)⁻¹ :=
          inv_strictAnti₀ (by positivity) homega_gt
        have hinv_le_one : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ hn1_ge
        have hpow4_le : (escapingOmega n)⁻¹ ^ 4 < ((n : ℝ) + 1)⁻¹ := by
          have hpos_o : 0 < (escapingOmega n)⁻¹ := inv_pos.mpr (escapingOmega_pos n)
          have hpow4 : (escapingOmega n)⁻¹ ^ 4 < ((n : ℝ) + 1)⁻¹ ^ 4 := by gcongr
          have h1 : ((n : ℝ) + 1)⁻¹ ^ 4 ≤ ((n : ℝ) + 1)⁻¹ := by
            have hp : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
            have hsq : ((n : ℝ) + 1)⁻¹ ^ 2 ≤ ((n : ℝ) + 1)⁻¹ := by nlinarith
            have hcb : ((n : ℝ) + 1)⁻¹ ^ 3 ≤ ((n : ℝ) + 1)⁻¹ := by nlinarith
            nlinarith
          linarith
        have hN_lt_n1 : (N : ℝ) < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN_le
          linarith
        have hrecip : ((n : ℝ) + 1)⁻¹ < ε := by
          have h1 : 1 / ε < (n : ℝ) + 1 := lt_trans hN hN_lt_n1
          rw [one_div] at h1
          have h2 := inv_strictAnti₀ (inv_pos.mpr hε) h1
          simpa [inv_inv] using h2
        have hstep : (escapingTent n t) ^ 2 * (escapingOmega n)⁻¹ ^ 4 ≤ (escapingOmega n)⁻¹ ^ 4 :=
          mul_le_of_le_one_left (by positivity) htent_sq
        linarith
      · push Not at hex
        have hz : ∀ n, escapingTent n t = 0 := fun n =>
          le_antisymm (hex n) (escapingTent_nonneg n t)
        rw [escapingL2Sq_of_all_zero hz]
        exact hε
    · -- Case `t0 > 1`: `w(t) = 0` identically on `(1, +infty)`.
      refine ⟨t0 - 1, by linarith, ?_⟩
      intro t ht
      have ht_gt : 1 < t := by
        have := (abs_lt.mp ht).1
        linarith
      have hzero_gt : ∀ s : ℝ, 1 < s → ∀ n : ℕ, escapingMode s n = 0 := by
        intro s hs n
        have htent0 : escapingTent n s = 0 := by
          have hnn := escapingTent_nonneg n s
          by_contra hnz
          have hpos : 0 < escapingTent n s := lt_of_le_of_ne hnn (Ne.symm hnz)
          have hhi := ((escapingTent_pos_iff n s).mp hpos).2
          have hinv : (0 : ℝ) < ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
          linarith
        simp [escapingMode, htent0]
      simp [hzero_gt t ht_gt, hzero_gt t0 ht0_gt, hε]
  · intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨escapingMid N, ?_, ?_, ?_⟩
    · have hmid_pos : 0 < escapingTent N (escapingMid N) := by
        rw [escapingTent_at_mid]; norm_num
      have hb := (escapingTent_pos_iff N (escapingMid N)).mp hmid_pos
      have hpow_ge : (N : ℝ) + 1 ≤ (2 : ℝ) ^ N := nat_add_one_le_two_pow N
      have hinv_le : ((2 : ℝ) ^ N)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) hpow_ge
      have hN1_gt : 1 / δ < (N : ℝ) + 1 := by linarith
      have hinv_lt : ((N : ℝ) + 1)⁻¹ < δ := by
        rw [one_div] at hN1_gt
        have := inv_strictAnti₀ (inv_pos.mpr hδ) hN1_gt
        simpa [inv_inv] using this
      have hlt_one : escapingMid N < 1 := by
        have hrad := escapingRad_pos N
        unfold escapingMid; linarith
      rw [abs_lt]
      constructor <;> linarith
    · have hrad := escapingRad_pos N
      unfold escapingMid; linarith
    · have heq :
          (∑' n : ℕ, (escapingOmega n) ^ 4 * (escapingMode (escapingMid N) n - escapingMode 1 n) ^ 2) =
            escapingH2Sq (escapingMid N) := by
        simp [escapingH2Sq, escapingMode_at_one]
      rw [heq]
      have hmid_pos : 0 < escapingTent N (escapingMid N) := by
        rw [escapingTent_at_mid]; norm_num
      rw [escapingH2Sq_at_single hmid_pos, escapingTent_at_mid]
      norm_num

end EscapingModeField

/-- Positive bridge 2 for H1: exact Young-dissipation step for the asymmetric Galerkin
difference identity. Spending `nu / 2 * d` twice (half of `2 nu * d`) leaves exactly
`nu * d` on the left-hand side. -/
theorem galerkin_cauchy_young_dissipation {nu u_inf f e d : ℝ}
    (hnu : 0 < nu) (he : 0 ≤ e) (hd : 0 ≤ d) :
    2 * (u_inf * Real.sqrt e * Real.sqrt d + f * Real.sqrt d) ≤
      nu * d + (2 / nu) * u_inf ^ 2 * e + (2 / nu) * f ^ 2 := by
  have hsq1 : 0 ≤ (Real.sqrt (nu / 2) * Real.sqrt d - Real.sqrt (2 / nu) * (u_inf * Real.sqrt e)) ^ 2 :=
    sq_nonneg _
  have hsq2 : 0 ≤ (Real.sqrt (nu / 2) * Real.sqrt d - Real.sqrt (2 / nu) * f) ^ 2 :=
    sq_nonneg _
  have hnu2_nn : 0 ≤ nu / 2 := by positivity
  have h2nu_nn : 0 ≤ 2 / nu := by positivity
  have hprod : Real.sqrt (nu / 2) * Real.sqrt (2 / nu) = 1 := by
    rw [← Real.sqrt_mul hnu2_nn]
    have h1 : nu / 2 * (2 / nu) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  have h1 : 2 * (u_inf * Real.sqrt e * Real.sqrt d) ≤
      (nu / 2) * d + (2 / nu) * u_inf ^ 2 * e := by
    have hexp :
        (Real.sqrt (nu / 2) * Real.sqrt d - Real.sqrt (2 / nu) * (u_inf * Real.sqrt e)) ^ 2 =
          (Real.sqrt (nu / 2)) ^ 2 * (Real.sqrt d) ^ 2
            - 2 * (Real.sqrt (nu / 2) * Real.sqrt (2 / nu)) * (u_inf * Real.sqrt e * Real.sqrt d)
            + (Real.sqrt (2 / nu)) ^ 2 * (u_inf ^ 2 * (Real.sqrt e) ^ 2) := by ring
    rw [hexp, Real.sq_sqrt hnu2_nn, Real.sq_sqrt hd, Real.sq_sqrt h2nu_nn, Real.sq_sqrt he,
      hprod] at hsq1
    linarith
  have h2 : 2 * (f * Real.sqrt d) ≤ (nu / 2) * d + (2 / nu) * f ^ 2 := by
    have hexp :
        (Real.sqrt (nu / 2) * Real.sqrt d - Real.sqrt (2 / nu) * f) ^ 2 =
          (Real.sqrt (nu / 2)) ^ 2 * (Real.sqrt d) ^ 2
            - 2 * (Real.sqrt (nu / 2) * Real.sqrt (2 / nu)) * (f * Real.sqrt d)
            + (Real.sqrt (2 / nu)) ^ 2 * f ^ 2 := by ring
    rw [hexp, Real.sq_sqrt hnu2_nn, Real.sq_sqrt hd, Real.sq_sqrt h2nu_nn, hprod] at hsq2
    linarith
  linarith

/-! ## H2: Sharpness of Trace `s = 3/2` & Classical `s = 7/2` vs. Positive `s > 1/2` Trace -/

/-- Elementary telescoping bound `sum_{j=1}^M 1 / j^2 <= 2` for every `M : N`. -/
theorem inv_sq_partial_sum_le_two (M : ℕ) :
    ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  induction M with
  | zero => simp
  | succ m _ =>
    cases m with
    | zero =>
      simp
    | succ k =>
      have htele : ∀ n : ℕ,
          ∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤
            2 - (1 : ℝ) / ((n : ℝ) + 1) := by
        intro n
        induction n with
        | zero =>
          simp
          norm_num
        | succ r ihr =>
          rw [Finset.sum_range_succ]
          have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
          have hstep : (1 : ℝ) / ((r : ℝ) + 2) ^ 2 ≤
              (1 : ℝ) / ((r : ℝ) + 1) - (1 : ℝ) / ((r : ℝ) + 2) := by
            have hdiff : (1 : ℝ) / ((r : ℝ) + 1) - (1 : ℝ) / ((r : ℝ) + 2) =
                1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
              field_simp
              ring
            rw [hdiff]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          have hr_eq : ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 := by push_cast; ring
          rw [hr_eq]
          linarith
      have hbound := htele (k + 1)
      have hpos : (0 : ℝ) ≤ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by positivity
      linarith

section SobolevEndpointWitnesses

/-- Amplitude `c_j = 1 / ((j + 1) * 2^{2(j + 1)})` for the `j`-th dyadic block of the
1D solenoidal shear witness (`H^{3/2}` tangential trace sharpness). -/
noncomputable def shearAmp (j : ℕ) : ℝ :=
  1 / (((j : ℝ) + 1) * (2 : ℝ) ^ (2 * (j + 1)))

/-- Complex Fourier amplitude `w_hat(+-n, 0, 0) = (0, -+ i c_j / 2, 0)` for the real
1D solenoidal shear `u = (0, u_2(x_1), 0)` (`sgn = false` -> `+n`, `sgn = true` -> `-n`). -/
noncomputable def shearModeHat (j : ℕ) (sgn : Bool) : ℂ × ℂ × ℂ :=
  if sgn then (0, Complex.I * ((shearAmp j / 2 : ℝ) : ℂ), 0)
  else (0, -Complex.I * ((shearAmp j / 2 : ℝ) : ℂ), 0)

/-- Physical-space velocity component `u_2(x_1) = sum_{j < M} sum_{n in [2^j, 2^{j+1})} c_j sin(2 pi n x_1)`
of the explicit `M`-block 1D real solenoidal shear `u(x) = (0, u_2(x_1), 0)`. -/
noncomputable def shearU2 (M : ℕ) (x1 : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)),
    shearAmp j * Real.sin (2 * Real.pi * (n : ℝ) * x1)

/-- Exact unnormalized `H^{3/2}` squared Fourier norm `sum_k |k|^3 |w_hat(k)|^2` of the
`M`-block 1D solenoidal shear (`sum` over both `+n` and `-n`). -/
noncomputable def shearH32NormSq (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)),
    ((n : ℝ) ^ 3) * (shearAmp j ^ 2 / 2)

/-- Exact tangential derivative coefficient `(1 / (2 pi)) * du_2/dx_1(0)` of `shearU2 M`. -/
noncomputable def shearDerivAtZeroCoeff (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)),
    (n : ℝ) * shearAmp j

/-- Refutation 1 of H2 (sharpness at `s = 3/2` for tangential viscous shear-stress trace):
for the explicit `M`-block 1D real solenoidal shear `u(x) = (0, shearU2 M x_1, 0)` with
Fourier modes `shearModeHat`:
1. Every mode `k = (+-n, 0, 0)` is strictly solenoidal (`k . w_hat(k) = 0`) and Hermitian
   (`w_hat(-k) = conj(w_hat(k))`), while `u_1 = 0` gives zero normal-normal stress.
2. Its exact `H^{3/2}` squared Fourier norm `shearH32NormSq M` is uniformly `<= 1` for all `M`.
3. `HasDerivAt (shearU2 M) (2 * pi * shearDerivAtZeroCoeff M) 0`, and
   `(1/4) H_M <= shearDerivAtZeroCoeff M` (diverging harmonic series as `M -> infty`). -/
theorem dyadic_shear_h32_trace_sharpness (M : ℕ) :
    (∀ (j n : ℕ) (sgn : Bool),
      let k1 : ℂ := if sgn then -(n : ℂ) else (n : ℂ)
      let w := shearModeHat j sgn
      k1 * w.1 + 0 * w.2.1 + 0 * w.2.2 = 0 ∧
      shearModeHat j (!sgn) =
        (starRingEnd ℂ w.1, starRingEnd ℂ w.2.1, starRingEnd ℂ w.2.2)) ∧
    (shearH32NormSq M ≤ 1) ∧
    HasDerivAt (shearU2 M) (2 * Real.pi * shearDerivAtZeroCoeff M) 0 ∧
    ((1 / 4 : ℝ) * ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 1) ≤ shearDerivAtZeroCoeff M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j n sgn
    cases sgn <;>
      simp [shearModeHat, Complex.conj_ofReal, map_ofNat]
  · have hblock : ∀ j ∈ Finset.range M,
        (∑ n ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)),
          ((n : ℝ) ^ 3) * (shearAmp j ^ 2 / 2)) ≤
          ((2 : ℝ) ^ j) * ((2 : ℝ) ^ (j + 1)) ^ 3 * (shearAmp j) ^ 2 := by
      intro j _
      have hterm : ∀ n ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)),
          ((n : ℝ) ^ 3) * (shearAmp j ^ 2 / 2) ≤ ((2 : ℝ) ^ (j + 1)) ^ 3 * (shearAmp j) ^ 2 := by
        intro n hn
        have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
          have : n < 2 ^ (j + 1) := (Finset.mem_Ico.mp hn).2
          exact_mod_cast le_of_lt this
        have hn3 : (n : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (j + 1)) ^ 3 := by gcongr
        have ha2 : 0 ≤ (shearAmp j) ^ 2 := sq_nonneg _
        have hhalf : (shearAmp j) ^ 2 / 2 ≤ (shearAmp j) ^ 2 := by linarith
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity) 3]
      have hsum := Finset.sum_le_sum hterm
      have hcard : (Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1))).card = 2 ^ j := by
        rw [Nat.card_Ico, pow_succ]
        omega
      simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
      linarith
    have hsum_le : shearH32NormSq M ≤
        ∑ j ∈ Finset.range M,
          ((2 : ℝ) ^ j) * ((2 : ℝ) ^ (j + 1)) ^ 3 * (shearAmp j) ^ 2 :=
      Finset.sum_le_sum hblock
    have hsimp : ∀ j ∈ Finset.range M,
        ((2 : ℝ) ^ j) * ((2 : ℝ) ^ (j + 1)) ^ 3 * (shearAmp j) ^ 2 =
          (1 / 2 : ℝ) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
      intro j _
      unfold shearAmp
      have h2ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      have hjne : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hp1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
      have hp2 : (2 : ℝ) ^ (2 * (j + 1)) = 4 * ((2 : ℝ) ^ j) ^ 2 := by
        rw [show 2 * (j + 1) = (j + 1) + (j + 1) by omega, pow_add, hp1]; ring
      rw [hp1, hp2]
      field_simp
      ring
    rw [Finset.sum_congr rfl hsimp, ← Finset.mul_sum] at hsum_le
    have hle := inv_sq_partial_sum_le_two M
    linarith
  · have houter : HasDerivAt (shearU2 M)
        (∑ j ∈ Finset.range M, ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)),
          shearAmp j * (2 * Real.pi * (n : ℝ))) 0 := by
      unfold shearU2
      refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun n _ => ?_
      have hlin : HasDerivAt (fun x1 : ℝ => 2 * Real.pi * (n : ℝ) * x1)
          (2 * Real.pi * (n : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi * (n : ℝ))
      have hsin := (Real.hasDerivAt_sin (2 * Real.pi * (n : ℝ) * 0)).comp (0 : ℝ) hlin
      have hmul := hsin.const_mul (shearAmp j)
      refine hmul.congr_deriv ?_
      simp [mul_zero, Real.cos_zero]
    refine houter.congr_deriv ?_
    unfold shearDerivAtZeroCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  · have hblock : ∀ j ∈ Finset.range M,
        (1 / 4 : ℝ) * ((1 : ℝ) / ((j : ℝ) + 1)) ≤
          ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)), (n : ℝ) * shearAmp j := by
      intro j _
      have ha_nn : 0 ≤ shearAmp j := by unfold shearAmp; positivity
      have hterm : ∀ n ∈ Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1)),
          ((2 : ℝ) ^ j) * shearAmp j ≤ (n : ℝ) * shearAmp j := by
        intro n hn
        have hn_ge : (2 : ℝ) ^ j ≤ (n : ℝ) := by
          exact_mod_cast (Finset.mem_Ico.mp hn).1
        exact mul_le_mul_of_nonneg_right hn_ge ha_nn
      have hsum := Finset.sum_le_sum hterm
      have hcard : (Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1))).card = 2 ^ j := by
        rw [Nat.card_Ico, pow_succ]
        omega
      simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
      have heq : ((2 : ℝ) ^ j) * (((2 : ℝ) ^ j) * shearAmp j) =
          (1 / 4 : ℝ) * ((1 : ℝ) / ((j : ℝ) + 1)) := by
        unfold shearAmp
        have h2ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
        have hjne : ((j : ℝ) + 1) ≠ 0 := by positivity
        have hp1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
        have hp2 : (2 : ℝ) ^ (2 * (j + 1)) = 4 * ((2 : ℝ) ^ j) ^ 2 := by
          rw [show 2 * (j + 1) = (j + 1) + (j + 1) by omega, pow_add, hp1]; ring
        rw [hp2]
        field_simp
      linarith
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hblock

/-- On the 3D dyadic cube `[0, B]^3`, `(|k|^2)^7 <= (47 * B^7)^2`, justifying `47 * B^7` as a
strict upper bound for the `H^{7/2}` per-mode weight `|k|^7` (`3^7 = 2187 < 2209 = 47^2`). -/
theorem cube_h72_mode_weight_cap {k1 k2 k3 B : ℝ}
    (hk1 : 0 ≤ k1) (hk1' : k1 ≤ B) (hk2 : 0 ≤ k2) (hk2' : k2 ≤ B)
    (hk3 : 0 ≤ k3) (hk3' : k3 ≤ B) :
    (k1 ^ 2 + k2 ^ 2 + k3 ^ 2) ^ 7 ≤ (47 * B ^ 7) ^ 2 := by
  have hB : 0 ≤ B := le_trans hk1 hk1'
  have hsum : k1 ^ 2 + k2 ^ 2 + k3 ^ 2 ≤ 3 * B ^ 2 := by nlinarith
  have hpow : (k1 ^ 2 + k2 ^ 2 + k3 ^ 2) ^ 7 ≤ (3 * B ^ 2) ^ 7 := by gcongr
  have h37 : (3 : ℝ) ^ 7 ≤ 47 ^ 2 := by norm_num
  calc
    (k1 ^ 2 + k2 ^ 2 + k3 ^ 2) ^ 7 ≤ (3 * B ^ 2) ^ 7 := hpow
    _ = 3 ^ 7 * (B ^ 7) ^ 2 := by ring
    _ ≤ 47 ^ 2 * (B ^ 7) ^ 2 := mul_le_mul_of_nonneg_right h37 (sq_nonneg _)
    _ = (47 * B ^ 7) ^ 2 := by ring

/-- Dyadic cube index set `Q_j = [2^j, 2^{j+1})^3` in `N^3` (`card Q_j = 2^{3j}`). -/
def dyadicCube (j : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.Ico (2 ^ j) (2 ^ (j + 1)) ×ˢ
    (Finset.Ico (2 ^ j) (2 ^ (j + 1)) ×ˢ Finset.Ico (2 ^ j) (2 ^ (j + 1)))

/-- Amplitude `c_j = 1 / ((j + 1) * 2^{5(j + 1)})` for the `j`-th dyadic cube block of the
3D real solenoidal `H^{7/2}` sharpness witness. -/
noncomputable def coneAmp (j : ℕ) : ℝ :=
  1 / (((j : ℝ) + 1) * (2 : ℝ) ^ (5 * (j + 1)))

/-- Real solenoidal Fourier amplitude `w_hat(+-k) = (c_j / 2) * (k_2 / 2^{j+1}, -k_1 / 2^{j+1}, 0)`
for mode `k = (k_1, k_2, k_3) in Q_j`. Purely real, hence automatically Hermitian (`w_hat(-k) = w_hat(k)`). -/
noncomputable def coneModeHat (j : ℕ) (k : ℕ × ℕ × ℕ) : ℝ × ℝ × ℝ :=
  let s : ℝ := coneAmp j / (2 * (2 : ℝ) ^ (j + 1))
  (s * (k.2.1 : ℝ), -s * (k.1 : ℝ), 0)

/-- Exact first velocity component `u_1(x_1, 0, 0) = sum_{j < M} sum_{k in Q_j} c_j * (k_2 / 2^{j+1}) * cos(2 pi k_1 x_1)`
along the `x_1`-axis for the explicit 3D real solenoidal dyadic-cube Fourier field. -/
noncomputable def coneU1Axis (M : ℕ) (x1 : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, ∑ k ∈ dyadicCube j,
    coneAmp j * ((k.2.1 : ℝ) / (2 : ℝ) ^ (j + 1)) * Real.cos (2 * Real.pi * (k.1 : ℝ) * x1)

/-- Exact first derivative `du_1/dx_1(x_1, 0, 0)` of `coneU1Axis M`. -/
noncomputable def coneU1AxisDeriv (M : ℕ) (x1 : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, ∑ k ∈ dyadicCube j,
    -(2 * Real.pi * (k.1 : ℝ)) * coneAmp j * ((k.2.1 : ℝ) / (2 : ℝ) ^ (j + 1)) *
      Real.sin (2 * Real.pi * (k.1 : ℝ) * x1)

/-- Exact unnormalized `H^{7/2}` squared Fourier norm `sum_k |k|^7 |w_hat(k)|^2` of the
`M`-block 3D solenoidal dyadic-cube field (summing over both `+k` and `-k`). -/
noncomputable def coneH72NormSq (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, ∑ k ∈ dyadicCube j,
    let w := coneModeHat j k
    let ksq : ℝ := (k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2
    Real.sqrt (ksq ^ 7) * (2 * (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2))

/-- Exact negative second-derivative coefficient `-(1 / (2 pi)^2) * d^2 u_1/dx_1^2(0, 0, 0)`. -/
noncomputable def coneSecondDerivCoeff (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, ∑ k ∈ dyadicCube j,
    (k.1 : ℝ) ^ 2 * ((k.2.1 : ℝ) / (2 : ℝ) ^ (j + 1)) * coneAmp j

/-- Refutation 2 of H2 (sharpness at `s = 7/2` for pointwise `C^2_x` classical PDE):
for the explicit 3D real solenoidal Hermitian Fourier field on `Q_j = [2^j, 2^{j+1})^3`
with amplitudes `coneModeHat`:
1. Every mode `+-k` is strictly divergence-free (`k . w_hat(+-k) = 0`) and real Hermitian.
2. Its exact `H^{7/2}` squared Fourier norm `coneH72NormSq M` is uniformly `<= 47 / 4` for all `M`.
3. `HasDerivAt (coneU1Axis M) (coneU1AxisDeriv M x1) x1` everywhere and
   `HasDerivAt (coneU1AxisDeriv M) (-(2 * pi)^2 * coneSecondDerivCoeff M) 0`, with
   `(1/64) H_M <= coneSecondDerivCoeff M` (diverging harmonic series as `M -> infty`). -/
theorem dyadic_cone_h72_classical_sharpness (M : ℕ) :
    (∀ (j : ℕ) (k : ℕ × ℕ × ℕ),
      let w := coneModeHat j k
      (k.1 : ℝ) * w.1 + (k.2.1 : ℝ) * w.2.1 + (k.2.2 : ℝ) * w.2.2 = 0) ∧
    (coneH72NormSq M ≤ 47 / 4) ∧
    (∀ x1 : ℝ, HasDerivAt (coneU1Axis M) (coneU1AxisDeriv M x1) x1) ∧
    HasDerivAt (coneU1AxisDeriv M) (-((2 * Real.pi) ^ 2) * coneSecondDerivCoeff M) 0 ∧
    ((1 / 64 : ℝ) * ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 1) ≤ coneSecondDerivCoeff M) := by
  have hcard_cube : ∀ j : ℕ, (dyadicCube j).card = 2 ^ (3 * j) := by
    intro j
    unfold dyadicCube
    have h1 : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card = 2 ^ j := by
      rw [Nat.card_Ico, pow_succ]; omega
    rw [Finset.card_product, Finset.card_product, h1]
    rw [show 3 * j = j + (j + j) by omega, pow_add, pow_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j k
    unfold coneModeHat
    dsimp only
    ring
  · have hblock : ∀ j ∈ Finset.range M,
        (∑ k ∈ dyadicCube j,
          let w := coneModeHat j k
          let ksq : ℝ := (k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2
          Real.sqrt (ksq ^ 7) * (2 * (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2))) ≤
        ((2 : ℝ) ^ (3 * j)) * (47 * ((2 : ℝ) ^ (j + 1)) ^ 7) * (coneAmp j) ^ 2 := by
      intro j _
      have hterm : ∀ k ∈ dyadicCube j,
          (let w := coneModeHat j k
           let ksq : ℝ := (k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2
           Real.sqrt (ksq ^ 7) * (2 * (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2))) ≤
          (47 * ((2 : ℝ) ^ (j + 1)) ^ 7) * (coneAmp j) ^ 2 := by
        intro k hk
        dsimp only
        unfold dyadicCube at hk
        rcases Finset.mem_product.mp hk with ⟨hk1m, hk23m⟩
        rcases Finset.mem_product.mp hk23m with ⟨hk2m, hk3m⟩
        have hk1_le : (k.1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast le_of_lt (Finset.mem_Ico.mp hk1m).2
        have hk2_le : (k.2.1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast le_of_lt (Finset.mem_Ico.mp hk2m).2
        have hk3_le : (k.2.2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast le_of_lt (Finset.mem_Ico.mp hk3m).2
        have hcap := cube_h72_mode_weight_cap (by positivity) hk1_le
          (by positivity) hk2_le (by positivity) hk3_le
        have hsqrt_le : Real.sqrt (((k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2) ^ 7) ≤
            47 * ((2 : ℝ) ^ (j + 1)) ^ 7 := by
          have hnn : 0 ≤ 47 * ((2 : ℝ) ^ (j + 1)) ^ 7 := by positivity
          rw [Real.sqrt_le_iff]
          exact ⟨hnn, hcap⟩
        have hw_le : 2 * ((coneModeHat j k).1 ^ 2 + (coneModeHat j k).2.1 ^ 2 +
            (coneModeHat j k).2.2 ^ 2) ≤ (coneAmp j) ^ 2 := by
          unfold coneModeHat
          dsimp only
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
          have h2ne : (2 : ℝ) ^ (j + 1) ≠ 0 := h2pos.ne'
          have hrew :
              2 * ((coneAmp j / (2 * (2 : ℝ) ^ (j + 1)) * (k.2.1 : ℝ)) ^ 2 +
                (-(coneAmp j / (2 * (2 : ℝ) ^ (j + 1))) * (k.1 : ℝ)) ^ 2 + 0 ^ 2) =
              (coneAmp j) ^ 2 * (((k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2) / (2 * ((2 : ℝ) ^ (j + 1)) ^ 2)) := by
            field_simp [h2ne]
            ring
          rw [hrew]
          have hfrac : ((k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2) / (2 * ((2 : ℝ) ^ (j + 1)) ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have h1sq : (k.1 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 := by nlinarith
            have h2sq : (k.2.1 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 := by nlinarith
            linarith
          have ha2 : 0 ≤ (coneAmp j) ^ 2 := sq_nonneg _
          nlinarith
        have hsqrt_nn : 0 ≤ Real.sqrt (((k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2) ^ 7) :=
          Real.sqrt_nonneg _
        have hw_nn : 0 ≤ 2 * ((coneModeHat j k).1 ^ 2 + (coneModeHat j k).2.1 ^ 2 +
            (coneModeHat j k).2.2 ^ 2) := by positivity
        calc
          Real.sqrt (((k.1 : ℝ) ^ 2 + (k.2.1 : ℝ) ^ 2 + (k.2.2 : ℝ) ^ 2) ^ 7) *
              (2 * ((coneModeHat j k).1 ^ 2 + (coneModeHat j k).2.1 ^ 2 + (coneModeHat j k).2.2 ^ 2))
            ≤ (47 * ((2 : ℝ) ^ (j + 1)) ^ 7) *
              (2 * ((coneModeHat j k).1 ^ 2 + (coneModeHat j k).2.1 ^ 2 + (coneModeHat j k).2.2 ^ 2)) :=
              mul_le_mul_of_nonneg_right hsqrt_le hw_nn
          _ ≤ (47 * ((2 : ℝ) ^ (j + 1)) ^ 7) * (coneAmp j) ^ 2 :=
              mul_le_mul_of_nonneg_left hw_le (by positivity)
      have hsum := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, hcard_cube j, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
      linarith
    have hsum_le : coneH72NormSq M ≤
        ∑ j ∈ Finset.range M,
          ((2 : ℝ) ^ (3 * j)) * (47 * ((2 : ℝ) ^ (j + 1)) ^ 7) * (coneAmp j) ^ 2 :=
      Finset.sum_le_sum hblock
    have hsimp : ∀ j ∈ Finset.range M,
        ((2 : ℝ) ^ (3 * j)) * (47 * ((2 : ℝ) ^ (j + 1)) ^ 7) * (coneAmp j) ^ 2 =
          (47 / 8 : ℝ) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
      intro j _
      unfold coneAmp
      have h2ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      have hjne : ((j : ℝ) + 1) ≠ 0 := by positivity
      have h3j : (2 : ℝ) ^ (3 * j) = ((2 : ℝ) ^ j) ^ 3 := by rw [pow_mul']
      have hj1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
      have h5j : (2 : ℝ) ^ (5 * (j + 1)) = 32 * ((2 : ℝ) ^ j) ^ 5 := by
        rw [show 5 * (j + 1) = 5 * j + 5 by omega, pow_add, pow_mul']; ring
      rw [h3j, hj1, h5j]
      field_simp
      ring
    rw [Finset.sum_congr rfl hsimp, ← Finset.mul_sum] at hsum_le
    have hle := inv_sq_partial_sum_le_two M
    linarith
  · intro x1
    unfold coneU1Axis coneU1AxisDeriv
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => ?_
    have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * (k.1 : ℝ) * t)
        (2 * Real.pi * (k.1 : ℝ)) x1 := by
      simpa using (hasDerivAt_id x1).const_mul (2 * Real.pi * (k.1 : ℝ))
    have hcos := (Real.hasDerivAt_cos (2 * Real.pi * (k.1 : ℝ) * x1)).comp x1 hlin
    have hmul := hcos.const_mul (coneAmp j * ((k.2.1 : ℝ) / (2 : ℝ) ^ (j + 1)))
    refine hmul.congr_deriv ?_
    ring
  · have houter : HasDerivAt (coneU1AxisDeriv M)
        (∑ j ∈ Finset.range M, ∑ k ∈ dyadicCube j,
          -(2 * Real.pi * (k.1 : ℝ)) * coneAmp j * ((k.2.1 : ℝ) / (2 : ℝ) ^ (j + 1)) *
            (2 * Real.pi * (k.1 : ℝ))) 0 := by
      unfold coneU1AxisDeriv
      refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => ?_
      have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * (k.1 : ℝ) * t)
          (2 * Real.pi * (k.1 : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi * (k.1 : ℝ))
      have hsin := (Real.hasDerivAt_sin (2 * Real.pi * (k.1 : ℝ) * 0)).comp (0 : ℝ) hlin
      have hmul := hsin.const_mul
        (-(2 * Real.pi * (k.1 : ℝ)) * coneAmp j * ((k.2.1 : ℝ) / (2 : ℝ) ^ (j + 1)))
      refine hmul.congr_deriv ?_
      simp [mul_zero, Real.cos_zero]
    refine houter.congr_deriv ?_
    unfold coneSecondDerivCoeff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · have hblock : ∀ j ∈ Finset.range M,
        (1 / 64 : ℝ) * ((1 : ℝ) / ((j : ℝ) + 1)) ≤
          ∑ k ∈ dyadicCube j, (k.1 : ℝ) ^ 2 * ((k.2.1 : ℝ) / (2 : ℝ) ^ (j + 1)) * coneAmp j := by
      intro j _
      have ha_nn : 0 ≤ coneAmp j := by unfold coneAmp; positivity
      have hterm : ∀ k ∈ dyadicCube j,
          ((2 : ℝ) ^ j) ^ 2 * (1 / 2 : ℝ) * coneAmp j ≤
            (k.1 : ℝ) ^ 2 * ((k.2.1 : ℝ) / (2 : ℝ) ^ (j + 1)) * coneAmp j := by
        intro k hk
        unfold dyadicCube at hk
        rcases Finset.mem_product.mp hk with ⟨hk1m, hk23m⟩
        rcases Finset.mem_product.mp hk23m with ⟨hk2m, _⟩
        have hk1_ge : (2 : ℝ) ^ j ≤ (k.1 : ℝ) := by
          exact_mod_cast (Finset.mem_Ico.mp hk1m).1
        have hk2_ge : (2 : ℝ) ^ j ≤ (k.2.1 : ℝ) := by
          exact_mod_cast (Finset.mem_Ico.mp hk2m).1
        have hk1sq : ((2 : ℝ) ^ j) ^ 2 ≤ (k.1 : ℝ) ^ 2 := by gcongr
        have hfrac : (1 / 2 : ℝ) ≤ (k.2.1 : ℝ) / (2 : ℝ) ^ (j + 1) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have hp : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
          linarith
        have hprod : ((2 : ℝ) ^ j) ^ 2 * (1 / 2 : ℝ) ≤
            (k.1 : ℝ) ^ 2 * ((k.2.1 : ℝ) / (2 : ℝ) ^ (j + 1)) :=
          mul_le_mul hk1sq hfrac (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_right hprod ha_nn
      have hsum := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, hcard_cube j, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
      have heq : ((2 : ℝ) ^ (3 * j)) * (((2 : ℝ) ^ j) ^ 2 * (1 / 2 : ℝ) * coneAmp j) =
          (1 / 64 : ℝ) * ((1 : ℝ) / ((j : ℝ) + 1)) := by
        unfold coneAmp
        have h2ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
        have hjne : ((j : ℝ) + 1) ≠ 0 := by positivity
        have h3j : (2 : ℝ) ^ (3 * j) = ((2 : ℝ) ^ j) ^ 3 := by rw [pow_mul']
        have h5j : (2 : ℝ) ^ (5 * (j + 1)) = 32 * ((2 : ℝ) ^ j) ^ 5 := by
          rw [show 5 * (j + 1) = 5 * j + 5 by omega, pow_add, pow_mul']; ring
        rw [h3j, h5j]
        field_simp
        ring
      linarith
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hblock

end SobolevEndpointWitnesses

private theorem telescoping_inv_succ (m : ℕ) :
    ∑ n ∈ Finset.range m, ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2)) =
      1 - (1 : ℝ) / ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ r ihr =>
    rw [Finset.sum_range_succ, ihr]
    push_cast
    ring

/-- Positive bridge for H2: 1D fiber Cauchy-Schwarz trace bound at `s = 1` (`> 1/2`),
with uniform finite-sum weight bound `sum_{n=0}^{N-1} 1 / (1 + (n + 1)^2) <= 3/2`. -/
theorem plane_trace_1d_fiber_cauchy_schwarz (N : ℕ) (a : ℕ → ℝ) :
    (∑ n ∈ Finset.range N, |a n|) ^ 2 ≤
      (∑ n ∈ Finset.range N, (1 : ℝ) / (1 + ((n : ℝ) + 1) ^ 2)) *
        (∑ n ∈ Finset.range N, (1 + ((n : ℝ) + 1) ^ 2) * (a n) ^ 2)
    ∧ (∑ n ∈ Finset.range N, (1 : ℝ) / (1 + ((n : ℝ) + 1) ^ 2)) ≤ 3 / 2 := by
  constructor
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun n => 1 / Real.sqrt (1 + ((n : ℝ) + 1) ^ 2))
      (fun n => Real.sqrt (1 + ((n : ℝ) + 1) ^ 2) * |a n|)
    have hlhs : ∀ n ∈ Finset.range N,
        (1 / Real.sqrt (1 + ((n : ℝ) + 1) ^ 2)) *
          (Real.sqrt (1 + ((n : ℝ) + 1) ^ 2) * |a n|) = |a n| := by
      intro n _
      have hpos : 0 < 1 + ((n : ℝ) + 1) ^ 2 := by positivity
      have hne : Real.sqrt (1 + ((n : ℝ) + 1) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp
    have hr1 : ∀ n ∈ Finset.range N,
        (1 / Real.sqrt (1 + ((n : ℝ) + 1) ^ 2)) ^ 2 = (1 : ℝ) / (1 + ((n : ℝ) + 1) ^ 2) := by
      intro n _
      have hnn : 0 ≤ 1 + ((n : ℝ) + 1) ^ 2 := by positivity
      rw [div_pow, one_pow, Real.sq_sqrt hnn]
    have hr2 : ∀ n ∈ Finset.range N,
        (Real.sqrt (1 + ((n : ℝ) + 1) ^ 2) * |a n|) ^ 2 =
          (1 + ((n : ℝ) + 1) ^ 2) * (a n) ^ 2 := by
      intro n _
      have hnn : 0 ≤ 1 + ((n : ℝ) + 1) ^ 2 := by positivity
      rw [mul_pow, Real.sq_sqrt hnn, sq_abs]
    rw [Finset.sum_congr rfl hlhs, Finset.sum_congr rfl hr1, Finset.sum_congr rfl hr2] at hcs
    exact hcs
  · cases N with
    | zero => simp; norm_num
    | succ m =>
      have hsplit : ∑ n ∈ Finset.range (m + 1), (1 : ℝ) / (1 + ((n : ℝ) + 1) ^ 2) =
          (1 / 2 : ℝ) + ∑ n ∈ Finset.range m, (1 : ℝ) / (1 + (((n + 1 : ℕ) : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_range_succ']
        norm_num
        ring
      rw [hsplit]
      have htail : ∑ n ∈ Finset.range m, (1 : ℝ) / (1 + (((n + 1 : ℕ) : ℝ) + 1) ^ 2) ≤ 1 := by
        have hcmp : ∑ n ∈ Finset.range m, (1 : ℝ) / (1 + (((n + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
            ∑ n ∈ Finset.range m, ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2)) := by
          refine Finset.sum_le_sum ?_
          intro n _
          have hdiff : (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2) =
              1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
            field_simp; ring
          rw [hdiff]
          push_cast
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have htele := telescoping_inv_succ m
        have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((m : ℝ) + 1) := by positivity
        linarith
      linarith

/-! ## H3: Explicit 24-Mode Proper-Patch Counterexample, Legacy `1/2`-Factor Seam, & Taylor-Green -/

section HalfSquareB1Field

set_option maxRecDepth 8192

/-- Explicit 24-mode `B = 1` solenoidal real velocity field on `[-1, 1]^3 \ {0}`:
`w_hat(h) = i (h_3, 0, -h_1) / |h|^6`, scaled by `216` so every mode vector is an exact integer
triple `v(h) = (216 / |h|^6) * (h_3, 0, -h_1)`. -/
def modesB1 : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  let coords : List ℤ := [-1, 0, 1]
  coords.flatMap fun h1 =>
    coords.flatMap fun h2 =>
      coords.filterMap fun h3 =>
        let r2 := h1 * h1 + h2 * h2 + h3 * h3
        if r2 = 0 then none
        else
          let s := 216 / (r2 * r2 * r2)
          let v := (h3 * s, (0 : ℤ), -h1 * s)
          if v = (0, 0, 0) then none else some ((h1, h2, h3), v)

def b1E1Scaled : ℤ :=
  modesB1.foldl (fun acc ⟨h, v⟩ =>
    let r2 := h.1 * h.1 + h.2.1 * h.2.1 + h.2.2 * h.2.2
    let vsq := v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2
    acc + r2 * vsq) 0

def b1E2Scaled : ℤ :=
  modesB1.foldl (fun acc ⟨h, v⟩ =>
    let r2 := h.1 * h.1 + h.2.1 * h.2.1 + h.2.2 * h.2.2
    let vsq := v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2
    acc + r2 * r2 * vsq) 0

/-- Half-square `sinc` factor for `m in {-2, -1, 0, 1, 2}`: returns `(coeff, piPower)` where
`sinc(0) = 1` -> `(1, 0)`, `sinc(+-1) = 2 / pi` -> `(2, 1)`, `sinc(+-2) = 0` -> `(0, 0)`. -/
def halfSquareSinc (m : ℤ) : ℤ × ℕ :=
  if m = 0 then (1, 0)
  else if m = 1 ∨ m = -1 then (2, 1)
  else (0, 0)

/-- Single-pair integer accumulator step for `b1PressureC60`. -/
def b1StepAccum (h vh m vm : ℤ × ℤ × ℤ) (acc : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (c0, c1, c2) := acc
  let k1 := h.1 + m.1
  let k2 := h.2.1 + m.2.1
  let k3 := h.2.2 + m.2.2
  let k2n := k1 * k1 + k2 * k2 + k3 * k3
  if k2n = 0 then (c0, c1, c2)
  else
    let (f2, p2) := halfSquareSinc k2
    let (f3, p3) := halfSquareSinc k3
    if f2 = 0 ∨ f3 = 0 then (c0, c1, c2)
    else
      let dot1 := k1 * vh.1 + k2 * vh.2.1 + k3 * vh.2.2
      let dot2 := k1 * vm.1 + k2 * vm.2.1 + k3 * vm.2.2
      let term := dot1 * dot2 * f2 * f3 * (60 / k2n)
      match p2 + p3 with
      | 0 => (c0 + term, c1, c2)
      | 1 => (c0, c1 + term, c2)
      | _ => (c0, c1, c2 + term)

/-- Exact integer triple `(60 * c0, 60 * c1, 60 * c2)` for the per-area half-square pressure
average `(c0 + c1 / pi + c2 / pi^2) / 216^2` computed directly from the 24-mode Fourier
convolution `p_hat(k) = (1 / |k|^2) sum_{h + m = k} (k . v(h)) (k . v(m))`. -/
def b1PressureC60 : ℤ × ℤ × ℤ :=
  modesB1.foldl (fun acc1 ⟨h, vh⟩ =>
    modesB1.foldl (fun acc ⟨m, vm⟩ => b1StepAccum h vh m vm acc) acc1) (0, 0, 0)

def b1AllDivisible60 : Bool :=
  modesB1.all fun ⟨h, _⟩ =>
    modesB1.all fun ⟨m, _⟩ =>
      let k1 := h.1 + m.1
      let k2 := h.2.1 + m.2.1
      let k3 := h.2.2 + m.2.2
      let k2n := k1 * k1 + k2 * k2 + k3 * k3
      let (f2, _) := halfSquareSinc k2
      let (f3, _) := halfSquareSinc k3
      if k2n = 0 ∨ f2 = 0 ∨ f3 = 0 then true else decide (60 % k2n = 0)

theorem modesB1_count : modesB1.length = 24 := by decide

theorem modesB1_solenoidal :
    modesB1.all (fun ⟨h, v⟩ => decide (h.1 * v.1 + h.2.1 * v.2.1 + h.2.2 * v.2.2 = 0)) = true := by
  decide

theorem modesB1_hermitian :
    modesB1.all (fun ⟨h, v⟩ =>
      modesB1.contains ((-h.1, -h.2.1, -h.2.2), (-v.1, -v.2.1, -v.2.2))) = true := by
  decide

theorem modesB1_divides_60 : b1AllDivisible60 = true := by decide
theorem modesB1_E1_val : b1E1Scaled = 213024 := by decide
theorem modesB1_E2_val : b1E2Scaled = 242496 := by decide
theorem modesB1_pressure_c60_val : b1PressureC60 = (-3212400, -33001344, -21219840) := by decide

/-- Scaled per-area pressure average `(216^2 / |Gamma|) int_Gamma p(0, x_2, x_3) dx_2 dx_3` of the
explicit 24-mode solenoidal field `modesB1` on `[-1/4, 1/4]^2`. -/
noncomputable def b1AvgPScaled : ℝ :=
  ((b1PressureC60.1 : ℝ) + (b1PressureC60.2.1 : ℝ) / Real.pi +
    (b1PressureC60.2.2 : ℝ) / Real.pi ^ 2) / 60

/-- Exact continuum real Fourier pressure on the plane `x_1 = 0` (scaled by `216^2`) generated
by the 24-mode solenoidal Hermitian field `modesB1`, with zero-mode (`k = 0`) explicitly excluded. -/
noncomputable def b1PairTerm (h vh m vm : ℤ × ℤ × ℤ) (x2 x3 : ℝ) : ℝ :=
  let k1 := h.1 + m.1
  let k2 := h.2.1 + m.2.1
  let k3 := h.2.2 + m.2.2
  let k2n := k1 * k1 + k2 * k2 + k3 * k3
  if k2n = 0 then 0
  else
    (((k1 * vh.1 + k2 * vh.2.1 + k3 * vh.2.2) *
      (k1 * vm.1 + k2 * vm.2.1 + k3 * vm.2.2) : ℤ) : ℝ) / (k2n : ℝ) *
      Real.cos (2 * Real.pi * ((k2 : ℝ) * x2 + (k3 : ℝ) * x3))

noncomputable def b1PressureOnPlane (x2 x3 : ℝ) : ℝ :=
  (modesB1.map fun p =>
    (modesB1.map fun q => b1PairTerm p.1 p.2 q.1 q.2 x2 x3).sum).sum

theorem modesB1_coords_le_one :
    modesB1.all (fun ⟨h, _⟩ => decide (-1 ≤ h.1 ∧ h.1 ≤ 1 ∧ -1 ≤ h.2.1 ∧ h.2.1 ≤ 1 ∧ -1 ≤ h.2.2 ∧ h.2.2 ≤ 1)) = true := by
  decide

private theorem half_square_sin_integral (k : ℤ) :
    ∫ x in (-(1 / 4 : ℝ))..(1 / 4), Real.sin (2 * Real.pi * (k : ℝ) * x) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    let F : ℝ → ℝ := fun x => -(Real.cos (2 * Real.pi * (k : ℝ) * x)) / (2 * Real.pi * (k : ℝ))
    have hd : ∀ x ∈ Set.uIcc (-(1 / 4 : ℝ)) (1 / 4),
        HasDerivAt F (Real.sin (2 * Real.pi * (k : ℝ) * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun u => 2 * Real.pi * (k : ℝ) * u) (2 * Real.pi * (k : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (k : ℝ))
      have hcos : HasDerivAt (fun u => Real.cos (2 * Real.pi * (k : ℝ) * u))
          (-Real.sin (2 * Real.pi * (k : ℝ) * x) * (2 * Real.pi * (k : ℝ))) x := by
        simpa using hlin.cos
      have hq := (hcos.fun_neg).div_const (2 * Real.pi * (k : ℝ))
      exact hq.congr_deriv (by field_simp [hpi_ne, hk_ne])
    have hc : ContinuousOn (fun x => Real.sin (2 * Real.pi * (k : ℝ) * x))
        (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    dsimp only [F]
    rw [show 2 * Real.pi * (k : ℝ) * (-(1 / 4 : ℝ)) = -(2 * Real.pi * (k : ℝ) * (1 / 4 : ℝ)) by ring,
      Real.cos_neg, sub_self]

private theorem half_square_cos_integral (k : ℤ) (hklo : -2 ≤ k) (hkhi : k ≤ 2) :
    2 * ∫ x in (-(1 / 4 : ℝ))..(1 / 4), Real.cos (2 * Real.pi * (k : ℝ) * x) =
      ((halfSquareSinc k).1 : ℝ) / Real.pi ^ (halfSquareSinc k).2 := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hnonzero : ∀ m : ℤ, m ≠ 0 →
      2 * ∫ x in (-(1 / 4 : ℝ))..(1 / 4), Real.cos (2 * Real.pi * (m : ℝ) * x) =
        2 * Real.sin (Real.pi * (m : ℝ) / 2) / (Real.pi * (m : ℝ)) := by
    intro m hm
    have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    let F : ℝ → ℝ := fun x => Real.sin (2 * Real.pi * (m : ℝ) * x) / (2 * Real.pi * (m : ℝ))
    have hd : ∀ x ∈ Set.uIcc (-(1 / 4 : ℝ)) (1 / 4),
        HasDerivAt F (Real.cos (2 * Real.pi * (m : ℝ) * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun u => 2 * Real.pi * (m : ℝ) * u) (2 * Real.pi * (m : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (m : ℝ))
      have hsin : HasDerivAt (fun u => Real.sin (2 * Real.pi * (m : ℝ) * u))
          (Real.cos (2 * Real.pi * (m : ℝ) * x) * (2 * Real.pi * (m : ℝ))) x := by
        simpa using hlin.sin
      exact (hsin.div_const (2 * Real.pi * (m : ℝ))).congr_deriv (by field_simp [hpi_ne, hm_ne])
    have hc : ContinuousOn (fun x => Real.cos (2 * Real.pi * (m : ℝ) * x))
        (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    dsimp only [F]
    rw [show 2 * Real.pi * (m : ℝ) * (-(1 / 4 : ℝ)) = -(Real.pi * (m : ℝ) / 2) by ring,
      show 2 * Real.pi * (m : ℝ) * (1 / 4 : ℝ) = Real.pi * (m : ℝ) / 2 by ring,
      Real.sin_neg]
    field_simp [hpi_ne, hm_ne]
    ring
  have hcases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [hnonzero (-2) (by decide)]
    have hs : Real.sin (Real.pi * ((-2 : ℤ) : ℝ) / 2) = 0 := by
      rw [show Real.pi * ((-2 : ℤ) : ℝ) / 2 = -Real.pi by push_cast; ring, Real.sin_neg, Real.sin_pi, neg_zero]
    rw [hs]
    simp [halfSquareSinc]
  · rw [hnonzero (-1) (by decide)]
    have hs : Real.sin (Real.pi * ((-1 : ℤ) : ℝ) / 2) = -1 := by
      rw [show Real.pi * ((-1 : ℤ) : ℝ) / 2 = -(Real.pi / 2) by push_cast; ring, Real.sin_neg, Real.sin_pi_div_two]
    rw [hs]
    simp [halfSquareSinc]
  · simp [halfSquareSinc, intervalIntegral.integral_const]
    norm_num
  · rw [hnonzero 1 (by decide)]
    have hs : Real.sin (Real.pi * ((1 : ℤ) : ℝ) / 2) = 1 := by
      rw [show Real.pi * ((1 : ℤ) : ℝ) / 2 = Real.pi / 2 by push_cast; ring, Real.sin_pi_div_two]
    rw [hs]
    simp [halfSquareSinc]
  · rw [hnonzero 2 (by decide)]
    have hs : Real.sin (Real.pi * ((2 : ℤ) : ℝ) / 2) = 0 := by
      rw [show Real.pi * ((2 : ℤ) : ℝ) / 2 = Real.pi by push_cast; ring, Real.sin_pi]
    rw [hs]
    simp [halfSquareSinc]

private theorem half_square_double_cos_integral (k2 k3 : ℤ)
    (h2lo : -2 ≤ k2) (h2hi : k2 ≤ 2) (h3lo : -2 ≤ k3) (h3hi : k3 ≤ 2) :
    4 * ∫ x2 in (-(1 / 4 : ℝ))..(1 / 4), ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
        Real.cos (2 * Real.pi * ((k2 : ℝ) * x2 + (k3 : ℝ) * x3)) =
      (((halfSquareSinc k2).1 : ℝ) / Real.pi ^ (halfSquareSinc k2).2) *
        (((halfSquareSinc k3).1 : ℝ) / Real.pi ^ (halfSquareSinc k3).2) := by
  have hinner : ∀ x2 : ℝ,
      (∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
        Real.cos (2 * Real.pi * ((k2 : ℝ) * x2 + (k3 : ℝ) * x3))) =
      Real.cos (2 * Real.pi * (k2 : ℝ) * x2) *
        (∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), Real.cos (2 * Real.pi * (k3 : ℝ) * x3)) := by
    intro x2
    have hrew : (fun x3 : ℝ => Real.cos (2 * Real.pi * ((k2 : ℝ) * x2 + (k3 : ℝ) * x3))) =
        (fun x3 : ℝ => Real.cos (2 * Real.pi * (k2 : ℝ) * x2) * Real.cos (2 * Real.pi * (k3 : ℝ) * x3) -
          Real.sin (2 * Real.pi * (k2 : ℝ) * x2) * Real.sin (2 * Real.pi * (k3 : ℝ) * x3)) := by
      ext x3
      rw [show 2 * Real.pi * ((k2 : ℝ) * x2 + (k3 : ℝ) * x3) =
          2 * Real.pi * (k2 : ℝ) * x2 + 2 * Real.pi * (k3 : ℝ) * x3 by ring, Real.cos_add]
    rw [hrew]
    have hc1 : ContinuousOn (fun x3 : ℝ => Real.cos (2 * Real.pi * (k2 : ℝ) * x2) *
        Real.cos (2 * Real.pi * (k3 : ℝ) * x3)) (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) := by fun_prop
    have hc2 : ContinuousOn (fun x3 : ℝ => Real.sin (2 * Real.pi * (k2 : ℝ) * x2) *
        Real.sin (2 * Real.pi * (k3 : ℝ) * x3)) (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) := by fun_prop
    rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      half_square_sin_integral k3, mul_zero, sub_zero]
  simp_rw [hinner, intervalIntegral.integral_mul_const]
  have h2 := half_square_cos_integral k2 h2lo h2hi
  have h3 := half_square_cos_integral k3 h3lo h3hi
  calc
    4 * ((∫ x2 in (-(1 / 4 : ℝ))..(1 / 4), Real.cos (2 * Real.pi * (k2 : ℝ) * x2)) *
          (∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), Real.cos (2 * Real.pi * (k3 : ℝ) * x3)))
        = (2 * ∫ x2 in (-(1 / 4 : ℝ))..(1 / 4), Real.cos (2 * Real.pi * (k2 : ℝ) * x2)) *
          (2 * ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), Real.cos (2 * Real.pi * (k3 : ℝ) * x3)) := by ring
    _ = (((halfSquareSinc k2).1 : ℝ) / Real.pi ^ (halfSquareSinc k2).2) *
          (((halfSquareSinc k3).1 : ℝ) / Real.pi ^ (halfSquareSinc k3).2) := by rw [h2, h3]

private theorem continuousOn_list_sum {α : Type*} (l : List α) (f : α → ℝ → ℝ) (s : Set ℝ)
    (hf : ∀ x ∈ l, ContinuousOn (f x) s) :
    ContinuousOn (fun t => (l.map fun x => f x t).sum) s := by
  induction l with
  | nil => simp [continuousOn_const]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf x (List.mem_cons_self ..)).add (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

private theorem integral_list_sum {α : Type*} (l : List α) (f : α → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ x ∈ l, ContinuousOn (f x) (Set.uIcc a b)) :
    (∫ t in a..b, (l.map fun x => f x t).sum) = (l.map fun x => ∫ t in a..b, f x t).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx : ContinuousOn (f x) (Set.uIcc a b) := hf x (List.mem_cons_self ..)
    have hxs : ContinuousOn (fun t => (xs.map fun y => f y t).sum) (Set.uIcc a b) :=
      continuousOn_list_sum xs f (Set.uIcc a b) (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    rw [intervalIntegral.integral_add hx.intervalIntegrable hxs.intervalIntegrable,
      ih fun y hy => hf y (List.mem_cons_of_mem _ hy)]

private noncomputable def evalTriple (t : ℤ × ℤ × ℤ) : ℝ :=
  ((t.1 : ℝ) + (t.2.1 : ℝ) / Real.pi + (t.2.2 : ℝ) / Real.pi ^ 2) / 60

private theorem b1PairTerm_double_integral (h vh m vm : ℤ × ℤ × ℤ) (acc : ℤ × ℤ × ℤ)
    (h2lo : -2 ≤ h.2.1 + m.2.1) (h2hi : h.2.1 + m.2.1 ≤ 2)
    (h3lo : -2 ≤ h.2.2 + m.2.2) (h3hi : h.2.2 + m.2.2 ≤ 2)
    (hdiv :
      let k1 := h.1 + m.1
      let k2 := h.2.1 + m.2.1
      let k3 := h.2.2 + m.2.2
      let k2n := k1 * k1 + k2 * k2 + k3 * k3
      k2n = 0 ∨ (halfSquareSinc k2).1 = 0 ∨ (halfSquareSinc k3).1 = 0 ∨ 60 % k2n = 0) :
    evalTriple (b1StepAccum h vh m vm acc) =
      evalTriple acc +
        4 * ∫ x2 in (-(1 / 4 : ℝ))..(1 / 4), ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
          b1PairTerm h vh m vm x2 x3 := by
  rcases acc with ⟨c0, c1, c2⟩
  dsimp only [b1StepAccum, b1PairTerm]
  set k1 : ℤ := h.1 + m.1
  set k2 : ℤ := h.2.1 + m.2.1
  set k3 : ℤ := h.2.2 + m.2.2
  set k2n : ℤ := k1 * k1 + k2 * k2 + k3 * k3
  by_cases hk2n : k2n = 0
  · simp [hk2n]
  · simp only [hk2n, ↓reduceIte]
    have hcoeff_pull :
        4 * ∫ x2 in (-(1 / 4 : ℝ))..(1 / 4), ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
          (((k1 * vh.1 + k2 * vh.2.1 + k3 * vh.2.2) *
            (k1 * vm.1 + k2 * vm.2.1 + k3 * vm.2.2) : ℤ) : ℝ) / (k2n : ℝ) *
            Real.cos (2 * Real.pi * ((k2 : ℝ) * x2 + (k3 : ℝ) * x3)) =
        ((((k1 * vh.1 + k2 * vh.2.1 + k3 * vh.2.2) *
            (k1 * vm.1 + k2 * vm.2.1 + k3 * vm.2.2) : ℤ) : ℝ) / (k2n : ℝ)) *
          ((((halfSquareSinc k2).1 : ℝ) / Real.pi ^ (halfSquareSinc k2).2) *
            (((halfSquareSinc k3).1 : ℝ) / Real.pi ^ (halfSquareSinc k3).2)) := by
      simp_rw [intervalIntegral.integral_const_mul]
      rw [← mul_assoc, mul_comm (4 : ℝ), mul_assoc,
        half_square_double_cos_integral k2 k3 h2lo h2hi h3lo h3hi]
    rw [hcoeff_pull]
    dsimp only at hdiv
    rcases hdiv with h0 | hf20 | hf30 | hmod
    · exact absurd h0 hk2n
    · simp only [hf20, true_or, ↓reduceIte, Int.cast_zero, zero_div, zero_mul, mul_zero, add_zero]
    · simp only [hf30, or_true, ↓reduceIte, Int.cast_zero, zero_div, mul_zero, add_zero]
    · by_cases hzero : (halfSquareSinc k2).1 = 0 ∨ (halfSquareSinc k3).1 = 0
      · rcases hzero with hf20 | hf30
        · simp only [hf20, true_or, ↓reduceIte, Int.cast_zero, zero_div, zero_mul, mul_zero, add_zero]
        · simp only [hf30, or_true, ↓reduceIte, Int.cast_zero, zero_div, mul_zero, add_zero]
      · simp only [hzero, ↓reduceIte]
        have hk2n_ne : (k2n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk2n
        have hquot_int : k2n * (60 / k2n) = 60 := by
          have := Int.mul_ediv_add_emod 60 k2n
          rw [hmod, add_zero] at this
          exact this
        have hinv_k2n : (k2n : ℝ)⁻¹ = ((60 / k2n : ℤ) : ℝ) / 60 := by
          have hq : (k2n : ℝ) * ((60 / k2n : ℤ) : ℝ) = 60 := by exact_mod_cast hquot_int
          field_simp [hk2n_ne]
          linarith
        have hp2_le : (halfSquareSinc k2).2 = 0 ∨ (halfSquareSinc k2).2 = 1 := by
          unfold halfSquareSinc; split_ifs <;> simp
        have hp3_le : (halfSquareSinc k3).2 = 0 ∨ (halfSquareSinc k3).2 = 1 := by
          unfold halfSquareSinc; split_ifs <;> simp
        rcases hp2_le with hp2 | hp2 <;> rcases hp3_le with hp3 | hp3 <;>
          simp only [hp2, hp3, evalTriple, pow_zero, pow_one, div_eq_mul_inv, hinv_k2n,
            Int.cast_add, Int.cast_mul] <;> ring

private theorem b1PairTerm_x3_cont (h vh m vm : ℤ × ℤ × ℤ) (x2 : ℝ) :
    ContinuousOn (fun x3 => b1PairTerm h vh m vm x2 x3) (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) := by
  unfold b1PairTerm; dsimp only; split_ifs
  · exact continuousOn_const
  · fun_prop

private theorem b1PairTerm_x2_cont (h vh m vm : ℤ × ℤ × ℤ) :
    ContinuousOn (fun x2 => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), b1PairTerm h vh m vm x2 x3)
      (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) := by
  unfold b1PairTerm
  dsimp only
  split_ifs
  · simp [continuousOn_const]
  · set k1 : ℤ := h.1 + m.1
    set k2 : ℤ := h.2.1 + m.2.1
    set k3 : ℤ := h.2.2 + m.2.2
    set c : ℝ :=
      (((k1 * vh.1 + k2 * vh.2.1 + k3 * vh.2.2) *
        (k1 * vm.1 + k2 * vm.2.1 + k3 * vm.2.2) : ℤ) : ℝ) /
        ((k1 * k1 + k2 * k2 + k3 * k3 : ℤ) : ℝ)
    have hfun_eq : (fun x2 : ℝ => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
        c * Real.cos (2 * Real.pi * ((k2 : ℝ) * x2 + (k3 : ℝ) * x3))) =
        (fun x2 : ℝ => c * (Real.cos (2 * Real.pi * (k2 : ℝ) * x2) *
          ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), Real.cos (2 * Real.pi * (k3 : ℝ) * x3))) := by
      ext x2
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hrew : (fun x3 : ℝ => Real.cos (2 * Real.pi * ((k2 : ℝ) * x2 + (k3 : ℝ) * x3))) =
          (fun x3 : ℝ => Real.cos (2 * Real.pi * (k2 : ℝ) * x2) * Real.cos (2 * Real.pi * (k3 : ℝ) * x3) -
            Real.sin (2 * Real.pi * (k2 : ℝ) * x2) * Real.sin (2 * Real.pi * (k3 : ℝ) * x3)) := by
        ext x3
        rw [show 2 * Real.pi * ((k2 : ℝ) * x2 + (k3 : ℝ) * x3) =
          2 * Real.pi * (k2 : ℝ) * x2 + 2 * Real.pi * (k3 : ℝ) * x3 by ring, Real.cos_add]
      rw [hrew]
      have hc1 : ContinuousOn (fun x3 : ℝ => Real.cos (2 * Real.pi * (k2 : ℝ) * x2) *
          Real.cos (2 * Real.pi * (k3 : ℝ) * x3)) (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) := by fun_prop
      have hc2 : ContinuousOn (fun x3 : ℝ => Real.sin (2 * Real.pi * (k2 : ℝ) * x2) *
          Real.sin (2 * Real.pi * (k3 : ℝ) * x3)) (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) := by fun_prop
      rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        half_square_sin_integral k3, mul_zero, sub_zero]
    rw [hfun_eq]
    fun_prop

private theorem b1_inner_fold_integral (h vh : ℤ × ℤ × ℤ)
    (L2 : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (acc : ℤ × ℤ × ℤ)
    (hq_c : ∀ q ∈ L2, -2 ≤ h.2.1 + q.1.2.1 ∧ h.2.1 + q.1.2.1 ≤ 2 ∧
      -2 ≤ h.2.2 + q.1.2.2 ∧ h.2.2 + q.1.2.2 ≤ 2)
    (hq_d : ∀ q ∈ L2,
      let k1 := h.1 + q.1.1
      let k2 := h.2.1 + q.1.2.1
      let k3 := h.2.2 + q.1.2.2
      let k2n := k1 * k1 + k2 * k2 + k3 * k3
      k2n = 0 ∨ (halfSquareSinc k2).1 = 0 ∨ (halfSquareSinc k3).1 = 0 ∨ 60 % k2n = 0) :
    evalTriple (L2.foldl (fun a ⟨m, vm⟩ => b1StepAccum h vh m vm a) acc) =
      evalTriple acc +
        4 * ∫ x2 in (-(1 / 4 : ℝ))..(1 / 4), ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
          (L2.map fun q => b1PairTerm h vh q.1 q.2 x2 x3).sum := by
  induction L2 generalizing acc with
  | nil => simp
  | cons q qs ih =>
    rcases q with ⟨m, vm⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := hq_c (m, vm) (List.mem_cons_self ..)
    have h2 := hq_d (m, vm) (List.mem_cons_self ..)
    have hstep := b1PairTerm_double_integral h vh m vm acc h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 h2
    have hih := ih (b1StepAccum h vh m vm acc)
      (fun r hr => hq_c r (List.mem_cons_of_mem _ hr))
      (fun r hr => hq_d r (List.mem_cons_of_mem _ hr))
    have hsplit_x3 : ∀ x2 : ℝ,
        (∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
          b1PairTerm h vh m vm x2 x3 + (qs.map fun r => b1PairTerm h vh r.1 r.2 x2 x3).sum) =
        (∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), b1PairTerm h vh m vm x2 x3) +
        (∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), (qs.map fun r => b1PairTerm h vh r.1 r.2 x2 x3).sum) := by
      intro x2
      have hqs_c := continuousOn_list_sum qs (fun r x3 => b1PairTerm h vh r.1 r.2 x2 x3)
        (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) (fun r _ => b1PairTerm_x3_cont h vh r.1 r.2 x2)
      exact intervalIntegral.integral_add (b1PairTerm_x3_cont h vh m vm x2).intervalIntegrable hqs_c.intervalIntegrable
    simp_rw [hsplit_x3]
    have hqs_x2_c : ContinuousOn
        (fun x2 => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), (qs.map fun r => b1PairTerm h vh r.1 r.2 x2 x3).sum)
        (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) := by
      have hrew : (fun x2 => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
          (qs.map fun r => b1PairTerm h vh r.1 r.2 x2 x3).sum) =
          (fun x2 => (qs.map fun r => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
            b1PairTerm h vh r.1 r.2 x2 x3).sum) := by
        ext x2
        exact integral_list_sum qs (fun r x3 => b1PairTerm h vh r.1 r.2 x2 x3) _ _
          (fun r _ => b1PairTerm_x3_cont h vh r.1 r.2 x2)
      rw [hrew]
      exact continuousOn_list_sum qs
        (fun r x2 => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), b1PairTerm h vh r.1 r.2 x2 x3)
        (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) (fun r _ => b1PairTerm_x2_cont h vh r.1 r.2)
    rw [intervalIntegral.integral_add (b1PairTerm_x2_cont h vh m vm).intervalIntegrable hqs_x2_c.intervalIntegrable]
    linarith

private theorem b1_outer_fold_integral
    (L1 L2 : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (acc : ℤ × ℤ × ℤ)
    (hp_c : ∀ p ∈ L1, -1 ≤ p.1.1 ∧ p.1.1 ≤ 1 ∧ -1 ≤ p.1.2.1 ∧ p.1.2.1 ≤ 1 ∧ -1 ≤ p.1.2.2 ∧ p.1.2.2 ≤ 1)
    (hq_all : ∀ q ∈ L2, -1 ≤ q.1.1 ∧ q.1.1 ≤ 1 ∧ -1 ≤ q.1.2.1 ∧ q.1.2.1 ≤ 1 ∧ -1 ≤ q.1.2.2 ∧ q.1.2.2 ≤ 1)
    (hp_d : ∀ p ∈ L1, ∀ q ∈ L2,
      let k1 := p.1.1 + q.1.1
      let k2 := p.1.2.1 + q.1.2.1
      let k3 := p.1.2.2 + q.1.2.2
      let k2n := k1 * k1 + k2 * k2 + k3 * k3
      k2n = 0 ∨ (halfSquareSinc k2).1 = 0 ∨ (halfSquareSinc k3).1 = 0 ∨ 60 % k2n = 0) :
    evalTriple (L1.foldl (fun a ⟨h, vh⟩ => L2.foldl (fun a' ⟨m, vm⟩ => b1StepAccum h vh m vm a') a) acc) =
      evalTriple acc +
        4 * ∫ x2 in (-(1 / 4 : ℝ))..(1 / 4), ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
          (L1.map fun p => (L2.map fun q => b1PairTerm p.1 p.2 q.1 q.2 x2 x3).sum).sum := by
  let rowTerm : ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ℝ → ℝ → ℝ :=
    fun p x2 x3 => (L2.map fun r => b1PairTerm p.1 p.2 r.1 r.2 x2 x3).sum
  have hrow_x3_cont : ∀ p x2,
      ContinuousOn (fun x3 => rowTerm p x2 x3) (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) := fun p x2 =>
    continuousOn_list_sum L2 (fun r x3 => b1PairTerm p.1 p.2 r.1 r.2 x2 x3)
      (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) (fun r _ => b1PairTerm_x3_cont p.1 p.2 r.1 r.2 x2)
  have hrow_x2_cont : ∀ p,
      ContinuousOn (fun x2 => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), rowTerm p x2 x3)
        (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) := by
    intro p
    have hrew : (fun x2 => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), rowTerm p x2 x3) =
        (fun x2 => (L2.map fun r => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
          b1PairTerm p.1 p.2 r.1 r.2 x2 x3).sum) := by
      ext x2
      exact integral_list_sum L2 (fun r x3 => b1PairTerm p.1 p.2 r.1 r.2 x2 x3)
        (-(1 / 4 : ℝ)) (1 / 4) (fun r _ => b1PairTerm_x3_cont p.1 p.2 r.1 r.2 x2)
    rw [hrew]
    exact continuousOn_list_sum L2
      (fun r x2 => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), b1PairTerm p.1 p.2 r.1 r.2 x2 x3)
      (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) (fun r _ => b1PairTerm_x2_cont p.1 p.2 r.1 r.2)
  change evalTriple (L1.foldl (fun a ⟨h, vh⟩ => L2.foldl (fun a' ⟨m, vm⟩ => b1StepAccum h vh m vm a') a) acc) =
    evalTriple acc +
      4 * ∫ x2 in (-(1 / 4 : ℝ))..(1 / 4), ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
        (L1.map fun p => rowTerm p x2 x3).sum
  induction L1 generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨h, vh⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hpc := hp_c (h, vh) (List.mem_cons_self ..)
    dsimp only at hpc
    have hin := b1_inner_fold_integral h vh L2 acc
      (fun q hq => by
        have hqc := hq_all q hq
        omega)
      (fun q hq => hp_d (h, vh) (List.mem_cons_self ..) q hq)
    have hih := ih (L2.foldl (fun a' ⟨m, vm⟩ => b1StepAccum h vh m vm a') acc)
      (fun r hr => hp_c r (List.mem_cons_of_mem _ hr))
      (fun r hr => hp_d r (List.mem_cons_of_mem _ hr))
    have hsplit_x3 : ∀ x2 : ℝ,
        (∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
          rowTerm (h, vh) x2 x3 + (ps.map fun p' => rowTerm p' x2 x3).sum) =
        (∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), rowTerm (h, vh) x2 x3) +
        (∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), (ps.map fun p' => rowTerm p' x2 x3).sum) := by
      intro x2
      have hps_c := continuousOn_list_sum ps (fun p' x3 => rowTerm p' x2 x3)
        (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) (fun p' _ => hrow_x3_cont p' x2)
      exact intervalIntegral.integral_add (hrow_x3_cont (h, vh) x2).intervalIntegrable hps_c.intervalIntegrable
    simp_rw [hsplit_x3]
    have hps_x2_c : ContinuousOn
        (fun x2 => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), (ps.map fun p' => rowTerm p' x2 x3).sum)
        (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) := by
      have hrew : (fun x2 => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
          (ps.map fun p' => rowTerm p' x2 x3).sum) =
          (fun x2 => (ps.map fun p' => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), rowTerm p' x2 x3).sum) := by
        ext x2
        exact integral_list_sum ps (fun p' x3 => rowTerm p' x2 x3)
          (-(1 / 4 : ℝ)) (1 / 4) (fun p' _ => hrow_x3_cont p' x2)
      rw [hrew]
      exact continuousOn_list_sum ps
        (fun p' x2 => ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4), rowTerm p' x2 x3)
        (Set.uIcc (-(1 / 4 : ℝ)) (1 / 4)) (fun p' _ => hrow_x2_cont p')
    rw [intervalIntegral.integral_add (hrow_x2_cont (h, vh)).intervalIntegrable hps_x2_c.intervalIntegrable]
    have hin' : evalTriple (L2.foldl (fun a' ⟨m, vm⟩ => b1StepAccum h vh m vm a') acc) =
        evalTriple acc + 4 * ∫ x2 in (-(1 / 4 : ℝ))..(1 / 4), ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
          rowTerm (h, vh) x2 x3 := hin
    linarith

/-- End-to-end continuum derivation: the per-area iterated `intervalIntegral` of the finite
24-mode Fourier pressure `b1PressureOnPlane` over the half-square `[-1/4, 1/4]^2` (area `1/4`,
zero-mode excluded) equals `b1AvgPScaled` identically. -/
theorem b1_half_square_pressure_integral_eq_b1AvgPScaled :
    4 * ∫ x2 in (-(1 / 4 : ℝ))..(1 / 4), ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
      b1PressureOnPlane x2 x3 = b1AvgPScaled := by
  have hcoords : ∀ p ∈ modesB1,
      -1 ≤ p.1.1 ∧ p.1.1 ≤ 1 ∧ -1 ≤ p.1.2.1 ∧ p.1.2.1 ≤ 1 ∧ -1 ≤ p.1.2.2 ∧ p.1.2.2 ≤ 1 := by
    intro p hp
    have := List.all_eq_true.mp modesB1_coords_le_one p hp
    simpa using this
  have hdiv : ∀ p ∈ modesB1, ∀ q ∈ modesB1,
      let k1 := p.1.1 + q.1.1
      let k2 := p.1.2.1 + q.1.2.1
      let k3 := p.1.2.2 + q.1.2.2
      let k2n := k1 * k1 + k2 * k2 + k3 * k3
      k2n = 0 ∨ (halfSquareSinc k2).1 = 0 ∨ (halfSquareSinc k3).1 = 0 ∨ 60 % k2n = 0 := by
    intro p hp q hq
    have h1 := List.all_eq_true.mp modesB1_divides_60 p hp
    have h2 := List.all_eq_true.mp h1 q hq
    dsimp only at h2 ⊢
    by_cases h0 : (p.1.1 + q.1.1) * (p.1.1 + q.1.1) + (p.1.2.1 + q.1.2.1) * (p.1.2.1 + q.1.2.1) +
        (p.1.2.2 + q.1.2.2) * (p.1.2.2 + q.1.2.2) = 0
    · exact Or.inl h0
    · by_cases hf2 : (halfSquareSinc (p.1.2.1 + q.1.2.1)).1 = 0
      · exact Or.inr (Or.inl hf2)
      · by_cases hf3 : (halfSquareSinc (p.1.2.2 + q.1.2.2)).1 = 0
        · exact Or.inr (Or.inr (Or.inl hf3))
        · simp only [h0, hf2, hf3, or_self, ↓reduceIte, decide_eq_true_eq] at h2
          exact Or.inr (Or.inr (Or.inr h2))
  have hmain := b1_outer_fold_integral modesB1 modesB1 (0, 0, 0) hcoords hcoords hdiv
  have hzero : evalTriple (0, 0, 0) = 0 := by simp [evalTriple]
  have hfold_eq :
      modesB1.foldl (fun a ⟨h, vh⟩ => modesB1.foldl (fun a' ⟨m, vm⟩ => b1StepAccum h vh m vm a') a) (0, 0, 0) =
        b1PressureC60 := rfl
  have hpress_eq : ∀ x2 x3 : ℝ,
      (modesB1.map fun p => (modesB1.map fun q => b1PairTerm p.1 p.2 q.1 q.2 x2 x3).sum).sum =
        b1PressureOnPlane x2 x3 := fun _ _ => rfl
  rw [hfold_eq, hzero, zero_add] at hmain
  simpa [hpress_eq, evalTriple, b1AvgPScaled] using hmain.symm

/-- Refutation 1 of H3: the explicit 24-mode `B = 1` solenoidal real Fourier trial field
`modesB1` (`modesB1_solenoidal`, `modesB1_hermitian`) produces a continuum per-area half-square
pressure integral (`b1_half_square_pressure_integral_eq_b1AvgPScaled`) strictly exceeding both
full-plane per-area constants (`385296 / 10^9` for `r_2^2` and `298380 / 10^8` for `r_1 r_2`). -/
theorem half_square_per_area_refutes_full_plane :
    (4 * ∫ x2 in (-(1 / 4 : ℝ))..(1 / 4), ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
        b1PressureOnPlane x2 x3 = b1AvgPScaled)
    ∧ (385296 : ℝ) / 10 ^ 9 <
        |4 * ∫ x2 in (-(1 / 4 : ℝ))..(1 / 4), ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
          b1PressureOnPlane x2 x3| / (16 * Real.pi ^ 4 * (b1E2Scaled : ℝ))
    ∧ (298380 : ℝ) / 10 ^ 8 <
        |4 * ∫ x2 in (-(1 / 4 : ℝ))..(1 / 4), ∫ x3 in (-(1 / 4 : ℝ))..(1 / 4),
          b1PressureOnPlane x2 x3| / (8 * Real.pi ^ 3 * Real.sqrt ((b1E1Scaled : ℝ) * (b1E2Scaled : ℝ))) := by
  have hint := b1_half_square_pressure_integral_eq_b1AvgPScaled
  refine ⟨hint, ?_⟩
  rw [hint]
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by
    have := Real.pi_gt_d20; linarith
  have hpi_hi : Real.pi < (3.1416 : ℝ) := by
    have := Real.pi_lt_d20; linarith
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have havg_eq : b1AvgPScaled =
      (-3212400 - 33001344 / Real.pi - 21219840 / Real.pi ^ 2) / 60 := by
    unfold b1AvgPScaled
    rw [modesB1_pressure_c60_val]
    push_cast
    ring
  have havg_neg : b1AvgPScaled < 0 := by
    rw [havg_eq]
    have h1 : (0 : ℝ) < 33001344 / Real.pi := by positivity
    have h2 : (0 : ℝ) < 21219840 / Real.pi ^ 2 := by positivity
    linarith
  have habs_ge : (264449 : ℝ) < |b1AvgPScaled| := by
    rw [abs_of_neg havg_neg, havg_eq]
    have h1 : (33001344 : ℝ) / (3.1416 : ℝ) < 33001344 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) hpi_pos hpi_hi
    have hpi2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
    have h2 : (21219840 : ℝ) / (3.1416 : ℝ) ^ 2 < 21219840 / Real.pi ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos hpi_pos) hpi2
    norm_num at h1 h2 ⊢
    linarith
  rw [modesB1_E1_val, modesB1_E2_val]
  push_cast
  constructor
  · have hden_pos : 0 < 16 * Real.pi ^ 4 * (242496 : ℝ) := by positivity
    rw [lt_div_iff₀ hden_pos]
    have hpi4 : Real.pi ^ 4 < (3.1416 : ℝ) ^ 4 := by gcongr
    have hbound : ((385296 : ℝ) / 10 ^ 9) * (16 * (3.1416 : ℝ) ^ 4 * 242496) < 264449 := by
      norm_num
    nlinarith
  · have hden_pos : 0 < 8 * Real.pi ^ 3 * Real.sqrt ((213024 : ℝ) * 242496) := by positivity
    rw [lt_div_iff₀ hden_pos]
    have hsqrt_lt : Real.sqrt ((213024 : ℝ) * 242496) < 227283 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hpi3 : Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 := by gcongr
    have hprod_lt : 8 * Real.pi ^ 3 * Real.sqrt ((213024 : ℝ) * 242496) <
        8 * (3.1416 : ℝ) ^ 3 * 227283 := by
      have h1 : 8 * Real.pi ^ 3 < 8 * (3.1416 : ℝ) ^ 3 := by linarith
      exact mul_lt_mul'' h1 hsqrt_lt (by positivity) (Real.sqrt_nonneg _)
    have hbound : ((298380 : ℝ) / 10 ^ 8) * (8 * (3.1416 : ℝ) ^ 3 * 227283) < 264449 := by
      norm_num
    nlinarith

end HalfSquareB1Field

section FullPlaneSixModeWitness

/-- Explicit 6-mode real solenoidal velocity field on `T_1^3`, scaled by `8`:
`u_1(x) = (1 + (1/2) cos(2 pi x_1)) cos(2 pi x_2)`, `u_2(x) = (1/2) sin(2 pi x_1) sin(2 pi x_2)`,
`u_3(x) = 0`. Every entry `(k, w_s)` gives integer wavevector `k` and real Fourier amplitude
`w_hat(k) = w_s / 8`. -/
def sixModeFullPlane : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  [ ((0, 1, 0), (4, 0, 0)),
    ((0, -1, 0), (4, 0, 0)),
    ((1, 1, 0), (1, -1, 0)),
    ((1, -1, 0), (1, 1, 0)),
    ((-1, 1, 0), (1, 1, 0)),
    ((-1, -1, 0), (1, -1, 0)) ]

def sixModeE2Scaled : ℤ :=
  sixModeFullPlane.foldl (fun acc ⟨k, w⟩ =>
    let k2 := k.1 * k.1 + k.2.1 * k.2.1 + k.2.2 * k.2.2
    let w2 := w.1 * w.1 + w.2.1 * w.2.1 + w.2.2 * w.2.2
    acc + k2 * k2 * w2) 0

/-- Scaled full-plane pressure average `64 * int_{T^2} p(0, x_2, x_3) dx_2 dx_3` computed directly
from the Fourier convolution `p_hat(k) = -(1/|k|^2) sum_{h+m=k} (k . w_hat(h)) (k . w_hat(m))`
summed over transverse-zero modes `k = (k_1, 0, 0)` with `k_1 != 0`. -/
def sixModePlanePressureScaled : ℤ :=
  sixModeFullPlane.foldl (fun acc1 ⟨h, wh⟩ =>
    sixModeFullPlane.foldl (fun acc ⟨m, wm⟩ =>
      let k1 := h.1 + m.1
      let k2 := h.2.1 + m.2.1
      let k3 := h.2.2 + m.2.2
      if k1 ≠ 0 ∧ k2 = 0 ∧ k3 = 0 then
        let dot1 := k1 * wh.1 + k2 * wh.2.1 + k3 * wh.2.2
        let dot2 := k1 * wm.1 + k2 * wm.2.1 + k3 * wm.2.2
        acc - (dot1 * dot2) / (k1 * k1)
      else acc) acc1) 0

def sixModeDividesExact : Bool :=
  sixModeFullPlane.all fun ⟨h, wh⟩ =>
    sixModeFullPlane.all fun ⟨m, wm⟩ =>
      let k1 := h.1 + m.1
      let k2 := h.2.1 + m.2.1
      let k3 := h.2.2 + m.2.2
      if k1 ≠ 0 ∧ k2 = 0 ∧ k3 = 0 then
        let dot1 := k1 * wh.1 + k2 * wh.2.1 + k3 * wh.2.2
        let dot2 := k1 * wm.1 + k2 * wm.2.1 + k3 * wm.2.2
        decide ((dot1 * dot2) % (k1 * k1) = 0)
      else true

theorem sixModeFullPlane_solenoidal :
    sixModeFullPlane.all (fun ⟨k, w⟩ => decide (k.1 * w.1 + k.2.1 * w.2.1 + k.2.2 * w.2.2 = 0)) = true := by
  decide

theorem sixModeFullPlane_hermitian :
    sixModeFullPlane.all (fun ⟨k, w⟩ => sixModeFullPlane.contains ((-k.1, -k.2.1, -k.2.2), w)) = true := by
  decide

theorem sixModeFullPlane_divides_exact : sixModeDividesExact = true := by decide
theorem sixModeFullPlane_E2_val : sixModeE2Scaled = 64 := by decide
theorem sixModeFullPlane_plane_pressure_val : sixModePlanePressureScaled = -36 := by decide

/-- Refutation 2 of H3 (in-house legacy `1/2`-factor seam hazard): passing the per-area
full-plane constant `385296 / 10^9` directly into a legacy `(A / 2) * p_coeff` slot halves it
to `192648 / 10^9`, admitting the rounded grid-20 Rust pressure budget `203 / 2^20`, which is
strictly violated by the explicit 6-mode solenoidal real full-plane witness `sixModeFullPlane`
(computed ratio `|-36| / ((2 pi)^4 * 64) = 9 / (256 pi^4)`). -/
theorem legacy_half_factor_seam_hazard_refuted :
    (1 / 2 : ℝ) * ((385296 : ℝ) / 10 ^ 9) < (203 : ℝ) / 1048576
    ∧ (203 : ℝ) / 1048576 <
      |(sixModePlanePressureScaled : ℝ)| / ((2 * Real.pi) ^ 4 * (sixModeE2Scaled : ℝ)) := by
  constructor
  · norm_num
  · rw [sixModeFullPlane_plane_pressure_val, sixModeFullPlane_E2_val]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    have hpow : (2 * Real.pi) ^ 4 < (2 * (3.15 : ℝ)) ^ 4 := by gcongr
    have hsimp : |((-36 : ℤ) : ℝ)| / ((2 * Real.pi) ^ 4 * ((64 : ℤ) : ℝ)) =
        9 / (16 * (2 * Real.pi) ^ 4) := by
      norm_num
      field_simp
      ring
    rw [hsimp]
    have hstep : 9 / (16 * (2 * (3.15 : ℝ)) ^ 4) < 9 / (16 * (2 * Real.pi) ^ 4) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hnum : (203 : ℝ) / 1048576 < 9 / (16 * (2 * (3.15 : ℝ)) ^ 4) := by norm_num
    linarith

end FullPlaneSixModeWitness

section TaylorGreenTraction

/-- First velocity component `u_1(x_1, x_2) = sin(2 pi x_1) cos(2 pi x_2)` of the stationary
2D-in-3D Taylor-Green vortex on `T_1^3`. -/
noncomputable def tgU1 (x1 x2 : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x1) * Real.cos (2 * Real.pi * x2)

/-- Second velocity component `u_2(x_1, x_2) = -cos(2 pi x_1) sin(2 pi x_2)`. -/
noncomputable def tgU2 (x1 x2 : ℝ) : ℝ :=
  -Real.cos (2 * Real.pi * x1) * Real.sin (2 * Real.pi * x2)

/-- Mean-zero Taylor-Green pressure `p(x_1, x_2) = (1/4)(cos(4 pi x_1) + cos(4 pi x_2))`. -/
noncomputable def tgP (x1 x2 : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (Real.cos (4 * Real.pi * x1) + Real.cos (4 * Real.pi * x2))

noncomputable def tgDu1Dx1 (x1 x2 : ℝ) : ℝ :=
  2 * Real.pi * Real.cos (2 * Real.pi * x1) * Real.cos (2 * Real.pi * x2)

noncomputable def tgDu1Dx2 (x1 x2 : ℝ) : ℝ :=
  -2 * Real.pi * Real.sin (2 * Real.pi * x1) * Real.sin (2 * Real.pi * x2)

noncomputable def tgDu2Dx1 (x1 x2 : ℝ) : ℝ :=
  2 * Real.pi * Real.sin (2 * Real.pi * x1) * Real.sin (2 * Real.pi * x2)

noncomputable def tgDu2Dx2 (x1 x2 : ℝ) : ℝ :=
  -2 * Real.pi * Real.cos (2 * Real.pi * x1) * Real.cos (2 * Real.pi * x2)

noncomputable def tgDpDx1 (x1 _x2 : ℝ) : ℝ :=
  -Real.pi * Real.sin (4 * Real.pi * x1)

noncomputable def tgDpDx2 (_x1 x2 : ℝ) : ℝ :=
  -Real.pi * Real.sin (4 * Real.pi * x2)

/-- Normal traction integrand `tau_11(0, x_2, x_3) = -p(0, x_2) + 2 nu (du_1/dx_1)(0, x_2)`
on the plane `x_1 = 0`. -/
noncomputable def tgTraction11 (nu x2 _x3 : ℝ) : ℝ :=
  -tgP 0 x2 + 2 * nu * tgDu1Dx1 0 x2

theorem hasDerivAt_tgU1_x1 (x1 x2 : ℝ) :
    HasDerivAt (fun t => tgU1 t x2) (tgDu1Dx1 x1 x2) x1 := by
  unfold tgU1 tgDu1Dx1
  have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) x1 := by
    simpa using (hasDerivAt_id x1).const_mul (2 * Real.pi)
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * x1)).comp x1 hlin
  simpa [mul_assoc, mul_left_comm, mul_comm] using hsin.mul_const (Real.cos (2 * Real.pi * x2))

theorem hasDerivAt_tgU1_x2 (x1 x2 : ℝ) :
    HasDerivAt (fun t => tgU1 x1 t) (tgDu1Dx2 x1 x2) x2 := by
  unfold tgU1 tgDu1Dx2
  have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) x2 := by
    simpa using (hasDerivAt_id x2).const_mul (2 * Real.pi)
  have hcos := (Real.hasDerivAt_cos (2 * Real.pi * x2)).comp x2 hlin
  have hmul := hcos.const_mul (Real.sin (2 * Real.pi * x1))
  refine hmul.congr_deriv ?_
  ring

theorem hasDerivAt_tgU2_x1 (x1 x2 : ℝ) :
    HasDerivAt (fun t => tgU2 t x2) (tgDu2Dx1 x1 x2) x1 := by
  unfold tgU2 tgDu2Dx1
  have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) x1 := by
    simpa using (hasDerivAt_id x1).const_mul (2 * Real.pi)
  have hcos := ((Real.hasDerivAt_cos (2 * Real.pi * x1)).comp x1 hlin).neg
  have hmul := hcos.mul_const (Real.sin (2 * Real.pi * x2))
  refine hmul.congr_deriv ?_
  ring

theorem hasDerivAt_tgU2_x2 (x1 x2 : ℝ) :
    HasDerivAt (fun t => tgU2 x1 t) (tgDu2Dx2 x1 x2) x2 := by
  unfold tgU2 tgDu2Dx2
  have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) x2 := by
    simpa using (hasDerivAt_id x2).const_mul (2 * Real.pi)
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * x2)).comp x2 hlin
  have hmul := hsin.const_mul (-Real.cos (2 * Real.pi * x1))
  refine hmul.congr_deriv ?_
  ring

theorem hasDerivAt_tgP_x1 (x1 x2 : ℝ) :
    HasDerivAt (fun t => tgP t x2) (tgDpDx1 x1 x2) x1 := by
  unfold tgP tgDpDx1
  have hlin : HasDerivAt (fun t : ℝ => 4 * Real.pi * t) (4 * Real.pi) x1 := by
    simpa using (hasDerivAt_id x1).const_mul (4 * Real.pi)
  have hcos := (Real.hasDerivAt_cos (4 * Real.pi * x1)).comp x1 hlin
  have hadd := hcos.add_const (Real.cos (4 * Real.pi * x2))
  have hmul := hadd.const_mul (1 / 4 : ℝ)
  refine hmul.congr_deriv ?_
  ring

theorem hasDerivAt_tgP_x2 (x1 x2 : ℝ) :
    HasDerivAt (fun t => tgP x1 t) (tgDpDx2 x1 x2) x2 := by
  unfold tgP tgDpDx2
  have hlin : HasDerivAt (fun t : ℝ => 4 * Real.pi * t) (4 * Real.pi) x2 := by
    simpa using (hasDerivAt_id x2).const_mul (4 * Real.pi)
  have hcos := (Real.hasDerivAt_cos (4 * Real.pi * x2)).comp x2 hlin
  have hadd := hcos.const_add (Real.cos (4 * Real.pi * x1))
  have hmul := hadd.const_mul (1 / 4 : ℝ)
  refine hmul.congr_deriv ?_
  ring

/-- The Taylor-Green velocity field is identically divergence-free (`du_1/dx_1 + du_2/dx_2 = 0`). -/
theorem tg_div_free (x1 x2 : ℝ) :
    tgDu1Dx1 x1 x2 + tgDu2Dx2 x1 x2 = 0 := by
  unfold tgDu1Dx1 tgDu2Dx2
  ring

/-- The Taylor-Green pressure `p = +(1/4)(cos(4 pi x_1) + cos(4 pi x_2))` satisfies the exact
stationary Euler balance `nabla p = -(u . nabla) u` everywhere on `R^2`, fixing the pressure sign. -/
theorem tg_euler_pressure_balance (x1 x2 : ℝ) :
    tgDpDx1 x1 x2 = -(tgU1 x1 x2 * tgDu1Dx1 x1 x2 + tgU2 x1 x2 * tgDu1Dx2 x1 x2) ∧
    tgDpDx2 x1 x2 = -(tgU1 x1 x2 * tgDu2Dx1 x1 x2 + tgU2 x1 x2 * tgDu2Dx2 x1 x2) := by
  unfold tgDpDx1 tgDpDx2 tgU1 tgU2 tgDu1Dx1 tgDu1Dx2 tgDu2Dx1 tgDu2Dx2
  have hsin1 : Real.sin (4 * Real.pi * x1) =
      2 * Real.sin (2 * Real.pi * x1) * Real.cos (2 * Real.pi * x1) := by
    have h4 : 4 * Real.pi * x1 = 2 * (2 * Real.pi * x1) := by ring
    rw [h4, Real.sin_two_mul]
  have hsin2 : Real.sin (4 * Real.pi * x2) =
      2 * Real.sin (2 * Real.pi * x2) * Real.cos (2 * Real.pi * x2) := by
    have h4 : 4 * Real.pi * x2 = 2 * (2 * Real.pi * x2) := by ring
    rw [h4, Real.sin_two_mul]
  have hid1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x1)
  have hid2 := Real.sin_sq_add_cos_sq (2 * Real.pi * x2)
  constructor
  · rw [hsin1]
    linear_combination
      2 * Real.pi * Real.sin (2 * Real.pi * x1) * Real.cos (2 * Real.pi * x1) * hid2
  · rw [hsin2]
    linear_combination
      2 * Real.pi * Real.sin (2 * Real.pi * x2) * Real.cos (2 * Real.pi * x2) * hid1

/-- Exact pressure contribution to the normal traction over `x_1 = 0, [0, 1/4] x [0, 1/2]`:
`int_0^{1/2} int_0^{1/4} (-p(0, x_2)) dx_2 dx_3 = -1/32`. -/
theorem taylor_green_pressure_patch_integral :
    (∫ _x3 in (0 : ℝ)..(1 / 2 : ℝ), ∫ x2 in (0 : ℝ)..(1 / 4 : ℝ), (-tgP 0 x2)) =
      -(1 / 32 : ℝ) := by
  have hinner :
      (∫ x2 in (0 : ℝ)..(1 / 4 : ℝ), (-tgP 0 x2)) = -(1 / 16 : ℝ) := by
    let F : ℝ → ℝ := fun x2 =>
      -(1 / 4 : ℝ) * x2 - (1 / (16 * Real.pi)) * Real.sin (4 * Real.pi * x2)
    have hderiv : ∀ x2 ∈ Set.uIcc (0 : ℝ) (1 / 4 : ℝ), HasDerivAt F (-tgP 0 x2) x2 := by
      intro x2 _
      have hlin : HasDerivAt (fun t : ℝ => 4 * Real.pi * t) (4 * Real.pi) x2 := by
        simpa using (hasDerivAt_id x2).const_mul (4 * Real.pi)
      have hsin := (Real.hasDerivAt_sin (4 * Real.pi * x2)).comp x2 hlin
      have hterm1 : HasDerivAt (fun t : ℝ => -(1 / 4 : ℝ) * t) (-(1 / 4 : ℝ)) x2 := by
        simpa using (hasDerivAt_id x2).const_mul (-(1 / 4 : ℝ))
      have hterm2 := hsin.const_mul (1 / (16 * Real.pi))
      have hsub := hterm1.sub hterm2
      refine hsub.congr_deriv ?_
      unfold tgP
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      simp only [mul_zero, Real.cos_zero]
      field_simp [hpi]
      ring
    have hint : IntervalIntegrable (fun x2 : ℝ => -tgP 0 x2) MeasureTheory.volume 0 (1 / 4) := by
      unfold tgP
      exact (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 4))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have h4 : 4 * Real.pi * (1 / 4 : ℝ) = Real.pi := by ring
    rw [h4, Real.sin_pi]
    simp only [mul_zero, Real.sin_zero]
    ring
  simp only [hinner, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Exact viscous contribution to the normal traction over `x_1 = 0, [0, 1/4] x [0, 1/2]`:
`int_0^{1/2} int_0^{1/4} (2 nu (du_1/dx_1)(0, x_2)) dx_2 dx_3 = nu`. -/
theorem taylor_green_viscous_patch_integral (nu : ℝ) :
    (∫ _x3 in (0 : ℝ)..(1 / 2 : ℝ), ∫ x2 in (0 : ℝ)..(1 / 4 : ℝ), (2 * nu * tgDu1Dx1 0 x2)) =
      nu := by
  have hinner :
      (∫ x2 in (0 : ℝ)..(1 / 4 : ℝ), (2 * nu * tgDu1Dx1 0 x2)) = 2 * nu := by
    let F : ℝ → ℝ := fun x2 => 2 * nu * Real.sin (2 * Real.pi * x2)
    have hderiv : ∀ x2 ∈ Set.uIcc (0 : ℝ) (1 / 4 : ℝ),
        HasDerivAt F (2 * nu * tgDu1Dx1 0 x2) x2 := by
      intro x2 _
      have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) x2 := by
        simpa using (hasDerivAt_id x2).const_mul (2 * Real.pi)
      have hsin := (Real.hasDerivAt_sin (2 * Real.pi * x2)).comp x2 hlin
      have hmul := hsin.const_mul (2 * nu)
      refine hmul.congr_deriv ?_
      unfold tgDu1Dx1
      simp only [mul_zero, Real.cos_zero]
      ring
    have hint : IntervalIntegrable (fun x2 : ℝ => 2 * nu * tgDu1Dx1 0 x2)
        MeasureTheory.volume 0 (1 / 4) := by
      unfold tgDu1Dx1
      exact (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 4))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have h2 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [h2, Real.sin_pi_div_two, mul_zero, Real.sin_zero]
    ring
  simp only [hinner, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Positive bridge for H3 (exact physical normalization control): integrating the explicit
stationary Taylor-Green normal traction `tau_11(0, x_2, x_3) = -p(0, x_2) + 2 nu (du_1/dx_1)(0, x_2)`
(with `div u = 0` and `nabla p = -(u . nabla) u` verified above) over the patch
`[0, 1/4] x [0, 1/2]` gives identically `J = nu - 1/32`. -/
theorem taylor_green_exact_traction_control (nu : ℝ) :
    (∫ x3 in (0 : ℝ)..(1 / 2 : ℝ), ∫ x2 in (0 : ℝ)..(1 / 4 : ℝ), tgTraction11 nu x2 x3) =
      nu - 1 / 32 := by
  have hintP : IntervalIntegrable (fun x2 : ℝ => -tgP 0 x2) MeasureTheory.volume 0 (1 / 4) := by
    unfold tgP
    exact (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 4))
  have hintV : IntervalIntegrable (fun x2 : ℝ => 2 * nu * tgDu1Dx1 0 x2)
      MeasureTheory.volume 0 (1 / 4) := by
    unfold tgDu1Dx1
    exact (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 4))
  have hsplit :
      (∫ x3 in (0 : ℝ)..(1 / 2 : ℝ), ∫ x2 in (0 : ℝ)..(1 / 4 : ℝ), tgTraction11 nu x2 x3) =
        (∫ _x3 in (0 : ℝ)..(1 / 2 : ℝ), ∫ x2 in (0 : ℝ)..(1 / 4 : ℝ), (-tgP 0 x2)) +
        (∫ _x3 in (0 : ℝ)..(1 / 2 : ℝ), ∫ x2 in (0 : ℝ)..(1 / 4 : ℝ), (2 * nu * tgDu1Dx1 0 x2)) := by
    have hinner : ∀ _x3 : ℝ,
        (∫ x2 in (0 : ℝ)..(1 / 4 : ℝ), tgTraction11 nu x2 _x3) =
          (∫ x2 in (0 : ℝ)..(1 / 4 : ℝ), (-tgP 0 x2)) +
          (∫ x2 in (0 : ℝ)..(1 / 4 : ℝ), (2 * nu * tgDu1Dx1 0 x2)) := by
      intro _x3
      unfold tgTraction11
      exact intervalIntegral.integral_add hintP hintV
    simp_rw [hinner]
    exact intervalIntegral.integral_add
      intervalIntegrable_const intervalIntegrable_const
  rw [hsplit, taylor_green_pressure_patch_integral, taylor_green_viscous_patch_integral]
  ring

end TaylorGreenTraction

/-! ## H4: Exact `HasDerivAt` Peano 4th-Derivative Bounds, `O_h` Bijection, & `R=4` vs. `R=8` -/

/-- Refutation 1 of H4 (Agmon rounding-order trap): multiplying the already-rounded
`C_WA = 418322 / 2^20` by `sqrt(2/3)` strictly exceeds `C_A_sol = 341558 / 2^20`,
proved by exact integer arithmetic `2 * 418322^2 > 3 * 341558^2`. -/
theorem agmon_rounding_order_trap_refuted :
    (3 : ℕ) * 341558 ^ 2 < 2 * 418322 ^ 2 := by
  decide

section PeanoFourthDerivatives

/-- The face-shell integrand `f(x, y) = (1 + x^2 + y^2)^{-2}` in the Peano quadrature remainder. -/
noncomputable def peanoF (x y : ℝ) : ℝ := 1 / (1 + x ^ 2 + y ^ 2) ^ 2

noncomputable def peanoF_x (x y : ℝ) : ℝ := -4 * x / (1 + x ^ 2 + y ^ 2) ^ 3

noncomputable def peanoF_xx (x y : ℝ) : ℝ :=
  4 * (5 * x ^ 2 - (1 + y ^ 2)) / (1 + x ^ 2 + y ^ 2) ^ 4

noncomputable def peanoF_xxx (x y : ℝ) : ℝ :=
  24 * x * (3 * (1 + y ^ 2) - 5 * x ^ 2) / (1 + x ^ 2 + y ^ 2) ^ 5

/-- Exact pure fourth partial derivative `d^4/dx^4 (1 + x^2 + y^2)^{-2}`. -/
noncomputable def peanoF_xxxx (x y : ℝ) : ℝ :=
  24 * (3 * (1 + y ^ 2) ^ 2 - 42 * x ^ 2 * (1 + y ^ 2) + 35 * x ^ 4) /
    (1 + x ^ 2 + y ^ 2) ^ 6

noncomputable def peanoF_xxy (x y : ℝ) : ℝ :=
  24 * y * (1 + y ^ 2 - 7 * x ^ 2) / (1 + x ^ 2 + y ^ 2) ^ 5

/-- Exact mixed fourth partial derivative `d^4/(dx^2 dy^2) (1 + x^2 + y^2)^{-2}`. -/
noncomputable def peanoF_xxyy (x y : ℝ) : ℝ :=
  24 * (1 - 6 * x ^ 2 - 6 * y ^ 2 - 7 * x ^ 4 - 7 * y ^ 4 + 66 * x ^ 2 * y ^ 2) /
    (1 + x ^ 2 + y ^ 2) ^ 6

private theorem s_pos (x y : ℝ) : 0 < 1 + x ^ 2 + y ^ 2 := by positivity
private theorem s_ne (x y : ℝ) : 1 + x ^ 2 + y ^ 2 ≠ 0 := (s_pos x y).ne'

private theorem hasDerivAt_s_x (x y : ℝ) :
    HasDerivAt (fun t : ℝ => 1 + t ^ 2 + y ^ 2) (2 * x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  simpa using ((h1.const_add 1).add_const (y ^ 2))

private theorem hasDerivAt_s_y (x y : ℝ) :
    HasDerivAt (fun t : ℝ => 1 + x ^ 2 + t ^ 2) (2 * y) y := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  simpa using h1.const_add (1 + x ^ 2)

theorem hasDerivAt_peanoF_x (x y : ℝ) :
    HasDerivAt (fun t => peanoF t y) (peanoF_x x y) x := by
  unfold peanoF peanoF_x
  have hs := hasDerivAt_s_x x y
  have hpow : HasDerivAt (fun t => (1 + t ^ 2 + y ^ 2) ^ 2)
      (2 * (1 + x ^ 2 + y ^ 2) ^ 1 * (2 * x)) x := hs.pow 2
  have hdiv := (hasDerivAt_const x (1 : ℝ)).div hpow (pow_ne_zero 2 (s_ne x y))
  refine hdiv.congr_deriv ?_
  have hne := s_ne x y
  field_simp
  ring

theorem hasDerivAt_peanoF_xx (x y : ℝ) :
    HasDerivAt (fun t => peanoF_x t y) (peanoF_xx x y) x := by
  unfold peanoF_x peanoF_xx
  have hnum : HasDerivAt (fun t : ℝ => -4 * t) (-4) x := by
    simpa using (hasDerivAt_id x).const_mul (-4 : ℝ)
  have hden : HasDerivAt (fun t => (1 + t ^ 2 + y ^ 2) ^ 3)
      (3 * (1 + x ^ 2 + y ^ 2) ^ 2 * (2 * x)) x := (hasDerivAt_s_x x y).pow 3
  have hdiv := hnum.div hden (pow_ne_zero 3 (s_ne x y))
  refine hdiv.congr_deriv ?_
  have hne := s_ne x y
  field_simp
  ring

theorem hasDerivAt_peanoF_xxx (x y : ℝ) :
    HasDerivAt (fun t => peanoF_xx t y) (peanoF_xxx x y) x := by
  unfold peanoF_xx peanoF_xxx
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hnum : HasDerivAt (fun t : ℝ => 4 * (5 * t ^ 2 - (1 + y ^ 2))) (40 * x) x :=
    (((hsq.const_mul 5).sub_const (1 + y ^ 2)).const_mul 4).congr_deriv (by ring)
  have hden : HasDerivAt (fun t => (1 + t ^ 2 + y ^ 2) ^ 4)
      (4 * (1 + x ^ 2 + y ^ 2) ^ 3 * (2 * x)) x := (hasDerivAt_s_x x y).pow 4
  have hdiv := hnum.div hden (pow_ne_zero 4 (s_ne x y))
  refine hdiv.congr_deriv ?_
  have hne := s_ne x y
  field_simp
  ring

theorem hasDerivAt_peanoF_xxxx (x y : ℝ) :
    HasDerivAt (fun t => peanoF_xxx t y) (peanoF_xxxx x y) x := by
  unfold peanoF_xxx peanoF_xxxx
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hlin : HasDerivAt (fun t : ℝ => 24 * t) 24 x := by
    simpa using (hasDerivAt_id x).const_mul (24 : ℝ)
  have hfac : HasDerivAt (fun t : ℝ => 3 * (1 + y ^ 2) - 5 * t ^ 2) (-10 * x) x :=
    ((hasDerivAt_const x (3 * (1 + y ^ 2))).sub (hsq.const_mul 5)).congr_deriv (by ring)
  have hnum := hlin.mul hfac
  have hden : HasDerivAt (fun t => (1 + t ^ 2 + y ^ 2) ^ 5)
      (5 * (1 + x ^ 2 + y ^ 2) ^ 4 * (2 * x)) x := (hasDerivAt_s_x x y).pow 5
  have hdiv := hnum.div hden (pow_ne_zero 5 (s_ne x y))
  refine hdiv.congr_deriv ?_
  have hne := s_ne x y
  dsimp only [Pi.mul_apply]
  field_simp
  ring

theorem hasDerivAt_peanoF_xxy (x y : ℝ) :
    HasDerivAt (fun t => peanoF_xx x t) (peanoF_xxy x y) y := by
  unfold peanoF_xx peanoF_xxy
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have hnum : HasDerivAt (fun t : ℝ => 4 * (5 * x ^ 2 - (1 + t ^ 2))) (-8 * y) y :=
    (((hasDerivAt_const y (5 * x ^ 2)).sub (hsq.const_add 1)).const_mul 4).congr_deriv (by ring)
  have hden : HasDerivAt (fun t => (1 + x ^ 2 + t ^ 2) ^ 4)
      (4 * (1 + x ^ 2 + y ^ 2) ^ 3 * (2 * y)) y := (hasDerivAt_s_y x y).pow 4
  have hdiv := hnum.div hden (pow_ne_zero 4 (s_ne x y))
  refine hdiv.congr_deriv ?_
  have hne := s_ne x y
  field_simp
  ring

theorem hasDerivAt_peanoF_xxyy (x y : ℝ) :
    HasDerivAt (fun t => peanoF_xxy x t) (peanoF_xxyy x y) y := by
  unfold peanoF_xxy peanoF_xxyy
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have hlin : HasDerivAt (fun t : ℝ => 24 * t) 24 y := by
    simpa using (hasDerivAt_id y).const_mul (24 : ℝ)
  have hfac : HasDerivAt (fun t : ℝ => 1 + t ^ 2 - 7 * x ^ 2) (2 * y) y := by
    simpa using (hsq.const_add 1).sub_const (7 * x ^ 2)
  have hnum := hlin.mul hfac
  have hden : HasDerivAt (fun t => (1 + x ^ 2 + t ^ 2) ^ 5)
      (5 * (1 + x ^ 2 + y ^ 2) ^ 4 * (2 * y)) y := (hasDerivAt_s_y x y).pow 5
  have hdiv := hnum.div hden (pow_ne_zero 5 (s_ne x y))
  refine hdiv.congr_deriv ?_
  have hne := s_ne x y
  dsimp only [Pi.mul_apply]
  field_simp
  ring

theorem peanoF_fourth_derivs_at_origin :
    peanoF_xxxx 0 0 = 72 ∧ peanoF_xxyy 0 0 = 24 := by
  unfold peanoF_xxxx peanoF_xxyy
  norm_num

/-- Positive bridge 1 for H4: exact 4th-derivative bounds `|peanoF_xxxx x y| <= 72` and
`|peanoF_xxyy x y| <= 24` on `[0, 1]^2`, where `peanoF_xxxx` and `peanoF_xxyy` are proved to be
the literal 4th partial derivatives of `f(x, y) = (1 + x^2 + y^2)^{-2}` by `HasDerivAt`. -/
theorem peano_f_fourth_deriv_bounds {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |peanoF_xxxx x y| ≤ 72 ∧ |peanoF_xxyy x y| ≤ 24 := by
  have ha0 : 0 ≤ x ^ 2 := sq_nonneg x
  have ha1 : x ^ 2 ≤ 1 := by nlinarith
  have hb0 : 0 ≤ y ^ 2 := sq_nonneg y
  have hb1 : y ^ 2 ≤ 1 := by nlinarith
  set a := x ^ 2
  set b := y ^ 2
  set v := 1 + b
  set s := 1 + a + b
  have hv1 : 1 ≤ v := by dsimp [v]; linarith
  have hs1 : 1 ≤ s := by dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs6_pos : 0 < s ^ 6 := by positivity
  have hs4_le_s6 : s ^ 4 ≤ s ^ 6 := by
    have h1 : 1 ≤ s ^ 2 := by nlinarith
    have h4 : 0 ≤ s ^ 4 := by positivity
    nlinarith
  have hsv : s = a + v := by dsimp [s, v]; ring
  constructor
  · unfold peanoF_xxxx
    have hnum_eq : 24 * (3 * (1 + y ^ 2) ^ 2 - 42 * x ^ 2 * (1 + y ^ 2) + 35 * x ^ 4) /
        (1 + x ^ 2 + y ^ 2) ^ 6 =
        24 * (3 * v ^ 2 - 42 * a * v + 35 * a ^ 2) / s ^ 6 := by
      dsimp [a, b, v, s]; ring
    rw [hnum_eq, abs_div, abs_of_pos hs6_pos, div_le_iff₀ hs6_pos, abs_le]
    constructor
    · -- `-72 s^6 <= 24 (3 v^2 - 42 a v + 35 a^2)` via `3 s^4 + (3 v^2 - 42 a v + 35 a^2) >= 0`
      have hlo : -3 * s ^ 4 ≤ 3 * v ^ 2 - 42 * a * v + 35 * a ^ 2 := by
        have hexp : 3 * s ^ 4 + (3 * v ^ 2 - 42 * a * v + 35 * a ^ 2) =
            (3 * v ^ 4 - 3 * v ^ 2) + (12 * a * v ^ 3 - 12 * a * v) +
            (18 * a ^ 2 * v ^ 2 - 18 * a ^ 2) +
            (6 * (v - (5 / 2 : ℝ) * a) ^ 2 + (31 / 2 : ℝ) * a ^ 2) +
            12 * a ^ 3 * v + 3 * a ^ 4 := by
          rw [hsv]; ring
        have h1 : 0 ≤ 3 * v ^ 4 - 3 * v ^ 2 := by
          have hv_sub : 0 ≤ v - 1 := by linarith
          have hf : 3 * v ^ 4 - 3 * v ^ 2 = 3 * v ^ 2 * (v - 1) * (v + 1) := by ring
          rw [hf]; positivity
        have h2 : 0 ≤ 12 * a * v ^ 3 - 12 * a * v := by
          have hv_sub : 0 ≤ v - 1 := by linarith
          have hf : 12 * a * v ^ 3 - 12 * a * v = 12 * a * v * (v - 1) * (v + 1) := by ring
          rw [hf]; positivity
        have h3 : 0 ≤ 18 * a ^ 2 * v ^ 2 - 18 * a ^ 2 := by
          have hv_sub : 0 ≤ v - 1 := by linarith
          have hf : 18 * a ^ 2 * v ^ 2 - 18 * a ^ 2 = 18 * a ^ 2 * (v - 1) * (v + 1) := by ring
          rw [hf]; positivity
        have h4 : 0 ≤ 6 * (v - (5 / 2 : ℝ) * a) ^ 2 + (31 / 2 : ℝ) * a ^ 2 := by positivity
        have h5 : 0 ≤ 12 * a ^ 3 * v + 3 * a ^ 4 := by positivity
        linarith
      linarith
    · -- `24 (3 v^2 - 42 a v + 35 a^2) <= 72 s^6` via `3 s^4 - (3 v^2 - 42 a v + 35 a^2) >= 0`
      have hhi : 3 * v ^ 2 - 42 * a * v + 35 * a ^ 2 ≤ 3 * s ^ 4 := by
        have hexp : 3 * s ^ 4 - (3 * v ^ 2 - 42 * a * v + 35 * a ^ 2) =
            (3 * v ^ 4 - 3 * v ^ 2) + 12 * a * v ^ 3 +
            (18 * a ^ 2 * v ^ 2 - 18 * a ^ 2) +
            (42 * a * v - 42 * a ^ 2) +
            25 * a ^ 2 + 12 * a ^ 3 * v + 3 * a ^ 4 := by
          rw [hsv]; ring
        have h1 : 0 ≤ 3 * v ^ 4 - 3 * v ^ 2 := by
          have hv_sub : 0 ≤ v - 1 := by linarith
          have hf : 3 * v ^ 4 - 3 * v ^ 2 = 3 * v ^ 2 * (v - 1) * (v + 1) := by ring
          rw [hf]; positivity
        have h2 : 0 ≤ 18 * a ^ 2 * v ^ 2 - 18 * a ^ 2 := by
          have hv_sub : 0 ≤ v - 1 := by linarith
          have hf : 18 * a ^ 2 * v ^ 2 - 18 * a ^ 2 = 18 * a ^ 2 * (v - 1) * (v + 1) := by ring
          rw [hf]; positivity
        have h3 : 0 ≤ 42 * a * v - 42 * a ^ 2 := by
          have hav : 0 ≤ v - a := by linarith
          have hf : 42 * a * v - 42 * a ^ 2 = 42 * a * (v - a) := by ring
          rw [hf]; positivity
        have h4 : 0 ≤ 12 * a * v ^ 3 + 25 * a ^ 2 + 12 * a ^ 3 * v + 3 * a ^ 4 := by positivity
        linarith
      linarith
  · unfold peanoF_xxyy
    have hnum_eq :
        24 * (1 - 6 * x ^ 2 - 6 * y ^ 2 - 7 * x ^ 4 - 7 * y ^ 4 + 66 * x ^ 2 * y ^ 2) /
          (1 + x ^ 2 + y ^ 2) ^ 6 =
        8 * (3 - 18 * a - 18 * b - 21 * a ^ 2 - 21 * b ^ 2 + 198 * a * b) / s ^ 6 := by
      dsimp [a, b, s]; ring
    rw [hnum_eq, abs_div, abs_of_pos hs6_pos, div_le_iff₀ hs6_pos, abs_le]
    constructor
    · have hlo : -3 * s ^ 4 ≤
          3 - 18 * a - 18 * b - 21 * a ^ 2 - 21 * b ^ 2 + 198 * a * b := by
        have h1 : 3 - 18 * a - 18 * b - 21 * a ^ 2 - 21 * b ^ 2 + 198 * a * b +
            3 * s ^ 4 =
            3 * (1 - a - a ^ 2) ^ 2 + 3 * (1 - b - b ^ 2) ^ 2
            + 6 * a ^ 3 + 6 * b ^ 3
            + 234 * a * b + 36 * a ^ 2 * b + 36 * a * b ^ 2
            + 12 * a ^ 3 * b + 18 * a ^ 2 * b ^ 2 + 12 * a * b ^ 3 := by
          dsimp [s]; ring
        have hpos : 0 ≤ 3 * (1 - a - a ^ 2) ^ 2 + 3 * (1 - b - b ^ 2) ^ 2
            + 6 * a ^ 3 + 6 * b ^ 3
            + 234 * a * b + 36 * a ^ 2 * b + 36 * a * b ^ 2
            + 12 * a ^ 3 * b + 18 * a ^ 2 * b ^ 2 + 12 * a * b ^ 3 := by
          positivity
        linarith
      linarith
    · have hhi : 3 - 18 * a - 18 * b - 21 * a ^ 2 - 21 * b ^ 2 + 198 * a * b ≤
          3 * s ^ 4 := by
        have hdiff : 3 * s ^ 4 -
            (3 - 18 * a - 18 * b - 21 * a ^ 2 - 21 * b ^ 2 + 198 * a * b) =
            30 * a + 30 * b + 39 * a ^ 2 + 39 * b ^ 2 - 162 * a * b
            + 12 * a ^ 3 + 12 * b ^ 3 + 36 * a ^ 2 * b + 36 * a * b ^ 2
            + 3 * a ^ 4 + 3 * b ^ 4 + 12 * a ^ 3 * b + 18 * a ^ 2 * b ^ 2 + 12 * a * b ^ 3 := by
          dsimp [s]; ring
        have hquad : 0 ≤ 30 * a + 30 * b + 39 * a ^ 2 + 39 * b ^ 2 - 162 * a * b
            + 36 * a ^ 2 * b + 36 * a * b ^ 2 + 18 * a ^ 2 * b ^ 2 := by
          have hlow : 30 * a * b * (1 - b) + 30 * a * b * (1 - a) ≤
              30 * a * (1 - b) + 30 * b * (1 - a) := by
            have h1 : 0 ≤ 30 * a * (1 - b) ^ 2 := by positivity
            have h2 : 0 ≤ 30 * b * (1 - a) ^ 2 := by positivity
            have h3 : 30 * a * (1 - b) + 30 * b * (1 - a) -
                (30 * a * b * (1 - b) + 30 * a * b * (1 - a)) =
                30 * a * (1 - b) ^ 2 + 30 * b * (1 - a) ^ 2 := by ring
            linarith
          have hpos2 : 0 ≤ 39 * (a - b) ^ 2 + 36 * a * b + 6 * a * b * (a + b) + 18 * a ^ 2 * b ^ 2 := by
            positivity
          linarith
        have hpos3 : 0 ≤ 12 * a ^ 3 + 12 * b ^ 3 + 3 * a ^ 4 + 3 * b ^ 4
            + 12 * a ^ 3 * b + 12 * a * b ^ 3 := by positivity
        linarith
      linarith

end PeanoFourthDerivatives

/-! Positive bridge 2 for H4: exact `O_h`-folding bijection to the full lattice cube
`[-R, R]^3 \ {0}` for arbitrary `R`, alternating-series integral bracket for
`I = int_0^1 (2 + t^2)^{-1} dt`, kernel-checked (`decide`, zero `native_decide`) certificates
for `R = 4` and `R = 8`, and derived clearance/failure inequalities. -/
section HeadAndTail

set_option maxRecDepth 2048

def headScale : ℕ := 2 ^ 96

structure OhRow where
  weight : ℕ
  den : ℕ
  cap : ℕ
deriving DecidableEq, Repr

def ohWeight (a b c : ℕ) : ℕ :=
  let perms := if a = c then 1 else if a = b ∨ b = c then 3 else 6
  let signs := (if a = 0 then 1 else 2) *
               (if b = 0 then 1 else 2) * (if c = 0 then 1 else 2)
  perms * signs

def mkOhRow (a b c : ℕ) : OhRow :=
  let w := ohWeight a b c
  let d := (a * a + b * b + c * c) ^ 2
  ⟨w, d, (w * headScale + d - 1) / d⟩

def ohTriples (radius : ℕ) : List (ℕ × ℕ × ℕ) := do
  let j ← List.range radius
  let a := j + 1
  let b ← List.range (a + 1)
  let c ← List.range (b + 1)
  pure (a, b, c)

def ohRows (radius : ℕ) : List OhRow :=
  (ohTriples radius).map fun t => mkOhRow t.1 t.2.1 t.2.2

def ohRowGood (r : OhRow) : Bool :=
  decide (0 < r.den ∧ r.weight * headScale ≤ r.cap * r.den)

def ohScaledSum : List OhRow → ℚ
  | [] => 0
  | r :: rest => (r.weight : ℚ) * (headScale : ℚ) / (r.den : ℚ) + ohScaledSum rest

def ohUnits : List OhRow → ℕ
  | [] => 0
  | r :: rest => r.cap + ohUnits rest

theorem ohRow_sound (r : OhRow) (h : ohRowGood r = true) :
    (r.weight : ℚ) * (headScale : ℚ) / (r.den : ℚ) ≤ (r.cap : ℚ) := by
  have hc : 0 < r.den ∧ r.weight * headScale ≤ r.cap * r.den := of_decide_eq_true h
  have hd : 0 < (r.den : ℚ) := by exact_mod_cast hc.1
  apply (div_le_iff₀ hd).2
  exact_mod_cast hc.2

theorem ohList_sound (rs : List OhRow) (h : rs.all ohRowGood = true) :
    ohScaledSum rs ≤ (ohUnits rs : ℚ) := by
  induction rs with
  | nil => simp [ohScaledSum, ohUnits]
  | cons r rest ih =>
    have hr : ohRowGood r = true := by cases hgr : ohRowGood r <;> simp_all
    have ht : rest.all ohRowGood = true := by simpa [hr] using h
    simpa only [ohScaledSum, ohUnits, Nat.cast_add] using
      add_le_add (ohRow_sound r hr) (ih ht)

/-- Nonzero integer lattice cube `[-R, R]^3 \ {0}`. -/
noncomputable def cubeBox (R : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(R : ℤ)) R ×ˢ (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R)).erase (0, 0, 0)

/-- Sort three natural numbers in descending order `(a, b, c)` with `a >= b >= c`. -/
def sort3Desc (x y z : ℕ) : ℕ × ℕ × ℕ :=
  if y ≤ x then
    if z ≤ y then (x, y, z)
    else if z ≤ x then (x, z, y)
    else (z, x, y)
  else
    if z ≤ x then (y, x, z)
    else if z ≤ y then (y, z, x)
    else (z, y, x)

def sortAbsTriple (p : ℤ × ℤ × ℤ) : ℕ × ℕ × ℕ :=
  sort3Desc p.1.natAbs p.2.1.natAbs p.2.2.natAbs

private def signVals (n : ℕ) : Finset ℤ :=
  if n = 0 then {0} else {(n : ℤ), -(n : ℤ)}

private def permSet (a b c : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}

private def ohOrbit (a b c : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (permSet a b c).biUnion fun t =>
    signVals t.1 ×ˢ (signVals t.2.1 ×ˢ signVals t.2.2)

private theorem card_signVals (n : ℕ) :
    (signVals n).card = if n = 0 then 1 else 2 := by
  unfold signVals
  split_ifs with h
  · simp
  · rw [Finset.card_pair]
    omega

private theorem mem_signVals_iff (n : ℕ) (z : ℤ) : z ∈ signVals n ↔ z.natAbs = n := by
  unfold signVals
  split_ifs with h
  · subst h; simp
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> simp
    · intro hz
      rcases Int.natAbs_eq z with hpos | hneg
      · left; omega
      · right; omega

private theorem sort3Desc_spec (x y z : ℕ) :
    let t := sort3Desc x y z
    t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1
    ∧ t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2 = x * x + y * y + z * z
    ∧ (x, y, z) ∈ permSet t.1 t.2.1 t.2.2 := by
  unfold sort3Desc permSet
  split_ifs <;> refine ⟨by dsimp only; omega, by dsimp only; omega, by simp [add_comm, add_left_comm, add_assoc], by simp⟩

private theorem sort3Desc_mem_permSet_iff {a b c x y z : ℕ} (hcb : c ≤ b) (hba : b ≤ a) :
    sort3Desc x y z = (a, b, c) ↔ (x, y, z) ∈ permSet a b c := by
  constructor
  · intro h
    have hs := sort3Desc_spec x y z
    rw [h] at hs
    exact hs.2.2.2
  · intro hmem
    unfold permSet at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    unfold sort3Desc
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      split_ifs <;> ext <;> dsimp <;> omega

private theorem card_permSet {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a) :
    (permSet a b c).card = if a = c then 1 else if a = b ∨ b = c then 3 else 6 := by
  unfold permSet
  by_cases hac : a = c
  · have hab : a = b := by omega
    subst hac hab
    simp
  · by_cases hab : a = b
    · subst hab
      simp only [hac, ↓reduceIte, true_or]
      have hset : ({(a, a, c), (a, c, a), (a, a, c), (a, c, a), (c, a, a), (c, a, a)} :
          Finset (ℕ × ℕ × ℕ)) = {(a, a, c), (a, c, a), (c, a, a)} := by
        ext p; simp
      rw [hset]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp [hac]
    · by_cases hbc : b = c
      · subst hbc
        simp only [hac, ↓reduceIte, or_true]
        have hset : ({(a, b, b), (a, b, b), (b, a, b), (b, b, a), (b, a, b), (b, b, a)} :
            Finset (ℕ × ℕ × ℕ)) = {(a, b, b), (b, a, b), (b, b, a)} := by
          ext p; simp
        rw [hset]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp; omega
        · simp [hab]
      · simp only [hac, hab, hbc, or_self, ↓reduceIte]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp; omega
        · simp; omega
        · simp; omega
        · simp; omega
        · simp; omega

private theorem card_ohOrbit {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a) :
    (ohOrbit a b c).card = ohWeight a b c := by
  unfold ohOrbit ohWeight
  rw [Finset.card_biUnion]
  · have hconst : ∀ t ∈ permSet a b c,
        (signVals t.1 ×ˢ (signVals t.2.1 ×ˢ signVals t.2.2)).card =
          (if a = 0 then 1 else 2) * (if b = 0 then 1 else 2) * (if c = 0 then 1 else 2) := by
      intro t ht
      rw [Finset.card_product, Finset.card_product, card_signVals, card_signVals, card_signVals]
      unfold permSet at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_permSet hcb hba]
  · intro t1 _ t2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_product, mem_signVals_iff] at hp1 hp2
    apply hne
    ext
    · omega
    · omega
    · omega

private theorem mem_ohTriples_iff (R : ℕ) (t : ℕ × ℕ × ℕ) :
    t ∈ ohTriples R ↔ 1 ≤ t.1 ∧ t.1 ≤ R ∧ t.2.1 ≤ t.1 ∧ t.2.2 ≤ t.2.1 := by
  rcases t with ⟨a, b, c⟩
  unfold ohTriples
  simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_range, List.mem_pure, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, b', hb', c', hc', rfl, rfl, rfl⟩
    omega
  · rintro ⟨ha1, haR, hba, hcb⟩
    refine ⟨a - 1, by omega, b, by omega, c, by omega, by omega, rfl, rfl⟩

private theorem ohTriples_nodup (R : ℕ) : (ohTriples R).Nodup := by
  unfold ohTriples
  simp only [List.bind_eq_flatMap, List.pure_def]
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro j _
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro b _
      rw [List.nodup_flatMap]
      refine ⟨fun c _ => List.nodup_singleton _, ?_⟩
      refine (List.nodup_range (n := b + 1)).imp ?_
      intro c1 c2 hne t ht1 ht2
      simp only [List.mem_singleton] at ht1 ht2
      rw [ht1] at ht2
      exact hne (by injection ht2 with _ h2; injection h2)
    · refine (List.nodup_range (n := j + 1 + 1)).imp ?_
      intro b1 b2 hne t ht1 ht2
      simp only [List.mem_flatMap, List.mem_singleton] at ht1 ht2
      rcases ht1 with ⟨c1, _, rfl⟩
      rcases ht2 with ⟨c2, _, h⟩
      exact hne (by injection h with _ h2; injection h2)
  · refine (List.nodup_range (n := R)).imp ?_
    intro j1 j2 hne t ht1 ht2
    simp only [List.mem_flatMap, List.mem_singleton] at ht1 ht2
    rcases ht1 with ⟨b1, _, c1, _, rfl⟩
    rcases ht2 with ⟨b2, _, c2, _, h⟩
    have : j1 + 1 = j2 + 1 := by injection h
    exact hne (by omega)

private theorem filter_cubeBox_eq_ohOrbit {R a b c : ℕ}
    (ha1 : 1 ≤ a) (haR : a ≤ R) (hba : b ≤ a) (hcb : c ≤ b) :
    (cubeBox R).filter (fun p => sortAbsTriple p = (a, b, c)) = ohOrbit a b c := by
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, cubeBox, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc,
    sortAbsTriple, sort3Desc_mem_permSet_iff hcb hba, ohOrbit, Finset.mem_biUnion,
    mem_signVals_iff]
  constructor
  · rintro ⟨_, hperm⟩
    exact ⟨(x.natAbs, y.natAbs, z.natAbs), hperm, rfl, rfl, rfl⟩
  · rintro ⟨⟨u, v, w⟩, hperm, rfl, rfl, rfl⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hperm⟩
    · intro h0
      have hx0 : x = 0 := by injection h0
      have hy0 : y = 0 := by injection h0 with _ h1; injection h1
      have hz0 : z = 0 := by injection h0 with _ h1; injection h1
      subst hx0 hy0 hz0
      unfold permSet at hperm
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hperm
      rcases hperm with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h1, _⟩ |
        ⟨_, _, h1⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1⟩ <;> omega
    · unfold permSet at hperm
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hperm
      have hxle : x.natAbs ≤ R := by
        rcases hperm with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ |
          ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
      omega
    · unfold permSet at hperm
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hperm
      have hyle : y.natAbs ≤ R := by
        rcases hperm with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ |
          ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega
      omega
    · unfold permSet at hperm
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hperm
      have hzle : z.natAbs ≤ R := by
        rcases hperm with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ |
          ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> omega
      omega

private theorem ohScaledSum_map_triples (ts : List (ℕ × ℕ × ℕ)) :
    ohScaledSum (ts.map fun t => mkOhRow t.1 t.2.1 t.2.2) / (headScale : ℚ) =
      (ts.map fun t =>
        (ohWeight t.1 t.2.1 t.2.2 : ℚ) / (((t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2) ^ 2 : ℕ) : ℚ)).sum := by
  have hs : (headScale : ℚ) ≠ 0 := by norm_num [headScale]
  induction ts with
  | nil => simp [ohScaledSum]
  | cons t rest ih =>
    rw [List.map_cons, ohScaledSum, List.map_cons, List.sum_cons, add_div, ih]
    congr 1
    unfold mkOhRow
    field_simp

/-- Exact `O_h`-folding bijection for arbitrary radius `R`: the full lattice sum of `|k|^{-4}` over
`[-R, R]^3 \ {0}` equals `ohScaledSum (ohRows R) / headScale`. -/
theorem head_covers_cube_box (R : ℕ) :
    ∑ p ∈ cubeBox R,
      ((((p.1 : ℚ) ^ 2 + (p.2.1 : ℚ) ^ 2 + (p.2.2 : ℚ) ^ 2) ^ 2))⁻¹ =
    ohScaledSum (ohRows R) / (headScale : ℚ) := by
  have hmaps : ∀ p ∈ cubeBox R, sortAbsTriple p ∈ (ohTriples R).toFinset := by
    intro ⟨x, y, z⟩ hp
    rw [List.mem_toFinset, mem_ohTriples_iff]
    simp only [cubeBox, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨hne, hx, hy, hz⟩
    have hs := sort3Desc_spec x.natAbs y.natAbs z.natAbs
    have hsum_pos : 0 < x.natAbs * x.natAbs + y.natAbs * y.natAbs + z.natAbs * z.natAbs := by
      by_contra h0
      push Not at h0
      have hx0 : x.natAbs = 0 := by nlinarith
      have hy0 : y.natAbs = 0 := by nlinarith
      have hz0 : z.natAbs = 0 := by nlinarith
      apply hne
      ext <;> simp_all
    set t := sort3Desc x.natAbs y.natAbs z.natAbs
    have ht1_pos : 1 ≤ t.1 := by
      by_contra h0
      have : t.1 = 0 := by omega
      have : t.2.1 = 0 := by omega
      have : t.2.2 = 0 := by omega
      have : t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2 = 0 := by simp [*]
      omega
    have ht1_le : t.1 ≤ R := by
      have hperm := hs.2.2.2
      unfold permSet at hperm
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hperm
      rcases hperm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
    exact ⟨ht1_pos, ht1_le, hs.2.1, hs.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ t ∈ (ohTriples R).toFinset,
      ∑ p ∈ (cubeBox R).filter (fun p => sortAbsTriple p = t),
        ((((p.1 : ℚ) ^ 2 + (p.2.1 : ℚ) ^ 2 + (p.2.2 : ℚ) ^ 2) ^ 2))⁻¹ =
      (ohWeight t.1 t.2.1 t.2.2 : ℚ) /
        (((t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2) ^ 2 : ℕ) : ℚ) := by
    intro ⟨a, b, c⟩ ht
    rw [List.mem_toFinset, mem_ohTriples_iff] at ht
    rcases ht with ⟨ha1, haR, hba, hcb⟩
    have hconst : ∀ p ∈ (cubeBox R).filter (fun p => sortAbsTriple p = (a, b, c)),
        ((((p.1 : ℚ) ^ 2 + (p.2.1 : ℚ) ^ 2 + (p.2.2 : ℚ) ^ 2) ^ 2))⁻¹ =
        ((((a * a + b * b + c * c) ^ 2 : ℕ) : ℚ))⁻¹ := by
      intro ⟨x, y, z⟩ hp
      simp only [Finset.mem_filter, sortAbsTriple] at hp
      have hs := sort3Desc_spec x.natAbs y.natAbs z.natAbs
      rw [hp.2] at hs
      have hq : (x : ℚ) ^ 2 + (y : ℚ) ^ 2 + (z : ℚ) ^ 2 =
          ((a * a + b * b + c * c : ℕ) : ℚ) := by
        have hnat : (x.natAbs * x.natAbs + y.natAbs * y.natAbs + z.natAbs * z.natAbs : ℕ) =
            a * a + b * b + c * c := hs.2.2.1.symm
        have hq' : ((x.natAbs : ℚ) ^ 2 + (y.natAbs : ℚ) ^ 2 + (z.natAbs : ℚ) ^ 2) =
            ((a * a + b * b + c * c : ℕ) : ℚ) := by
          have := congrArg (Nat.cast (R := ℚ)) hnat
          simpa [sq] using this
        have hx2 : (x.natAbs : ℚ) ^ 2 = (x : ℚ) ^ 2 := by simp
        have hy2 : (y.natAbs : ℚ) ^ 2 = (y : ℚ) ^ 2 := by simp
        have hz2 : (z.natAbs : ℚ) ^ 2 = (z : ℚ) ^ 2 := by simp
        linarith
      rw [hq]
      norm_cast
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      filter_cubeBox_eq_ohOrbit ha1 haR hba hcb, card_ohOrbit hcb hba, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hfib, List.sum_toFinset _ (ohTriples_nodup R)]
  unfold ohRows
  rw [ohScaledSum_map_triples]

theorem head4_oh_valid : (ohRows 4).all ohRowGood = true := by decide
theorem head4_oh_count : (ohRows 4).length = 34 := by decide
theorem head4_oh_units : ohUnits (ohRows 4) = 1126996622988227724373821668977 := by decide

theorem head8_oh_valid : (ohRows 8).all ohRowGood = true := by decide
theorem head8_oh_count : (ohRows 8).length = 164 := by decide
theorem head8_oh_units : ohUnits (ohRows 8) = 1212628198831260052284700122471 := by decide

theorem head4_oh_folded_bound :
    ohScaledSum (ohRows 4) ≤ (1126996622988227724373821668977 : ℚ) := by
  simpa only [head4_oh_units, Nat.cast_ofNat] using ohList_sound (ohRows 4) head4_oh_valid

theorem head8_oh_folded_bound :
    ohScaledSum (ohRows 8) ≤ (1212628198831260052284700122471 : ℚ) := by
  simpa only [head8_oh_units, Nat.cast_ofNat] using ohList_sound (ohRows 8) head8_oh_valid

/-- Derived real upper bound on `∑_{k in [-R, R]^3 \ {0}} |k|^{-4}` from the kernel `decide`
`O_h` certificate at scale `2^96`. -/
noncomputable def headUpper (R : ℕ) : ℝ :=
  (ohUnits (ohRows R) : ℝ) / (headScale : ℝ)

theorem cubeBox_sum_le_head8Upper :
    ((∑ p ∈ cubeBox 8,
      ((((p.1 : ℚ) ^ 2 + (p.2.1 : ℚ) ^ 2 + (p.2.2 : ℚ) ^ 2) ^ 2))⁻¹ : ℚ) : ℝ) ≤
    headUpper 8 := by
  rw [head_covers_cube_box 8]
  unfold headUpper
  have hq : ohScaledSum (ohRows 8) / (headScale : ℚ) ≤
      (ohUnits (ohRows 8) : ℚ) / (headScale : ℚ) := by
    rw [head8_oh_units]
    exact div_le_div_of_nonneg_right head8_oh_folded_bound (by positivity)
  have hr : ((ohScaledSum (ohRows 8) / (headScale : ℚ) : ℚ) : ℝ) ≤
      (((ohUnits (ohRows 8) : ℚ) / (headScale : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hq
  simpa only [Rat.cast_div, Rat.cast_natCast] using hr

/-- Alternating partial sum of `I = int_0^1 (2 + t^2)^{-1} dt`. -/
noncomputable def peanoIPartial (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, ((-1 : ℝ) ^ k) / ((2 : ℝ) ^ (k + 1) * (2 * (k : ℝ) + 1))

private theorem geom_alt_ident (m : ℕ) (u : ℝ) (hu : 1 + u ≠ 0) :
    (1 + u)⁻¹ = (∑ k ∈ Finset.range m, (-u) ^ k) + (-u) ^ m / (1 + u) := by
  have h1 : (∑ k ∈ Finset.range m, (-u) ^ k) * (1 + u) = 1 - (-u) ^ m := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  field_simp
  linarith

/-- Certified alternating-series bracket for `I = int_0^1 (2 + t^2)^{-1} dt`:
`peanoIPartial 12 <= I <= peanoIPartial 13`. -/
theorem peano_I_bracket :
    peanoIPartial 12 ≤ (∫ t in (0 : ℝ)..1, (2 + t ^ 2)⁻¹)
    ∧ (∫ t in (0 : ℝ)..1, (2 + t ^ 2)⁻¹) ≤ peanoIPartial 13 := by
  have hint_sum : ∀ m : ℕ,
      (∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range m, ((-1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) * t ^ (2 * k)) =
        peanoIPartial m := by
    intro m
    rw [intervalIntegral.integral_finsetSum]
    · unfold peanoIPartial
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have h0 : (0 : ℝ) ^ (2 * k + 1) = 0 := zero_pow (by omega)
      rw [one_pow, h0, sub_zero]
      push_cast
      have h1 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      have h2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    · intro k _
      exact (continuous_const.mul (continuous_pow (2 * k))).intervalIntegrable 0 1
  have hint_f : IntervalIntegrable (fun t : ℝ => (2 + t ^ 2)⁻¹) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (continuous_const.add (continuous_pow 2)).inv₀ (fun t => (by positivity : (0 : ℝ) < 2 + t ^ 2).ne')
  have hdecomp : ∀ (m : ℕ) (t : ℝ),
      (2 + t ^ 2)⁻¹ =
        (∑ k ∈ Finset.range m, ((-1 : ℝ) ^ k / (2 : ℝ) ^ (k + 1)) * t ^ (2 * k)) +
        ((-1 : ℝ) ^ m * t ^ (2 * m)) / ((2 : ℝ) ^ m * (2 + t ^ 2)) := by
    intro m t
    have hpos : (0 : ℝ) < 1 + t ^ 2 / 2 := by positivity
    have hg := geom_alt_ident m (t ^ 2 / 2) hpos.ne'
    have hlhs : (2 + t ^ 2)⁻¹ = (1 / 2 : ℝ) * (1 + t ^ 2 / 2)⁻¹ := by
      have h2 : 2 + t ^ 2 = 2 * (1 + t ^ 2 / 2) := by ring
      rw [h2, mul_inv]; ring
    have hpow_neg : ∀ k : ℕ, (-(t ^ 2 / 2)) ^ k = ((-1 : ℝ) ^ k * t ^ (2 * k)) / (2 : ℝ) ^ k := by
      intro k
      have : -(t ^ 2 / 2) = ((-1 : ℝ) * t ^ 2) / 2 := by ring
      rw [this, div_pow, mul_pow, ← pow_mul]
    rw [hlhs, hg, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro k _
      rw [hpow_neg k, pow_succ]
      ring
    · rw [hpow_neg m]
      have h2t : (2 + t ^ 2) ≠ 0 := (by positivity : (0 : ℝ) < 2 + t ^ 2).ne'
      have h1t : (1 + t ^ 2 / 2) ≠ 0 := hpos.ne'
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
  constructor
  · rw [← hint_sum 12]
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ hint_f ?_
    · exact (continuous_finsetSum _ fun k _ =>
        continuous_const.mul (continuous_pow (2 * k))).intervalIntegrable 0 1
    · intro t _
      rw [hdecomp 12 t]
      have hrem : 0 ≤ ((-1 : ℝ) ^ 12 * t ^ (2 * 12)) / ((2 : ℝ) ^ 12 * (2 + t ^ 2)) := by
        have h1 : (-1 : ℝ) ^ 12 = 1 := by norm_num
        have h2 : t ^ (2 * 12) = (t ^ 2) ^ 12 := by rw [pow_mul]
        rw [h1, one_mul, h2]
        positivity
      linarith
  · rw [← hint_sum 13]
    refine intervalIntegral.integral_mono_on (by norm_num) hint_f ?_ ?_
    · exact (continuous_finsetSum _ fun k _ =>
        continuous_const.mul (continuous_pow (2 * k))).intervalIntegrable 0 1
    · intro t _
      rw [hdecomp 13 t]
      have hrem : ((-1 : ℝ) ^ 13 * t ^ (2 * 13)) / ((2 : ℝ) ^ 13 * (2 + t ^ 2)) ≤ 0 := by
        have h1 : (-1 : ℝ) ^ 13 = -1 := by norm_num
        have h2 : t ^ (2 * 13) = (t ^ 2) ^ 13 := by rw [pow_mul]
        rw [h1, h2]
        have hnn : 0 ≤ (t ^ 2) ^ 13 / ((2 : ℝ) ^ 13 * (2 + t ^ 2)) := by positivity
        have heq : (-1 * (t ^ 2) ^ 13) / ((2 : ℝ) ^ 13 * (2 + t ^ 2)) =
            -((t ^ 2) ^ 13 / ((2 : ℝ) ^ 13 * (2 + t ^ 2))) := by ring
        linarith
      linarith

/-- Basel/zeta(4)/Peano tail upper bound for shells `R + 1, R + 2, ...` using certified `N = 6`
alternating-series brackets `peanoIPartial 12 <= I <= peanoIPartial 13`. -/
noncomputable def tailUpper (R : ℕ) : ℝ :=
  let P2 : ℝ := Real.pi ^ 2 / 6 - ∑ n ∈ Finset.range R, (1 : ℝ) / ((n : ℝ) + 1) ^ 2
  let P4 : ℝ := Real.pi ^ 4 / 90 - ∑ n ∈ Finset.range R, (1 : ℝ) / ((n : ℝ) + 1) ^ 4
  let P6_hi : ℝ := (1 : ℝ) / (5 * ((R : ℝ) + 1 / 2) ^ 5)
  (24 * peanoIPartial 13) * P2 + (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * peanoIPartial 12) * P4 +
    (44 / 5 : ℝ) * P6_hi

/-- Refutation 2 of H4 (derived directly from `O_h` cube-box heads + Peano/Basel/zeta(4) tails,
with zero hardcoded decimal approximations): the `R = 4` upper bound `headUpper 4 + tailUpper 4`
exceeds the literal `C_W2 = 107996 / 2^20` threshold, whereas `R = 8` (`headUpper 8 + tailUpper 8`)
strictly clears BOTH `C_W2 = 107996 / 2^20` and `C_inf2_sol = 88179 / 2^20`. -/
theorem radius_four_fails_literal_cw2_while_radius_eight_clears :
    headUpper 8 + tailUpper 8 < (4 * Real.pi ^ 2 * ((107996 : ℝ) / 1048576)) ^ 2
    ∧ (4 * Real.pi ^ 2 * ((107996 : ℝ) / 1048576)) ^ 2 < headUpper 4 + tailUpper 4
    ∧ (2 / 3 : ℝ) * (headUpper 8 + tailUpper 8) <
        (4 * Real.pi ^ 2 * ((88179 : ℝ) / 1048576)) ^ 2 := by
  have hpi_lo : (3.1415926535 : ℝ) < Real.pi := by
    have := Real.pi_gt_d20; linarith
  have hpi_hi : Real.pi < (3.1415926536 : ℝ) := by
    have := Real.pi_lt_d20; linarith
  have hpi2_lo : (3.1415926535 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (3.1415926536 : ℝ) ^ 2 := by nlinarith
  have hpi4_lo : (3.1415926535 : ℝ) ^ 4 < Real.pi ^ 4 := by gcongr
  have hpi4_hi : Real.pi ^ 4 < (3.1415926536 : ℝ) ^ 4 := by gcongr
  have hI12 : peanoIPartial 12 = (119306004715 : ℝ) / 274136518656 := by
    unfold peanoIPartial; norm_num [Finset.sum_range_succ]
  have hI13 : peanoIPartial 13 = (5965367163611 : ℝ) / 13706825932800 := by
    unfold peanoIPartial; norm_num [Finset.sum_range_succ]
  have hhead8 : headUpper 8 = (1212628198831260052284700122471 : ℝ) / (2 : ℝ) ^ 96 := by
    unfold headUpper headScale
    rw [head8_oh_units]
    norm_num
  have hhead4 : headUpper 4 = (1126996622988227724373821668977 : ℝ) / (2 : ℝ) ^ 96 := by
    unfold headUpper headScale
    rw [head4_oh_units]
    norm_num
  have hz8_lt : headUpper 8 + tailUpper 8 < (16532360 : ℝ) / 10 ^ 6 := by
    unfold tailUpper
    rw [hhead8, hI12, hI13]
    norm_num [Finset.sum_range_succ] at hpi2_hi hpi4_lo ⊢
    nlinarith
  have hz4_gt : (16533260 : ℝ) / 10 ^ 6 < headUpper 4 + tailUpper 4 := by
    unfold tailUpper
    rw [hhead4, hI12, hI13]
    norm_num [Finset.sum_range_succ] at hpi2_lo hpi4_hi ⊢
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (4 * (3.1415926535 : ℝ) ^ 2 * ((107996 : ℝ) / 1048576)) ^ 2 <
        (4 * Real.pi ^ 2 * ((107996 : ℝ) / 1048576)) ^ 2 := by gcongr
    have h2 : (16532360 : ℝ) / 10 ^ 6 <
        (4 * (3.1415926535 : ℝ) ^ 2 * ((107996 : ℝ) / 1048576)) ^ 2 := by norm_num
    linarith
  · have h1 : (4 * Real.pi ^ 2 * ((107996 : ℝ) / 1048576)) ^ 2 <
        (4 * (3.1415926536 : ℝ) ^ 2 * ((107996 : ℝ) / 1048576)) ^ 2 := by gcongr
    have h2 : (4 * (3.1415926536 : ℝ) ^ 2 * ((107996 : ℝ) / 1048576)) ^ 2 <
        (16533260 : ℝ) / 10 ^ 6 := by norm_num
    linarith
  · have h1 : (4 * (3.1415926535 : ℝ) ^ 2 * ((88179 : ℝ) / 1048576)) ^ 2 <
        (4 * Real.pi ^ 2 * ((88179 : ℝ) / 1048576)) ^ 2 := by gcongr
    have h2 : (2 / 3 : ℝ) * ((16532360 : ℝ) / 10 ^ 6) <
        (4 * (3.1415926535 : ℝ) ^ 2 * ((88179 : ℝ) / 1048576)) ^ 2 := by norm_num
    linarith

/-! ### Complete Lattice-Tail Proof: Every Omitted Shell Beyond Radius `R` Is Bounded by `tailUpper R` -/

/-- The `n`-th cubic shell `{k in [-n, n]^3 : max(|k_1|, |k_2|, |k_3|) = n}` for `n >= 1`. -/
noncomputable def shellBox (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  cubeBox n \ cubeBox (n - 1)

/-- Exact real lattice-shell sum `sum_{max(|k_1|,|k_2|,|k_3|) = n} |k|^{-4}`. -/
noncomputable def shellSum (n : ℕ) : ℝ :=
  ∑ p ∈ shellBox n, (((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 2)⁻¹

/-- 1D composite trapezoid rule with `n` uniform subintervals on `[0, 1]`. -/
noncomputable def trap1D (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
    (g ((k : ℝ) / (n : ℝ)) + g (((k : ℝ) + 1) / (n : ℝ))) / 2

/-- 2D composite trapezoid rule on `[0, 1]^2` with `n x n` uniform cells. -/
noncomputable def trap2D (n : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  trap1D n (fun y => trap1D n (fun x => f x y))

private noncomputable def faceW (n : ℕ) (z : ℤ) : ℝ :=
  if z.natAbs = n then 1 / 2 else 1

private theorem cubeBox_mono {a b : ℕ} (h : a ≤ b) : cubeBox a ⊆ cubeBox b := by
  intro p hp
  simp only [cubeBox, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  exact ⟨hp.1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem cubeBox_sum_split (R M : ℕ) (hRM : R ≤ M) (g : ℤ × ℤ × ℤ → ℝ) :
    (∑ p ∈ cubeBox M, g p) =
      (∑ p ∈ cubeBox R, g p) + ∑ k ∈ Finset.range (M - R), ∑ p ∈ shellBox (R + 1 + k), g p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hRM
  clear hRM
  simp only [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hreassoc :
        (∑ p ∈ cubeBox R, g p) +
          ((∑ x ∈ Finset.range m, ∑ p ∈ shellBox (R + 1 + x), g p) +
            ∑ p ∈ shellBox (R + 1 + m), g p) =
        ((∑ p ∈ cubeBox R, g p) + ∑ x ∈ Finset.range m, ∑ p ∈ shellBox (R + 1 + x), g p) +
          ∑ p ∈ shellBox (R + 1 + m), g p := by ring
    rw [hreassoc, ← ih]
    have hsub : cubeBox (R + m) ⊆ cubeBox (R + (m + 1)) := cubeBox_mono (by omega)
    have hsdiff := Finset.sum_sdiff hsub (f := g)
    have heq : shellBox (R + 1 + m) = cubeBox (R + (m + 1)) \ cubeBox (R + m) := by
      unfold shellBox
      have h1 : R + 1 + m = R + (m + 1) := by omega
      have h2 : R + (m + 1) - 1 = R + m := by omega
      rw [h1, h2]
    rw [heq]
    linarith

private theorem trap1D_eq_endpoint_weights {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    (n : ℝ) * trap1D n g =
      ∑ k ∈ Finset.range (n + 1), (if k = 0 ∨ k = n then (1 / 2 : ℝ) else 1) * g ((k : ℝ) / (n : ℝ)) := by
  unfold trap1D
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, mul_one_div_cancel hn0, one_mul]
  have hsplit : ∀ m : ℕ, 1 ≤ m →
      (∑ k ∈ Finset.range m, (g ((k : ℝ) / (n : ℝ)) + g (((k : ℝ) + 1) / (n : ℝ))) / 2) =
      ∑ k ∈ Finset.range (m + 1),
        (if k = 0 ∨ k = m then (1 / 2 : ℝ) else 1) * g ((k : ℝ) / (n : ℝ)) := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction r with
    | zero =>
      simp only [Nat.add_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num
      ring
    | succ d ih =>
      have hm1 : 1 + (d + 1) = (1 + d) + 1 := by omega
      rw [hm1, Finset.sum_range_succ, ih]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hmid :
          (∑ x ∈ Finset.range (1 + d),
            (if x = 0 ∨ x = 1 + d then (1 / 2 : ℝ) else 1) * g ((x : ℝ) / (n : ℝ))) =
          (∑ x ∈ Finset.range (1 + d),
            (if x = 0 ∨ x = 1 + d + 1 then (1 / 2 : ℝ) else 1) * g ((x : ℝ) / (n : ℝ))) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [Finset.mem_range] at hx
        have h1 : x ≠ 1 + d := by omega
        have h2 : x ≠ 1 + d + 1 := by omega
        simp [h1, h2]
      rw [Finset.sum_range_succ, hmid]
      have hne0 : 1 + d ≠ 0 := by omega
      have hne1 : 1 + d ≠ 1 + d + 1 := by omega
      simp only [hne0, hne1, or_self, or_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
  exact hsplit n hn

private theorem sum_Icc_faceW_even {n : ℕ} (hn : 1 ≤ n) (g : ℤ → ℝ)
    (heven : ∀ z : ℤ, g (-z) = g z) :
    (∑ z ∈ Finset.Icc (-(n : ℤ)) n, faceW n z * g z) =
      2 * ∑ k ∈ Finset.range (n + 1), (if k = 0 ∨ k = n then (1 / 2 : ℝ) else 1) * g (k : ℤ) := by
  have hmaps : ∀ z ∈ Finset.Icc (-(n : ℤ)) n, z.natAbs ∈ Finset.range (n + 1) := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_range] at hk
  by_cases hk0 : k = 0
  · subst hk0
    have hfib : (Finset.Icc (-(n : ℤ)) n).filter (fun z : ℤ => z.natAbs = 0) = {0} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Int.natAbs_eq_zero]
      constructor
      · exact fun h => h.2
      · rintro rfl; refine ⟨⟨by omega, by omega⟩, rfl⟩
    rw [hfib, Finset.sum_singleton]
    have hn0 : (0 : ℕ) ≠ n := by omega
    simp [faceW, hn0]
  · have hfib : (Finset.Icc (-(n : ℤ)) n).filter (fun z : ℤ => z.natAbs = k) = {(k : ℤ), -(k : ℤ)} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hnat⟩
        rcases Int.natAbs_eq z with hpos | hneg
        · left; omega
        · right; omega
      · rintro (rfl | rfl)
        · exact ⟨⟨by omega, by omega⟩, Int.natAbs_natCast k⟩
        · exact ⟨⟨by omega, by omega⟩, by simp⟩
    rw [hfib, Finset.sum_pair (by omega : (k : ℤ) ≠ -(k : ℤ)), heven (k : ℤ)]
    unfold faceW
    simp only [Int.natAbs_natCast, Int.natAbs_neg, hk0, false_or]
    split_ifs <;> ring

private theorem face_sum_eq_four_trap2D {n : ℕ} (hn : 1 ≤ n) :
    (∑ y ∈ Finset.Icc (-(n : ℤ)) n, ∑ z ∈ Finset.Icc (-(n : ℤ)) n,
      faceW n y * faceW n z * ((((n : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ 2))⁻¹) =
    (4 / (n : ℝ) ^ 2) * trap2D n peanoF := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1 : ∀ y : ℤ,
      (∑ z ∈ Finset.Icc (-(n : ℤ)) n,
        faceW n z * ((((n : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ 2))⁻¹) =
      2 * ∑ j ∈ Finset.range (n + 1),
        (if j = 0 ∨ j = n then (1 / 2 : ℝ) else 1) *
          ((((n : ℝ) ^ 2 + (y : ℝ) ^ 2 + ((j : ℤ) : ℝ) ^ 2) ^ 2))⁻¹ := by
    intro y
    exact sum_Icc_faceW_even hn
      (fun z => ((((n : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ 2))⁻¹)
      (fun z => by push_cast; ring)
  have houter :
      (∑ y ∈ Finset.Icc (-(n : ℤ)) n, ∑ z ∈ Finset.Icc (-(n : ℤ)) n,
        faceW n y * faceW n z * ((((n : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ 2))⁻¹) =
      ∑ y ∈ Finset.Icc (-(n : ℤ)) n, faceW n y *
        (2 * ∑ j ∈ Finset.range (n + 1),
          (if j = 0 ∨ j = n then (1 / 2 : ℝ) else 1) *
            ((((n : ℝ) ^ 2 + (y : ℝ) ^ 2 + ((j : ℤ) : ℝ) ^ 2) ^ 2))⁻¹) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← h1 y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [houter, sum_Icc_faceW_even hn _ (fun y => by
    congr 1; refine Finset.sum_congr rfl fun j _ => by push_cast; ring)]
  unfold trap2D
  have htx : ∀ y : ℝ, trap1D n (fun x => peanoF x y) =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range (n + 1),
        (if k = 0 ∨ k = n then (1 / 2 : ℝ) else 1) * peanoF ((k : ℝ) / (n : ℝ)) y := by
    intro y
    have := trap1D_eq_endpoint_weights hn (fun x => peanoF x y)
    field_simp at this ⊢
    linarith
  have hty := trap1D_eq_endpoint_weights hn (fun y => trap1D n (fun x => peanoF x y))
  have htrap2 : trap1D n (fun y => trap1D n (fun x => peanoF x y)) =
      (1 / (n : ℝ) ^ 2) *
        ∑ i ∈ Finset.range (n + 1),
          (if i = 0 ∨ i = n then (1 / 2 : ℝ) else 1) *
            (∑ j ∈ Finset.range (n + 1),
              (if j = 0 ∨ j = n then (1 / 2 : ℝ) else 1) *
                peanoF ((j : ℝ) / (n : ℝ)) ((i : ℝ) / (n : ℝ))) := by
    have hty' : trap1D n (fun y => trap1D n (fun x => peanoF x y)) =
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range (n + 1),
          (if i = 0 ∨ i = n then (1 / 2 : ℝ) else 1) *
            trap1D n (fun x => peanoF x ((i : ℝ) / (n : ℝ))) := by
      field_simp at hty ⊢; linarith
    rw [hty']
    have hpull1 :
        (∑ i ∈ Finset.range (n + 1),
          (if i = 0 ∨ i = n then (1 / 2 : ℝ) else 1) *
            trap1D n (fun x => peanoF x ((i : ℝ) / (n : ℝ)))) =
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range (n + 1),
          (if i = 0 ∨ i = n then (1 / 2 : ℝ) else 1) *
            ∑ j ∈ Finset.range (n + 1),
              (if j = 0 ∨ j = n then (1 / 2 : ℝ) else 1) *
                peanoF ((j : ℝ) / (n : ℝ)) ((i : ℝ) / (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [htx]; ring
    rw [hpull1]; ring
  rw [htrap2]
  have hscale : ∀ i j : ℕ,
      ((((n : ℝ) ^ 2 + ((i : ℤ) : ℝ) ^ 2 + ((j : ℤ) : ℝ) ^ 2) ^ 2))⁻¹ =
        (1 / (n : ℝ) ^ 4) * peanoF ((j : ℝ) / (n : ℝ)) ((i : ℝ) / (n : ℝ)) := by
    intro i j
    unfold peanoF
    push_cast
    have hs1 : 0 < (n : ℝ) ^ 2 + (i : ℝ) ^ 2 + (j : ℝ) ^ 2 := by positivity
    have hs2 : 0 < 1 + ((j : ℝ) / (n : ℝ)) ^ 2 + ((i : ℝ) / (n : ℝ)) ^ 2 := by positivity
    field_simp
    ring
  have hpull2 :
      2 * (∑ i ∈ Finset.range (n + 1),
        (if i = 0 ∨ i = n then (1 / 2 : ℝ) else 1) *
          (2 * ∑ j ∈ Finset.range (n + 1),
            (if j = 0 ∨ j = n then (1 / 2 : ℝ) else 1) *
              ((((n : ℝ) ^ 2 + ((i : ℤ) : ℝ) ^ 2 + ((j : ℤ) : ℝ) ^ 2) ^ 2))⁻¹)) =
      (4 / (n : ℝ) ^ 4) * ∑ i ∈ Finset.range (n + 1),
        (if i = 0 ∨ i = n then (1 / 2 : ℝ) else 1) *
          ∑ j ∈ Finset.range (n + 1),
            (if j = 0 ∨ j = n then (1 / 2 : ℝ) else 1) *
              peanoF ((j : ℝ) / (n : ℝ)) ((i : ℝ) / (n : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner :
        (∑ j ∈ Finset.range (n + 1),
          (if j = 0 ∨ j = n then (1 / 2 : ℝ) else 1) *
            ((((n : ℝ) ^ 2 + ((i : ℤ) : ℝ) ^ 2 + ((j : ℤ) : ℝ) ^ 2) ^ 2))⁻¹) =
        (1 / (n : ℝ) ^ 4) * ∑ j ∈ Finset.range (n + 1),
          (if j = 0 ∨ j = n then (1 / 2 : ℝ) else 1) *
            peanoF ((j : ℝ) / (n : ℝ)) ((i : ℝ) / (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hscale i j]; ring
    rw [hinner]; ring
  rw [hpull2]
  ring

/-- Exact shell-to-trapezoid identity for every cubic shell `n >= 1`:
`shellSum n = (24 / n^2) * trap2D n peanoF + 2 / (9 n^4)`. -/
theorem shell_sum_eq_trapezoid {n : ℕ} (hn : 1 ≤ n) :
    shellSum n = (24 / (n : ℝ) ^ 2) * trap2D n peanoF + 2 / (9 * (n : ℝ) ^ 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let I : Finset ℤ := Finset.Icc (-(n : ℤ)) n
  let g : ℤ × ℤ × ℤ → ℝ := fun p =>
    ((((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 2))⁻¹
  let w6 : ℤ × ℤ × ℤ → ℝ := fun p =>
    (if p.1.natAbs = n then faceW n p.2.1 * faceW n p.2.2 else 0) +
    (if p.2.1.natAbs = n then faceW n p.1 * faceW n p.2.2 else 0) +
    (if p.2.2.natAbs = n then faceW n p.1 * faceW n p.2.1 else 0)
  have hmem_shell : ∀ p : ℤ × ℤ × ℤ,
      p ∈ shellBox n ↔
        p.1 ∈ I ∧ p.2.1 ∈ I ∧ p.2.2 ∈ I ∧
        (p.1.natAbs = n ∨ p.2.1.natAbs = n ∨ p.2.2.natAbs = n) := by
    intro ⟨x, y, z⟩
    simp only [shellBox, cubeBox, I, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_product,
      Finset.mem_Icc, not_and]
    constructor
    · rintro ⟨⟨hne, hx, hy, hz⟩, hnot⟩
      refine ⟨hx, hy, hz, ?_⟩
      by_contra hlt
      push Not at hlt
      apply hnot hne <;> omega
    · rintro ⟨hx, hy, hz, hmax⟩
      refine ⟨⟨?_, hx, hy, hz⟩, ?_⟩
      · intro h0
        have hx0 : x = 0 := by injection h0
        have hy0 : y = 0 := by injection h0 with _ h1; injection h1
        have hz0 : z = 0 := by injection h0 with _ h1; injection h1
        subst hx0 hy0 hz0
        simp at hmax; omega
      · intro _ hx' hy' hz'
        omega
  have hpoint : ∀ p ∈ shellBox n,
      g p = w6 p * g p +
        (if p.1.natAbs = n ∧ p.2.1.natAbs = n ∧ p.2.2.natAbs = n then (1 / 4 : ℝ) * g p else 0) := by
    intro ⟨x, y, z⟩ hp
    have hms := (hmem_shell (x, y, z)).mp hp
    rcases hms with ⟨_, _, _, hmax⟩
    dsimp only [w6, faceW]
    by_cases hx : x.natAbs = n <;> by_cases hy : y.natAbs = n <;> by_cases hz : z.natAbs = n
    · simp [hx, hy, hz]; ring
    · simp [hx, hy, hz]; ring
    · simp [hx, hy, hz]; ring
    · simp [hx, hy, hz]
    · simp [hx, hy, hz]; ring
    · simp [hx, hy, hz]
    · simp [hx, hy, hz]
    · exfalso; rcases hmax with h | h | h <;> contradiction
  have hshell_eq : shellSum n =
      (∑ p ∈ shellBox n, w6 p * g p) +
      ∑ p ∈ shellBox n,
        (if p.1.natAbs = n ∧ p.2.1.natAbs = n ∧ p.2.2.natAbs = n then (1 / 4 : ℝ) * g p else 0) := by
    unfold shellSum
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpoint
  have hcorners :
      (∑ p ∈ shellBox n,
        (if p.1.natAbs = n ∧ p.2.1.natAbs = n ∧ p.2.2.natAbs = n then (1 / 4 : ℝ) * g p else 0)) =
      2 / (9 * (n : ℝ) ^ 4) := by
    rw [← Finset.sum_filter]
    have hfilt : (shellBox n).filter (fun p => p.1.natAbs = n ∧ p.2.1.natAbs = n ∧ p.2.2.natAbs = n) =
        signVals n ×ˢ (signVals n ×ˢ signVals n) := by
      ext ⟨x, y, z⟩
      simp only [Finset.mem_filter, hmem_shell, Finset.mem_product, mem_signVals_iff, I,
        Finset.mem_Icc]
      constructor
      · rintro ⟨_, hx, hy, hz⟩; exact ⟨hx, hy, hz⟩
      · rintro ⟨hx, hy, hz⟩
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Or.inl hx⟩,
          hx, hy, hz⟩
    rw [hfilt]
    have hconst : ∀ p ∈ signVals n ×ˢ (signVals n ×ˢ signVals n),
        (1 / 4 : ℝ) * g p = (1 / 4 : ℝ) * (9 * (n : ℝ) ^ 4)⁻¹ := by
      intro ⟨x, y, z⟩ hp
      simp only [Finset.mem_product, mem_signVals_iff] at hp
      rcases hp with ⟨hx, hy, hz⟩
      have hx2 : (x : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
        have : (x.natAbs : ℝ) ^ 2 = (x : ℝ) ^ 2 := by simp
        rw [← this, hx]
      have hy2 : (y : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
        have : (y.natAbs : ℝ) ^ 2 = (y : ℝ) ^ 2 := by simp
        rw [← this, hy]
      have hz2 : (z : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
        have : (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := by simp
        rw [← this, hz]
      dsimp only [g]
      rw [hx2, hy2, hz2]
      ring_nf
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      Finset.card_product, Finset.card_product, card_signVals]
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte]
    push_cast
    ring
  have hfaces :
      (∑ p ∈ shellBox n, w6 p * g p) = (24 / (n : ℝ) ^ 2) * trap2D n peanoF := by
    have hfull : (∑ p ∈ shellBox n, w6 p * g p) =
        ∑ p ∈ I ×ˢ (I ×ˢ I), w6 p * g p := by
      refine (Finset.sum_subset ?_ ?_)
      · intro p hp
        have hms := (hmem_shell p).mp hp
        simp only [Finset.mem_product]
        exact ⟨hms.1, hms.2.1, hms.2.2.1⟩
      · intro p hp hnot
        simp only [Finset.mem_product] at hp
        have hnone : p.1.natAbs ≠ n ∧ p.2.1.natAbs ≠ n ∧ p.2.2.natAbs ≠ n := by
          by_contra hsome
          push Not at hsome
          apply hnot
          rw [hmem_shell]
          refine ⟨hp.1, hp.2.1, hp.2.2, ?_⟩
          tauto
        simp [w6, hnone.1, hnone.2.1, hnone.2.2]
    rw [hfull]
    have hsplit3 :
        (∑ p ∈ I ×ˢ (I ×ˢ I), w6 p * g p) =
        (∑ p ∈ I ×ˢ (I ×ˢ I), (if p.1.natAbs = n then faceW n p.2.1 * faceW n p.2.2 * g p else 0)) +
        (∑ p ∈ I ×ˢ (I ×ˢ I), (if p.2.1.natAbs = n then faceW n p.1 * faceW n p.2.2 * g p else 0)) +
        (∑ p ∈ I ×ˢ (I ×ˢ I), (if p.2.2.natAbs = n then faceW n p.1 * faceW n p.2.1 * g p else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [w6]
      split_ifs <;> ring
    have hpair : (I.filter fun z : ℤ => z.natAbs = n) = {(n : ℤ), -(n : ℤ)} := by
      ext z
      simp only [Finset.mem_filter, I, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hnat⟩
        rcases Int.natAbs_eq z with hpos | hneg
        · left; omega
        · right; omega
      · rintro (rfl | rfl)
        · exact ⟨⟨by omega, by omega⟩, Int.natAbs_natCast n⟩
        · exact ⟨⟨by omega, by omega⟩, by simp⟩
    have hne : (n : ℤ) ≠ -(n : ℤ) := by omega
    have hface1 :
        (∑ p ∈ I ×ˢ (I ×ˢ I), (if p.1.natAbs = n then faceW n p.2.1 * faceW n p.2.2 * g p else 0)) =
        2 * ((4 / (n : ℝ) ^ 2) * trap2D n peanoF) := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product]
      rw [← face_sum_eq_four_trap2D hn]
      have h1 :
          (∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I,
            if x.natAbs = n then faceW n y * faceW n z * g (x, y, z) else 0) =
          ∑ x ∈ I.filter (fun z : ℤ => z.natAbs = n),
            ∑ y ∈ I, ∑ z ∈ I, faceW n y * faceW n z * g (x, y, z) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      rw [h1, hpair, Finset.sum_pair hne]
      have heq_neg :
          (∑ y ∈ I, ∑ z ∈ I, faceW n y * faceW n z * g (-(n : ℤ), y, z)) =
          ∑ y ∈ I, ∑ z ∈ I, faceW n y * faceW n z * g ((n : ℤ), y, z) := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        dsimp only [g]; push_cast; ring
      rw [heq_neg]
      have hpos_eq :
          (∑ y ∈ I, ∑ z ∈ I, faceW n y * faceW n z * g ((n : ℤ), y, z)) =
          ∑ y ∈ Finset.Icc (-(n : ℤ)) n, ∑ z ∈ Finset.Icc (-(n : ℤ)) n,
            faceW n y * faceW n z * ((((n : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ 2))⁻¹ := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        dsimp only [g]; push_cast; rfl
      rw [hpos_eq]; ring
    have hface2 :
        (∑ p ∈ I ×ˢ (I ×ˢ I), (if p.2.1.natAbs = n then faceW n p.1 * faceW n p.2.2 * g p else 0)) =
        ∑ p ∈ I ×ˢ (I ×ˢ I), (if p.1.natAbs = n then faceW n p.2.1 * faceW n p.2.2 * g p else 0) := by
      refine Finset.sum_bij (fun p _ => (p.2.1, p.1, p.2.2)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_product] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2⟩
      · intro p1 _ p2 _ h; injection h with h1 h2; injection h2 with h2a h2b; ext <;> assumption
      · intro q hq; refine ⟨(q.2.1, q.1, q.2.2), ?_, by ext <;> rfl⟩
        simp only [Finset.mem_product] at hq ⊢; exact ⟨hq.2.1, hq.1, hq.2.2⟩
      · intro p _; dsimp only [g]; split_ifs <;> ring_nf
    have hface3 :
        (∑ p ∈ I ×ˢ (I ×ˢ I), (if p.2.2.natAbs = n then faceW n p.1 * faceW n p.2.1 * g p else 0)) =
        ∑ p ∈ I ×ˢ (I ×ˢ I), (if p.1.natAbs = n then faceW n p.2.1 * faceW n p.2.2 * g p else 0) := by
      refine Finset.sum_bij (fun p _ => (p.2.2, p.2.1, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_product] at hp ⊢; exact ⟨hp.2.2, hp.2.1, hp.1⟩
      · intro p1 _ p2 _ h; injection h with h1 h2; injection h2 with h2a h2b; ext <;> assumption
      · intro q hq; refine ⟨(q.2.2, q.2.1, q.1), ?_, by ext <;> rfl⟩
        simp only [Finset.mem_product] at hq ⊢; exact ⟨hq.2.2, hq.2.1, hq.1⟩
      · intro p _; dsimp only [g]; split_ifs <;> ring_nf
    rw [hsplit3, hface2, hface3, hface1]
    ring
  rw [hshell_eq, hfaces, hcorners]

/-- Single-interval 4th-order Euler-Maclaurin identity by fourfold integration by parts against
the nonnegative quartic Peano kernel `p(t) = (t - a)^2 (b - t)^2 / 24`. -/
private theorem single_cell_euler_maclaurin_4th {a b M : ℝ} (hab : a ≤ b)
    {g0 g1 g2 g3 g4 : ℝ → ℝ}
    (hd1 : ∀ t ∈ Set.uIcc a b, HasDerivAt g0 (g1 t) t)
    (hd2 : ∀ t ∈ Set.uIcc a b, HasDerivAt g1 (g2 t) t)
    (hd3 : ∀ t ∈ Set.uIcc a b, HasDerivAt g2 (g3 t) t)
    (hd4 : ∀ t ∈ Set.uIcc a b, HasDerivAt g3 (g4 t) t)
    (hc1 : ContinuousOn g1 (Set.uIcc a b))
    (hc2 : ContinuousOn g2 (Set.uIcc a b))
    (hc3 : ContinuousOn g3 (Set.uIcc a b))
    (hc4 : ContinuousOn g4 (Set.uIcc a b))
    (hM : ∀ t ∈ Set.Icc a b, |g4 t| ≤ M) :
    |((b - a) / 2) * (g0 a + g0 b) - (∫ t in a..b, g0 t) -
      ((b - a) ^ 2 / 12) * (g1 b - g1 a)| ≤ M * (b - a) ^ 5 / 720 := by
  let p0 : ℝ → ℝ := fun t => (t - a) ^ 2 * (b - t) ^ 2 / 24
  let p1 : ℝ → ℝ := fun t => (t - a) * (b - t) * (a + b - 2 * t) / 12
  let p2 : ℝ → ℝ := fun t => (6 * t ^ 2 - 6 * (a + b) * t + (a ^ 2 + 4 * a * b + b ^ 2)) / 12
  let p3 : ℝ → ℝ := fun t => t - (a + b) / 2
  have hp1 : ∀ t, HasDerivAt p0 (p1 t) t := by
    intro t
    have hta : HasDerivAt (fun s => s - a) 1 t := (hasDerivAt_id' t).sub_const a
    have h1 : HasDerivAt (fun s => (s - a) ^ 2) (2 * (t - a)) t :=
      (hta.pow 2).congr_deriv (by ring)
    have hbt : HasDerivAt (fun s => b - s) (-1) t :=
      ((hasDerivAt_const t b).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s => (b - s) ^ 2) (-2 * (b - t)) t :=
      (hbt.pow 2).congr_deriv (by ring)
    exact ((h1.mul h2).div_const 24).congr_deriv (by dsimp [p1]; ring)
  have hp2 : ∀ t, HasDerivAt p1 (p2 t) t := by
    intro t
    have h1 : HasDerivAt (fun s => s - a) 1 t := (hasDerivAt_id' t).sub_const a
    have h2 : HasDerivAt (fun s => b - s) (-1) t :=
      ((hasDerivAt_const t b).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s => a + b - 2 * s) (-2) t :=
      ((hasDerivAt_const t (a + b)).sub ((hasDerivAt_id' t).const_mul (2 : ℝ))).congr_deriv (by ring)
    exact (((h1.mul h2).mul h3).div_const 12).congr_deriv (by dsimp [p2]; ring)
  have hp3 : ∀ t, HasDerivAt p2 (p3 t) t := by
    intro t
    have hsq : HasDerivAt (fun s => 6 * s ^ 2) (12 * t) t :=
      ((hasDerivAt_pow 2 t).const_mul 6).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s => 6 * (a + b) * s) (6 * (a + b)) t :=
      ((hasDerivAt_id' t).const_mul (6 * (a + b))).congr_deriv (by ring)
    exact (((hsq.sub hlin).add_const (a ^ 2 + 4 * a * b + b ^ 2)).div_const 12).congr_deriv
      (by dsimp [p3]; ring)
  have hp4 : ∀ t, HasDerivAt p3 1 t := by
    intro t; exact (hasDerivAt_id' t).sub_const ((a + b) / 2)
  have hcp0 : Continuous p0 := by dsimp [p0]; fun_prop
  have hcp1 : Continuous p1 := by dsimp [p1]; fun_prop
  have hcp2 : Continuous p2 := by dsimp [p2]; fun_prop
  have hcp3 : Continuous p3 := by dsimp [p3]; fun_prop
  have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => hp1 t) hd4 (hcp1.intervalIntegrable a b) hc4.intervalIntegrable
  have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => hp2 t) hd3 (hcp2.intervalIntegrable a b) hc3.intervalIntegrable
  have ibp3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => hp3 t) hd2 (hcp3.intervalIntegrable a b) hc2.intervalIntegrable
  have ibp4 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => hp4 t) hd1 (continuous_const.intervalIntegrable a b) hc1.intervalIntegrable
  have h1g : (∫ t in a..b, (1 : ℝ) * g0 t) = ∫ t in a..b, g0 t := by simp
  have hident :
      ((b - a) / 2) * (g0 a + g0 b) - (∫ t in a..b, g0 t) - ((b - a) ^ 2 / 12) * (g1 b - g1 a) =
      -(∫ t in a..b, p0 t * g4 t) := by
    have hp0a : p0 a = 0 := by simp [p0]
    have hp0b : p0 b = 0 := by simp [p0]
    have hp1a : p1 a = 0 := by simp [p1]
    have hp1b : p1 b = 0 := by simp [p1]
    have hp2a : p2 a = (b - a) ^ 2 / 12 := by dsimp [p2]; ring
    have hp2b : p2 b = (b - a) ^ 2 / 12 := by dsimp [p2]; ring
    have hp3a : p3 a = -(b - a) / 2 := by dsimp [p3]; ring
    have hp3b : p3 b = (b - a) / 2 := by dsimp [p3]; ring
    rw [hp0a, hp0b] at ibp1
    rw [hp1a, hp1b] at ibp2
    rw [hp2a, hp2b] at ibp3
    rw [hp3a, hp3b, h1g] at ibp4
    linarith
  rw [hident, abs_neg]
  have hint_p0 : (∫ t in a..b, p0 t) = (b - a) ^ 5 / 720 := by
    let P : ℝ → ℝ := fun t =>
      (t - a) ^ 3 * (6 * (t - a) ^ 2 - 15 * (b - a) * (t - a) + 10 * (b - a) ^ 2) / 720
    have hP : ∀ t ∈ Set.uIcc a b, HasDerivAt P (p0 t) t := by
      intro t _
      have hta : HasDerivAt (fun s => s - a) 1 t := (hasDerivAt_id' t).sub_const a
      have h3 : HasDerivAt (fun s => (s - a) ^ 3) (3 * (t - a) ^ 2) t :=
        (hta.pow 3).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => 6 * (s - a) ^ 2 - 15 * (b - a) * (s - a) + 10 * (b - a) ^ 2)
          (12 * (t - a) - 15 * (b - a)) t := by
        have ha := ((hta.pow 2).const_mul 6).congr_deriv (by ring : 6 * (2 * (t - a) ^ 1 * 1) = 12 * (t - a))
        have hb := (hta.const_mul (15 * (b - a))).congr_deriv (by ring : 15 * (b - a) * 1 = 15 * (b - a))
        exact ((ha.sub hb).add_const (10 * (b - a) ^ 2)).congr_deriv (by ring)
      exact ((h3.mul h2).div_const 720).congr_deriv (by dsimp [p0]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP (hcp0.intervalIntegrable a b)]
    dsimp [P]; ring
  have hnorm : |∫ t in a..b, p0 t * g4 t| ≤ ∫ t in a..b, M * p0 t := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs hab (μ := MeasureTheory.volume)
      (f := fun t => p0 t * g4 t)
    have h2 : (∫ t in a..b, |p0 t * g4 t|) ≤ ∫ t in a..b, M * p0 t := by
      refine intervalIntegral.integral_mono_on hab ?_ ((continuous_const.mul hcp0).intervalIntegrable a b) ?_
      · exact (hcp0.continuousOn.mul hc4).abs.intervalIntegrable
      · intro t ht
        have hp0_nn : 0 ≤ p0 t := by dsimp [p0]; positivity
        rw [abs_mul, abs_of_nonneg hp0_nn, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM t ht) hp0_nn
    linarith
  rw [intervalIntegral.integral_const_mul, hint_p0] at hnorm
  linarith

/-- Composite 4th-order Euler-Maclaurin bound on `[0, 1]` with `n >= 1` uniform subintervals. -/
private theorem trap1D_euler_maclaurin_4th {n : ℕ} (hn : 1 ≤ n) {M : ℝ}
    {g0 g1 g2 g3 g4 : ℝ → ℝ}
    (hd1 : ∀ t, HasDerivAt g0 (g1 t) t)
    (hd2 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hd3 : ∀ t, HasDerivAt g2 (g3 t) t)
    (hd4 : ∀ t, HasDerivAt g3 (g4 t) t)
    (hc0 : Continuous g0) (hc1 : Continuous g1) (hc2 : Continuous g2)
    (hc3 : Continuous g3) (hc4 : Continuous g4)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g4 t| ≤ M) :
    |trap1D n g0 - (∫ t in (0 : ℝ)..1, g0 t) - (g1 1 - g1 0) / (12 * (n : ℝ) ^ 2)| ≤
      M / (720 * (n : ℝ) ^ 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let a : ℕ → ℝ := fun k => (k : ℝ) / (n : ℝ)
  have hsum_int : (∑ k ∈ Finset.range n, ∫ t in a k..a (k + 1), g0 t) = ∫ t in (0 : ℝ)..1, g0 t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a := a) (n := n)
      (fun k _ => hc0.intervalIntegrable (a k) (a (k + 1)))
    have ha0 : a 0 = 0 := by simp [a]
    have han : a n = 1 := by simp [a, hn_ne]
    rw [ha0, han] at this
    exact this
  have hsum_g1 : (∑ k ∈ Finset.range n, (g1 (a (k + 1)) - g1 (a k))) = g1 1 - g1 0 := by
    have := Finset.sum_range_sub (fun k => g1 (a k)) n
    have ha0 : a 0 = 0 := by simp [a]
    have han : a n = 1 := by simp [a, hn_ne]
    rw [ha0, han] at this
    exact this
  have hdiff_eq :
      trap1D n g0 - (∫ t in (0 : ℝ)..1, g0 t) - (g1 1 - g1 0) / (12 * (n : ℝ) ^ 2) =
      ∑ k ∈ Finset.range n,
        (((a (k + 1) - a k) / 2) * (g0 (a k) + g0 (a (k + 1))) -
          (∫ t in a k..a (k + 1), g0 t) -
          ((a (k + 1) - a k) ^ 2 / 12) * (g1 (a (k + 1)) - g1 (a k))) := by
    have hstep : ∀ k : ℕ, a (k + 1) - a k = 1 / (n : ℝ) := by
      intro k; dsimp [a]; push_cast; field_simp; ring
    simp_rw [hstep, Finset.sum_sub_distrib, hsum_int, ← Finset.mul_sum, hsum_g1]
    unfold trap1D
    dsimp [a]
    have hsum_eq :
        (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (g0 ((k : ℝ) / (n : ℝ)) + g0 (((k : ℝ) + 1) / (n : ℝ))) / 2 =
        1 / (n : ℝ) / 2 * ∑ i ∈ Finset.range n, (g0 ((i : ℝ) / (n : ℝ)) + g0 (((i + 1 : ℕ) : ℝ) / (n : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; ring
    rw [hsum_eq]
    ring
  rw [hdiff_eq]
  calc
    |∑ k ∈ Finset.range n,
        (((a (k + 1) - a k) / 2) * (g0 (a k) + g0 (a (k + 1))) -
          (∫ t in a k..a (k + 1), g0 t) -
          ((a (k + 1) - a k) ^ 2 / 12) * (g1 (a (k + 1)) - g1 (a k)))|
      ≤ ∑ k ∈ Finset.range n,
          |((a (k + 1) - a k) / 2) * (g0 (a k) + g0 (a (k + 1))) -
            (∫ t in a k..a (k + 1), g0 t) -
            ((a (k + 1) - a k) ^ 2 / 12) * (g1 (a (k + 1)) - g1 (a k))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, M * (1 / (n : ℝ)) ^ 5 / 720 := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hab : a k ≤ a (k + 1) := by
          dsimp [a]; apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos); push_cast; linarith
        have hsub : Set.Icc (a k) (a (k + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
          intro t ht
          refine ⟨?_, ?_⟩
          · have h0 : (0 : ℝ) ≤ a k := by dsimp [a]; positivity
            linarith [ht.1]
          · have h1 : a (k + 1) ≤ 1 := by
              dsimp [a]; rw [div_le_one hn_pos]; exact_mod_cast hk
            linarith [ht.2]
        have hcell := single_cell_euler_maclaurin_4th hab
          (fun t _ => hd1 t) (fun t _ => hd2 t) (fun t _ => hd3 t) (fun t _ => hd4 t)
          hc1.continuousOn hc2.continuousOn hc3.continuousOn hc4.continuousOn
          (fun t ht => hM t (hsub ht))
        have hlen : a (k + 1) - a k = 1 / (n : ℝ) := by
          dsimp [a]; push_cast; field_simp; ring
        simpa only [hlen] using hcell
    _ = M / (720 * (n : ℝ) ^ 4) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- Single-interval 2nd-order trapezoid error by twofold integration by parts against
`q(t) = (t - a)(b - t) / 2 >= 0`. -/
private theorem single_cell_trap_2nd {a b K : ℝ} (hab : a ≤ b)
    {g0 g1 g2 : ℝ → ℝ}
    (hd1 : ∀ t ∈ Set.uIcc a b, HasDerivAt g0 (g1 t) t)
    (hd2 : ∀ t ∈ Set.uIcc a b, HasDerivAt g1 (g2 t) t)
    (hc1 : ContinuousOn g1 (Set.uIcc a b))
    (hc2 : ContinuousOn g2 (Set.uIcc a b))
    (hK : ∀ t ∈ Set.Icc a b, |g2 t| ≤ K) :
    |((b - a) / 2) * (g0 a + g0 b) - (∫ t in a..b, g0 t)| ≤ K * (b - a) ^ 3 / 12 := by
  let q0 : ℝ → ℝ := fun t => (t - a) * (b - t) / 2
  let q1 : ℝ → ℝ := fun t => (a + b) / 2 - t
  have hq1 : ∀ t, HasDerivAt q0 (q1 t) t := by
    intro t
    have h1 : HasDerivAt (fun s => s - a) 1 t := (hasDerivAt_id' t).sub_const a
    have h2 : HasDerivAt (fun s => b - s) (-1) t :=
      ((hasDerivAt_const t b).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    exact ((h1.mul h2).div_const 2).congr_deriv (by dsimp [q1]; ring)
  have hq2 : ∀ t, HasDerivAt q1 (-1) t := by
    intro t
    exact ((hasDerivAt_const t ((a + b) / 2)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
  have hcq0 : Continuous q0 := by dsimp [q0]; fun_prop
  have hcq1 : Continuous q1 := by dsimp [q1]; fun_prop
  have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => hq1 t) hd2 (hcq1.intervalIntegrable a b) hc2.intervalIntegrable
  have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ => hq2 t) hd1 (continuous_const.intervalIntegrable a b) hc1.intervalIntegrable
  have hneg : (∫ t in a..b, (-1 : ℝ) * g0 t) = -(∫ t in a..b, g0 t) := by
    simp
  have hident :
      ((b - a) / 2) * (g0 a + g0 b) - (∫ t in a..b, g0 t) = ∫ t in a..b, q0 t * g2 t := by
    have hq0a : q0 a = 0 := by simp [q0]
    have hq0b : q0 b = 0 := by simp [q0]
    have hq1a : q1 a = (b - a) / 2 := by dsimp [q1]; ring
    have hq1b : q1 b = -(b - a) / 2 := by dsimp [q1]; ring
    rw [hq0a, hq0b] at ibp1
    rw [hq1a, hq1b, hneg] at ibp2
    linarith
  rw [hident]
  have hint_q0 : (∫ t in a..b, q0 t) = (b - a) ^ 3 / 12 := by
    let Q : ℝ → ℝ := fun t => (t - a) ^ 2 * (3 * (b - a) - 2 * (t - a)) / 12
    have hQ : ∀ t ∈ Set.uIcc a b, HasDerivAt Q (q0 t) t := by
      intro t _
      have hta : HasDerivAt (fun s => s - a) 1 t := (hasDerivAt_id' t).sub_const a
      have h1 : HasDerivAt (fun s => (s - a) ^ 2) (2 * (t - a)) t :=
        (hta.pow 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => 3 * (b - a) - 2 * (s - a)) (-2) t :=
        ((hasDerivAt_const t (3 * (b - a))).sub (hta.const_mul 2)).congr_deriv (by ring)
      exact ((h1.mul h2).div_const 12).congr_deriv (by dsimp [q0]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ (hcq0.intervalIntegrable a b)]
    dsimp [Q]; ring
  have hnorm : |∫ t in a..b, q0 t * g2 t| ≤ ∫ t in a..b, K * q0 t := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs hab (μ := MeasureTheory.volume)
      (f := fun t => q0 t * g2 t)
    have h2 : (∫ t in a..b, |q0 t * g2 t|) ≤ ∫ t in a..b, K * q0 t := by
      refine intervalIntegral.integral_mono_on hab ?_ ((continuous_const.mul hcq0).intervalIntegrable a b) ?_
      · exact (hcq0.continuousOn.mul hc2).abs.intervalIntegrable
      · intro t ht
        have hq0_nn : 0 ≤ q0 t := by
          dsimp [q0]
          have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1
          have hbt : 0 ≤ b - t := sub_nonneg.mpr ht.2
          positivity
        rw [abs_mul, abs_of_nonneg hq0_nn, mul_comm]
        exact mul_le_mul_of_nonneg_right (hK t ht) hq0_nn
    linarith
  rw [intervalIntegral.integral_const_mul, hint_q0] at hnorm
  linarith

/-- Composite 2nd-order trapezoid error on `[0, 1]` with `n >= 1` uniform subintervals. -/
private theorem trap1D_error_2nd {n : ℕ} (hn : 1 ≤ n) {K : ℝ}
    {g0 g1 g2 : ℝ → ℝ}
    (hd1 : ∀ t, HasDerivAt g0 (g1 t) t)
    (hd2 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hc0 : Continuous g0) (hc1 : Continuous g1) (hc2 : Continuous g2)
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g2 t| ≤ K) :
    |trap1D n g0 - (∫ t in (0 : ℝ)..1, g0 t)| ≤ K / (12 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let a : ℕ → ℝ := fun k => (k : ℝ) / (n : ℝ)
  have hsum_int : (∑ k ∈ Finset.range n, ∫ t in a k..a (k + 1), g0 t) = ∫ t in (0 : ℝ)..1, g0 t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a := a) (n := n)
      (fun k _ => hc0.intervalIntegrable (a k) (a (k + 1)))
    have ha0 : a 0 = 0 := by simp [a]
    have han : a n = 1 := by simp [a, hn_ne]
    rw [ha0, han] at this
    exact this
  have hdiff_eq :
      trap1D n g0 - (∫ t in (0 : ℝ)..1, g0 t) =
      ∑ k ∈ Finset.range n,
        (((a (k + 1) - a k) / 2) * (g0 (a k) + g0 (a (k + 1))) -
          (∫ t in a k..a (k + 1), g0 t)) := by
    have hstep : ∀ k : ℕ, a (k + 1) - a k = 1 / (n : ℝ) := by
      intro k; dsimp [a]; push_cast; field_simp; ring
    simp_rw [hstep, Finset.sum_sub_distrib, hsum_int]
    unfold trap1D
    dsimp [a]
    have hsum_eq :
        (∑ x ∈ Finset.range n, 1 / (n : ℝ) / 2 * (g0 ((x : ℝ) / (n : ℝ)) + g0 (((x + 1 : ℕ) : ℝ) / (n : ℝ)))) =
        (1 / (n : ℝ)) * ∑ x ∈ Finset.range n, (g0 ((x : ℝ) / (n : ℝ)) + g0 (((x : ℝ) + 1) / (n : ℝ))) / 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; ring
    rw [hsum_eq]
  rw [hdiff_eq]
  calc
    |∑ k ∈ Finset.range n,
        (((a (k + 1) - a k) / 2) * (g0 (a k) + g0 (a (k + 1))) -
          (∫ t in a k..a (k + 1), g0 t))|
      ≤ ∑ k ∈ Finset.range n,
          |((a (k + 1) - a k) / 2) * (g0 (a k) + g0 (a (k + 1))) -
            (∫ t in a k..a (k + 1), g0 t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, K * (1 / (n : ℝ)) ^ 3 / 12 := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hab : a k ≤ a (k + 1) := by
          dsimp [a]; apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos); push_cast; linarith
        have hsub : Set.Icc (a k) (a (k + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
          intro t ht
          refine ⟨?_, ?_⟩
          · have h0 : (0 : ℝ) ≤ a k := by dsimp [a]; positivity
            linarith [ht.1]
          · have h1 : a (k + 1) ≤ 1 := by
              dsimp [a]; rw [div_le_one hn_pos]; exact_mod_cast hk
            linarith [ht.2]
        have hcell := single_cell_trap_2nd hab
          (fun t _ => hd1 t) (fun t _ => hd2 t) hc1.continuousOn hc2.continuousOn
          (fun t ht => hK t (hsub ht))
        have hlen : a (k + 1) - a k = 1 / (n : ℝ) := by
          dsimp [a]; push_cast; field_simp; ring
        simpa only [hlen] using hcell
    _ = K / (12 * (n : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- Exact 1D FTC evaluation of `I = int_0^1 (2 + t^2)^{-1} dt = arctan(1 / sqrt 2) / sqrt 2`. -/
private theorem integral_inv_two_add_sq_eq_arctan :
    (∫ t in (0 : ℝ)..1, (2 + t ^ 2)⁻¹) = Real.arctan (1 / Real.sqrt 2) / Real.sqrt 2 := by
  let F : ℝ → ℝ := fun t => Real.arctan (t / Real.sqrt 2) / Real.sqrt 2
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((2 + t ^ 2)⁻¹) t := by
    intro t _
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hlin : HasDerivAt (fun s : ℝ => s / Real.sqrt 2) (1 / Real.sqrt 2) t := by
      simpa using (hasDerivAt_id t).div_const (Real.sqrt 2)
    have harc := (Real.hasDerivAt_arctan (t / Real.sqrt 2)).comp t hlin
    refine (harc.div_const (Real.sqrt 2)).congr_deriv ?_
    have hpos : 0 < 2 + t ^ 2 := by positivity
    have h1 : 1 + (t / Real.sqrt 2) ^ 2 = (2 + t ^ 2) / 2 := by
      rw [div_pow, hsq]; field_simp
    rw [h1]
    field_simp
    rw [hsq]
  have hint : IntervalIntegrable (fun t : ℝ => (2 + t ^ 2)⁻¹) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact (continuous_const.add (continuous_pow 2)).inv₀ (fun t => (by positivity : (0 : ℝ) < 2 + t ^ 2).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [F]

/-- Exact 1D iterated integral of `peanoF`: `int_0^1 (int_0^1 (1 + x^2 + y^2)^{-2} dx) dy = I`. -/
private theorem integral_peanoF_eq_I :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, peanoF x y) = ∫ t in (0 : ℝ)..1, (2 + t ^ 2)⁻¹ := by
  have hinner : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..1, peanoF x y) =
        1 / (2 * (1 + y ^ 2) * (2 + y ^ 2)) +
        Real.arctan (1 / Real.sqrt (1 + y ^ 2)) / (2 * (1 + y ^ 2) * Real.sqrt (1 + y ^ 2)) := by
    intro y
    set a := Real.sqrt (1 + y ^ 2)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have ha2 : a ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    let G : ℝ → ℝ := fun x =>
      x / (2 * (1 + y ^ 2) * (1 + x ^ 2 + y ^ 2)) +
      Real.arctan (x / a) / (2 * (1 + y ^ 2) * a)
    have hG : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (peanoF x y) x := by
      intro x _
      have hsx := hasDerivAt_s_x x y
      have hden1 : HasDerivAt (fun t => 2 * (1 + y ^ 2) * (1 + t ^ 2 + y ^ 2))
          (2 * (1 + y ^ 2) * (2 * x)) x := hsx.const_mul _
      have hne1 : 2 * (1 + y ^ 2) * (1 + x ^ 2 + y ^ 2) ≠ 0 := by positivity
      have ht1 := (hasDerivAt_id' x).div hden1 hne1
      have hlin : HasDerivAt (fun t : ℝ => t / a) (1 / a) x := by
        simpa using (hasDerivAt_id' x).div_const a
      have ht2 := ((Real.hasDerivAt_arctan (x / a)).comp x hlin).div_const (2 * (1 + y ^ 2) * a)
      refine (ht1.add ht2).congr_deriv ?_
      unfold peanoF
      have h1 : 1 + (x / a) ^ 2 = (1 + x ^ 2 + y ^ 2) / (1 + y ^ 2) := by
        rw [div_pow, ha2]; field_simp; ring
      rw [h1]
      have hpos1 : (0 : ℝ) < 1 + y ^ 2 := by positivity
      have hpos2 : (0 : ℝ) < 1 + x ^ 2 + y ^ 2 := by positivity
      field_simp
      rw [ha2]
      ring
    have hint : IntervalIntegrable (fun x => peanoF x y) MeasureTheory.volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      unfold peanoF
      exact continuous_const.div
        (((continuous_const.add (continuous_pow 2)).add continuous_const).pow 2)
        (fun x => pow_ne_zero 2 (s_ne x y))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
    dsimp [G]
    norm_num
  simp_rw [hinner]
  have hcA : Continuous (fun y : ℝ => 1 / (2 * (1 + y ^ 2) * (2 + y ^ 2))) :=
    continuous_const.div (by fun_prop) (fun y => by positivity)
  have hcB : Continuous (fun y : ℝ =>
      Real.arctan (1 / Real.sqrt (1 + y ^ 2)) / (2 * (1 + y ^ 2) * Real.sqrt (1 + y ^ 2))) := by
    refine (Real.continuous_arctan.comp
      (continuous_const.div (Continuous.sqrt (by fun_prop))
        (fun y => (Real.sqrt_pos.mpr (by positivity)).ne'))).div ?_ ?_
    · exact (continuous_const.mul (by fun_prop)).mul (Continuous.sqrt (by fun_prop))
    · intro y
      have : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
      positivity
  rw [intervalIntegral.integral_add (hcA.intervalIntegrable 0 1) (hcB.intervalIntegrable 0 1)]
  -- Integrate term B by parts: u(y) = arctan(1 / sqrt(1 + y^2)), v(y) = y / (2 sqrt(1 + y^2)).
  let u : ℝ → ℝ := fun y => Real.arctan (1 / Real.sqrt (1 + y ^ 2))
  let v : ℝ → ℝ := fun y => y / (2 * Real.sqrt (1 + y ^ 2))
  let u' : ℝ → ℝ := fun y => -y / ((2 + y ^ 2) * Real.sqrt (1 + y ^ 2))
  let v' : ℝ → ℝ := fun y => 1 / (2 * (1 + y ^ 2) * Real.sqrt (1 + y ^ 2))
  have hsqrt_deriv : ∀ y : ℝ, HasDerivAt (fun t => Real.sqrt (1 + t ^ 2)) (y / Real.sqrt (1 + y ^ 2)) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    have hpos : (1 + y ^ 2 : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 1 + y ^ 2).ne'
    exact (h1.sqrt hpos).congr_deriv (by ring)
  have hu : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' y) y := by
    intro y _
    have hs_pos : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs_ne : Real.sqrt (1 + y ^ 2) ≠ 0 := hs_pos.ne'
    have hsq : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hinv := (hasDerivAt_const y (1 : ℝ)).div (hsqrt_deriv y) hs_ne
    have harc := (Real.hasDerivAt_arctan (1 / Real.sqrt (1 + y ^ 2))).comp y hinv
    refine harc.congr_deriv ?_
    dsimp [u']
    have h1 : 1 + (1 / Real.sqrt (1 + y ^ 2)) ^ 2 = (2 + y ^ 2) / (1 + y ^ 2) := by
      rw [div_pow, one_pow, hsq]; field_simp; ring
    rw [h1]
    have h2 : (0 : ℝ) < 1 + y ^ 2 := by positivity
    have h3 : (0 : ℝ) < 2 + y ^ 2 := by positivity
    field_simp
    try rw [hsq]
    try ring
  have hv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' y) y := by
    intro y _
    have hs_pos : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs_ne : Real.sqrt (1 + y ^ 2) ≠ 0 := hs_pos.ne'
    have hsq : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hden := (hsqrt_deriv y).const_mul (2 : ℝ)
    refine ((hasDerivAt_id' y).div hden (by positivity)).congr_deriv ?_
    dsimp [v']
    have h2 : (0 : ℝ) < 1 + y ^ 2 := by positivity
    field_simp
    try rw [hsq]
    try ring
  have hcu' : Continuous u' :=
    continuous_neg.div
      (((continuous_const.add (continuous_pow 2)).mul (Continuous.sqrt (by fun_prop))))
      (fun y => by have : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity); positivity)
  have hcv' : Continuous v' :=
    continuous_const.div ((continuous_const.mul (by fun_prop)).mul (Continuous.sqrt (by fun_prop)))
      (fun y => by have : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity); positivity)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hcu'.intervalIntegrable 0 1) (hcv'.intervalIntegrable 0 1)
  have hB_eq :
      (∫ y in (0 : ℝ)..1, Real.arctan (1 / Real.sqrt (1 + y ^ 2)) / (2 * (1 + y ^ 2) * Real.sqrt (1 + y ^ 2))) =
      ∫ y in (0 : ℝ)..1, u y * v' y := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp [u, v']; ring
  rw [hB_eq, hibp]
  have hprod_eq :
      (∫ y in (0 : ℝ)..1, u' y * v y) =
      -(∫ y in (0 : ℝ)..1, y ^ 2 / (2 * (1 + y ^ 2) * (2 + y ^ 2))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp [u', v]
    have hs_ne : Real.sqrt (1 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    have h1 : (0 : ℝ) < 1 + y ^ 2 := by positivity
    have h2 : (0 : ℝ) < 2 + y ^ 2 := by positivity
    field_simp
    try rw [hsq]
    try ring
  rw [hprod_eq]
  have hcC : Continuous (fun y : ℝ => y ^ 2 / (2 * (1 + y ^ 2) * (2 + y ^ 2))) :=
    (continuous_pow 2).div (by fun_prop) (fun y => by positivity)
  have hcomb :
      (∫ y in (0 : ℝ)..1, 1 / (2 * (1 + y ^ 2) * (2 + y ^ 2))) +
      (∫ y in (0 : ℝ)..1, y ^ 2 / (2 * (1 + y ^ 2) * (2 + y ^ 2))) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (2 + t ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_add (hcA.intervalIntegrable 0 1) (hcC.intervalIntegrable 0 1),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have h1 : (0 : ℝ) < 1 + y ^ 2 := by positivity
    have h2 : (0 : ℝ) < 2 + y ^ 2 := by positivity
    field_simp
  have huv_eval : u 1 * v 1 - u 0 * v 0 = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (2 + t ^ 2)⁻¹ := by
    rw [integral_inv_two_add_sq_eq_arctan]
    dsimp [u, v]
    norm_num
    ring
  linarith

/-- Exact 1D FTC evaluation of the boundary derivative integral:
`int_0^1 peanoF_x 1 y dy = -(3 / 8) * I - 13 / 72`. -/
private theorem integral_peanoF_x_one :
    (∫ y in (0 : ℝ)..1, peanoF_x 1 y) =
      -(3 / 8 : ℝ) * (∫ t in (0 : ℝ)..1, (2 + t ^ 2)⁻¹) - 13 / 72 := by
  let F : ℝ → ℝ := fun y => -(y / (2 * (2 + y ^ 2) ^ 2) + 3 * y / (8 * (2 + y ^ 2)))
  have hF : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (peanoF_x 1 y + (3 / 8 : ℝ) * (2 + y ^ 2)⁻¹) y := by
    intro y _
    have hs : HasDerivAt (fun t : ℝ => 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 2
    have hs2 : HasDerivAt (fun t : ℝ => (2 + t ^ 2) ^ 2) (2 * (2 + y ^ 2) * (2 * y)) y := by
      have hcomp := (hasDerivAt_pow 2 (2 + y ^ 2)).comp y hs
      simpa [Function.comp_def, pow_one] using hcomp
    have h1 := (hasDerivAt_id' y).div (hs2.const_mul 2) (by positivity)
    have h2 := ((hasDerivAt_id' y).const_mul 3).div (hs.const_mul 8) (by positivity)
    refine (h1.add h2).neg.congr_deriv ?_
    unfold peanoF_x
    have hpos : (0 : ℝ) < 2 + y ^ 2 := by positivity
    have h1y : 1 + 1 ^ 2 + y ^ 2 = 2 + y ^ 2 := by ring
    rw [h1y]
    field_simp
    ring
  have hint : IntervalIntegrable (fun y => peanoF_x 1 y + (3 / 8 : ℝ) * (2 + y ^ 2)⁻¹)
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    unfold peanoF_x
    exact (continuous_const.div (by fun_prop) (fun y => (by positivity : (0 : ℝ) < (1 + 1 ^ 2 + y ^ 2) ^ 3).ne')).add
      (continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
        (fun y => (by positivity : (0 : ℝ) < 2 + y ^ 2).ne')))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  have hc1 : Continuous (fun y => peanoF_x 1 y) := by
    unfold peanoF_x
    exact continuous_const.div (by fun_prop) (fun y => (by positivity : (0 : ℝ) < (1 + 1 ^ 2 + y ^ 2) ^ 3).ne')
  have hc2 : Continuous (fun y : ℝ => (3 / 8 : ℝ) * (2 + y ^ 2)⁻¹) :=
    continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
      (fun y => (by positivity : (0 : ℝ) < 2 + y ^ 2).ne'))
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul] at hftc
  have hval : F 1 - F 0 = -13 / 72 := by dsimp [F]; norm_num
  linarith

/-- Second derivative bound for the boundary function `h(y) = peanoF_x 1 y = -4 / (2 + y^2)^3`:
`|h''(y)| <= 3 / 2` on `[0, 1]`. -/
private theorem boundary_peanoF_x_one_trap_err {n : ℕ} (hn : 1 ≤ n) :
    |trap1D n (fun y => peanoF_x 1 y) - (∫ y in (0 : ℝ)..1, peanoF_x 1 y)| ≤
      (3 / 2 : ℝ) / (12 * (n : ℝ) ^ 2) := by
  let g1 : ℝ → ℝ := fun y => 24 * y / (2 + y ^ 2) ^ 4
  let g2 : ℝ → ℝ := fun y => 24 * (2 - 7 * y ^ 2) / (2 + y ^ 2) ^ 5
  have hd1 : ∀ y, HasDerivAt (fun t => peanoF_x 1 t) (g1 y) y := by
    intro y
    unfold peanoF_x
    have hs : HasDerivAt (fun t : ℝ => 1 + 1 ^ 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (1 + (1 : ℝ) ^ 2)
    have hdiv := (hasDerivAt_const y (-4 * (1 : ℝ))).div (hs.pow 3)
      (by positivity : (0 : ℝ) < (1 + (1 : ℝ) ^ 2 + y ^ 2) ^ 3).ne'
    refine hdiv.congr_deriv ?_
    dsimp [g1]
    have h1y : 1 + (1 : ℝ) ^ 2 + y ^ 2 = 2 + y ^ 2 := by ring
    rw [h1y]
    have hpos : (0 : ℝ) < 2 + y ^ 2 := by positivity
    field_simp
    ring
  have hd2 : ∀ y, HasDerivAt g1 (g2 y) y := by
    intro y
    have hs : HasDerivAt (fun t : ℝ => 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 2
    have hnum : HasDerivAt (fun t : ℝ => 24 * t) 24 y := by
      simpa using (hasDerivAt_id' y).const_mul (24 : ℝ)
    refine (hnum.div (hs.pow 4) (by positivity : (0 : ℝ) < (2 + y ^ 2) ^ 4).ne').congr_deriv ?_
    dsimp [g2]
    have hpos : (0 : ℝ) < 2 + y ^ 2 := by positivity
    field_simp
    ring
  have hK : ∀ y ∈ Set.Icc (0 : ℝ) 1, |g2 y| ≤ 3 / 2 := by
    intro y hy
    have hb0 : 0 ≤ y ^ 2 := sq_nonneg y
    have hb1 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    set b := y ^ 2
    dsimp [g2]
    have hden_pos : 0 < (2 + b) ^ 5 := by positivity
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, abs_le]
    constructor
    · have hexp : (3 / 2 : ℝ) * (2 + b) ^ 5 + 24 * (2 - 7 * b) =
          (96 - 48 * b) + 120 * b ^ 2 + 60 * b ^ 3 + 15 * b ^ 4 + (3 / 2 : ℝ) * b ^ 5 := by ring
      have h1 : 0 ≤ 96 - 48 * b := by linarith
      have h2 : 0 ≤ 120 * b ^ 2 + 60 * b ^ 3 + 15 * b ^ 4 + (3 / 2 : ℝ) * b ^ 5 := by positivity
      linarith
    · have hexp : (3 / 2 : ℝ) * (2 + b) ^ 5 - 24 * (2 - 7 * b) =
          288 * b + 120 * b ^ 2 + 60 * b ^ 3 + 15 * b ^ 4 + (3 / 2 : ℝ) * b ^ 5 := by ring
      have h1 : 0 ≤ 288 * b + 120 * b ^ 2 + 60 * b ^ 3 + 15 * b ^ 4 + (3 / 2 : ℝ) * b ^ 5 := by
        positivity
      linarith
  have hc0 : Continuous (fun y => peanoF_x 1 y) := by
    unfold peanoF_x; exact continuous_const.div (by fun_prop) (fun y => by positivity)
  have hc1 : Continuous g1 := (by fun_prop : Continuous fun y : ℝ => 24 * y).div
    (by fun_prop) (fun y => by positivity)
  have hc2 : Continuous g2 := (by fun_prop : Continuous fun y : ℝ => 24 * (2 - 7 * y ^ 2)).div
    (by fun_prop) (fun y => by positivity)
  exact trap1D_error_2nd hn hd1 hd2 hc0 hc1 hc2 hK

/-- Sharp per-shell Peano upper bound for every cubic shell `n >= 1`:
`shellSum n <= (24 * I) / n^2 + (-(1/2) - (3/2) * I) / n^4 + (44 / 5) / n^6`. -/
theorem shell_sum_le_peano {n : ℕ} (hn : 1 ≤ n) :
    let I : ℝ := ∫ t in (0 : ℝ)..1, (2 + t ^ 2)⁻¹
    shellSum n ≤ (24 * I) / (n : ℝ) ^ 2 + (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * I) / (n : ℝ) ^ 4 +
      (44 / 5 : ℝ) / (n : ℝ) ^ 6 := by
  dsimp only
  set I : ℝ := ∫ t in (0 : ℝ)..1, (2 + t ^ 2)⁻¹
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpeano_c0 : ∀ y : ℝ, Continuous (fun x => peanoF x y) := fun y => by
    unfold peanoF; exact continuous_const.div (by fun_prop) (fun x => pow_ne_zero 2 (s_ne x y))
  have hpeano_c1 : ∀ y : ℝ, Continuous (fun x => peanoF_x x y) := fun y => by
    unfold peanoF_x
    exact (by fun_prop : Continuous fun x : ℝ => -4 * x).div (by fun_prop)
      (fun x => pow_ne_zero 3 (s_ne x y))
  have hpeano_c2 : ∀ y : ℝ, Continuous (fun x => peanoF_xx x y) := fun y => by
    unfold peanoF_xx
    exact (by fun_prop : Continuous fun x : ℝ => 4 * (5 * x ^ 2 - (1 + y ^ 2))).div (by fun_prop)
      (fun x => pow_ne_zero 4 (s_ne x y))
  have hpeano_c3 : ∀ y : ℝ, Continuous (fun x => peanoF_xxx x y) := fun y => by
    unfold peanoF_xxx
    exact (by fun_prop : Continuous fun x : ℝ => 24 * x * (3 * (1 + y ^ 2) - 5 * x ^ 2)).div
      (by fun_prop) (fun x => pow_ne_zero 5 (s_ne x y))
  have hpeano_c4 : ∀ y : ℝ, Continuous (fun x => peanoF_xxxx x y) := fun y => by
    unfold peanoF_xxxx
    exact (by fun_prop : Continuous fun x : ℝ =>
      24 * (3 * (1 + y ^ 2) ^ 2 - 42 * x ^ 2 * (1 + y ^ 2) + 35 * x ^ 4)).div (by fun_prop)
      (fun x => pow_ne_zero 6 (s_ne x y))
  -- 1) For every `y in [0, 1]`, 4th-order Euler-Maclaurin in `x`:
  have hx_bound : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      trap1D n (fun x => peanoF x y) ≤
        (∫ x in (0 : ℝ)..1, peanoF x y) + peanoF_x 1 y / (12 * (n : ℝ) ^ 2) +
          72 / (720 * (n : ℝ) ^ 4) := by
    intro y hy
    have h4 := trap1D_euler_maclaurin_4th hn
      (fun x => hasDerivAt_peanoF_x x y)
      (fun x => hasDerivAt_peanoF_xx x y)
      (fun x => hasDerivAt_peanoF_xxx x y)
      (fun x => hasDerivAt_peanoF_xxxx x y)
      (hpeano_c0 y) (hpeano_c1 y) (hpeano_c2 y) (hpeano_c3 y) (hpeano_c4 y)
      (fun x hx => (peano_f_fourth_deriv_bounds hx.1 hx.2 hy.1 hy.2).1)
    have h0 : peanoF_x 0 y = 0 := by simp [peanoF_x]
    rw [h0, sub_zero, abs_le] at h4
    linarith [h4.2]
  -- Apply monotone linearity of `trap1D n` in `y`:
  have htrap_mono : ∀ f g : ℝ → ℝ, (∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ g y) →
      trap1D n f ≤ trap1D n g := by
    intro f g hfg
    unfold trap1D
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have ha : (k : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast le_of_lt hk)⟩
    have hb : ((k : ℝ) + 1) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hk)⟩
    linarith [hfg _ ha, hfg _ hb]
  have htrap_add : ∀ f g : ℝ → ℝ, trap1D n (fun y => f y + g y) = trap1D n f + trap1D n g := by
    intro f g
    unfold trap1D
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have htrap_const : ∀ c : ℝ, trap1D n (fun _ => c) = c := by
    intro c
    unfold trap1D
    simp only [add_self_div_two, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have htrap_mul : ∀ (c : ℝ) (f : ℝ → ℝ), trap1D n (fun y => c * f y) = c * trap1D n f := by
    intro c f
    unfold trap1D
    have h1 : ∀ k, (c * f ((k : ℝ) / (n : ℝ)) + c * f (((k : ℝ) + 1) / (n : ℝ))) / 2 =
        c * ((f ((k : ℝ) / (n : ℝ)) + f (((k : ℝ) + 1) / (n : ℝ))) / 2) := fun k => by ring
    simp_rw [h1, ← Finset.mul_sum]; ring
  have hstep1 : trap2D n peanoF ≤
      trap1D n (fun y => ∫ x in (0 : ℝ)..1, peanoF x y) +
      trap1D n (fun y => peanoF_x 1 y) / (12 * (n : ℝ) ^ 2) +
      72 / (720 * (n : ℝ) ^ 4) := by
    unfold trap2D
    have h1 := htrap_mono _ _ hx_bound
    have h2 : trap1D n (fun y => (∫ x in (0 : ℝ)..1, peanoF x y) +
        peanoF_x 1 y / (12 * (n : ℝ) ^ 2) + 72 / (720 * (n : ℝ) ^ 4)) =
        trap1D n (fun y => ∫ x in (0 : ℝ)..1, peanoF x y) +
        (1 / (12 * (n : ℝ) ^ 2)) * trap1D n (fun y => peanoF_x 1 y) +
        72 / (720 * (n : ℝ) ^ 4) := by
      have hdiv : ∀ y, peanoF_x 1 y / (12 * (n : ℝ) ^ 2) =
          (1 / (12 * (n : ℝ) ^ 2)) * peanoF_x 1 y := fun y => by ring
      simp_rw [hdiv]
      rw [htrap_add, htrap_add, htrap_mul, htrap_const]
    rw [h2] at h1
    have hdiv_eq : (1 / (12 * (n : ℝ) ^ 2)) * trap1D n (fun y => peanoF_x 1 y) =
        trap1D n (fun y => peanoF_x 1 y) / (12 * (n : ℝ) ^ 2) := by ring
    linarith
  -- 2) Bound `trap1D n (fun y => int_0^1 peanoF x y dx)` by integrating 4th-order EM in `y` over `x in [0, 1]`:
  have hstep2 : trap1D n (fun y => ∫ x in (0 : ℝ)..1, peanoF x y) ≤
      I + (∫ x in (0 : ℝ)..1, peanoF_x 1 x) / (12 * (n : ℝ) ^ 2) + 72 / (720 * (n : ℝ) ^ 4) := by
    have hy_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        trap1D n (fun y => peanoF x y) ≤
          (∫ y in (0 : ℝ)..1, peanoF x y) + peanoF_x 1 x / (12 * (n : ℝ) ^ 2) +
            72 / (720 * (n : ℝ) ^ 4) := by
      intro x hx
      have hsym : ∀ y, peanoF x y = peanoF y x := fun y => by unfold peanoF; ring_nf
      simp_rw [hsym]
      exact hx_bound x hx
    have hswap : trap1D n (fun y => ∫ x in (0 : ℝ)..1, peanoF x y) =
        ∫ x in (0 : ℝ)..1, trap1D n (fun y => peanoF x y) := by
      unfold trap1D
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      · congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcA := hpeano_c0 ((k : ℝ) / (n : ℝ))
        have hcB := hpeano_c0 (((k : ℝ) + 1) / (n : ℝ))
        rw [intervalIntegral.integral_div,
          intervalIntegral.integral_add (hcA.intervalIntegrable 0 1) (hcB.intervalIntegrable 0 1)]
      · intro k _
        exact (((hpeano_c0 ((k : ℝ) / (n : ℝ))).add
          (hpeano_c0 (((k : ℝ) + 1) / (n : ℝ)))).div_const 2).intervalIntegrable 0 1
    rw [hswap]
    have hint_lhs : IntervalIntegrable (fun x => trap1D n (fun y => peanoF x y))
        MeasureTheory.volume 0 1 := by
      unfold trap1D
      refine (continuous_const.mul (continuous_finsetSum _ fun k _ =>
        ((hpeano_c0 _).add (hpeano_c0 _)).div_const 2)).intervalIntegrable 0 1
    have hcont_int : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..1, peanoF x y) := by
      have hsym_int : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, peanoF x y) = ∫ y in (0 : ℝ)..1, peanoF y x := by
        intro x; refine intervalIntegral.integral_congr fun y _ => by unfold peanoF; ring_nf
      -- Explicit formula from `integral_peanoF_eq_I` proof is continuous in `x`!
      have hformula : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, peanoF x y) =
          1 / (2 * (1 + x ^ 2) * (2 + x ^ 2)) +
          Real.arctan (1 / Real.sqrt (1 + x ^ 2)) / (2 * (1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) := by
        intro x
        rw [hsym_int x]
        set a := Real.sqrt (1 + x ^ 2)
        have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
        have ha2 : a ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
        let G : ℝ → ℝ := fun y =>
          y / (2 * (1 + x ^ 2) * (1 + y ^ 2 + x ^ 2)) +
          Real.arctan (y / a) / (2 * (1 + x ^ 2) * a)
        have hG : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (peanoF y x) y := by
          intro y _
          have hsy := hasDerivAt_s_x y x
          have ht1 := (hasDerivAt_id' y).div (hsy.const_mul (2 * (1 + x ^ 2))) (by positivity)
          have hlin : HasDerivAt (fun t : ℝ => t / a) (1 / a) y := by
            simpa using (hasDerivAt_id' y).div_const a
          have ht2 := ((Real.hasDerivAt_arctan (y / a)).comp y hlin).div_const (2 * (1 + x ^ 2) * a)
          refine (ht1.add ht2).congr_deriv ?_
          unfold peanoF
          have h1 : 1 + (y / a) ^ 2 = (1 + y ^ 2 + x ^ 2) / (1 + x ^ 2) := by
            rw [div_pow, ha2]; field_simp; ring
          rw [h1]
          have hpos1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
          have hpos2 : (0 : ℝ) < 1 + y ^ 2 + x ^ 2 := by positivity
          field_simp
          rw [ha2]
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG ((hpeano_c0 x).intervalIntegrable 0 1)]
        dsimp [G]; norm_num
      have heq_fn : (fun x => ∫ y in (0 : ℝ)..1, peanoF x y) = fun x =>
          1 / (2 * (1 + x ^ 2) * (2 + x ^ 2)) +
          Real.arctan (1 / Real.sqrt (1 + x ^ 2)) / (2 * (1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) :=
        funext hformula
      rw [heq_fn]
      refine (continuous_const.div (by fun_prop) (fun x => by positivity)).add ?_
      refine (Real.continuous_arctan.comp
        (continuous_const.div (Continuous.sqrt (by fun_prop))
          (fun x => (Real.sqrt_pos.mpr (by positivity)).ne'))).div
        ((continuous_const.mul (by fun_prop)).mul (Continuous.sqrt (by fun_prop)))
        (fun x => by have : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity); positivity)
    have hcont_bx : Continuous (fun x : ℝ => peanoF_x 1 x / (12 * (n : ℝ) ^ 2)) := by
      unfold peanoF_x
      exact (continuous_const.div (by fun_prop) (fun x => by positivity)).div_const _
    have hint_rhs : IntervalIntegrable
        (fun x => (∫ y in (0 : ℝ)..1, peanoF x y) + peanoF_x 1 x / (12 * (n : ℝ) ^ 2) +
          72 / (720 * (n : ℝ) ^ 4)) MeasureTheory.volume 0 1 :=
      ((hcont_int.add hcont_bx).add continuous_const).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs hy_pt
    have h12 : IntervalIntegrable
        (fun x => (∫ y in (0 : ℝ)..1, peanoF x y) + peanoF_x 1 x / (12 * (n : ℝ) ^ 2))
        MeasureTheory.volume 0 1 :=
      (hcont_int.add hcont_bx).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add h12 (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_add (hcont_int.intervalIntegrable 0 1) (hcont_bx.intervalIntegrable 0 1),
      intervalIntegral.integral_div, intervalIntegral.integral_const] at hmono
    have hsym_double : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, peanoF x y) = I := by
      have h1 : ∀ x, (∫ y in (0 : ℝ)..1, peanoF x y) = ∫ y in (0 : ℝ)..1, peanoF y x := fun x =>
        intervalIntegral.integral_congr fun y _ => by unfold peanoF; ring_nf
      simp_rw [h1]
      exact integral_peanoF_eq_I
    rw [hsym_double] at hmono
    simpa only [sub_zero, one_smul] using hmono
  -- 3) Bound the boundary trapezoid `trap1D n (peanoF_x 1 ·)` using 2nd-order trapezoid error:
  have hstep3 : trap1D n (fun y => peanoF_x 1 y) ≤
      (∫ y in (0 : ℝ)..1, peanoF_x 1 y) + (3 / 2 : ℝ) / (12 * (n : ℝ) ^ 2) := by
    have h := (abs_le.mp (boundary_peanoF_x_one_trap_err hn)).2
    linarith
  have hbx_val := integral_peanoF_x_one
  have htrap_bound : trap2D n peanoF ≤
      I + (-(3 / 8 : ℝ) * I - 13 / 72) / (6 * (n : ℝ) ^ 2) + (101 / 480 : ℝ) / (n : ℝ) ^ 4 := by
    have hdiv_step3 :
        trap1D n (fun y => peanoF_x 1 y) / (12 * (n : ℝ) ^ 2) ≤
        ((∫ y in (0 : ℝ)..1, peanoF_x 1 y) + (3 / 2 : ℝ) / (12 * (n : ℝ) ^ 2)) /
          (12 * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hstep3 (by positivity)
    have hcomb : trap2D n peanoF ≤
        I + (∫ x in (0 : ℝ)..1, peanoF_x 1 x) / (12 * (n : ℝ) ^ 2) + 72 / (720 * (n : ℝ) ^ 4) +
        ((∫ y in (0 : ℝ)..1, peanoF_x 1 y) + (3 / 2 : ℝ) / (12 * (n : ℝ) ^ 2)) /
          (12 * (n : ℝ) ^ 2) + 72 / (720 * (n : ℝ) ^ 4) := by linarith
    rw [hbx_val] at hcomb
    have heq :
        I + (-(3 / 8 : ℝ) * I - 13 / 72) / (12 * (n : ℝ) ^ 2) + 72 / (720 * (n : ℝ) ^ 4) +
        ((-(3 / 8 : ℝ) * I - 13 / 72) + (3 / 2 : ℝ) / (12 * (n : ℝ) ^ 2)) /
          (12 * (n : ℝ) ^ 2) + 72 / (720 * (n : ℝ) ^ 4) =
        I + (-(3 / 8 : ℝ) * I - 13 / 72) / (6 * (n : ℝ) ^ 2) + (101 / 480 : ℝ) / (n : ℝ) ^ 4 := by
      field_simp; ring
    linarith
  rw [shell_sum_eq_trapezoid hn]
  have hmul := mul_le_mul_of_nonneg_left htrap_bound (by positivity : 0 ≤ 24 / (n : ℝ) ^ 2)
  have hexp :
      (24 / (n : ℝ) ^ 2) * (I + (-(3 / 8 : ℝ) * I - 13 / 72) / (6 * (n : ℝ) ^ 2) +
        (101 / 480 : ℝ) / (n : ℝ) ^ 4) + 2 / (9 * (n : ℝ) ^ 4) =
      (24 * I) / (n : ℝ) ^ 2 + (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * I) / (n : ℝ) ^ 4 +
        (101 / 20 : ℝ) / (n : ℝ) ^ 6 := by
    field_simp; ring
  have h101 : (101 / 20 : ℝ) / (n : ℝ) ^ 6 ≤ (44 / 5 : ℝ) / (n : ℝ) ^ 6 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- Elementary polynomial telescoping bound: `n^{-6} <= ((n - 1/2)^{-5} - (n + 1/2)^{-5}) / 5`
for every `n >= 1`. -/
private theorem inv_pow6_le_midpoint_diff {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / (n : ℝ) ^ 6 ≤
      ((1 : ℝ) / (5 * ((n : ℝ) - 1 / 2) ^ 5) - (1 : ℝ) / (5 * ((n : ℝ) + 1 / 2) ^ 5)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 / 2 := by linarith
  have hp_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
  have hm_ne : (n : ℝ) - 1 / 2 ≠ 0 := hm_pos.ne'
  have hp_ne : (n : ℝ) + 1 / 2 ≠ 0 := hp_pos.ne'
  have hdiff :
      (1 : ℝ) / (5 * ((n : ℝ) - 1 / 2) ^ 5) - (1 : ℝ) / (5 * ((n : ℝ) + 1 / 2) ^ 5) =
      (((n : ℝ) + 1 / 2) ^ 5 - ((n : ℝ) - 1 / 2) ^ 5) /
        (5 * ((n : ℝ) - 1 / 2) ^ 5 * ((n : ℝ) + 1 / 2) ^ 5) := by
    set a : ℝ := ((n : ℝ) - 1 / 2) ^ 5
    set b : ℝ := ((n : ℝ) + 1 / 2) ^ 5
    have ha : a ≠ 0 := by positivity
    have hb : b ≠ 0 := by positivity
    field_simp [ha, hb]
  rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly :
      (((n : ℝ) + 1 / 2) ^ 5 - ((n : ℝ) - 1 / 2) ^ 5) * (n : ℝ) ^ 6 -
        5 * ((n : ℝ) - 1 / 2) ^ 5 * ((n : ℝ) + 1 / 2) ^ 5 =
      (35 / 4 : ℝ) * (n : ℝ) ^ 8 - (49 / 16 : ℝ) * (n : ℝ) ^ 6 +
        (25 / 32 : ℝ) * (n : ℝ) ^ 4 - (25 / 256 : ℝ) * (n : ℝ) ^ 2 + 5 / 1024 := by
    ring
  have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn2_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hn6_nn : (0 : ℝ) ≤ (n : ℝ) ^ 6 := by positivity
  have h8 : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 8 := by nlinarith
  have h4 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by nlinarith
  have hpos : 0 ≤ (35 / 4 : ℝ) * (n : ℝ) ^ 8 - (49 / 16 : ℝ) * (n : ℝ) ^ 6 +
      (25 / 32 : ℝ) * (n : ℝ) ^ 4 - (25 / 256 : ℝ) * (n : ℝ) ^ 2 + 5 / 1024 := by
    linarith
  linarith

private theorem shifted_hasSum_inv_pow {p : ℕ} {S : ℝ} (R : ℕ)
    (hsum : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ p) S)
    (hp0 : 0 < p) :
    HasSum (fun k : ℕ => (1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ p)
      (S - ∑ n ∈ Finset.range R, (1 : ℝ) / ((n : ℝ) + 1) ^ p) := by
  have hshift := (hasSum_nat_add_iff' (R + 1) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ p)).mpr hsum
  have hhead : (∑ n ∈ Finset.range (R + 1), (1 : ℝ) / (n : ℝ) ^ p) =
      ∑ n ∈ Finset.range R, (1 : ℝ) / ((n : ℝ) + 1) ^ p := by
    rw [Finset.sum_range_succ']
    have h0 : (0 : ℝ) ^ p = 0 := zero_pow (by omega)
    simp only [Nat.cast_zero, h0, div_zero, add_zero, Nat.cast_add, Nat.cast_one]
  rw [hhead] at hshift
  refine hshift.congr_fun fun k => ?_
  have hk : k + (R + 1) = R + 1 + k := by omega
  rw [hk]

/-- **Tail-shell dominance theorem:** the infinite sum of `|k|^{-4}` over ALL cubic shells
strictly outside `[-R, R]^3` (`n = R + 1, R + 2, ...`) is summable and bounded above by
`tailUpper R` (and hence every finite partial cube difference `cubeBox M \ cubeBox R` is
also bounded by `tailUpper R`). -/
theorem tail_shells_le_tailUpper (R : ℕ) :
    Summable (fun k : ℕ => shellSum (R + 1 + k))
    ∧ (∑' k : ℕ, shellSum (R + 1 + k)) ≤ tailUpper R
    ∧ ∀ M : ℕ, R ≤ M →
        (∑ p ∈ cubeBox M \ cubeBox R,
          ((((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 2))⁻¹) ≤ tailUpper R := by
  set I : ℝ := ∫ t in (0 : ℝ)..1, (2 + t ^ 2)⁻¹
  have hI_br := peano_I_bracket
  have hI_lo : peanoIPartial 12 ≤ I := hI_br.1
  have hI_hi : I ≤ peanoIPartial 13 := hI_br.2
  have h2 := shifted_hasSum_inv_pow R hasSum_zeta_two (by norm_num)
  have h4 := shifted_hasSum_inv_pow R hasSum_zeta_four (by norm_num)
  -- Telescoping upper bound for `sum_{k >= 0} 1 / (R + 1 + k)^6`:
  have h6_sum : Summable (fun k : ℕ => (1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 6) := by
    have hcmp : ∀ k : ℕ, (1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 6 ≤
        (1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 2 := by
      intro k
      have hk1 : (1 : ℝ) ≤ ((R + 1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ R + 1 + k)
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hk1 (by norm_num : 2 ≤ 6))
    exact Summable.of_nonneg_of_le (fun k => by positivity) hcmp h2.summable
  have h6_le : (∑' k : ℕ, (1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 6) ≤
      (1 : ℝ) / (5 * ((R : ℝ) + 1 / 2) ^ 5) := by
    refine h6_sum.tsum_le_of_sum_range_le ?_
    intro N
    calc
      (∑ k ∈ Finset.range N, (1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 6)
        ≤ ∑ k ∈ Finset.range N,
            ((1 : ℝ) / (5 * (((R + 1 + k : ℕ) : ℝ) - 1 / 2) ^ 5) -
             (1 : ℝ) / (5 * (((R + 1 + k : ℕ) : ℝ) + 1 / 2) ^ 5)) :=
          Finset.sum_le_sum fun k _ => inv_pow6_le_midpoint_diff (by omega)
      _ = (1 : ℝ) / (5 * ((R : ℝ) + 1 / 2) ^ 5) -
          (1 : ℝ) / (5 * ((R : ℝ) + (N : ℝ) + 1 / 2) ^ 5) := by
          have htele := Finset.sum_range_sub'
            (fun k => (1 : ℝ) / (5 * ((R : ℝ) + (k : ℝ) + 1 / 2) ^ 5)) N
          have hcongr :
              (∑ k ∈ Finset.range N,
                ((1 : ℝ) / (5 * (((R + 1 + k : ℕ) : ℝ) - 1 / 2) ^ 5) -
                 (1 : ℝ) / (5 * (((R + 1 + k : ℕ) : ℝ) + 1 / 2) ^ 5))) =
              ∑ k ∈ Finset.range N,
                ((1 : ℝ) / (5 * ((R : ℝ) + (k : ℝ) + 1 / 2) ^ 5) -
                 (1 : ℝ) / (5 * ((R : ℝ) + ((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 5)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            push_cast; ring_nf
          rw [hcongr, htele]
          simp
      _ ≤ (1 : ℝ) / (5 * ((R : ℝ) + 1 / 2) ^ 5) := by
          have hpos : (0 : ℝ) ≤ (1 : ℝ) / (5 * ((R : ℝ) + (N : ℝ) + 1 / 2) ^ 5) := by positivity
          linarith
  -- Per-shell upper bound with certified `I` brackets:
  let ub : ℕ → ℝ := fun k =>
    (24 * peanoIPartial 13) * ((1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 2) +
    (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * peanoIPartial 12) * ((1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 4) +
    (44 / 5 : ℝ) * ((1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 6)
  have hshell_nn : ∀ k : ℕ, 0 ≤ shellSum (R + 1 + k) := fun k => by
    unfold shellSum
    exact Finset.sum_nonneg fun p _ => by positivity
  have hshell_le_ub : ∀ k : ℕ, shellSum (R + 1 + k) ≤ ub k := by
    intro k
    have hpeano := shell_sum_le_peano (n := R + 1 + k) (by omega)
    dsimp only [ub]
    have h1 : (24 * I) / ((R + 1 + k : ℕ) : ℝ) ^ 2 ≤
        (24 * peanoIPartial 13) * ((1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 2) := by
      have : (24 * I) / ((R + 1 + k : ℕ) : ℝ) ^ 2 =
          (24 * I) * ((1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2' : (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * I) / ((R + 1 + k : ℕ) : ℝ) ^ 4 ≤
        (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * peanoIPartial 12) * ((1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 4) := by
      have : (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * I) / ((R + 1 + k : ℕ) : ℝ) ^ 4 =
          (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * I) * ((1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 4) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : (44 / 5 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 6 =
        (44 / 5 : ℝ) * ((1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 6) := by ring
    linarith
  have hub_sum : Summable ub :=
    ((h2.summable.mul_left _).add (h4.summable.mul_left _)).add (h6_sum.mul_left _)
  have hshell_sum : Summable (fun k : ℕ => shellSum (R + 1 + k)) :=
    Summable.of_nonneg_of_le hshell_nn hshell_le_ub hub_sum
  have htsum_le : (∑' k : ℕ, shellSum (R + 1 + k)) ≤ tailUpper R := by
    have h1 : (∑' k : ℕ, shellSum (R + 1 + k)) ≤ ∑' k : ℕ, ub k :=
      hshell_sum.tsum_le_tsum hshell_le_ub hub_sum
    have h2' : (∑' k : ℕ, ub k) =
        (24 * peanoIPartial 13) * (Real.pi ^ 2 / 6 - ∑ n ∈ Finset.range R, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) +
        (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * peanoIPartial 12) *
          (Real.pi ^ 4 / 90 - ∑ n ∈ Finset.range R, (1 : ℝ) / ((n : ℝ) + 1) ^ 4) +
        (44 / 5 : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 6) := by
      dsimp only [ub]
      rw [Summable.tsum_add ((h2.summable.mul_left _).add (h4.summable.mul_left _)) (h6_sum.mul_left _),
        Summable.tsum_add (h2.summable.mul_left _) (h4.summable.mul_left _),
        tsum_mul_left, tsum_mul_left, tsum_mul_left, h2.tsum_eq, h4.tsum_eq]
    unfold tailUpper
    have h3 : (44 / 5 : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((R + 1 + k : ℕ) : ℝ) ^ 6) ≤
        (44 / 5 : ℝ) * ((1 : ℝ) / (5 * ((R : ℝ) + 1 / 2) ^ 5)) :=
      mul_le_mul_of_nonneg_left h6_le (by norm_num)
    linarith
  refine ⟨hshell_sum, htsum_le, ?_⟩
  intro M hRM
  have hsub : cubeBox R ⊆ cubeBox M := cubeBox_mono hRM
  have hsdiff := Finset.sum_sdiff hsub
    (f := fun p : ℤ × ℤ × ℤ => ((((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 2))⁻¹)
  have hsplit := cubeBox_sum_split R M hRM
    (fun p : ℤ × ℤ × ℤ => ((((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 2))⁻¹)
  have hdiff_eq :
      (∑ p ∈ cubeBox M \ cubeBox R,
        ((((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 2))⁻¹) =
      ∑ k ∈ Finset.range (M - R), shellSum (R + 1 + k) := by
    unfold shellSum; linarith
  rw [hdiff_eq]
  have hpart : (∑ k ∈ Finset.range (M - R), shellSum (R + 1 + k)) ≤
      ∑' k : ℕ, shellSum (R + 1 + k) :=
    hshell_sum.sum_le_tsum (Finset.range (M - R)) (fun k _ => hshell_nn k)
  linarith

/-- **End-to-end 3D lattice sum clearance theorem:** combining the kernel-checked `R = 8`
`O_h`-folded head bound (`cubeBox_sum_le_head8Upper`), the proved infinite-shell Peano tail
dominance (`tail_shells_le_tailUpper 8`), and the literal dyadic cutoff comparisons
(`radius_four_fails_literal_cw2_while_radius_eight_clears`) proves directly that the ACTUAL
3D lattice sum `Z_3(4) = sum_{k != 0} |k|^{-4}` (over all shells `n >= 1`, and over every
finite cube `[-M, M]^3 \ {0}`) strictly clears BOTH `C_W2 = 107996 / 2^20` and
`C_inf2_sol = 88179 / 2^20`. -/
theorem full_lattice_sum_clears_cw2_and_sol :
    let head8 : ℝ :=
      ∑ p ∈ cubeBox 8, ((((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 2))⁻¹
    let tail8 : ℝ := ∑' k : ℕ, shellSum (9 + k)
    head8 + tail8 < (4 * Real.pi ^ 2 * ((107996 : ℝ) / 1048576)) ^ 2
    ∧ (2 / 3 : ℝ) * (head8 + tail8) < (4 * Real.pi ^ 2 * ((88179 : ℝ) / 1048576)) ^ 2
    ∧ ∀ M : ℕ,
        (∑ p ∈ cubeBox M, ((((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 2))⁻¹) <
          (4 * Real.pi ^ 2 * ((107996 : ℝ) / 1048576)) ^ 2
        ∧ (2 / 3 : ℝ) *
            (∑ p ∈ cubeBox M, ((((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 2))⁻¹) <
          (4 * Real.pi ^ 2 * ((88179 : ℝ) / 1048576)) ^ 2 := by
  dsimp only
  have hhead_cast :
      (∑ p ∈ cubeBox 8, ((((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 2))⁻¹) =
      ((∑ p ∈ cubeBox 8,
        ((((p.1 : ℚ) ^ 2 + (p.2.1 : ℚ) ^ 2 + (p.2.2 : ℚ) ^ 2) ^ 2))⁻¹ : ℚ) : ℝ) := by
    push_cast; rfl
  have hhead_le :
      (∑ p ∈ cubeBox 8, ((((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 2))⁻¹) ≤
      headUpper 8 := by
    rw [hhead_cast]; exact cubeBox_sum_le_head8Upper
  have htail := tail_shells_le_tailUpper 8
  have hclear := radius_four_fails_literal_cw2_while_radius_eight_clears
  refine ⟨by linarith [htail.2.1, hclear.1], by linarith [htail.2.1, hclear.2.2], ?_⟩
  intro M
  let f : ℤ × ℤ × ℤ → ℝ :=
    fun p => ((((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 2))⁻¹
  have hf_nn : ∀ p, 0 ≤ f p := fun p => inv_nonneg.mpr (sq_nonneg _)
  have hM_le_max : (∑ p ∈ cubeBox M, f p) ≤ ∑ p ∈ cubeBox (max 8 M), f p :=
    Finset.sum_le_sum_of_subset_of_nonneg (cubeBox_mono (le_max_right 8 M)) (fun p _ _ => hf_nn p)
  have hsub : cubeBox 8 ⊆ cubeBox (max 8 M) := cubeBox_mono (le_max_left 8 M)
  have hsdiff := Finset.sum_sdiff hsub (f := f)
  have htailM := htail.2.2 (max 8 M) (le_max_left 8 M)
  have hsum_le : (∑ p ∈ cubeBox M, f p) ≤ headUpper 8 + tailUpper 8 := by
    dsimp only [f] at hM_le_max hsdiff
    linarith
  exact ⟨by linarith [hclear.1], by linarith [hclear.2.2]⟩

end HeadAndTail

/-! ## H5: Fixed-Width Multi-Limb Refinement Hazards -/

/-- Refutation 1 of H5: non-canonical negative zero on the Aeneas-extracted `I256` type
has identical mathematical value `0` to `I256_ZERO` yet sets the raw sign flag `negative = true`
and violates `i256Canonical`. Because raw sign checks such as `hom_controls_nonneg` inspect
`.negative` directly (unlike `i256_cmp`, which explicitly normalizes zero via `i256_mag_is_zero`),
canonicality is load-bearing for `i256Val_nonneg_iff` and `hom_controls_nonneg`. -/
theorem noncanonical_neg_zero_breaks_raw_sign_check :
    let negZero : hom_poly.kernel.I256 :=
      { negative := true, limbs := hom_poly.kernel.I256_ZERO.limbs }
    i256Val negZero = i256Val hom_poly.kernel.I256_ZERO
    ∧ negZero.negative = true
    ∧ negZero.negative ≠ hom_poly.kernel.I256_ZERO.negative
    ∧ ¬ i256Canonical negZero := by
  dsimp only
  refine ⟨?_, rfl, ?_, ?_⟩
  · simp [i256Val, hom_poly.kernel.I256_ZERO]
  · simp [hom_poly.kernel.I256_ZERO]
  · intro hcan
    rcases hcan with hfalse | hnz
    · cases hfalse
    · exact hnz i256_zero_mag4Val

/-- Refutation 2 of H5: accumulating 4 full `u64 * u64` products in one `u128` column
overflows `2^128` (strictly exceeding `2^128 - 1`), proving why row-wise schoolbook
multiply-accumulate (`mac_fits`: `a * b + old + carry < 2^128`) is required. -/
theorem four_product_column_overflows_u128 :
    2 ^ 128 ≤ 4 * (2 ^ 64 - 1) ^ 2
    ∧ (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) + (2 ^ 64 - 1) < 2 ^ 128 := by
  decide

end Navier.ContinuumBridgeHypotheses
