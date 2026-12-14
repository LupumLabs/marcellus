import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Active-Shell Quadratic Metrics, Elementary Kolmogorov Hypocoercivity, and Beltrami Modulation

Mechanizes conditional active-shell energy-barrier lemmas, division-free Schur-complement tail checks,
elementary full-3D linear Kolmogorov common metrics, both the polynomial and audit-sharpened
`R`-independent 2.5D streamwise-independent Kolmogorov nonlinear trapping theorems, exact
energy-threshold enclosures, and sharp refutations for pure-Squire non-coercivity, 6D
Beltrami modulation decoupling, Taylor-Green vertical pressure residual, frozen-spectrum
inference on rotating eigenbases, and scalar tracking-tube vs. global-regularity separation.
-/

namespace Navier
namespace ActiveShellKolmogorovBasin

open Real

/-! ## H1: Conditional Active-Shell Energy Barrier, Division-Free Schur Tail, and Handoff -/

/-- Low-mode active-shell nonlinear correction combines cleanly into `C_star * (1 + K * h)`. -/
theorem active_shell_nonlinear_correction_combine
    (C_star K h H1 H2 : ℝ) :
    C_star * H1 * H2 ^ 2 + h * K * C_star * H1 * H2 ^ 2 =
      C_star * (1 + K * h) * H1 * H2 ^ 2 := by
  ring

/-- Initial active-shell `H^1` barrier estimate: if `E0 <= M * H1_0^2` and
`H1_0 < delta * sqrt(m / M) / (C_star * (1 + K * h))`, then the initial nonlinear term
`C_star * (1 + K * h) * sqrt(E0 / m)` lies strictly below the dissipation margin `delta`. -/
theorem active_shell_trapping_radius_closes_barrier
    {delta m M C_star K h H1_0 E0 : ℝ}
    (hm : 0 < m) (hM : 0 < M)
    (hC : 0 < C_star) (hK : 0 ≤ K) (hh : 0 ≤ h)
    (hH1 : 0 ≤ H1_0)
    (hE0 : E0 ≤ M * H1_0 ^ 2)
    (hR : H1_0 < delta * Real.sqrt (m / M) / (C_star * (1 + K * h))) :
    C_star * (1 + K * h) * Real.sqrt (E0 / m) < delta := by
  have h1Kh : 0 < 1 + K * h := by nlinarith
  have hden : 0 < C_star * (1 + K * h) := mul_pos hC h1Kh
  have hsqrt_le : Real.sqrt (E0 / m) ≤ Real.sqrt (M / m) * H1_0 := by
    have hdiv : E0 / m ≤ (M / m) * H1_0 ^ 2 := by
      calc E0 / m ≤ (M * H1_0 ^ 2) / m := div_le_div_of_nonneg_right hE0 hm.le
        _ = (M / m) * H1_0 ^ 2 := by ring
    calc Real.sqrt (E0 / m)
        ≤ Real.sqrt ((M / m) * H1_0 ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt (M / m) * Real.sqrt (H1_0 ^ 2) := Real.sqrt_mul (div_nonneg hM.le hm.le) _
      _ = Real.sqrt (M / m) * H1_0 := by rw [Real.sqrt_sq hH1]
  have hprod_sqrt : Real.sqrt (M / m) * Real.sqrt (m / M) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hM.le hm.le)]
    have h1 : (M / m) * (m / M) = 1 := by field_simp [hm.ne', hM.ne']
    rw [h1, Real.sqrt_one]
  have hstep : C_star * (1 + K * h) * Real.sqrt (E0 / m) ≤
      C_star * (1 + K * h) * Real.sqrt (M / m) * H1_0 := by
    have := mul_le_mul_of_nonneg_left hsqrt_le hden.le
    linarith
  have hmul : C_star * (1 + K * h) * Real.sqrt (M / m) * H1_0 < delta := by
    have hMpos : 0 < Real.sqrt (M / m) := Real.sqrt_pos.mpr (div_pos hM hm)
    have hlt := mul_lt_mul_of_pos_left hR (mul_pos hden hMpos)
    have hrhs : C_star * (1 + K * h) * Real.sqrt (M / m) *
        (delta * Real.sqrt (m / M) / (C_star * (1 + K * h))) = delta := by
      calc C_star * (1 + K * h) * Real.sqrt (M / m) *
            (delta * Real.sqrt (m / M) / (C_star * (1 + K * h)))
          = delta * (Real.sqrt (M / m) * Real.sqrt (m / M)) *
              ((C_star * (1 + K * h)) / (C_star * (1 + K * h))) := by ring
        _ = delta * 1 * 1 := by rw [hprod_sqrt, div_self hden.ne']
        _ = delta := by ring
    linarith
  linarith

/-- Conditional active-shell energy barrier lemma: assuming a continuous nonnegative energy `E` on
`[t0, T]` differentiable on `(t0, T)` obeys the differential dissipation inequality `hdiss`
  `E'(t) <= -(delta - C_star * (1 + K * h) * sqrt(E(t) / m)) * D(t)` (`D(t) >= 0`),
starting inside `H1_0 < delta * sqrt(m / M) / (C_star * (1 + K * h))` with `E(t0) <= M * H1_0^2`,
traps `E(t) <= E(t0)` on the entire interval `[t0, T]` with strictly positive dissipation margin
`C_star * (1 + K * h) * sqrt(E(t) / m) < delta`. (Deriving `hdiss` from a specific PDE and active-shell
metric is an external hypothesis discharged by callers, not proved inside this lemma.) -/
theorem active_shell_trajectory_trapping
    {t0 T delta m M C_star K h H1_0 : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hC : 0 < C_star) (hK : 0 ≤ K) (hh : 0 ≤ h) (hH1 : 0 ≤ H1_0)
    {E E' D : ℝ → ℝ}
    (hE_nn : ∀ t ∈ Set.Icc t0 T, 0 ≤ E t)
    (hD_nn : ∀ t ∈ Set.Ioo t0 T, 0 ≤ D t)
    (hcont : ContinuousOn E (Set.Icc t0 T))
    (hderiv : ∀ t ∈ Set.Ioo t0 T, HasDerivAt E (E' t) t)
    (hdiss : ∀ t ∈ Set.Ioo t0 T,
      E' t ≤ -(delta - C_star * (1 + K * h) * Real.sqrt (E t / m)) * D t)
    (hE0 : E t0 ≤ M * H1_0 ^ 2)
    (hR : H1_0 < delta * Real.sqrt (m / M) / (C_star * (1 + K * h))) :
    let B : ℝ := m * (delta / (C_star * (1 + K * h))) ^ 2
    E t0 < B ∧
    (∀ t ∈ Set.Icc t0 T, E t ≤ E t0 ∧ C_star * (1 + K * h) * Real.sqrt (E t / m) < delta) := by
  intro B
  have h1Kh : 0 < 1 + K * h := by nlinarith
  have hden : 0 < C_star * (1 + K * h) := mul_pos hC h1Kh
  have hinit_lt : C_star * (1 + K * h) * Real.sqrt (E t0 / m) < delta :=
    active_shell_trapping_radius_closes_barrier hm hM hC hK hh hH1 hE0 hR
  have hdelta_pos : 0 < delta :=
    lt_of_le_of_lt (mul_nonneg hden.le (Real.sqrt_nonneg _)) hinit_lt
  have hE0_lt_B : E t0 < B := by
    have hrt : Real.sqrt (E t0 / m) < delta / (C_star * (1 + K * h)) :=
      (lt_div_iff₀ hden).mpr (by linarith)
    have hsq : E t0 / m < (delta / (C_star * (1 + K * h))) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hrt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      by_cases h0 : t0 ≤ T
      · rwa [Real.sq_sqrt (div_nonneg (hE_nn t0 ⟨le_rfl, h0⟩) hm.le)] at h1
      · have hsq_nn : 0 ≤ (delta / (C_star * (1 + K * h))) ^ 2 := sq_nonneg _
        by_cases he : 0 ≤ E t0 / m
        · rwa [Real.sq_sqrt he] at h1
        · push Not at he; linarith
    dsimp [B]
    exact (div_lt_iff₀ hm).mp hsq |>.trans_eq (mul_comm _ _)
  have hlt_margin : ∀ y : ℝ, y < B → C_star * (1 + K * h) * Real.sqrt (y / m) < delta := by
    intro y hy
    have hdiv : y / m < (delta / (C_star * (1 + K * h))) ^ 2 := by
      rw [div_lt_iff₀ hm]; dsimp [B] at hy; linarith
    have hrt : Real.sqrt (y / m) < delta / (C_star * (1 + K * h)) := by
      have h1 : Real.sqrt (y / m) < Real.sqrt ((delta / (C_star * (1 + K * h))) ^ 2) := by
        by_cases hyn : 0 ≤ y / m
        · exact Real.sqrt_lt_sqrt hyn hdiv
        · push Not at hyn
          rw [Real.sqrt_eq_zero_of_nonpos hyn.le]
          exact Real.sqrt_pos.mpr (sq_pos_of_pos (div_pos hdelta_pos hden))
      rwa [Real.sqrt_sq (div_nonneg hdelta_pos.le hden.le)] at h1
    have := mul_lt_mul_of_pos_left hrt hden
    rwa [mul_div_cancel₀ _ hden.ne'] at this
  have hbelow_M : ∀ M_thr : ℝ, E t0 < M_thr → M_thr < B → ∀ t ∈ Set.Icc t0 T, E t < M_thr := by
    intro M_thr hE0M hMB t ht
    by_contra hge
    push Not at hge
    let S : Set ℝ := {s ∈ Set.Icc t0 T | M_thr ≤ E s}
    have hS_ne : S.Nonempty := ⟨t, ht, hge⟩
    have hS_closed : IsClosed S := by
      have hpre : S = Set.Icc t0 T ∩ E ⁻¹' Set.Ici M_thr := rfl
      rw [hpre]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ hs => hs.1)
    obtain ⟨tstar, htstar_mem, htstar_min⟩ := hS_compact.exists_isMinOn hS_ne continuousOn_id
    have htstar_gt : t0 < tstar := by
      rcases eq_or_lt_of_le htstar_mem.1.1 with rfl | hlt
      · linarith [htstar_mem.2]
      · exact hlt
    have hsub_icc : Set.Icc t0 tstar ⊆ Set.Icc t0 T := Set.Icc_subset_Icc_right htstar_mem.1.2
    have hsub_ioo : Set.Ioo t0 tstar ⊆ Set.Ioo t0 T := Set.Ioo_subset_Ioo_right htstar_mem.1.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope E E' htstar_gt
      (hcont.mono hsub_icc) (fun s hs => hderiv s (hsub_ioo hs))
    have hEc_lt_M : E c < M_thr := by
      by_contra hge_c
      push Not at hge_c
      have hc_mem : c ∈ S := ⟨hsub_icc (Set.Ioo_subset_Icc_self hc), hge_c⟩
      have hle : tstar ≤ c := htstar_min hc_mem
      linarith [hc.2]
    have hmar : C_star * (1 + K * h) * Real.sqrt (E c / m) < delta :=
      hlt_margin (E c) (lt_trans hEc_lt_M hMB)
    have hE'c_le : E' c ≤ 0 := by
      have hd := hdiss c (hsub_ioo hc)
      have hnn := mul_nonneg (by linarith : 0 ≤ delta - C_star * (1 + K * h) * Real.sqrt (E c / m))
        (hD_nn c (hsub_ioo hc))
      linarith
    have hpos : 0 < tstar - t0 := sub_pos.mpr htstar_gt
    have hdiff_le : E tstar - E t0 ≤ 0 := by
      have h1 : (E tstar - E t0) / (tstar - t0) ≤ 0 := by linarith
      rw [div_le_iff₀ hpos] at h1
      linarith
    linarith [htstar_mem.2]
  refine ⟨hE0_lt_B, fun t ht => ?_⟩
  have hle : E t ≤ E t0 := by
    by_contra hgt
    push Not at hgt
    let M_thr : ℝ := min ((E t0 + E t) / 2) ((E t0 + B) / 2)
    have hE0M : E t0 < M_thr := lt_min (by linarith) (by linarith)
    have hMB : M_thr < B := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hlt := hbelow_M M_thr hE0M hMB t ht
    have hM_le : M_thr ≤ (E t0 + E t) / 2 := min_le_left _ _
    linarith
  exact ⟨hle, hlt_margin (E t) (lt_of_le_of_lt hle hE0_lt_B)⟩

/-- Division-free scalar Schur complement equivalence: `F0 * x^2 - 2*c*x*y + beta0 * y^2 >= 0`
for all `x, y` iff `beta0 * F0 - c^2 >= 0` (when `beta0 > 0`). -/
theorem division_free_schur_complement_iff {F0 c beta0 : ℝ} (hb : 0 < beta0) :
    (∀ x y : ℝ, 0 ≤ F0 * x ^ 2 - 2 * c * x * y + beta0 * y ^ 2) ↔
      0 ≤ beta0 * F0 - c ^ 2 := by
  constructor
  · intro h
    have hxy := h beta0 c
    have hrew : F0 * beta0 ^ 2 - 2 * c * beta0 * c + beta0 * c ^ 2 =
        beta0 * (beta0 * F0 - c ^ 2) := by ring
    rw [hrew] at hxy
    exact nonneg_of_mul_nonneg_right hxy hb
  · intro h x y
    have hcomp : beta0 * (F0 * x ^ 2 - 2 * c * x * y + beta0 * y ^ 2) =
        (beta0 * F0 - c ^ 2) * x ^ 2 + (beta0 * y - c * x) ^ 2 := by ring
    have hnn : 0 ≤ beta0 * (F0 * x ^ 2 - 2 * c * x * y + beta0 * y ^ 2) := by
      rw [hcomp]
      exact add_nonneg (mul_nonneg h (sq_nonneg x)) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right hnn hb

/-- Division-free vector-coupled Schur complement sufficiency over `Fin n`. -/
theorem division_free_vector_schur_sufficient {n : ℕ}
    {F0 beta0 : ℝ} {c : Fin n → ℝ} (hb : 0 < beta0)
    (hschur : ∑ i : Fin n, (c i) ^ 2 ≤ beta0 * F0) :
    ∀ (x : ℝ) (y : Fin n → ℝ),
      0 ≤ F0 * x ^ 2 - 2 * x * (∑ i : Fin n, c i * y i) +
            beta0 * (∑ i : Fin n, (y i) ^ 2) := by
  intro x y
  have hsum_sq : 0 ≤ ∑ i : Fin n, (beta0 * y i - c i * x) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hexpand :
      ∑ i : Fin n, (beta0 * y i - c i * x) ^ 2 =
        beta0 ^ 2 * (∑ i : Fin n, (y i) ^ 2) -
        2 * beta0 * x * (∑ i : Fin n, c i * y i) +
        x ^ 2 * (∑ i : Fin n, (c i) ^ 2) := by
    have h1 : ∀ i : Fin n, (beta0 * y i - c i * x) ^ 2 =
        beta0 ^ 2 * (y i) ^ 2 - 2 * beta0 * x * (c i * y i) + x ^ 2 * (c i) ^ 2 := by
      intro i; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hmul :
      beta0 * (F0 * x ^ 2 - 2 * x * (∑ i : Fin n, c i * y i) +
          beta0 * (∑ i : Fin n, (y i) ^ 2)) =
        (beta0 * F0 - ∑ i : Fin n, (c i) ^ 2) * x ^ 2 +
          ∑ i : Fin n, (beta0 * y i - c i * x) ^ 2 := by
    rw [hexpand]; ring
  have hnn : 0 ≤ beta0 * (F0 * x ^ 2 - 2 * x * (∑ i : Fin n, c i * y i) +
      beta0 * (∑ i : Fin n, (y i) ^ 2)) := by
    rw [hmul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hschur) (sq_nonneg x)) hsum_sq
  exact nonneg_of_mul_nonneg_right hnn hb

/-- Exact rational test certifying equal-ABC pure-tail `H^1` coercivity
`n > R * (2 * sqrt 2 + sqrt (3 / n))`. -/
theorem abc_pure_tail_h1_coercivity_criterion {R n : ℝ}
    (hR : 0 < R) (hn : 0 < n)
    (hD : 0 < (n / R) ^ 2 - 8 - 3 / n)
    (hD2 : 96 / n < ((n / R) ^ 2 - 8 - 3 / n) ^ 2) :
    R * (2 * Real.sqrt 2 + Real.sqrt (3 / n)) < n := by
  have hpos_rhs : 0 < 2 * Real.sqrt 2 + Real.sqrt (3 / n) := by
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have : 0 ≤ Real.sqrt (3 / n) := Real.sqrt_nonneg _
    linarith
  have hprod_sq : (4 * Real.sqrt (6 / n)) ^ 2 = 96 / n := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have h4lt : 4 * Real.sqrt (6 / n) < (n / R) ^ 2 - 8 - 3 / n := by
    have hsq_lt : (4 * Real.sqrt (6 / n)) ^ 2 < ((n / R) ^ 2 - 8 - 3 / n) ^ 2 := by
      rw [hprod_sq]; exact hD2
    nlinarith [Real.sqrt_nonneg (6 / n)]
  have hsq_sum : (2 * Real.sqrt 2 + Real.sqrt (3 / n)) ^ 2 =
      8 + 3 / n + 4 * Real.sqrt (6 / n) := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3n : (Real.sqrt (3 / n)) ^ 2 = 3 / n := Real.sq_sqrt (by positivity)
    have hmul : Real.sqrt 2 * Real.sqrt (3 / n) = Real.sqrt (6 / n) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    calc (2 * Real.sqrt 2 + Real.sqrt (3 / n)) ^ 2
        = 4 * (Real.sqrt 2) ^ 2 + (Real.sqrt (3 / n)) ^ 2 +
            4 * (Real.sqrt 2 * Real.sqrt (3 / n)) := by ring
      _ = 4 * 2 + 3 / n + 4 * Real.sqrt (6 / n) := by rw [h2, h3n, hmul]
      _ = 8 + 3 / n + 4 * Real.sqrt (6 / n) := by ring
  have hsq_lt2 : (2 * Real.sqrt 2 + Real.sqrt (3 / n)) ^ 2 < (n / R) ^ 2 := by
    rw [hsq_sum]; linarith
  have hlt_div : 2 * Real.sqrt 2 + Real.sqrt (3 / n) < n / R := by
    have hnR : 0 < n / R := div_pos hn hR
    nlinarith
  exact (lt_div_iff₀ hR).mp hlt_div |> fun h => by linarith

/-- Exact rational test certifying Kolmogorov pure-tail `H^1` coercivity
`n > R * (1 + 1 / sqrt n)`. -/
theorem kolmogorov_pure_tail_h1_coercivity_criterion {R n : ℝ}
    (hR : 0 < R) (hn : 0 < n)
    (hgt : R < n) (hpoly : R ^ 2 < n * (n - R) ^ 2) :
    R * (1 + 1 / Real.sqrt n) < n := by
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have h1 : (R / Real.sqrt n) ^ 2 < (n - R) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn.le]
    exact (div_lt_iff₀ hn).mpr (by linarith)
  have h2 : R / Real.sqrt n < n - R := by
    have hnn : 0 ≤ R / Real.sqrt n := div_nonneg hR.le hsqn.le
    nlinarith
  have h3 : R * (1 + 1 / Real.sqrt n) = R + R / Real.sqrt n := by ring
  linarith

/-- Conservative decaying-reference handoff into the proved global `H^1` trapping ball:
`4 * pi^2 * sqrt 3 / 16 < 5` (equal-ABC at `rho <= 1/16`) and
`4 * pi^2 / (sqrt 2 * 8) < 5` (Kolmogorov at `rho <= 1/8`), and `10 < (512/53) * sqrt(3/2)`. -/
theorem decaying_reference_handoff_constants :
    4 * Real.pi ^ 2 * Real.sqrt 3 * (1 / 16 : ℝ) < 5 ∧
    4 * Real.pi ^ 2 / Real.sqrt 2 * (1 / 8 : ℝ) < 5 ∧
    (10 : ℝ) < (512 / 53 : ℝ) * Real.sqrt (3 / 2) := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 < 9.87 := by nlinarith
  have hsq3 : Real.sqrt 3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq2 : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq32 : (1.224 : ℝ) < Real.sqrt (3 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Real.sqrt_nonneg 3]
  · have hdiv : 4 * Real.pi ^ 2 / Real.sqrt 2 < 4 * 9.87 / 1.414 := by
      have hnum : 4 * Real.pi ^ 2 < 4 * 9.87 := by linarith
      calc 4 * Real.pi ^ 2 / Real.sqrt 2
          < 4 * 9.87 / Real.sqrt 2 := div_lt_div_of_pos_right hnum (by linarith)
        _ < 4 * 9.87 / 1.414 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hsq2
    linarith
  · nlinarith

/-! ## H2: Elementary Full-3D Linear Kolmogorov Metric & Sharpened 2.5D Nonlinear Trapping -/

/-- Exact short-box Kolmogorov 2x2 quadratic form identity (`b > 1`):
with `A = 1 + R^2 / (4 * b^2 * (b - 1))`, the dissipation form splits as an exact sum of squares. -/
theorem short_box_kolmogorov_spd_identity {b R x y : ℝ} (hb : 1 < b) :
    (1 + R ^ 2 / (4 * b ^ 2 * (b - 1))) * (b - 1) * x ^ 2 - (R / b) * x * y + y ^ 2 =
      (b - 1) * x ^ 2 + ((R / (2 * b)) * x - y) ^ 2 := by
  have hb0 : b ≠ 0 := by linarith
  have hbm : b - 1 ≠ 0 := by linarith
  field_simp [hb0, hbm]
  ring

/-- Doubling the excess weight gives a strict coercive lower bound on both short-box components. -/
theorem short_box_kolmogorov_coercive {b R x y : ℝ} (hb : 1 < b) :
    (1 / 2) * ((b - 1) * x ^ 2 + y ^ 2) ≤
      (1 + R ^ 2 / (2 * b ^ 2 * (b - 1))) * (b - 1) * x ^ 2 - (R / b) * x * y + y ^ 2 := by
  have hb0 : b ≠ 0 := by linarith
  have hbm : b - 1 ≠ 0 := by linarith
  have hident :
      (1 + R ^ 2 / (2 * b ^ 2 * (b - 1))) * (b - 1) * x ^ 2 - (R / b) * x * y + y ^ 2 -
        (1 / 2) * ((b - 1) * x ^ 2 + y ^ 2) =
      (1 / 2) * (b - 1) * x ^ 2 + (1 / 2) * ((R / b) * x - y) ^ 2 := by
    field_simp [hb0, hbm]
    ring
  have hnn : 0 ≤ (1 / 2) * (b - 1) * x ^ 2 + (1 / 2) * ((R / b) * x - y) ^ 2 := by
    have : 0 < b - 1 := by linarith
    positivity
  linarith

/-- Audit sharpening for unit-cube generic modes (`k_x != 0`):
`kz^2 / (1 + kz^2)^2 <= 1/4`, tightening the generic weight from `1 + R^2/4` to `1 + R^2/8`. -/
theorem cube_generic_squire_factor_sharp (kz : ℝ) :
    kz ^ 2 / (1 + kz ^ 2) ^ 2 ≤ 1 / 4 := by
  have hpos : 0 < (1 + kz ^ 2) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg (kz ^ 2 - 1)]

/-- Audit-tightened cube generic quadratic dissipation bound with weight `A_g = 1 + R^2 / 8`. -/
theorem cube_generic_kolmogorov_sharpened_coercive (R f eta : ℝ) :
    f ^ 2 ≤ (1 + R ^ 2 / 8) * f ^ 2 - (R / 2) * |f| * |eta| + (1 / 2) * eta ^ 2 := by
  have hident :
      (1 + R ^ 2 / 8) * f ^ 2 - (R / 2) * |f| * |eta| + (1 / 2) * eta ^ 2 - f ^ 2 =
        (1 / 2) * ((R / 2) * |f| - |eta|) ^ 2 := by
    have hf : |f| ^ 2 = f ^ 2 := sq_abs f
    have he : |eta| ^ 2 = eta ^ 2 := sq_abs eta
    nlinarith
  have hnn : 0 ≤ (1 / 2) * ((R / 2) * |f| - |eta|) ^ 2 := by positivity
  linarith

/-- Streamwise-mean lift-up quadratic metric with weight `p_0 = 1 + R^2`. -/
theorem streamwise_mean_liftup_coercive (R s v : ℝ) :
    (1 / 2) * s ^ 2 + (1 + R ^ 2 / 2) * v ^ 2 ≤
      s ^ 2 + (1 + R ^ 2) * v ^ 2 - R * |s| * |v| := by
  have hident :
      s ^ 2 + (1 + R ^ 2) * v ^ 2 - R * |s| * |v| -
        ((1 / 2) * s ^ 2 + (1 + R ^ 2 / 2) * v ^ 2) =
      (1 / 2) * (|s| - R * |v|) ^ 2 := by
    have hs : |s| ^ 2 = s ^ 2 := sq_abs s
    have hv : |v| ^ 2 = v ^ 2 := sq_abs v
    nlinarith
  have hnn : 0 ≤ (1 / 2) * (|s| - R * |v|) ^ 2 := by positivity
  linarith

/-- Audit-sharpened **R-independent** 2.5D streamwise-independent Kolmogorov nonlinear
trapping inequality: using direct solenoidal `||v||_inf <= C_star * H2_v` cancels `sqrt p`
completely, and direct Poincare on the lift-up term reduces the weight to `p = R^2 + 1`. -/
theorem kolmogorov_25d_r_independent_nonlinear_trapping
    {nu R C_star H1_s H1_v H2_s H2_v : ℝ}
    (hnu : 0 < nu) (hC : 0 < C_star)
    (h1s : 0 ≤ H1_s) (h2s : 0 ≤ H2_s) (h2v : 0 ≤ H2_v)
    (hball : Real.sqrt (H1_s ^ 2 + H1_v ^ 2) < nu / C_star) :
    let p : ℝ := R ^ 2 + 1
    let E : ℝ := H1_s ^ 2 + p * H1_v ^ 2
    let D : ℝ := H2_s ^ 2 + p * H2_v ^ 2
    -- 1) Linear lift-up absorption with p = R^2 + 1 leaves at least (nu / 2) * D:
    (nu * R * H2_v * H2_s ≤ nu * D - (nu / 2) * D) ∧
    -- 2) Direct solenoidal convection bound gains 1 / (2 * sqrt p):
    (C_star * H2_v * H1_s * H2_s ≤ (C_star / (2 * Real.sqrt p)) * Real.sqrt E * D) ∧
    -- 3) The sqrt p cancels with sqrt E <= sqrt p * H1(w), yielding strict R-independent decay:
    ((C_star / (2 * Real.sqrt p)) * Real.sqrt E < nu / 2) ∧
    -- 4) Combined dissipation rate is strictly nonnegative (zero only when D = 0):
    (0 ≤ ((nu / 2) - (C_star / (2 * Real.sqrt p)) * Real.sqrt E) * D) := by
  intro p E D
  have hp1 : 1 ≤ p := by dsimp [p]; nlinarith
  have hp : 0 < p := by linarith
  have hsqp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have h1 : nu * R * H2_v * H2_s ≤ nu * D - (nu / 2) * D := by
    have hsq : 0 ≤ (nu / 2) * (H2_s - R * H2_v) ^ 2 + (nu / 2) * H2_v ^ 2 := by positivity
    dsimp [D, p]
    nlinarith
  have h2 : C_star * H2_v * H1_s * H2_s ≤ (C_star / (2 * Real.sqrt p)) * Real.sqrt E * D := by
    have hH1s_le : H1_s ≤ Real.sqrt E := by
      have : H1_s ^ 2 ≤ E := by dsimp [E]; nlinarith
      calc H1_s = Real.sqrt (H1_s ^ 2) := (Real.sqrt_sq h1s).symm
        _ ≤ Real.sqrt E := Real.sqrt_le_sqrt this
    have hamgm : 2 * Real.sqrt p * H2_v * H2_s ≤ D := by
      have : 0 ≤ (H2_s - Real.sqrt p * H2_v) ^ 2 := sq_nonneg _
      have hsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp.le
      dsimp [D]
      nlinarith
    have hdiv_amgm : H2_v * H2_s ≤ D / (2 * Real.sqrt p) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt p)]
      linarith
    calc C_star * H2_v * H1_s * H2_s
        = C_star * H1_s * (H2_v * H2_s) := by ring
      _ ≤ C_star * Real.sqrt E * (D / (2 * Real.sqrt p)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hH1s_le hC.le
          · exact hdiv_amgm
          · exact mul_nonneg h2v h2s
          · exact mul_nonneg hC.le (Real.sqrt_nonneg _)
      _ = (C_star / (2 * Real.sqrt p)) * Real.sqrt E * D := by ring
  have h3 : (C_star / (2 * Real.sqrt p)) * Real.sqrt E < nu / 2 := by
    have hE_le : E ≤ p * (H1_s ^ 2 + H1_v ^ 2) := by
      dsimp [E]
      nlinarith [sq_nonneg H1_s]
    have hsqrtE : Real.sqrt E ≤ Real.sqrt p * Real.sqrt (H1_s ^ 2 + H1_v ^ 2) := by
      calc Real.sqrt E
          ≤ Real.sqrt (p * (H1_s ^ 2 + H1_v ^ 2)) := Real.sqrt_le_sqrt hE_le
        _ = Real.sqrt p * Real.sqrt (H1_s ^ 2 + H1_v ^ 2) := Real.sqrt_mul hp.le _
    have hstep1 : (C_star / (2 * Real.sqrt p)) * Real.sqrt E ≤
        (C_star / 2) * Real.sqrt (H1_s ^ 2 + H1_v ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrtE (by positivity : 0 ≤ C_star / (2 * Real.sqrt p))
      have hcancel : (C_star / (2 * Real.sqrt p)) *
          (Real.sqrt p * Real.sqrt (H1_s ^ 2 + H1_v ^ 2)) =
          (C_star / 2) * Real.sqrt (H1_s ^ 2 + H1_v ^ 2) := by
        field_simp [hsqp.ne']
      linarith
    have hstep2 : (C_star / 2) * Real.sqrt (H1_s ^ 2 + H1_v ^ 2) < nu / 2 := by
      have hmul := mul_lt_mul_of_pos_left hball (by positivity : 0 < C_star / 2)
      have hcancel : (C_star / 2) * (nu / C_star) = nu / 2 := by field_simp [hC.ne']
      linarith
    linarith
  have h4 : 0 ≤ ((nu / 2) - (C_star / (2 * Real.sqrt p)) * Real.sqrt E) * D :=
    mul_nonneg (by linarith) hD_nn
  exact ⟨h1, h2, h3, h4⟩

/-- **Trajectory Invariance Theorem (R-Independent 2.5D Kolmogorov Trapping Barrier):**
Any continuous trajectory `(H1_s, H1_v, H2_s, H2_v)` on `[t0, T]` (`t0 <= T`) whose weighted
energy `E(t) = H1_s(t)^2 + (R^2 + 1) * H1_v(t)^2` is differentiable on `(t0, T)` and obeys
the 2.5D dissipation balance
  `E'(t) <= -2 * nu * D(t) + 2 * nu * R * H2_v(t) * H2_s(t) + 2 * C_star * H2_v(t) * H1_s(t) * H2_s(t)`
(`D(t) = H2_s(t)^2 + (R^2 + 1) * H2_v(t)^2`), starting strictly inside the R-independent
unweighted initial ball `sqrt(H1_s(t0)^2 + H1_v(t0)^2) < nu / C_star`, satisfies:
1. `E(t0) < (R^2 + 1) * (nu / C_star)^2` (strictly below the weighted trapping barrier `B`);
2. `∀ t ∈ [t0, T], E(t) <= E(t0) ∧ E(t) < B` (forward invariance and monotonicity of `E` on `[t0, T]`);
3. `∀ t ∈ [t0, T], sqrt(H1_s(t)^2 + H1_v(t)^2) <= sqrt(E(t0))` (uniform unweighted bound). -/
theorem kolmogorov_25d_r_independent_trajectory_trapping
    {t0 T nu R C_star : ℝ} (hnu : 0 < nu) (hC : 0 < C_star)
    {H1_s H1_v H2_s H2_v E' : ℝ → ℝ}
    (h1s : ∀ t ∈ Set.Icc t0 T, 0 ≤ H1_s t)
    (h2s : ∀ t ∈ Set.Icc t0 T, 0 ≤ H2_s t)
    (h2v : ∀ t ∈ Set.Icc t0 T, 0 ≤ H2_v t)
    (hcont : ContinuousOn (fun t => H1_s t ^ 2 + (R ^ 2 + 1) * H1_v t ^ 2) (Set.Icc t0 T))
    (hderiv : ∀ t ∈ Set.Ioo t0 T,
      HasDerivAt (fun s => H1_s s ^ 2 + (R ^ 2 + 1) * H1_v s ^ 2) (E' t) t)
    (hdiss : ∀ t ∈ Set.Ioo t0 T,
      E' t ≤ -2 * nu * (H2_s t ^ 2 + (R ^ 2 + 1) * H2_v t ^ 2) +
        2 * nu * R * H2_v t * H2_s t + 2 * C_star * H2_v t * H1_s t * H2_s t)
    (hinit : Real.sqrt (H1_s t0 ^ 2 + H1_v t0 ^ 2) < nu / C_star) :
    let p : ℝ := R ^ 2 + 1
    let E : ℝ → ℝ := fun t => H1_s t ^ 2 + p * H1_v t ^ 2
    let B : ℝ := p * (nu / C_star) ^ 2
    E t0 < B ∧
    (∀ t ∈ Set.Icc t0 T, E t ≤ E t0 ∧ E t < B) ∧
    (∀ t ∈ Set.Icc t0 T, Real.sqrt (H1_s t ^ 2 + H1_v t ^ 2) ≤ Real.sqrt (E t0)) := by
  intro p E B
  have hp1 : 1 ≤ p := by dsimp [p]; nlinarith
  have hp : 0 < p := by linarith
  have hsqp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hE0_lt_B : E t0 < B := by
    have hE0_le : E t0 ≤ p * (H1_s t0 ^ 2 + H1_v t0 ^ 2) := by
      dsimp [E]; nlinarith [sq_nonneg (H1_s t0)]
    have hsq_lt : H1_s t0 ^ 2 + H1_v t0 ^ 2 < (nu / C_star) ^ 2 := by
      have hnn : 0 ≤ H1_s t0 ^ 2 + H1_v t0 ^ 2 := by positivity
      have h1 : (Real.sqrt (H1_s t0 ^ 2 + H1_v t0 ^ 2)) ^ 2 < (nu / C_star) ^ 2 :=
        pow_lt_pow_left₀ hinit (Real.sqrt_nonneg _) (by norm_num)
      rwa [Real.sq_sqrt hnn] at h1
    dsimp [B]
    nlinarith
  -- Whenever `E s < B` at an interior point `s ∈ (t0, T)`, the dissipation balance forces `E' s ≤ 0`.
  have hderiv_nonpos : ∀ s ∈ Set.Ioo t0 T, E s < B → E' s ≤ 0 := by
    intro s hs hEs_lt
    have hs_icc : s ∈ Set.Icc t0 T := Set.Ioo_subset_Icc_self hs
    have hD_nn : 0 ≤ H2_s s ^ 2 + p * H2_v s ^ 2 := by positivity
    have h1 : nu * R * H2_v s * H2_s s ≤
        nu * (H2_s s ^ 2 + p * H2_v s ^ 2) - (nu / 2) * (H2_s s ^ 2 + p * H2_v s ^ 2) := by
      have hsq : 0 ≤ (nu / 2) * (H2_s s - R * H2_v s) ^ 2 + (nu / 2) * H2_v s ^ 2 := by positivity
      dsimp [p]; nlinarith
    have h2 : C_star * H2_v s * H1_s s * H2_s s ≤
        (C_star / (2 * Real.sqrt p)) * Real.sqrt (E s) * (H2_s s ^ 2 + p * H2_v s ^ 2) := by
      have hH1s_le : H1_s s ≤ Real.sqrt (E s) := by
        have : H1_s s ^ 2 ≤ E s := by dsimp [E]; nlinarith
        calc H1_s s = Real.sqrt (H1_s s ^ 2) := (Real.sqrt_sq (h1s s hs_icc)).symm
          _ ≤ Real.sqrt (E s) := Real.sqrt_le_sqrt this
      have hamgm : 2 * Real.sqrt p * H2_v s * H2_s s ≤ H2_s s ^ 2 + p * H2_v s ^ 2 := by
        have : 0 ≤ (H2_s s - Real.sqrt p * H2_v s) ^ 2 := sq_nonneg _
        have hsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp.le
        nlinarith
      have hdiv_amgm : H2_v s * H2_s s ≤ (H2_s s ^ 2 + p * H2_v s ^ 2) / (2 * Real.sqrt p) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt p)]
        linarith
      calc C_star * H2_v s * H1_s s * H2_s s
          = C_star * H1_s s * (H2_v s * H2_s s) := by ring
        _ ≤ C_star * Real.sqrt (E s) * ((H2_s s ^ 2 + p * H2_v s ^ 2) / (2 * Real.sqrt p)) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hH1s_le hC.le
            · exact hdiv_amgm
            · exact mul_nonneg (h2v s hs_icc) (h2s s hs_icc)
            · exact mul_nonneg hC.le (Real.sqrt_nonneg _)
        _ = (C_star / (2 * Real.sqrt p)) * Real.sqrt (E s) * (H2_s s ^ 2 + p * H2_v s ^ 2) := by
            ring
    have h3 : (C_star / (2 * Real.sqrt p)) * Real.sqrt (E s) < nu / 2 := by
      have hsqrt_lt : Real.sqrt (E s) < Real.sqrt p * (nu / C_star) := by
        have hrhs : Real.sqrt B = Real.sqrt p * (nu / C_star) := by
          dsimp [B]
          rw [Real.sqrt_mul hp.le, Real.sqrt_sq (div_nonneg hnu.le hC.le)]
        rw [← hrhs]
        exact Real.sqrt_lt_sqrt (by dsimp [E]; positivity) hEs_lt
      have hmul := mul_lt_mul_of_pos_left hsqrt_lt (by positivity : 0 < C_star / (2 * Real.sqrt p))
      have hcancel : (C_star / (2 * Real.sqrt p)) * (Real.sqrt p * (nu / C_star)) = nu / 2 := by
        field_simp [hsqp.ne', hC.ne']
      linarith
    have h4 : 0 ≤ (nu / 2 - (C_star / (2 * Real.sqrt p)) * Real.sqrt (E s)) *
        (H2_s s ^ 2 + p * H2_v s ^ 2) := mul_nonneg (by linarith) hD_nn
    have hd := hdiss s hs
    linarith
  -- Compact first-exit contradiction: for every threshold `M ∈ (E t0, B)`, `E t < M` on `[t0, T]`.
  have hbelow_M : ∀ M : ℝ, E t0 < M → M < B → ∀ t ∈ Set.Icc t0 T, E t < M := by
    intro M hE0M hMB t ht
    by_contra hge
    push Not at hge
    let S : Set ℝ := {s ∈ Set.Icc t0 T | M ≤ E s}
    have hS_ne : S.Nonempty := ⟨t, ht, hge⟩
    have hS_closed : IsClosed S := by
      have hpre : S = Set.Icc t0 T ∩ E ⁻¹' Set.Ici M := rfl
      rw [hpre]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ hs => hs.1)
    obtain ⟨tstar, htstar_mem, htstar_min⟩ := hS_compact.exists_isMinOn hS_ne continuousOn_id
    have htstar_gt : t0 < tstar := by
      rcases eq_or_lt_of_le htstar_mem.1.1 with rfl | hlt
      · linarith [htstar_mem.2]
      · exact hlt
    have hsub_icc : Set.Icc t0 tstar ⊆ Set.Icc t0 T :=
      Set.Icc_subset_Icc_right htstar_mem.1.2
    have hsub_ioo : Set.Ioo t0 tstar ⊆ Set.Ioo t0 T :=
      Set.Ioo_subset_Ioo_right htstar_mem.1.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope E E' htstar_gt
      (hcont.mono hsub_icc) (fun s hs => hderiv s (hsub_ioo hs))
    have hEc_lt_M : E c < M := by
      by_contra hge_c
      push Not at hge_c
      have hc_mem : c ∈ S := ⟨hsub_icc (Set.Ioo_subset_Icc_self hc), hge_c⟩
      have hle : tstar ≤ c := htstar_min hc_mem
      linarith [hc.2]
    have hE'c_le : E' c ≤ 0 := hderiv_nonpos c (hsub_ioo hc) (lt_trans hEc_lt_M hMB)
    have hpos : 0 < tstar - t0 := sub_pos.mpr htstar_gt
    have hdiff_le : E tstar - E t0 ≤ 0 := by
      have h1 : (E tstar - E t0) / (tstar - t0) ≤ 0 := by linarith
      rw [div_le_iff₀ hpos] at h1
      linarith
    linarith [htstar_mem.2]
  have htrap : ∀ t ∈ Set.Icc t0 T, E t ≤ E t0 ∧ E t < B := by
    intro t ht
    have hle : E t ≤ E t0 := by
      by_contra hgt
      push Not at hgt
      let M : ℝ := min ((E t0 + E t) / 2) ((E t0 + B) / 2)
      have hE0M : E t0 < M := lt_min (by linarith) (by linarith)
      have hMB : M < B := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hlt := hbelow_M M hE0M hMB t ht
      have hM_le : M ≤ (E t0 + E t) / 2 := min_le_left _ _
      linarith
    exact ⟨hle, lt_of_le_of_lt hle hE0_lt_B⟩
  refine ⟨hE0_lt_B, htrap, fun t ht => ?_⟩
  have hle_E : H1_s t ^ 2 + H1_v t ^ 2 ≤ E t := by
    dsimp [E]; nlinarith [sq_nonneg (H1_v t)]
  exact Real.sqrt_le_sqrt (le_trans hle_E (htrap t ht).1)

/-- Certified zero-mean solenoidal `L^infty <- \dot H^2` embedding constant
`C_inf2_sol = 88179 / 2^20` (matching the zero-mode-excluded lattice estimate in
`ContinuumBridgeHypotheses`), yielding the exact R-independent trapping radius
`nu / C_inf2_sol = (2^20 / 88179) * nu` on mean-zero solenoidal perturbations. -/
noncomputable def certifiedSolenoidalEmbedding : ℝ := (88179 : ℝ) / (2 : ℝ) ^ 20

/-- Concrete comparison for mean-zero solenoidal perturbations: substituting the certified
zero-mean solenoidal embedding constant `C_star = 88179 / 2^20` into the trapping radius
`nu / C_star` yields `((2 : ℝ) ^ 20 / 88179) * nu`, which strictly dominates `11.89 * nu`,
`(200 / 17) * nu`, and the polynomial radius `(100 / (17 * (2 * R + 1))) * nu` for all `R >= 0`. -/
theorem kolmogorov_25d_sharpened_dominates_polynomial {nu R : ℝ} (hnu : 0 < nu) (hR : 0 ≤ R) :
    nu / certifiedSolenoidalEmbedding = ((2 : ℝ) ^ 20 / 88179) * nu ∧
    (100 / (17 * (2 * R + 1))) * nu < (200 / 17) * nu ∧
    (200 / 17 : ℝ) * nu < nu / certifiedSolenoidalEmbedding ∧
    (11.89 : ℝ) * nu < nu / certifiedSolenoidalEmbedding := by
  have hrad : nu / certifiedSolenoidalEmbedding = ((2 : ℝ) ^ 20 / 88179) * nu := by
    unfold certifiedSolenoidalEmbedding
    ring
  refine ⟨hrad, ?_, ?_, ?_⟩
  · have hpos : 0 < 17 * (2 * R + 1) := by positivity
    have hlt : 100 / (17 * (2 * R + 1)) < 200 / 17 := by
      rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 17)]
      nlinarith
    exact mul_lt_mul_of_pos_right hlt hnu
  · rw [hrad]; exact mul_lt_mul_of_pos_right (by norm_num) hnu
  · rw [hrad]; exact mul_lt_mul_of_pos_right (by norm_num) hnu

/-- Conditional trajectory trapping corollary at the certified zero-mean solenoidal embedding
constant `C_star = certifiedSolenoidalEmbedding = 88179 / 2^20`:
conditional on a trajectory `(H1_s, H1_v, H2_s, H2_v)` (homogeneous `\dot H^1` / `\dot H^2`
seminorms of a zero-mean solenoidal perturbation) satisfying the differential dissipation
inequality `hdiss` with `C_star = 88179 / 2^20`, starting inside the unweighted ball
`sqrt(H1_s(t0)^2 + H1_v(t0)^2) < (200 / 17) * nu` guarantees `E(t) <= E(t0) < B` on `[t0, T]`
for `B = (R^2 + 1) * ((2^20 / 88179) * nu)^2`. -/
theorem kolmogorov_25d_certified_solenoidal_trajectory_trapping
    {t0 T nu R : ℝ} (hnu : 0 < nu) (hR : 0 ≤ R)
    {H1_s H1_v H2_s H2_v E' : ℝ → ℝ}
    (h1s : ∀ t ∈ Set.Icc t0 T, 0 ≤ H1_s t)
    (h2s : ∀ t ∈ Set.Icc t0 T, 0 ≤ H2_s t)
    (h2v : ∀ t ∈ Set.Icc t0 T, 0 ≤ H2_v t)
    (hcont : ContinuousOn (fun t => H1_s t ^ 2 + (R ^ 2 + 1) * H1_v t ^ 2) (Set.Icc t0 T))
    (hderiv : ∀ t ∈ Set.Ioo t0 T,
      HasDerivAt (fun s => H1_s s ^ 2 + (R ^ 2 + 1) * H1_v s ^ 2) (E' t) t)
    (hdiss : ∀ t ∈ Set.Ioo t0 T,
      E' t ≤ -2 * nu * (H2_s t ^ 2 + (R ^ 2 + 1) * H2_v t ^ 2) +
        2 * nu * R * H2_v t * H2_s t +
        2 * certifiedSolenoidalEmbedding * H2_v t * H1_s t * H2_s t)
    (hinit : Real.sqrt (H1_s t0 ^ 2 + H1_v t0 ^ 2) < (200 / 17 : ℝ) * nu) :
    let p : ℝ := R ^ 2 + 1
    let E : ℝ → ℝ := fun t => H1_s t ^ 2 + p * H1_v t ^ 2
    let B : ℝ := p * (((2 : ℝ) ^ 20 / 88179) * nu) ^ 2
    E t0 < B ∧
    (∀ t ∈ Set.Icc t0 T, E t ≤ E t0 ∧ E t < B) := by
  have hcomp := kolmogorov_25d_sharpened_dominates_polynomial hnu hR
  have hC : 0 < certifiedSolenoidalEmbedding := by unfold certifiedSolenoidalEmbedding; positivity
  have hinit' : Real.sqrt (H1_s t0 ^ 2 + H1_v t0 ^ 2) < nu / certifiedSolenoidalEmbedding :=
    lt_trans hinit hcomp.2.2.1
  have htrap := kolmogorov_25d_r_independent_trajectory_trapping
    hnu hC h1s h2s h2v hcont hderiv hdiss hinit'
  dsimp only at htrap ⊢
  rw [hcomp.1] at htrap
  exact ⟨htrap.1, htrap.2.1⟩

/-- **Counterexample R1 (Mixed-Norm Non-Coercivity):** On pure Squire modes
`w = (0, 0, cos(alpha*X + n*Y))`, the ratio `h_1^2 / E_nonzero = (alpha^2 + n^2) / alpha^2`
is unbounded as `n -> infinity`, refuting `H^1` coercivity of the linear mixed metric. -/
theorem pure_squire_mixed_metric_non_coercive {alpha M : ℝ} (halpha : 0 < alpha) :
    ∃ n : ℕ, M < (alpha ^ 2 + (n : ℝ) ^ 2) / alpha ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (alpha * Real.sqrt (max M 0))
  refine ⟨n, ?_⟩
  rw [lt_div_iff₀ (sq_pos_of_pos halpha)]
  have h1 : alpha ^ 2 * max M 0 < (n : ℝ) ^ 2 := by
    have hsq : (alpha * Real.sqrt (max M 0)) ^ 2 = alpha ^ 2 * max M 0 := by
      rw [mul_pow, Real.sq_sqrt (le_max_right M 0)]
    have hnn : 0 ≤ alpha * Real.sqrt (max M 0) := mul_nonneg halpha.le (Real.sqrt_nonneg _)
    nlinarith
  have hM : M ≤ max M 0 := le_max_left M 0
  nlinarith [sq_pos_of_pos halpha]

/-! ## H3: Beltrami 6D Modulation Refutation, 1D Span Vanishing, and Taylor-Green Residual -/

private lemma integral_sin_0_2pi : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x = 0 := by
  rw [integral_sin]; simp [Real.cos_two_pi]

private lemma integral_cos_0_2pi : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x = 0 := by
  rw [integral_cos]; simp [Real.sin_two_pi]

private lemma integral_sin_sq_0_2pi : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x ^ 2 = Real.pi := by
  have h : ∀ x : ℝ, Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 := fun x => by
    rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq x]
  simp_rw [h]
  have hcos2 : IntervalIntegrable (fun x : ℝ => Real.cos (2 * x)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_const hcos2]
  rw [intervalIntegral.integral_const]
  have hc : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * x) = 0 := by
    have := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (2 : ℝ)) (by norm_num)
    rw [this, mul_zero, show 2 * (2 * Real.pi) = 4 * Real.pi by ring, integral_cos]
    simp [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring, Real.sin_two_mul]
  rw [hc]; simp

private lemma integral_cos_sq_0_2pi : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 2 = Real.pi := by
  have h : ∀ x : ℝ, Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := fun x => by
    linarith [Real.sin_sq_add_cos_sq x]
  simp_rw [h]
  have hsin2 : IntervalIntegrable (fun x : ℝ => Real.sin x ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_const hsin2]
  rw [intervalIntegral.integral_const, integral_sin_sq_0_2pi]
  simp; ring

private lemma integral_sin_mul_cos_0_2pi :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x * Real.cos x = 0 := by
  have h : ∀ x : ℝ, Real.sin x * Real.cos x = Real.sin (2 * x) / 2 := fun x => by
    rw [Real.sin_two_mul]; ring
  simp_rw [h, intervalIntegral.integral_div]
  have hs : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * x) = 0 := by
    have := intervalIntegral.integral_comp_mul_left (f := Real.sin) (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (2 : ℝ)) (by norm_num)
    rw [this, mul_zero, show 2 * (2 * Real.pi) = 4 * Real.pi by ring, integral_sin]
    simp [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring, Real.cos_two_mul]
    norm_num
  rw [hs]; ring

/-- **Counterexample R2 (Refuting 6D Quadratic-Only Beltrami Modulation):**
With equal-ABC `B = (sin Z + cos Y, sin X + cos Z, sin Y + cos X)`,
Beltrami mode `C = (0, sin X, cos X)`, and orthogonal solenoidal perturbation
`F = (0, -sin Z * cos X, 0)`, the exact volume-normalized average of `((B·∇)F + (F·∇)B)·C`
on `[0, 2*pi]^3` equals `1 / 4` (nonzero linear `O(w)` forcing into the 6D Beltrami kernel!). -/
theorem beltrami_six_dim_modulation_cross_projection_quarter :
    let integrand (X Y Z : ℝ) : ℝ :=
      ((Real.sin Z + Real.cos Y) * (Real.sin Z * Real.sin X) +
       (Real.sin Y + Real.cos X) * (-Real.cos Z * Real.cos X)) * Real.sin X +
      ((-Real.sin Z * Real.cos X) * Real.cos Y) * Real.cos X
    (∫ X in (0 : ℝ)..(2 * Real.pi),
      ∫ Y in (0 : ℝ)..(2 * Real.pi),
        ∫ Z in (0 : ℝ)..(2 * Real.pi), integrand X Y Z) / (2 * Real.pi) ^ 3 = 1 / 4 := by
  intro integrand
  have hZ : ∀ X Y : ℝ,
      ∫ Z in (0 : ℝ)..(2 * Real.pi), integrand X Y Z = Real.pi * Real.sin X ^ 2 := by
    intro X Y
    have hexp : ∀ Z : ℝ, integrand X Y Z =
        (Real.sin X ^ 2) * Real.sin Z ^ 2 +
        (Real.cos Y * Real.sin X ^ 2 - Real.cos X ^ 2 * Real.cos Y) * Real.sin Z +
        (-(Real.sin Y + Real.cos X) * Real.cos X * Real.sin X) * Real.cos Z := by
      intro Z; dsimp [integrand]; ring
    simp_rw [hexp]
    have h1 : IntervalIntegrable (fun Z => (Real.sin X ^ 2) * Real.sin Z ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun Z => (Real.cos Y * Real.sin X ^ 2 - Real.cos X ^ 2 * Real.cos Y) * Real.sin Z) MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun Z => (-(Real.sin Y + Real.cos X) * Real.cos X * Real.sin X) * Real.cos Z) MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [integral_sin_sq_0_2pi, integral_sin_0_2pi, integral_cos_0_2pi]
    ring
  simp_rw [hZ]
  have hY : ∀ X : ℝ,
      ∫ _ in (0 : ℝ)..(2 * Real.pi), Real.pi * Real.sin X ^ 2 =
        2 * Real.pi ^ 2 * Real.sin X ^ 2 := by
    intro X
    rw [intervalIntegral.integral_const]
    simp; ring
  simp_rw [hY]
  rw [intervalIntegral.integral_const_mul, integral_sin_sq_0_2pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Contrast with R2: for the exact same equal-ABC Beltrami field
`B = (sin Z + cos Y, sin X + cos Z, sin Y + cos X)` and orthogonal solenoidal perturbation
`F = (0, -sin Z * cos X, 0)`, the exact 3D volume-normalized projection onto the 1D span `span{B}`
of `(B·∇)F + (F·∇)B` on `[0, 2*pi]^3` vanishes identically (`0`), contrasting sharply with `1/4`
against `C`. -/
theorem beltrami_one_dim_span_projection_vanishes :
    let integrand (X Y Z : ℝ) : ℝ :=
      (Real.sin Z * Real.sin Y * Real.cos X) * (Real.sin Z + Real.cos Y) +
      ((Real.sin Z + Real.cos Y) * (Real.sin Z * Real.sin X) +
       (Real.sin Y + Real.cos X) * (-Real.cos Z * Real.cos X)) * (Real.sin X + Real.cos Z) +
      (-Real.sin Z * Real.cos X * Real.cos Y) * (Real.sin Y + Real.cos X)
    (∫ X in (0 : ℝ)..(2 * Real.pi),
      ∫ Y in (0 : ℝ)..(2 * Real.pi),
        ∫ Z in (0 : ℝ)..(2 * Real.pi), integrand X Y Z) / (2 * Real.pi) ^ 3 = 0 := by
  intro integrand
  have hsin2_cos : ∫ Z in (0 : ℝ)..(2 * Real.pi), Real.sin Z ^ 2 * Real.cos Z = 0 := by
    have hder : ∀ Z ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Real.sin t ^ 3 / 3) (Real.sin Z ^ 2 * Real.cos Z) Z := by
      intro Z _
      have h1 : HasDerivAt (fun t : ℝ => Real.sin t ^ 3 / 3)
          ((3 : ℝ) * Real.sin Z ^ 2 * Real.cos Z / 3) Z := by
        simpa using ((Real.hasDerivAt_sin Z).pow 3).div_const 3
      have hval : (3 : ℝ) * Real.sin Z ^ 2 * Real.cos Z / 3 = Real.sin Z ^ 2 * Real.cos Z := by
        ring
      rwa [hval] at h1
    have hcont : Continuous (fun t : ℝ => Real.sin t ^ 2 * Real.cos t) :=
      (Real.continuous_sin.pow 2).mul Real.continuous_cos
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]
    simp
  have hZ : ∀ X Y : ℝ,
      ∫ Z in (0 : ℝ)..(2 * Real.pi), integrand X Y Z =
        Real.pi * (Real.sin X ^ 2 - Real.cos X ^ 2) := by
    intro X Y
    let c1 := Real.sin Y * Real.cos X + Real.sin X ^ 2
    let c2 := -((Real.sin Y + Real.cos X) * Real.cos X)
    let c3 := Real.sin X
    let c4 := Real.cos Y * Real.sin X
    let c5 := Real.sin Y * Real.cos X * Real.cos Y + Real.cos Y * Real.sin X ^ 2 -
      Real.cos X * Real.cos Y * (Real.sin Y + Real.cos X)
    let c6 := -((Real.sin Y + Real.cos X) * Real.cos X * Real.sin X)
    have hexp : ∀ Z : ℝ, integrand X Y Z =
        c1 * Real.sin Z ^ 2 + c2 * Real.cos Z ^ 2 + c3 * (Real.sin Z ^ 2 * Real.cos Z) +
        c4 * (Real.sin Z * Real.cos Z) + c5 * Real.sin Z + c6 * Real.cos Z := by
      intro Z; dsimp [integrand, c1, c2, c3, c4, c5, c6]; ring
    simp_rw [hexp]
    have i1 : IntervalIntegrable (fun Z => c1 * Real.sin Z ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun Z => c2 * Real.cos Z ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun Z => c3 * (Real.sin Z ^ 2 * Real.cos Z)) MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((Real.continuous_sin.pow 2).mul Real.continuous_cos)).intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun Z => c4 * (Real.sin Z * Real.cos Z)) MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable _ _
    have i5 : IntervalIntegrable (fun Z => c5 * Real.sin Z) MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
    have i6 : IntervalIntegrable (fun Z => c6 * Real.cos Z) MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((((i1.add i2).add i3).add i4).add i5) i6,
        intervalIntegral.integral_add (((i1.add i2).add i3).add i4) i5,
        intervalIntegral.integral_add ((i1.add i2).add i3) i4,
        intervalIntegral.integral_add (i1.add i2) i3,
        intervalIntegral.integral_add i1 i2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [integral_sin_sq_0_2pi, integral_cos_sq_0_2pi, hsin2_cos,
        integral_sin_mul_cos_0_2pi, integral_sin_0_2pi, integral_cos_0_2pi]
    dsimp [c1, c2]; ring
  simp_rw [hZ]
  have hY : ∀ X : ℝ,
      ∫ _ in (0 : ℝ)..(2 * Real.pi), Real.pi * (Real.sin X ^ 2 - Real.cos X ^ 2) =
        (2 * Real.pi ^ 2) * (Real.sin X ^ 2 - Real.cos X ^ 2) := by
    intro X
    rw [intervalIntegral.integral_const]
    simp; ring
  simp_rw [hY]
  rw [intervalIntegral.integral_const_mul]
  have hX : ∫ X in (0 : ℝ)..(2 * Real.pi), (Real.sin X ^ 2 - Real.cos X ^ 2) = 0 := by
    have isin : IntervalIntegrable (fun X => Real.sin X ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Real.continuous_sin.pow 2).intervalIntegrable _ _
    have icos : IntervalIntegrable (fun X => Real.cos X ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub isin icos, integral_sin_sq_0_2pi, integral_cos_sq_0_2pi,
        sub_self]
  rw [hX]; simp

/-- **Counterexample R3 (Taylor-Green Poisson Pressure Vertical Derivative Identity):**
For the explicit Taylor-Green Poisson pressure `p(X, Y, Z) = (cos(2X) + cos(2Y)) * (1/8 + cos(2Z)/16)`,
proves the exact vertical partial derivative `∂_Z p = -(cos(2X) + cos(2Y)) * sin(2Z) / 8` and its
nonzero value `-∂_Z p(0, 0, pi / 4) = 1 / 4 != 0` (supporting the non-Beltrami vertical residual
calculation conditional on `p` being the Taylor-Green Poisson pressure). -/
theorem taylor_green_vertical_residual_nonzero :
    let p (X Y Z : ℝ) : ℝ := (Real.cos (2 * X) + Real.cos (2 * Y)) * (1 / 8 + Real.cos (2 * Z) / 16)
    (∀ X Y Z : ℝ, HasDerivAt (fun z => p X Y z)
      (-((Real.cos (2 * X) + Real.cos (2 * Y)) * Real.sin (2 * Z) / 8)) Z) ∧
    ((Real.cos (2 * (0 : ℝ)) + Real.cos (2 * (0 : ℝ))) * Real.sin (2 * (Real.pi / 4)) / 8 = 1 / 4) := by
  refine ⟨?_, ?_⟩
  · intro X Y Z
    have h2 : HasDerivAt (fun z : ℝ => 2 * z) 2 Z := by
      simpa using (hasDerivAt_id Z).const_mul 2
    have hc := (Real.hasDerivAt_cos (2 * Z)).comp Z h2
    have hdiv := (hc.div_const 16).const_add (1 / 8 : ℝ)
    have hmul := hdiv.const_mul (Real.cos (2 * X) + Real.cos (2 * Y))
    have hval : (Real.cos (2 * X) + Real.cos (2 * Y)) * (-Real.sin (2 * Z) * 2 / 16) =
        -((Real.cos (2 * X) + Real.cos (2 * Y)) * Real.sin (2 * Z) / 8) := by ring
    rwa [hval] at hmul
  · norm_num [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]

/-! ## H5: Energy-Threshold Enclosures, Frozen-Spectrum Refutation, and Tube vs. Regularity -/

/-- Scalar and 2x2 matrix bounds supporting the mean-zero Kolmogorov energy-threshold enclosure
`2 <= R_E <= 4` on `L_x <= 1, L_z = 1`:
- for `0 <= R <= 2`, the pointwise bound `R * |wx * wy| <= wx^2 + wy^2 + wz^2` (used with
  Poincare on mean-zero solenoidal perturbations);
- for `R > 4`, the 2-mode symmetrized dissipation matrix `S = -(A^T + A) = [[4, R/sqrt 2], [R/sqrt 2, 2]]`
  has strictly negative determinant `8 - R^2 / 2 < 0`. -/
theorem kolmogorov_energy_threshold_bounds :
    (∀ R wx wy wz : ℝ, 0 ≤ R → R ≤ 2 →
      R * |wx * wy| ≤ wx ^ 2 + wy ^ 2 + wz ^ 2) ∧
    (∀ R : ℝ, 4 < R →
      let A11 : ℝ := -2
      let A12 : ℝ := -R / Real.sqrt 2
      let A22 : ℝ := -1
      -- Symmetrized dissipation matrix `S = -(A^T + A) = [[4, R/sqrt 2], [R/sqrt 2, 2]]`
      (-2 * A11) * (-2 * A22) - (-A12) ^ 2 < 0) := by
  refine ⟨?_, ?_⟩
  · intro R wx wy wz hR0 hR2
    have h1 : 2 * |wx * wy| ≤ wx ^ 2 + wy ^ 2 := by
      have : 0 ≤ (|wx| - |wy|) ^ 2 := sq_nonneg _
      have hwx : |wx| ^ 2 = wx ^ 2 := sq_abs wx
      have hwy : |wy| ^ 2 = wy ^ 2 := sq_abs wy
      rw [abs_mul]; nlinarith
    nlinarith [sq_nonneg wz, abs_nonneg (wx * wy)]
  · intro R hR
    dsimp only
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcalc : (-2 * (-2 : ℝ)) * (-2 * (-1 : ℝ)) - (-(-R / Real.sqrt 2)) ^ 2 =
        8 - R ^ 2 / 2 := by
      have hneg : -(-R / Real.sqrt 2) = R / Real.sqrt 2 := by ring
      rw [hneg, div_pow, hsq]; ring
    rw [hcalc]
    nlinarith

/-- Scalar comparison supporting the equal-ABC energy-threshold upper bound `R_E <= 4 * sqrt 2`:
conditional on an admissible perturbation `v = C + t * F` having dissipation `1 + t^2 / 2` and
production `-R * t / 4`, choosing `t = -sqrt 2` gives `1 + t^2 / 2 < R * (-t / 4)` whenever
`R > 4 * sqrt 2`. -/
theorem equal_abc_energy_threshold_upper_bound {R : ℝ} (hR : 4 * Real.sqrt 2 < R) :
    let t : ℝ := -Real.sqrt 2
    1 + t ^ 2 / 2 < R * (-t / 4) := by
  intro t
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlhs : 1 + t ^ 2 / 2 = 2 := by
    dsimp [t]; rw [neg_sq, hsq]; norm_num
  have hrhs : R * (-t / 4) = R * Real.sqrt 2 / 4 := by
    dsimp [t]; ring
  rw [hlhs, hrhs]
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmul := mul_lt_mul_of_pos_right hR hpos
  have h4 : 4 * Real.sqrt 2 * Real.sqrt 2 = 8 := by
    calc 4 * Real.sqrt 2 * Real.sqrt 2 = 4 * (Real.sqrt 2) ^ 2 := by ring
      _ = 4 * 2 := by rw [hsq]
      _ = 8 := by norm_num
  linarith

/-- **Counterexample R4a (Refuting Frozen-Spectrum Inference):**
`D = diag(1, -3)` has frozen unstable eigenvalue `+1 > 0`, yet under rotation `Q(t) = exp(3 t J)`
the co-rotating generator `B = D - 3 J = [[1, 3], [-3, -3]]` has trace `-2 < 0`, determinant `6 > 0`,
and exact SPD Lyapunov function `V(y1, y2) = 7*y1^2 + 6*y1*y2 + 5*y2^2` satisfying
`V(y) > 0` and `dV/dt = -4*y1^2 - 12*y2^2 < 0` for every `(y1, y2) != (0, 0)`. -/
theorem rotating_eigenbasis_frozen_spectrum_refutation :
    ∀ y1 y2 : ℝ, (y1 ≠ 0 ∨ y2 ≠ 0) →
      0 < 7 * y1 ^ 2 + 6 * y1 * y2 + 5 * y2 ^ 2 ∧
      (14 * y1 + 6 * y2) * (y1 + 3 * y2) + (6 * y1 + 10 * y2) * (-3 * y1 - 3 * y2) =
        -(4 * y1 ^ 2 + 12 * y2 ^ 2) ∧
      (14 * y1 + 6 * y2) * (y1 + 3 * y2) + (6 * y1 + 10 * y2) * (-3 * y1 - 3 * y2) < 0 := by
  intro y1 y2 hnz
  have hV : 7 * y1 ^ 2 + 6 * y1 * y2 + 5 * y2 ^ 2 =
      4 * y1 ^ 2 + 2 * y2 ^ 2 + 3 * (y1 + y2) ^ 2 := by ring
  have hdV : (14 * y1 + 6 * y2) * (y1 + 3 * y2) + (6 * y1 + 10 * y2) * (-3 * y1 - 3 * y2) =
      -(4 * y1 ^ 2 + 12 * y2 ^ 2) := by ring
  refine ⟨?_, hdV, ?_⟩
  · rw [hV]
    rcases hnz with h1 | h2
    · have : 0 < y1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg y2, sq_nonneg (y1 + y2)]
    · have : 0 < y2 ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg y1, sq_nonneg (y1 + y2)]
  · rw [hdV]
    rcases hnz with h1 | h2
    · have : 0 < y1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg y2]
    · have : 0 < y2 ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg y1]

/-- **Counterexample R4b (Tracking-Tube Collapse vs. Global Regularity Separation):**
For `x'(tau) = (R * exp(-tau) - 1) * x - x^3` (`R >= 1`):
(1) the exact linear amplification factor `exp(R * (1 - exp(-tau)) - tau)` attains
`exp(R - 1) / R` at `tau = log R` (exponential tube collapse in `R`);
(2) yet `d/dtau (x^2) = 2 * (R * exp(-tau) - 1) * x^2 - 2 * x^4 <= 2 * (R * exp(-tau) - 1) * x^2`,
and for every `tau >= log (2 * R)` the coefficient satisfies `R * exp(-tau) - 1 <= -1 / 2 < 0`,
giving global attraction on all of `ℝ` without any small-data restriction. -/
theorem scalar_tracking_tube_vs_global_regularity {R : ℝ} (hR : 1 ≤ R) :
    let g (tau : ℝ) : ℝ := Real.exp (R * (1 - Real.exp (-tau)) - tau)
    (g (Real.log R) = Real.exp (R - 1) / R) ∧
    (∀ tau x : ℝ,
      2 * x * ((R * Real.exp (-tau) - 1) * x - x ^ 3) ≤
        2 * (R * Real.exp (-tau) - 1) * x ^ 2) ∧
    (∀ tau : ℝ, Real.log (2 * R) ≤ tau → R * Real.exp (-tau) - 1 ≤ -(1 / 2 : ℝ)) := by
  intro g
  have hRpos : 0 < R := by linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp [g]
    rw [Real.exp_neg, Real.exp_log hRpos]
    have hsub : R * (1 - R⁻¹) - Real.log R = (R - 1) - Real.log R := by
      field_simp [hRpos.ne']
    rw [hsub, Real.exp_sub, Real.exp_log hRpos]
  · intro tau x
    have h4 : 0 ≤ 2 * x ^ 4 := by positivity
    linarith
  · intro tau htau
    have h2R : 0 < 2 * R := by linarith
    have hexp_le : Real.exp (-tau) ≤ (2 * R)⁻¹ := by
      calc Real.exp (-tau)
          ≤ Real.exp (-Real.log (2 * R)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (2 * R)))⁻¹ := Real.exp_neg _
        _ = (2 * R)⁻¹ := by rw [Real.exp_log h2R]
    have hmul : R * Real.exp (-tau) ≤ R * (2 * R)⁻¹ :=
      mul_le_mul_of_nonneg_left hexp_le hRpos.le
    have hhalf : R * (2 * R)⁻¹ = 1 / 2 := by field_simp [hRpos.ne']
    linarith

end ActiveShellKolmogorovBasin
end Navier
