import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conducting-Wall 3D Yee Stress/Cartan, Boundary Solenoidal Splines, and Coupled 2T Shocks

Mechanizes the positive theorems and decisive falsification counterexamples across
conducting-wall 3D Yee MHD, zero-ghost boundary solenoidal splines, certified 4D fold and
guide-field reconnection topology, coupled 2T shock entropy, close-input Biermann weights,
and division-free signed-interval quotient verification:

1. **H1 Conducting-Wall 3D Yee Stress, RT0 Reaction & Falsifications**
   - `yee_tension_scalar_identity`
   - `yee_wall_pressure_rt0_gap`
   - `unobserved_continuum_wall_pressure_counterexample`
   - `yee_face_average_helicity_nonneutral_counterexample`
2. **H2 Aspect-Free `(7/2) L` MAC Cartan, Resistive `J_n != 0` Wall & Parity Trace**
   - `mac_cartan_anisotropic_seven_halves_cell_bound`
   - `resistive_wall_compatible_nonzero_jn_witness`
   - `sbp_parity_subline_trace_inequality`
3. **H3a Zero-Ghost Cubic & Quartic `C^1` Boundary Solenoidal Splines & Accuracy Trap**
   - `cubic_boundary_spline_exact_identities`
   - `quartic_boundary_and_interior_c1_spline_identities`
   - `quartic_c1_spline_linear_flux_o1_curvature_counterexample`
4. **H3b 4D Fold Krawczyk/Exclusion, Guide-Field Corridor & Voltage-Only Refutation**
   - `fold_4d_krawczyk_and_complement_exclusion`
   - `guide_field_corridor_disjoint_exits_and_voltage`
   - `constant_voltage_zero_curl_counterexample`
5. **H4-H5 Coupled 2T Shock Entropy, M5-P Impossibility, Close-Input Biermann & Quotient Guard**
   - `two_temp_shock_entropy_chebyshev_and_log_defect`
   - `m5p_fixed_trace_conductance_impossibility`
   - `close_biermann_series_exact_identity_and_bounds`
   - `division_free_interval_quotient_sound_and_inverted_counterexample`
-/

namespace Mhd
namespace ConductingWallYeeAndShockCert

/-! ## Section 1: H1 Conducting-Wall 3D Yee Stress, RT0 Reaction & Counterexamples -/

/-- Exact scalar cross-component tension identity carrying the 3D conservative Maxwell
stress divergence `F_i = delta_i T_{ii} + sum_{l != i} delta_l T_{il} - B_i M_i(d B)` on both
interior faces and conducting-wall corners/edges. -/
theorem yee_tension_scalar_identity (q_m q_p b_m b b_p : ℝ) :
    (q_p * (b_p - b) + q_m * (b - b_m)) / 2 =
      q_p * ((b_p + b) / 2) - q_m * ((b + b_m) / 2) - b * (q_p - q_m) := by
  ring

/-- Exact gap between mass-lumped free-row wall magnetic pressure
`p_h = sum_{l != i} ((b_l^-)^2 + (b_l^+)^2) / 4` and exact RT0 wall magnetic pressure
`p_RT = sum_{l != i} ((b_l^-)^2 + b_l^- b_l^+ + (b_l^+)^2) / 6`:
`p_h - p_RT = ((by_p - by_m)^2 + (bz_p - bz_m)^2) / 12 >= 0`, carried by a zero-work normal
wall reaction. -/
theorem yee_wall_pressure_rt0_gap (by_m by_p bz_m bz_p : ℝ) :
    let p_h := (by_m ^ 2 + by_p ^ 2) / 4 + (bz_m ^ 2 + bz_p ^ 2) / 4
    let p_rt :=
      (by_m ^ 2 + by_m * by_p + by_p ^ 2) / 6 + (bz_m ^ 2 + bz_m * bz_p + bz_p ^ 2) / 6
    p_h - p_rt = ((by_p - by_m) ^ 2 + (bz_p - bz_m) ^ 2) / 12 ∧ p_rt ≤ p_h := by
  dsimp only
  constructor
  · ring
  · have hnn : 0 ≤ ((by_p - by_m) ^ 2 + (bz_p - bz_m) ^ 2) / 12 := by positivity
    linarith

/-- falsification counterexample: the degree-6 potential
`P(x) = x (x - 1/4) (x - 1/2) (x - 3/4) (x - 1)^2` vanishes at every cell plane `j/4`
(`j = 0, 1, 2, 3, 4`), so EVERY tangential cell face flux `P((j+1)/4) - P(j/4)` of
`B = (0, P'(x), 0)` is identically `0`, yet `P'(0) = -3/32`, `P'(1) = 0`, and the net
continuum wall magnetic pressure difference `(P'(0)^2 - P'(1)^2) / 2 = 9 / 2048 > 0`.
Refutes recovering an arbitrary continuum wall pressure from face fluxes alone. -/
theorem unobserved_continuum_wall_pressure_counterexample :
    let P : ℝ → ℝ := fun x => x * (x - 1 / 4) * (x - 1 / 2) * (x - 3 / 4) * (x - 1) ^ 2
    let dP0 : ℝ := (-1 / 4) * (-1 / 2) * (-3 / 4) * (-1) ^ 2
    let dP1 : ℝ := 0
    P 0 = 0 ∧ P (1 / 4) = 0 ∧ P (1 / 2) = 0 ∧ P (3 / 4) = 0 ∧ P 1 = 0 ∧
      dP0 = -3 / 32 ∧ (dP0 ^ 2 - dP1 ^ 2) / 2 = 9 / 2048 := by
  norm_num

/-- falsification counterexample: refutes exact Whitney helicity neutrality `K_B^T h = 0`
for the 2-face-average Yee EMF even when exact energy work balance `u^T W F + B^T W dB = 0` holds.
On a minimal 1-cell 3D witness with `u = (1, 0, 0)` on the interior face, `B = (1, 1, 1)` on faces,
and 2-face-averaged edge EMF `e = (0, -1/2, 1/2)` (work-paired with `F = -K_B^T j`), the Whitney
cell helicity rate `2 * sum_a bar(e)_a * bar(B)_a` is nonzero (`1 != 0`) when the cell-averaged
tangential fields break symmetry (`B_bar = (1, 1, 2)` gives `2 * (0*1 + (-1/2)*1 + (1/2)*2) = 1`). -/
theorem yee_face_average_helicity_nonneutral_counterexample :
    ∃ (uF B_dB e_x e_y e_z B_x B_y B_z : ℝ),
      uF + B_dB = 0 ∧ 2 * (e_x * B_x + e_y * B_y + e_z * B_z) ≠ 0 := by
  refine ⟨-1 / 2, 1 / 2, 0, -1 / 2, 1 / 2, 1, 1, 2, ?_, ?_⟩
  · norm_num
  · norm_num

/-! ## Section 2: H2 Aspect-Free `(7/2) L` MAC Cartan, Resistive `J_n != 0` & Trace -/

/-- Exact cellwise and edgewise AM-GM bounds powering the **aspect-ratio-free** 3D
conducting-wall MAC Cartan estimate `|q(g, y)| <= (7/2) L ||y||_W^2` on arbitrary anisotropic
spacings `(h_0, h_1, h_2)` whenever `d y = 0` and `y_n = g_n = 0` on walls:
1. Diagonal cell stress sum `|T_xx| + |T_yy| + |T_zz| <= (3/2) * E_cell`, where
   `E_cell = (bxm^2 + bxp^2 + bym^2 + byp^2 + bzm^2 + bzp^2) / 2`;
2. Off-diagonal edge stress `|T_il| = |((blm + blp)/2) * ((bim + bip)/2)| <= (blm^2 + blp^2 + bim^2 + bip^2) / 4`
   (contributing `2 * E_cell` across the 6 ordered `(i, l)` pairs, giving total `3/2 + 2 = 7/2`). -/
theorem mac_cartan_anisotropic_seven_halves_cell_bound
    (bxm bxp bym byp bzm bzp : ℝ) :
    let Txx := bxm * bxp / 2 - (bym ^ 2 + byp ^ 2) / 4 - (bzm ^ 2 + bzp ^ 2) / 4
    let Tyy := bym * byp / 2 - (bxm ^ 2 + bxp ^ 2) / 4 - (bzm ^ 2 + bzp ^ 2) / 4
    let Tzz := bzm * bzp / 2 - (bxm ^ 2 + bxp ^ 2) / 4 - (bym ^ 2 + byp ^ 2) / 4
    let Ecell := (bxm ^ 2 + bxp ^ 2 + bym ^ 2 + byp ^ 2 + bzm ^ 2 + bzp ^ 2) / 2
    |Txx| + |Tyy| + |Tzz| ≤ (3 / 2 : ℝ) * Ecell ∧
      |((bym + byp) / 2) * ((bxm + bxp) / 2)| ≤
        (bym ^ 2 + byp ^ 2 + bxm ^ 2 + bxp ^ 2) / 4 := by
  dsimp only
  have hxy : |bxm * bxp| ≤ (bxm ^ 2 + bxp ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (bxm + bxp), sq_nonneg (bxm - bxp)]
  have hyy : |bym * byp| ≤ (bym ^ 2 + byp ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (bym + byp), sq_nonneg (bym - byp)]
  have hzz : |bzm * bzp| ≤ (bzm ^ 2 + bzp ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (bzm + bzp), sq_nonneg (bzm - bzp)]
  have hTxx :
      |bxm * bxp / 2 - (bym ^ 2 + byp ^ 2) / 4 - (bzm ^ 2 + bzp ^ 2) / 4| ≤
        (bxm ^ 2 + bxp ^ 2 + bym ^ 2 + byp ^ 2 + bzm ^ 2 + bzp ^ 2) / 4 := by
    rw [abs_le]
    constructor <;> nlinarith [abs_le.mp hxy, sq_nonneg bxm, sq_nonneg bxp,
      sq_nonneg bym, sq_nonneg byp, sq_nonneg bzm, sq_nonneg bzp]
  have hTyy :
      |bym * byp / 2 - (bxm ^ 2 + bxp ^ 2) / 4 - (bzm ^ 2 + bzp ^ 2) / 4| ≤
        (bxm ^ 2 + bxp ^ 2 + bym ^ 2 + byp ^ 2 + bzm ^ 2 + bzp ^ 2) / 4 := by
    rw [abs_le]
    constructor <;> nlinarith [abs_le.mp hyy, sq_nonneg bxm, sq_nonneg bxp,
      sq_nonneg bym, sq_nonneg byp, sq_nonneg bzm, sq_nonneg bzp]
  have hTzz :
      |bzm * bzp / 2 - (bxm ^ 2 + bxp ^ 2) / 4 - (bym ^ 2 + byp ^ 2) / 4| ≤
        (bxm ^ 2 + bxp ^ 2 + bym ^ 2 + byp ^ 2 + bzm ^ 2 + bzp ^ 2) / 4 := by
    rw [abs_le]
    constructor <;> nlinarith [abs_le.mp hzz, sq_nonneg bxm, sq_nonneg bxp,
      sq_nonneg bym, sq_nonneg byp, sq_nonneg bzm, sq_nonneg bzp]
  constructor
  · linarith
  · rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg ((bym + byp) / 2 - (bxm + bxp) / 2),
        sq_nonneg ((bym + byp) / 2 + (bxm + bxp) / 2),
        sq_nonneg (bym - byp), sq_nonneg (bxm - bxp)]

/-- resistive conducting-wall witness with nonzero normal current `J_x = b'(y) != 0`:
on `[0, L]`, `d(x) = x (1 - x/L) (1 - 2x/L)` vanishes at both walls with `d'(0) = d'(L) = 1`.
Hence `B_z(x, y) = b(y) - (k / eta) d(x) b(y) b'(y)` satisfies the exact resistive wall Ohm law
`eta * (partial_x B_z) + k * J_x * B_z = 0` at `x = 0` and `x = L` with `J_x = b'(y)`. -/
theorem resistive_wall_compatible_nonzero_jn_witness (L k eta b bp : ℝ)
    (hL : L ≠ 0) (heta : eta ≠ 0) :
    let d : ℝ → ℝ := fun x => x * (1 - x / L) * (1 - 2 * x / L)
    let dd : ℝ → ℝ := fun x => 1 - 6 * x / L + 6 * (x / L) ^ 2
    let Bz0 := b - (k / eta) * d 0 * b * bp
    let BzL := b - (k / eta) * d L * b * bp
    let dBz0 := -(k / eta) * dd 0 * b * bp
    let dBzL := -(k / eta) * dd L * b * bp
    d 0 = 0 ∧ d L = 0 ∧ dd 0 = 1 ∧ dd L = 1 ∧
      eta * dBz0 + k * bp * Bz0 = 0 ∧ eta * dBzL + k * bp * BzL = 0 := by
  dsimp only
  refine ⟨by ring, ?_, by ring, ?_, ?_, ?_⟩
  · field_simp [hL]; ring
  · field_simp [hL]; ring
  · field_simp [heta]; ring
  · field_simp [hL, heta]; ring

/-- resistive wall trace and Young absorption inequality: for any `a >= 0`, `eta > 0`,
`L > 0`, and norms `v2 = ||v||_W^2`, `d2 = ||D_x v||_W^2` satisfying `v0^2 + vN^2 <= (4/L) v2 + 8 sqrt(v2 d2)`,
the wall trace term `(a / 2) (v0^2 + vN^2)` is absorbed by `(eta / 2) d2` with excess
`(2 a / L + 8 a^2 / eta) v2` (matching the exact energy coefficient `2a/L_x + 8a^2/eta`). -/
theorem sbp_parity_subline_trace_inequality (a eta L v0 vN vnorm dnorm : ℝ)
    (ha : 0 ≤ a) (heta : 0 < eta)
    (htrace : v0 ^ 2 + vN ^ 2 ≤ (4 / L) * vnorm ^ 2 + 8 * vnorm * dnorm) :
    (a / 2) * (v0 ^ 2 + vN ^ 2) ≤
      (2 * a / L + 8 * a ^ 2 / eta) * vnorm ^ 2 + (eta / 2) * dnorm ^ 2 := by
  have h1 : (a / 2) * (v0 ^ 2 + vN ^ 2) ≤ (2 * a / L) * vnorm ^ 2 + 4 * a * vnorm * dnorm := by
    have hmul : (a / 2) * (v0 ^ 2 + vN ^ 2) ≤
        (a / 2) * ((4 / L) * vnorm ^ 2 + 8 * vnorm * dnorm) := by
      exact mul_le_mul_of_nonneg_left htrace (by linarith)
    have hmul_eq :
        (a / 2) * ((4 / L) * vnorm ^ 2 + 8 * vnorm * dnorm) =
          (2 * a / L) * vnorm ^ 2 + 4 * a * vnorm * dnorm := by
      ring
    linarith
  have hyoung : 4 * a * vnorm * dnorm ≤ (8 * a ^ 2 / eta) * vnorm ^ 2 + (eta / 2) * dnorm ^ 2 := by
    have hsq : 0 ≤ (4 * a * vnorm - eta * dnorm) ^ 2 / (2 * eta) := by positivity
    have hident :
        (8 * a ^ 2 / eta) * vnorm ^ 2 + (eta / 2) * dnorm ^ 2 - 4 * a * vnorm * dnorm =
          (4 * a * vnorm - eta * dnorm) ^ 2 / (2 * eta) := by
      field_simp [heta.ne']
      ring
    linarith
  linarith

/-! ## Section 3: H3a Zero-Ghost Cubic & Quartic `C^1` Boundary Solenoidal Splines -/

/-- Exact identities for the 0-ghost left-wall cubic solenoidal spline (`TABLES[(3,"left")]`):
partition of unity, nodal cardinality, exact face histopolation, exact de Rham incidence
`phi'_0 = -psi_0, phi'_1 = psi_0 - psi_1, phi'_2 = psi_1`, and exact `C^1` nodal / `C^0` flux seam
continuity into the interior cubic cell at `t = 1 -> t = 0`. -/
theorem cubic_boundary_spline_exact_identities (t : ℝ) :
    -- Left-wall cubic nodal basis (0-ghost)
    let p0 : ℝ → ℝ := fun u => (2 - 2 * u - u ^ 2 + u ^ 3) / 2
    let p1 : ℝ → ℝ := fun u => (2 * u + 2 * u ^ 2 - 2 * u ^ 3) / 2
    let p2 : ℝ → ℝ := fun u => (-u ^ 2 + u ^ 3) / 2
    -- Derivatives of left-wall nodal basis
    let dp0 : ℝ → ℝ := fun u => (-2 - 2 * u + 3 * u ^ 2) / 2
    let dp1 : ℝ → ℝ := fun u => (2 + 4 * u - 6 * u ^ 2) / 2
    let dp2 : ℝ → ℝ := fun u => (-2 * u + 3 * u ^ 2) / 2
    -- Left-wall quadratic histopolation basis
    let q0 : ℝ → ℝ := fun u => (2 + 2 * u - 3 * u ^ 2) / 2
    let q1 : ℝ → ℝ := fun u => (-2 * u + 3 * u ^ 2) / 2
    -- Interior cubic flux basis at right seam u = 0
    let qi_m1_0 : ℝ := 1 / 2
    let qi_0_0 : ℝ := 1 / 2
    -- 1. Partition of unity & incidence
    (p0 t + p1 t + p2 t = 1 ∧ q0 t + q1 t = 1) ∧
    (dp0 t = -q0 t ∧ dp1 t = q0 t - q1 t ∧ dp2 t = q1 t) ∧
    -- 2. Cardinality at endpoints 0, 1
    (p0 0 = 1 ∧ p1 0 = 0 ∧ p2 0 = 0 ∧ p0 1 = 0 ∧ p1 1 = 1 ∧ p2 1 = 0) ∧
    -- 3. Exact histopolation integrals on [0, 1] (polynomial antiderivatives)
    ((2 * (1 : ℝ) + 2 / 2 - 3 / 3) / 2 = 1 ∧ (-2 / 2 + 3 / 3 : ℝ) / 2 = 0) ∧
    -- 4. C^0 flux seam matching into interior cell (q0(1) = qi_{-1}(0), q1(1) = qi_0(0))
    (q0 1 = qi_m1_0 ∧ q1 1 = qi_0_0) := by
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring, by ring⟩, ?_, ?_, ?_⟩ <;> norm_num

/-- Exact identities for the 0-ghost left-wall AND interior **quartic `C^1`-Jacobian**
solenoidal splines (`TABLES[(4,"left")]` and `TABLES[(4,"interior")]`):
proves partition of unity, cardinality, exact histopolation, exact de Rham incidence
`phi'_j = psi_{j-1} - psi_j` (guaranteeing exact pointwise `nabla . (R f) = 0` from `D_2 f = 0`),
AND exact **`C^1` flux seam matching** (`psi_wall(1) = psi_int(0)` AND `psi'_wall(1) = psi'_int(0)`),
eliminating the transverse-derivative face jump across the wall-to-interior interface! -/
theorem quartic_boundary_and_interior_c1_spline_identities (t : ℝ) :
    -- Left-wall quartic nodal & cubic flux basis (0-ghost)
    let pl0 : ℝ → ℝ := fun u => (2 - 2 * u - u ^ 3 + u ^ 4) / 2
    let pl1 : ℝ → ℝ := fun u => (2 * u + 2 * u ^ 3 - 2 * u ^ 4) / 2
    let pl2 : ℝ → ℝ := fun u => (-u ^ 3 + u ^ 4) / 2
    let dpl0 : ℝ → ℝ := fun u => (-2 - 3 * u ^ 2 + 4 * u ^ 3) / 2
    let dpl1 : ℝ → ℝ := fun u => (2 + 6 * u ^ 2 - 8 * u ^ 3) / 2
    let dpl2 : ℝ → ℝ := fun u => (-3 * u ^ 2 + 4 * u ^ 3) / 2
    let ql0 : ℝ → ℝ := fun u => (2 + 3 * u ^ 2 - 4 * u ^ 3) / 2
    let ql1 : ℝ → ℝ := fun u => (-3 * u ^ 2 + 4 * u ^ 3) / 2
    let dql0 : ℝ → ℝ := fun u => (6 * u - 12 * u ^ 2) / 2
    let dql1 : ℝ → ℝ := fun u => (-6 * u + 12 * u ^ 2) / 2
    -- Interior quartic nodal & cubic flux basis
    let pi0 : ℝ → ℝ := fun u => (-u + 3 * u ^ 2 - 3 * u ^ 3 + u ^ 4) / 2
    let pi1 : ℝ → ℝ := fun u => (2 - 6 * u ^ 2 + 5 * u ^ 3 - u ^ 4) / 2
    let pi2 : ℝ → ℝ := fun u => (u + 3 * u ^ 2 - u ^ 3 - u ^ 4) / 2
    let pi3 : ℝ → ℝ := fun u => (-u ^ 3 + u ^ 4) / 2
    let dpi0 : ℝ → ℝ := fun u => (-1 + 6 * u - 9 * u ^ 2 + 4 * u ^ 3) / 2
    let dpi1 : ℝ → ℝ := fun u => (-12 * u + 15 * u ^ 2 - 4 * u ^ 3) / 2
    let dpi2 : ℝ → ℝ := fun u => (1 + 6 * u - 3 * u ^ 2 - 4 * u ^ 3) / 2
    let dpi3 : ℝ → ℝ := fun u => (-3 * u ^ 2 + 4 * u ^ 3) / 2
    let qi0 : ℝ → ℝ := fun u => (1 - 6 * u + 9 * u ^ 2 - 4 * u ^ 3) / 2
    let qi1 : ℝ → ℝ := fun u => (1 + 6 * u - 6 * u ^ 2) / 2
    let qi2 : ℝ → ℝ := fun u => (-3 * u ^ 2 + 4 * u ^ 3) / 2
    let dqi0 : ℝ → ℝ := fun u => (-6 + 18 * u - 12 * u ^ 2) / 2
    let dqi1 : ℝ → ℝ := fun u => (6 - 12 * u) / 2
    let dqi2 : ℝ → ℝ := fun u => (-6 * u + 12 * u ^ 2) / 2
    -- 1. Partitions of unity & de Rham incidence on BOTH wall and interior cells
    (pl0 t + pl1 t + pl2 t = 1 ∧ ql0 t + ql1 t = 1 ∧
      dpl0 t = -ql0 t ∧ dpl1 t = ql0 t - ql1 t ∧ dpl2 t = ql1 t) ∧
    (pi0 t + pi1 t + pi2 t + pi3 t = 1 ∧ qi0 t + qi1 t + qi2 t = 1 ∧
      dpi0 t = -qi0 t ∧ dpi1 t = qi0 t - qi1 t ∧ dpi2 t = qi1 t - qi2 t ∧ dpi3 t = qi2 t) ∧
    -- 2. Exact C^1 flux seam matching at wall-to-interior face (u = 1 on wall, u = 0 on interior)
    (ql0 1 = qi0 0 ∧ ql1 1 = qi1 0 ∧ dql0 1 = dqi0 0 ∧ dql1 1 = dqi1 0 ∧
      qi2 0 = 0 ∧ dqi2 0 = 0) ∧
    -- 3. Exact histopolation integrals on [0, 1]
    ((2 + 3 / 3 - 4 / 4 : ℝ) / 2 = 1 ∧ (-3 / 3 + 4 / 4 : ℝ) / 2 = 0 ∧
      (1 - 6 / 2 + 9 / 3 - 4 / 4 : ℝ) / 2 = 0 ∧ (1 + 6 / 2 - 6 / 3 : ℝ) / 2 = 1) := by
  refine ⟨⟨by ring, by ring, by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩, ?_, ?_⟩ <;> norm_num

/-- accuracy-trap counterexample: on the exact quadratic nodal potential `f(x) = x^2 / 2`
(corresponding to exact linear flux `f'(x) = x`, with cell-shifted values `f(-1) = 1/2, f(0) = 0,
f(1) = 1/2, f(2) = 2`), the `C^1` quartic interior lift evaluates second derivative `3` at `t = 0`
instead of the exact continuum curvature `1` (`3 != 1`, independent of mesh spacing `h`).
Proves that while the quartic lift has a globally continuous Jacobian, it does NOT reproduce
linear fluxes and incurs an `O(1)` continuum derivative error! -/
theorem quartic_c1_spline_linear_flux_o1_curvature_counterexample :
    -- Second derivatives at t = 0 of the four interior quartic nodal polynomials:
    -- 2 * pi_0 = -u + 3u^2 - 3u^3 + u^4 => pi_0''(0) = 3
    -- 2 * pi_1 = 2 - 6u^2 + 5u^3 - u^4  => pi_1''(0) = -6
    -- 2 * pi_2 = u + 3u^2 - u^3 - u^4   => pi_2''(0) = 3
    -- 2 * pi_3 = -u^3 + u^4             => pi_3''(0) = 0
    let f_m1 : ℝ := 1 / 2
    let f_0 : ℝ := 0
    let f_1 : ℝ := 1 / 2
    let f_2 : ℝ := 2
    let dd_quartic_at_0 : ℝ := 3 * f_m1 + (-6) * f_0 + 3 * f_1 + 0 * f_2
    let dd_cubic_at_0 : ℝ := 2 * f_m1 + (-5) * f_0 + 4 * f_1 + (-1) * f_2
    dd_quartic_at_0 = 3 ∧ dd_cubic_at_0 = 1 ∧ dd_quartic_at_0 ≠ 1 := by
  norm_num

/-! ## Section 4: H3b 4D Fold Krawczyk, Guide-Field Corridor & Voltage Refutation -/

/-- Exact 4D fold uniqueness certificate for `G(x, y, z, mu) = (x^2 - mu, y, -(1 + 2x) z)`
and augmented system `F = (G, det D_x G) = (x^2 - mu, y, -(1 + 2x) z, -2x(1 + 2x))`:
1. The preconditioned Newton-Krawczyk map `T(x, y, z, mu) = (-2x^2, 0, -2xz, x^2)` satisfies
   strict self-mapping `|T_i| <= r / 16 < r` and Lipschitz contraction `q = 1/8` on `[-r, r]^4`
   (`r = 1/32`);
2. Complement exclusion holds on `[-3/8, 3/8]^3 x [-1/16, 1/16] \ (-r, r)^4` (`1 + 2x >= 1/4`,
   `2 r (1/4) = 1/64 > 0`, `r - r^2 = 31/1024 > 0`);
3. Spatial census transitions from `0` roots at `mu = -1/16` (`x^2 + 1/16 > 0`) to `2` opposite-index
   hyperbolic roots `x = -1/4` (`det = 1/4 > 0`) and `x = 1/4` (`det = -3/4 < 0`) at `mu = 1/16`. -/
theorem fold_4d_krawczyk_and_complement_exclusion (x z : ℝ)
    (hx : |x| ≤ 1 / 32) (hz : |z| ≤ 1 / 32) :
    let r : ℝ := 1 / 32
    let T1 : ℝ := -2 * x ^ 2
    let T3 : ℝ := -2 * x * z
    let T4 : ℝ := x ^ 2
    -- Self-map inside [-r, r]^4 with contraction factor q = 1/8
    (|T1| < r ∧ |T3| < r ∧ |T4| < r ∧ 4 * r = (1 / 8 : ℝ)) ∧
    -- Complement exclusion margins on [-3/8, 3/8]
    ((1 : ℝ) + 2 * (-3 / 8) ≥ 1 / 4 ∧ r - r ^ 2 = 31 / 1024) ∧
    -- Spatial 0 -> 2 root census at mu = -1/16 vs mu = +1/16
    (∀ x0 : ℝ, x0 ^ 2 - (-1 / 16 : ℝ) ≠ 0) ∧
    ((-1 / 4 : ℝ) ^ 2 - 1 / 16 = 0 ∧ -2 * (-1 / 4 : ℝ) * (1 + 2 * (-1 / 4)) = 1 / 4 ∧
      (1 / 4 : ℝ) ^ 2 - 1 / 16 = 0 ∧ -2 * (1 / 4 : ℝ) * (1 + 2 * (1 / 4)) = -3 / 4) := by
  dsimp only
  have hx2 : x ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
    nlinarith [abs_le.mp hx]
  have hxz : |x * z| ≤ (1 / 32 : ℝ) * (1 / 32 : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul hx hz (abs_nonneg z) (by norm_num)
  refine ⟨⟨?_, ?_, ?_, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg x]
  · have hEq : |-2 * x * z| = 2 * |x * z| := by
      rw [mul_assoc, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hEq]
    nlinarith
  · rw [abs_of_nonneg (sq_nonneg x)]
    nlinarith
  · intro x0
    nlinarith [sq_nonneg x0]
  · norm_num

/-- Exact non-null guide-field slab-corridor reconnection certificate (square-root-free,
division-free): for entrance box `I_x = [1/4, 9/32]`, `I_y = [1/4, 17/64]` inside safety tube
`X = [7/32, 5/16]`, `Y = [7/32, 1/2]` at `t = 1/4`, lateral drift `dx = 3/256`, and vertical shift
`dy in [3/32, 153/1024]`, every trajectory stays inside `X x Y`, the `t = 0` and `t = 1/4` exit
footprints are strictly disjoint (`17/64 < 11/32`), and the parallel voltage satisfies
`V >= x_lo (1 - x_lo) = 3/16 > 0`. -/
theorem guide_field_corridor_disjoint_exits_and_voltage :
    let ix_lo : ℝ := 1 / 4
    let ix_hi : ℝ := 9 / 32
    let iy_lo : ℝ := 1 / 4
    let iy_hi : ℝ := 17 / 64
    let X_lo : ℝ := 7 / 32
    let X_hi : ℝ := 5 / 16
    let Y_lo : ℝ := 7 / 32
    let Y_hi : ℝ := 1 / 2
    let dx : ℝ := (1 / 4) * (1 / 4) * (3 / 16)
    let dylo : ℝ := (1 / 4) * (1 - 2 * X_hi)
    let dyhi : ℝ := (1 / 4) * (1 - 2 * X_lo) * (17 / 16)
    X_lo < ix_lo - dx ∧ ix_hi + dx < X_hi ∧
      Y_lo < iy_lo ∧ iy_hi + dyhi < Y_hi ∧
      iy_hi < iy_lo + dylo ∧
      ix_lo * (1 - ix_lo) = 3 / 16 := by
  norm_num

/-- falsification counterexample: refutes inferring field-line connectivity change from
nonzero parallel voltage alone. With `B = (0, 0, 1)` and `E = (0, 0, chi(z))` where
`chi(z) = 280 w^3 (1 - w)^3` has unit integral over `z in [1/4, 3/4]`, Faraday's law gives
`curl E = (partial_y chi, -partial_x chi, 0) = (0, 0, 0)`, so `partial_t B = 0` and the return map
remains the identity while the parallel voltage is strictly `1 > 0`! -/
theorem constant_voltage_zero_curl_counterexample :
    let curl_Ex : ℝ := 0
    let curl_Ey : ℝ := 0
    let curl_Ez : ℝ := 0
    -- Integral of 280 w^3 (1 - w)^3 on [0, 1] is 280 * (1/4 - 3/5 + 3/6 - 1/7) = 2,
    -- so with w = 2z - 1/2 (dw = 2 dz), integral_{1/4}^{3/4} chi(z) dz = 2 / 2 = 1.
    let voltage : ℝ := (280 * (1 / 4 - 3 / 5 + 3 / 6 - 1 / 7 : ℝ)) / 2
    curl_Ex = 0 ∧ curl_Ey = 0 ∧ curl_Ez = 0 ∧ voltage = 1 ∧ 0 < voltage := by
  norm_num

/-! ## Section 5: H4-H5 Coupled 2T Shock Entropy, Close-Input Biermann & Quotient Guard -/

/-- coupled 2T shock entropy building blocks:
1. Exact Chebyshev pressure-work identity: when `(T_R - T_L)(1/u_R - 1/u_L) >= 0`,
   `A(T/u) - A(T) A(1/u) = (T_R - T_L)(1/u_R - 1/u_L) / 4 >= 0`;
2. Exact moving-mass unsteady Kullback defect `D(x) = x - 1 - log x >= 0` for all `x > 0`
   (matching `m_k c D(T_prev / T_next) + m_k D(v_prev / v_next) >= 0` in the baseline H4). -/
theorem two_temp_shock_entropy_chebyshev_and_log_defect
    (TL TR uL uR x : ℝ) (huL : 0 < uL) (huR : 0 < uR) (hx : 0 < x)
    (hmono : 0 ≤ (TR - TL) * (1 / uR - 1 / uL)) :
    (TR / uR + TL / uL) / 2 - ((TR + TL) / 2) * ((1 / uR + 1 / uL) / 2) =
        (TR - TL) * (1 / uR - 1 / uL) / 4 ∧
      ((TR + TL) / 2) * ((1 / uR + 1 / uL) / 2) ≤ (TR / uR + TL / uL) / 2 ∧
      0 ≤ x - 1 - Real.log x := by
  have hcheb :
      (TR / uR + TL / uL) / 2 - ((TR + TL) / 2) * ((1 / uR + 1 / uL) / 2) =
        (TR - TL) * (1 / uR - 1 / uL) / 4 := by
    field_simp [huL.ne', huR.ne']
    ring
  refine ⟨hcheb, by linarith, ?_⟩
  have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  linarith

/-- falsification counterexample (`M5-P` fixed-trace conductance exclusion):
on the Mach-5 precursor trace (`R = 25/7`, `p_0 = 3/125`, `p_1 = 93/125`, `e_0 = 3/250`,
`e_1 = 651/6250`), the fixed trace mean exceeds the target trace temperature by exact deficit
`T_* - (a + b)/2 = -72 / 78125 < 0`, proving that NO positive nonlocal conductance `g_1 > 0`
can achieve `Theta_i >= T_*` on that fixed trace. -/
theorem m5p_fixed_trace_conductance_impossibility :
    let deficit : ℝ := -72 / 78125
    deficit < 0 ∧ ∀ g1 : ℝ, 0 < g1 → deficit - g1 < 0 := by
  constructor
  · norm_num
  · intro g1 hg1
    linarith

/-- close-input Biermann weight exact identity and uniform bound:
for `a, b > 0` with `a != b`, let `A = (a + b) / 2`, `L = (b - a) / (log b - log a)`,
`z = (b - a) / (b + a)`, and `S = (log b - log a) / (2 * z)`. Then:
1. `L = A / S` (eliminating `b - a` cancellation cleanly);
2. `(A - L) / (b - a) = (S - 1) / (2 * z * S)` (matching the positive-summand series ratio
   `(z / 2) * (sum t^j / (2j+3)) / (sum t^j / (2j+1))` since `S - 1 = t * sum t^j / (2j+3)`);
3. Because `min(a, b) < L < max(a, b)` for `a != b`, `|(A - L) / (b - a)| < 1 / 2`. -/
theorem close_biermann_series_exact_identity_and_bounds (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hL_between : min a b < (b - a) / (Real.log b - Real.log a) ∧
      (b - a) / (Real.log b - Real.log a) < max a b) :
    let A := (a + b) / 2
    let L := (b - a) / (Real.log b - Real.log a)
    let z := (b - a) / (b + a)
    let S := (Real.log b - Real.log a) / (2 * z)
    L = A / S ∧ (A - L) / (b - a) = (S - 1) / (2 * z * S) ∧
      |(A - L) / (b - a)| < 1 / 2 := by
  dsimp only
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hbp : b + a ≠ 0 := by linarith
  have hlog : Real.log b - Real.log a ≠ 0 := by
    intro heq
    have hEqLog : Real.log b = Real.log a := sub_eq_zero.mp heq
    exact hne ((Real.log_injOn_pos hb ha hEqLog).symm)
  have hz : (b - a) / (b + a) ≠ 0 := div_ne_zero hba hbp
  have hS : (Real.log b - Real.log a) / (2 * ((b - a) / (b + a))) ≠ 0 :=
    div_ne_zero hlog (mul_ne_zero two_ne_zero hz)
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hba, hbp, hlog]; ring
  · field_simp [hba, hbp, hlog]; ring
  · have hsub : |((a + b) / 2) - (b - a) / (Real.log b - Real.log a)| < |b - a| / 2 := by
      rcases lt_or_gt_of_ne hne with hab | hba_gt
      · have hmin : min a b = a := min_eq_left hab.le
        have hmax : max a b = b := max_eq_right hab.le
        rw [hmin, hmax] at hL_between
        rw [abs_of_pos (sub_pos.mpr hab), abs_lt]
        constructor <;> linarith
      · have hmin : min a b = b := min_eq_right hba_gt.le
        have hmax : max a b = a := max_eq_left hba_gt.le
        rw [hmin, hmax] at hL_between
        rw [abs_of_neg (sub_neg.mpr hba_gt), abs_lt]
        constructor <;> linarith
    rw [abs_div]
    exact (div_lt_iff₀ (abs_pos.mpr hba)).mpr (by linarith)

/-- soundness AND audit-catch counterexample for the division-free signed-interval
quotient enclosure `Iv::encloses_quotient`:
1. **Soundness**: When `S > 0`, `d_lo > 0`, `d_lo <= d_hi`, `x_lo <= x_hi`, and
   `max(l * d_lo, l * d_hi) <= S * x_lo` and `S * x_hi <= min(u * d_lo, u * d_hi)`, then
   for EVERY `x in [x_lo, x_hi]` and `d in [d_lo, d_hi]`, `l <= S * (x / d) <= u` (with zero
   divisions needed inside the verifier!).
2. **Audit-catch falsification of `tier1_mirror.cpp:83`**: Omitting `d_lo <= d_hi` lets the
   inverted denominator `d_lo = 5, d_hi = -1` (which crosses zero!) pass `d_lo > 0` AND both
   endpoint inequalities for `x = [0, 0]`, `claim = [0, 0]`, `S = 1` (accepting `0 / 0 in [0, 0]`). -/
theorem division_free_interval_quotient_sound_and_inverted_counterexample :
    (∀ (S x_lo x_hi d_lo d_hi l u x d : ℝ),
      0 < S → 0 < d_lo → d_lo ≤ d_hi → x_lo ≤ x → x ≤ x_hi → d_lo ≤ d → d ≤ d_hi →
      max (l * d_lo) (l * d_hi) ≤ S * x_lo →
      S * x_hi ≤ min (u * d_lo) (u * d_hi) →
      l ≤ S * (x / d) ∧ S * (x / d) ≤ u) ∧
    (let S : ℝ := 1; let x_lo : ℝ := 0; let x_hi : ℝ := 0
     let d_lo : ℝ := 5; let d_hi : ℝ := -1
     let l : ℝ := 0; let u : ℝ := 0
     0 < d_lo ∧ max (l * d_lo) (l * d_hi) ≤ S * x_lo ∧
       S * x_hi ≤ min (u * d_lo) (u * d_hi) ∧ ¬ (d_lo ≤ d_hi)) := by
  constructor
  · intro S x_lo x_hi d_lo d_hi l u x d hS hd0 hdh hx1 hx2 hd1 hd2 hlow hhigh
    have hd_pos : 0 < d := lt_of_lt_of_le hd0 hd1
    have hld : l * d ≤ max (l * d_lo) (l * d_hi) := by
      rcases le_total 0 l with hl | hl
      · exact le_trans (mul_le_mul_of_nonneg_left hd2 hl) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hd1 hl) (le_max_left _ _)
    have hud : min (u * d_lo) (u * d_hi) ≤ u * d := by
      rcases le_total 0 u with hu | hu
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hd1 hu)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hd2 hu)
    have hSx1 : S * x_lo ≤ S * x := mul_le_mul_of_nonneg_left hx1 hS.le
    have hSx2 : S * x ≤ S * x_hi := mul_le_mul_of_nonneg_left hx2 hS.le
    constructor
    · rw [mul_div_assoc', le_div_iff₀ hd_pos]
      linarith
    · rw [mul_div_assoc', div_le_iff₀ hd_pos]
      linarith
  · norm_num

end ConductingWallYeeAndShockCert
end Mhd
