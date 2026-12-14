import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# In-House Frontier Theorems

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (& Curved-Roof Obstruction, `s_0` Ratio Monotonicity
   and Rational Bracket, `s = 9/5` All-Sonic Second-Green Dichotomy, Universal Multi-Mach
   Long-Range Cutoffs, and Exact Polynomial Lift)**
   - `curved_roof_collapse_and_wson_monotonicity`
   - `sonic_dichotomy_long_range_and_polynomial_lift`

2. **Section 2 (& Signed Stretched Transfers, Pair/Triple Variance
   Ratio Bounds, Deterministic-vs-DP Separation, Isolated-Cell Global Floor, Stretched SBP
   Narrow-Minus-Wide Factorization, Strong No-Slip MAC Corner Obstruction, Universal Symmetric
   Pareto Identity, Exact Telescoping Law, Global Smooth-Envelope Rescue, and Cubic Grading Cliff)**
   - `block_variance_ratio_and_dp_separation`
   - `narrow_wide_mac_corner_pareto_and_envelope`

3. **Section 3 (& Quartic Primal Impossibility Ceiling `< 10` on the
   Two-Pattern Spline Relaxation, Universal `W^{4, \infty}` Endpoint-Repair Cubic Dual
   Lower Bounds `864000/124789` and `2778300/401203`, 4-Piece Quartic Perfect-Spline Repairs
   `25/3`, `317/45`, and `7` Beating `16`, and Single-Piece Third-Jet Identities)**
   - `quartic_primal_concavity_and_t_elimination`
   - `two_pattern_relaxation_primal_ceiling_below_ten`
   - `endpoint_repair_dual_lower_and_quartic_upper`
-/

namespace Mhd
namespace StretchedShockSplineFrontiers

/-! ## Section 1: & (2T Shocks, Curved Roofs, Sonic Dichotomy) -/

/-- Curved-Roof Obstruction, Algebraic `s_0` Uniqueness, and Rational Bracket:
1. Strict monotonicity of `W_son(u)^3 = (27 / 8) * u^5 * (2 * u - J)^3` on `u > J / 2`:
   for any `J > 0` and `J / 2 < u1 < u2`, `u1^5 * (2 * u1 - J)^3 < u2^5 * (2 * u2 - J)^3`.
2. Polynomial reduction, strict monotonicity, algebraic uniqueness, and exact sign criterion on
   `(0, 9/5)`: the cubed roof ratio
   `R_roof(s) = 2048 * ((s + 3) / (5 * s + 3))^5 * ((9 - 5 * s) / (5 * s + 3))^3`
   is strictly decreasing on `(0, 9/5)` and satisfies `W_son(u_+(s))^3 < e(m(s))^3 ↔ R_roof(s) < 1`;
   hence any threshold `s_0 ∈ (0, 9/5)` with `R_roof(s_0) = 1` is unique, lies in `(63/50, 631/500)`,
   and satisfies `W_son(u_+(s))^3 < e(m(s))^3 ↔ s_0 < s` (existence of `s_0` follows from
   continuity/IVT outside this purely algebraic import closure).
3. cubed-rational roof contradiction at `s = 633 / 500`, `z = 843 / 1000`, `a = 1 / 2^28`,
   `lam = 2^20`: `W_son(z)^3 < (6 / 25)^3`, `e(m)^3 > (241 / 1000)^3`, `q(z) = -19311 / 105500000 < -1 / 6000`,
   and `16000 * a = 125 / 2097152 < 1 / 1000`.
4. sharper contradiction at `s = 631 / 500` (4x closer to `s_0 ≈ 1.261221`), `z = 8443 / 10000`,
   `a = 1 / 2^38`, `lam = 2^28`: `W_son(z)^3 < (603 / 2500)^3`, `e(m)^3 > (151 / 625)^3`, gap
   `151 / 625 - 603 / 2500 = 1 / 2500`, `q(z) < -1 / 650000`, and `1700000 * a < 1 / 2500`.
5. Contrast below `s_0`: at `s = 63 / 50`, `e(m)^3 < W_son(u_+)^3`, so the downstream sonic ceiling
   lies strictly above `e(m)` throughout `[u_+, m]`.
6. Exact slab-rise coefficient `((4/3) * (5/2) * 2 / (4/5)^3) * (2 * q_inv) * (1/10) = (125/48) * q_inv`
   and universal endpoint-gap contradiction (`Wz < w_hi ∧ e_lo < Wm ∧ Wm - Wz < e_lo - w_hi → False`). -/
theorem curved_roof_collapse_and_wson_monotonicity
    (J u1 u2 : ℝ) (hJ : 0 < J) (hu1 : J / 2 < u1) (h12 : u1 < u2) :
    (u1 ^ 5 * (2 * u1 - J) ^ 3 < u2 ^ 5 * (2 * u2 - J) ^ 3) ∧
    (∀ s_gen : ℝ, 0 < s_gen →
      let Jg := 1 + (3 / 5) / s_gen
      let mg := 5 * Jg / 8
      let upg := (s_gen + 3) / (4 * s_gen)
      (upg ^ 2 * (3 * upg ^ 2 - (3 / 2) * Jg * upg) ^ 3 < mg ^ 5 * (Jg - mg) ^ 3 / 8 ↔
        2048 * (s_gen + 3) ^ 5 * (9 - 5 * s_gen) ^ 3 < (5 * s_gen + 3) ^ 8)) ∧
    ((∀ s1 s2 : ℝ, 0 < s1 → s1 < s2 → s2 < 9 / 5 →
        2048 * ((s2 + 3) / (5 * s2 + 3)) ^ 5 * ((9 - 5 * s2) / (5 * s2 + 3)) ^ 3 <
        2048 * ((s1 + 3) / (5 * s1 + 3)) ^ 5 * ((9 - 5 * s1) / (5 * s1 + 3)) ^ 3) ∧
     (∀ s0 : ℝ, 0 < s0 → s0 < 9 / 5 →
        2048 * (s0 + 3) ^ 5 * (9 - 5 * s0) ^ 3 = (5 * s0 + 3) ^ 8 →
        (63 / 50 < s0 ∧ s0 < 631 / 500) ∧
        (∀ s_gen : ℝ, 0 < s_gen → s_gen < 9 / 5 →
          (2048 * (s_gen + 3) ^ 5 * (9 - 5 * s_gen) ^ 3 < (5 * s_gen + 3) ^ 8 ↔ s0 < s_gen)))) ∧
    ((∀ q_inv : ℝ, ((4 / 3 : ℝ) * (5 / 2) * 2 / (4 / 5) ^ 3) * (2 * q_inv) * (1 / 10) =
        (125 / 48) * q_inv) ∧
     (∀ Wz Wm w_hi e_lo : ℝ, Wz < w_hi → e_lo < Wm → Wm - Wz < e_lo - w_hi → False)) ∧
    (let s : ℝ := 633 / 500
     let J1 : ℝ := 1 + (3 / 5) / s
     let m1 : ℝ := 5 * J1 / 8
     let up1 : ℝ := (s + 3) / (4 * s)
     let z1 : ℝ := 843 / 1000
     let a1 : ℝ := 1 / (2 : ℝ) ^ 28
     let lam1 : ℝ := (2 : ℝ) ^ 20
     z1 ^ 2 * (3 * z1 ^ 2 - (3 / 2) * J1 * z1) ^ 3 < (6 / 25 : ℝ) ^ 3 ∧
     (241 / 1000 : ℝ) ^ 3 < m1 ^ 5 * (J1 - m1) ^ 3 / 8 ∧
     2 * (z1 - 1) * (z1 - up1) = -19311 / 105500000 ∧
     2 * (z1 - 1) * (z1 - up1) < -1 / 6000 ∧
     (2 / 7 : ℝ) * (10 / 3) ^ 3 / (2 * lam1) < 1 / 24000 ∧
     3 * a1 < 1 / 24000 ∧
     16000 * a1 = 125 / 2097152 ∧
     16000 * a1 < 1 / 1000) ∧
    (let s2 : ℝ := 631 / 500
     let J2 : ℝ := 1 + (3 / 5) / s2
     let m2 : ℝ := 5 * J2 / 8
     let up2 : ℝ := (s2 + 3) / (4 * s2)
     let z2 : ℝ := 8443 / 10000
     let a2 : ℝ := 1 / (2 : ℝ) ^ 38
     let lam2 : ℝ := (2 : ℝ) ^ 28
     z2 ^ 2 * (3 * z2 ^ 2 - (3 / 2) * J2 * z2) ^ 3 < (603 / 2500 : ℝ) ^ 3 ∧
     (151 / 625 : ℝ) ^ 3 < m2 ^ 5 * (J2 - m2) ^ 3 / 8 ∧
     (151 / 625 : ℝ) - 603 / 2500 = 1 / 2500 ∧
     2 * (z2 - 1) * (z2 - up2) < -1 / 650000 ∧
     (2 / 7 : ℝ) * (10 / 3) ^ 3 / (2 * lam2) < 1 / 2600000 ∧
     3 * a2 < 1 / 2600000 ∧
     1700000 * a2 < 1 / 2500) ∧
    (let s0 : ℝ := 63 / 50
     let J0 : ℝ := 1 + (3 / 5) / s0
     let m0 : ℝ := 5 * J0 / 8
     let up0 : ℝ := (s0 + 3) / (4 * s0)
     m0 ^ 5 * (J0 - m0) ^ 3 / 8 < up0 ^ 2 * (3 * up0 ^ 2 - (3 / 2) * J0 * up0) ^ 3) := by
  have hR_dec : ∀ s1 s2 : ℝ, 0 < s1 → s1 < s2 → s2 < 9 / 5 →
      2048 * ((s2 + 3) / (5 * s2 + 3)) ^ 5 * ((9 - 5 * s2) / (5 * s2 + 3)) ^ 3 <
      2048 * ((s1 + 3) / (5 * s1 + 3)) ^ 5 * ((9 - 5 * s1) / (5 * s1 + 3)) ^ 3 := by
    intro s1 s2 hs1 h12s hs2
    have hd1 : (0 : ℝ) < 5 * s1 + 3 := by linarith
    have hd2 : (0 : ℝ) < 5 * s2 + 3 := by linarith
    have ha_lt : (s2 + 3) / (5 * s2 + 3) < (s1 + 3) / (5 * s1 + 3) := by
      rw [div_lt_div_iff₀ hd2 hd1]
      nlinarith
    have hb_lt : (9 - 5 * s2) / (5 * s2 + 3) < (9 - 5 * s1) / (5 * s1 + 3) := by
      rw [div_lt_div_iff₀ hd2 hd1]
      nlinarith
    have ha2_pos : 0 < (s2 + 3) / (5 * s2 + 3) := div_pos (by linarith) hd2
    have hb2_pos : 0 < (9 - 5 * s2) / (5 * s2 + 3) := div_pos (by linarith) hd2
    have ha5 : ((s2 + 3) / (5 * s2 + 3)) ^ 5 < ((s1 + 3) / (5 * s1 + 3)) ^ 5 :=
      pow_lt_pow_left₀ ha_lt ha2_pos.le (by norm_num)
    have hb3 : ((9 - 5 * s2) / (5 * s2 + 3)) ^ 3 < ((9 - 5 * s1) / (5 * s1 + 3)) ^ 3 :=
      pow_lt_pow_left₀ hb_lt hb2_pos.le (by norm_num)
    have hmul := mul_lt_mul'' ha5 hb3 (pow_nonneg ha2_pos.le 5) (pow_nonneg hb2_pos.le 3)
    linarith
  have hR_eq : ∀ s_g : ℝ, 0 < s_g →
      2048 * ((s_g + 3) / (5 * s_g + 3)) ^ 5 * ((9 - 5 * s_g) / (5 * s_g + 3)) ^ 3 =
      2048 * (s_g + 3) ^ 5 * (9 - 5 * s_g) ^ 3 / (5 * s_g + 3) ^ 8 := by
    intro s_g hs_g
    have hd : (5 * s_g + 3 : ℝ) ≠ 0 := by linarith
    field_simp [hd]
  refine ⟨?_, ?_, ⟨hR_dec, ?_⟩, ⟨fun _ => by ring, fun _ _ _ _ h1 h2 h3 => by linarith⟩, by dsimp only; norm_num, by dsimp only; norm_num, by dsimp only; norm_num⟩
  · have hu1_pos : 0 < u1 := by linarith
    have hu2_pos : 0 < u2 := by linarith
    have hv1_pos : 0 < 2 * u1 - J := by linarith
    have hv12 : 2 * u1 - J < 2 * u2 - J := by linarith
    have hu5 : u1 ^ 5 < u2 ^ 5 := pow_lt_pow_left₀ h12 hu1_pos.le (by norm_num)
    have hv3 : (2 * u1 - J) ^ 3 < (2 * u2 - J) ^ 3 := pow_lt_pow_left₀ hv12 hv1_pos.le (by norm_num)
    exact mul_lt_mul'' hu5 hv3 (pow_nonneg hu1_pos.le 5) (pow_nonneg hv1_pos.le 3)
  · intro s_gen hs_gen
    dsimp only
    have hden_pos : (0 : ℝ) < 16777216000 * s_gen ^ 8 := by positivity
    have hlhs : ((s_gen + 3) / (4 * s_gen)) ^ 2 *
        (3 * ((s_gen + 3) / (4 * s_gen)) ^ 2 -
          3 / 2 * (1 + 3 / 5 / s_gen) * ((s_gen + 3) / (4 * s_gen))) ^ 3 =
        27 * (2048 * (s_gen + 3) ^ 5 * (9 - 5 * s_gen) ^ 3) / (16777216000 * s_gen ^ 8) := by
      field_simp [hs_gen.ne']
      ring
    have hrhs : (5 * (1 + 3 / 5 / s_gen) / 8) ^ 5 *
        ((1 + 3 / 5 / s_gen) - 5 * (1 + 3 / 5 / s_gen) / 8) ^ 3 / 8 =
        27 * (5 * s_gen + 3) ^ 8 / (16777216000 * s_gen ^ 8) := by
      field_simp [hs_gen.ne']
      ring
    rw [hlhs, hrhs, div_lt_div_iff_of_pos_right hden_pos]
    constructor <;> intro h <;> linarith
  · intro s0 hs0_lo hs0_hi hs0_eq
    have hd0 : (0 : ℝ) < (5 * s0 + 3) ^ 8 := by positivity
    have hR0_one :
        2048 * ((s0 + 3) / (5 * s0 + 3)) ^ 5 * ((9 - 5 * s0) / (5 * s0 + 3)) ^ 3 = 1 := by
      rw [hR_eq s0 hs0_lo, hs0_eq, div_self hd0.ne']
    have hsign : ∀ s_gen : ℝ, 0 < s_gen → s_gen < 9 / 5 →
        (2048 * (s_gen + 3) ^ 5 * (9 - 5 * s_gen) ^ 3 < (5 * s_gen + 3) ^ 8 ↔ s0 < s_gen) := by
      intro s_gen hg_lo hg_hi
      have hdg : (0 : ℝ) < (5 * s_gen + 3) ^ 8 := by positivity
      have hlt_iff :
          2048 * (s_gen + 3) ^ 5 * (9 - 5 * s_gen) ^ 3 < (5 * s_gen + 3) ^ 8 ↔
          2048 * ((s_gen + 3) / (5 * s_gen + 3)) ^ 5 * ((9 - 5 * s_gen) / (5 * s_gen + 3)) ^ 3 < 1 := by
        rw [hR_eq s_gen hg_lo, div_lt_one hdg]
      rw [hlt_iff]
      constructor
      · intro hlt
        by_contra hnot
        have hnot' : s_gen ≤ s0 := le_of_not_gt hnot
        rcases lt_or_eq_of_le hnot' with hlt0 | heq0
        · have hgt := hR_dec s_gen s0 hg_lo hlt0 hs0_hi
          linarith
        · subst heq0
          linarith
      · intro hgt
        have hlt := hR_dec s0 s_gen hs0_lo hgt hg_hi
        linarith
    refine ⟨⟨?_, ?_⟩, hsign⟩
    · by_contra hle
      have hle' : s0 ≤ 63 / 50 := le_of_not_gt hle
      have h63_gt : (5 * (63 / 50 : ℝ) + 3) ^ 8 <
          2048 * ((63 / 50 : ℝ) + 3) ^ 5 * (9 - 5 * (63 / 50 : ℝ)) ^ 3 := by norm_num
      have h63_imp := (hsign (63 / 50) (by norm_num) (by norm_num)).2
      rcases lt_or_eq_of_le hle' with hlt | heq
      · have hbad := h63_imp hlt
        linarith
      · rw [heq] at hs0_eq
        linarith
    · have h631_lt : 2048 * ((631 / 500 : ℝ) + 3) ^ 5 * (9 - 5 * (631 / 500 : ℝ)) ^ 3 <
          (5 * (631 / 500 : ℝ) + 3) ^ 8 := by norm_num
      exact (hsign (631 / 500) (by norm_num) (by norm_num)).1 h631_lt

/-- Sonic Compatibility Monotonicity, Sharp `s = 9/5` Dichotomy,
Multi-Mach Long-Range Cutoffs, and Exact Polynomial Lift:
1. Sonic compatibility polynomial `C(u) = -2*(u - 5*J/8)^2 + d^2/2 - (2/3)*k*(5*J/2 - 4*u)*(7*u - 4*J)`:
   satisfies `C(J / 2) = d^2 / 2 + (16 * k - 3) * J^2 / 96` and for `0 ≤ k ≤ 3 / 22`, `J > 0`,
   `u ∈ [J / 2, 5 * J / 8]`, `C(J / 2) ≤ C(u)`.
2. Exact factorization at `a = 0`: with `J = 1 + 3 / (5 * s)` and `d = 1 - (s + 3) / (4 * s)`,
   `d^2 / 2 - J^2 / 32 = (5 * s - 9) * (5 * s - 3) / (100 * s^2)`, which is strictly negative on
   `(19 / 15, 9 / 5)` (witness `s = 3 / 2 => C(J / 2) = (98 * k - 9) / 300 < 0` for `k < 9 / 98`)
   and strictly positive for every `s > 9 / 5`.
3. Universal all-collapse long-range cutoffs as functions of `s`: canonical `∀ s ≥ 2`,
   `(Js / 2)^7 / (7 * Cs0) < 41 / 100`; `∀ s ≥ 3`, `< 1 / 20`; `∀ s ≥ 6`, `< 1 / 72`;
   weak Spitzer `∀ s ≥ 6`, `(10 / 3)^5 * ((Js / 2)^7 / (7 * Cs0))^2 < (2 / 7)^2`; and universal
   strict lower floor `∀ s > 9 / 5`, `1 / 224 < (Js / 2)^7 / (7 * Cs0)`.
4. Exact polynomial lift time-change identities (`T = alpha * r^2`, `kappa = r^5`). -/
theorem sonic_dichotomy_long_range_and_polynomial_lift
    (u J d k s alpha r a lam A Q P : ℝ)
    (hJ : 0 < J) (hk_hi : k ≤ 3 / 22)
    (hu_lo : J / 2 ≤ u) (hu_hi : u ≤ 5 * J / 8)
    (hs : 0 < s)
    (h_alpha : alpha ≠ 0) (hr : r ≠ 0) (ha : a ≠ 0) (hlam : lam ≠ 0)
    (hD : (8 * u ^ 2 - 5 * J * u + 2 * (alpha * r ^ 2)) / 3 ≠ 0) :
    (let C := fun x : ℝ =>
       -(2 * (x - 5 * J / 8) ^ 2 - d ^ 2 / 2) - (2 / 3) * k * (5 * J / 2 - 4 * x) * (7 * x - 4 * J)
     C (J / 2) = d ^ 2 / 2 + (16 * k - 3) * J ^ 2 / 96 ∧
     C (J / 2) ≤ C u ∧
     (∀ a_c : ℝ, (43 * a_c ≤ 3 → a_c ≤ 3 / 22) ∧ (67 * a_c ≤ 3 → (5 / 2) * a_c ≤ 3 / 22))) ∧
    (let Js := 1 + (3 / 5) / s
     let ds := 1 - (s + 3) / (4 * s)
     let Cs0 := ds ^ 2 / 2 - Js ^ 2 / 32
     Cs0 = (5 * s - 9) * (5 * s - 3) / (100 * s ^ 2) ∧
     (19 / 15 < s ∧ s < 9 / 5 → Cs0 < 0) ∧
     (9 / 5 < s → 0 < Cs0) ∧
     (∀ s0 : ℝ, 9 / 5 < s0 → s0 ≤ s →
       let Js0 := 1 + (3 / 5) / s0
       let ds0 := 1 - (s0 + 3) / (4 * s0)
       (Js / 2) ^ 7 / (7 * Cs0) ≤ (Js0 / 2) ^ 7 / (7 * (ds0 ^ 2 / 2 - Js0 ^ 2 / 32))) ∧
     (2 ≤ s → (Js / 2) ^ 7 / (7 * Cs0) < 41 / 100) ∧
     (3 ≤ s → (Js / 2) ^ 7 / (7 * Cs0) < 1 / 20) ∧
     (6 ≤ s → (Js / 2) ^ 7 / (7 * Cs0) < 1 / 72 ∧
       (10 / 3 : ℝ) ^ 5 * ((Js / 2) ^ 7 / (7 * Cs0)) ^ 2 < (2 / 7) ^ 2) ∧
     (9 / 5 < s → (1 / 224 : ℝ) < (Js / 2) ^ 7 / (7 * Cs0))) ∧
    (let J32 : ℝ := 1 + (3 / 5) / (3 / 2)
     let d32 : ℝ := 1 - ((3 / 2) + 3) / (4 * (3 / 2))
     d32 ^ 2 / 2 + (16 * k - 3) * J32 ^ 2 / 96 = (98 * k - 9) / 300) ∧
    (let T := alpha * r ^ 2
     let S := u * (J - u)
     let I := S - T
     let D := (8 * u ^ 2 - 5 * J * u + 2 * T) / 3
     let q := 2 * (u - 5 * J / 8) ^ 2 - d ^ 2 / 2
     let tf := 2 * alpha * a * lam ^ 2 * u * r ^ 6 * D
     tf * (u * (q - (1 - a) * Q + (2 / 3) * a * A * (T / u ^ 2) * (2 * I - S)) / (a * r ^ 5 * D)) =
       (if u = 0 then 0 else
        2 * alpha * lam ^ 2 * r * (u ^ 2 * (q - (1 - a) * Q) + (2 / 3) * a * A * T * (2 * I - S))) ∧
     tf * (((1 - a) * Q - q) / (2 * alpha * a * r ^ 6)) = lam ^ 2 * u * D * ((1 - a) * Q - q) ∧
     tf * ((Q - q) / (a * lam ^ 2)) = 2 * alpha * u * r ^ 6 * D * (Q - q) ∧
     tf * P = 2 * alpha * a * lam ^ 2 * u * r ^ 6 * D * P) := by
  refine ⟨?_, ?_, by dsimp only; ring, ?_⟩
  · dsimp only
    refine ⟨by ring, ?_, fun a_c => ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · have hid :
          (-(2 * (u - 5 * J / 8) ^ 2 - d ^ 2 / 2) - (2 / 3) * k * (5 * J / 2 - 4 * u) * (7 * u - 4 * J)) -
          (-(2 * (J / 2 - 5 * J / 8) ^ 2 - d ^ 2 / 2) -
            (2 / 3) * k * (5 * J / 2 - 4 * (J / 2)) * (7 * (J / 2) - 4 * J)) =
          (u - J / 2) * ((3 - 22 * k) * J + (112 * k - 12) * (u - J / 2)) / 6 := by ring
      have hlin : 0 ≤ (3 - 22 * k) * J + (112 * k - 12) * (u - J / 2) := by
        have hcomb : (3 - 22 * k) * J + (112 * k - 12) * (u - J / 2) =
            (1 - 8 * (u - J / 2) / J) * ((3 - 22 * k) * J) +
            (8 * (u - J / 2) / J) * ((3 / 2 - 8 * k) * J) := by
          have hJne : J ≠ 0 := hJ.ne'
          field_simp [hJne]
          ring
        have h1 : 0 ≤ 3 - 22 * k := by linarith
        have h2 : 0 ≤ 3 / 2 - 8 * k := by linarith
        have ht0 : 0 ≤ 8 * (u - J / 2) / J := by positivity
        have ht1 : 8 * (u - J / 2) / J ≤ 1 := by
          rw [div_le_one hJ]
          linarith
        nlinarith
      have hdiff_nn : 0 ≤ (u - J / 2) * ((3 - 22 * k) * J + (112 * k - 12) * (u - J / 2)) / 6 :=
        div_nonneg (mul_nonneg (by linarith) hlin) (by norm_num)
      linarith
  · dsimp only
    have hsne : s ≠ 0 := hs.ne'
    have hfac : (1 - (s + 3) / (4 * s)) ^ 2 / 2 - (1 + 3 / 5 / s) ^ 2 / 32 =
        (5 * s - 9) * (5 * s - 3) / (100 * s ^ 2) := by
      field_simp [hsne]
      ring
    have hmono : ∀ s0 : ℝ, 9 / 5 < s0 → s0 ≤ s →
        let Js0 := 1 + (3 / 5) / s0
        let ds0 := 1 - (s0 + 3) / (4 * s0)
        ((1 + 3 / 5 / s) / 2) ^ 7 / (7 * ((1 - (s + 3) / (4 * s)) ^ 2 / 2 - (1 + 3 / 5 / s) ^ 2 / 32)) ≤
        (Js0 / 2) ^ 7 / (7 * (ds0 ^ 2 / 2 - Js0 ^ 2 / 32)) := by
      intro s0 hs0 hle
      dsimp only
      have hs0_pos : 0 < s0 := by linarith
      have hfac0 : (1 - (s0 + 3) / (4 * s0)) ^ 2 / 2 - (1 + 3 / 5 / s0) ^ 2 / 32 =
          (5 * s0 - 9) * (5 * s0 - 3) / (100 * s0 ^ 2) := by
        field_simp [hs0_pos.ne']
        ring
      have hC0_pos : 0 < (1 - (s0 + 3) / (4 * s0)) ^ 2 / 2 - (1 + 3 / 5 / s0) ^ 2 / 32 := by
        rw [hfac0]
        exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
      have hC_ge : (1 - (s0 + 3) / (4 * s0)) ^ 2 / 2 - (1 + 3 / 5 / s0) ^ 2 / 32 ≤
          (1 - (s + 3) / (4 * s)) ^ 2 / 2 - (1 + 3 / 5 / s) ^ 2 / 32 := by
        rw [hfac, hfac0]
        have hdiff : (5 * s - 9) * (5 * s - 3) / (100 * s ^ 2) -
            (5 * s0 - 9) * (5 * s0 - 3) / (100 * s0 ^ 2) =
            3 * (s - s0) * ((10 * s0 - 9) * s + (10 * s - 9) * s0) / (100 * s ^ 2 * s0 ^ 2) := by
          field_simp [hsne, hs0_pos.ne']
          ring
        have hnn : 0 ≤ 3 * (s - s0) * ((10 * s0 - 9) * s + (10 * s - 9) * s0) /
            (100 * s ^ 2 * s0 ^ 2) := by
          have h1 : 0 ≤ s - s0 := by linarith
          have h2 : 0 ≤ (10 * s0 - 9) * s + (10 * s - 9) * s0 := by nlinarith
          positivity
        linarith
      have hJ_pos : 0 ≤ (1 + 3 / 5 / s) / 2 := by positivity
      have hJ_le : (1 + 3 / 5 / s) / 2 ≤ (1 + 3 / 5 / s0) / 2 := by
        have hinv : (3 / 5 : ℝ) / s ≤ (3 / 5) / s0 :=
          div_le_div_of_nonneg_left (by norm_num) hs0_pos hle
        linarith
      have hJ7 : ((1 + 3 / 5 / s) / 2) ^ 7 ≤ ((1 + 3 / 5 / s0) / 2) ^ 7 :=
        pow_le_pow_left₀ hJ_pos hJ_le 7
      have hC_pos : 0 < (1 - (s + 3) / (4 * s)) ^ 2 / 2 - (1 + 3 / 5 / s) ^ 2 / 32 :=
        lt_of_lt_of_le hC0_pos hC_ge
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hJ7 (show 0 ≤ 7 * ((1 - (s0 + 3) / (4 * s0)) ^ 2 / 2 - (1 + 3 / 5 / s0) ^ 2 / 32) by positivity)
      have h2 := mul_le_mul_of_nonneg_left
        (show 7 * ((1 - (s0 + 3) / (4 * s0)) ^ 2 / 2 - (1 + 3 / 5 / s0) ^ 2 / 32) ≤
          7 * ((1 - (s + 3) / (4 * s)) ^ 2 / 2 - (1 + 3 / 5 / s) ^ 2 / 32) by linarith)
        (show 0 ≤ ((1 + 3 / 5 / s0) / 2) ^ 7 by positivity)
      linarith
    refine ⟨hfac, ?_, ?_, hmono, ?_, ?_, ?_, ?_⟩
    · intro ⟨hlo, hhi⟩
      rw [hfac]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by positivity)
    · intro hhi
      rw [hfac]
      exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    · intro hs2
      have hm := hmono 2 (by norm_num) hs2
      have hnum : ((1 + (3 / 5 : ℝ) / 2) / 2) ^ 7 /
          (7 * ((1 - ((2 : ℝ) + 3) / (4 * 2)) ^ 2 / 2 - (1 + (3 / 5 : ℝ) / 2) ^ 2 / 32)) <
          41 / 100 := by norm_num
      exact lt_of_le_of_lt hm hnum
    · intro hs3
      have hm := hmono 3 (by norm_num) hs3
      have hnum : ((1 + (3 / 5 : ℝ) / 3) / 2) ^ 7 /
          (7 * ((1 - ((3 : ℝ) + 3) / (4 * 3)) ^ 2 / 2 - (1 + (3 / 5 : ℝ) / 3) ^ 2 / 32)) <
          1 / 20 := by norm_num
      exact lt_of_le_of_lt hm hnum
    · intro hs6
      have hm := hmono 6 (by norm_num) hs6
      have hCs_pos : 0 < (1 - (s + 3) / (4 * s)) ^ 2 / 2 - (1 + 3 / 5 / s) ^ 2 / 32 := by
        rw [hfac]
        exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
      have hval_nonneg : 0 ≤ ((1 + 3 / 5 / s) / 2) ^ 7 /
          (7 * ((1 - (s + 3) / (4 * s)) ^ 2 / 2 - (1 + 3 / 5 / s) ^ 2 / 32)) := by positivity
      have hcan6 : ((1 + (3 / 5 : ℝ) / 6) / 2) ^ 7 /
          (7 * ((1 - ((6 : ℝ) + 3) / (4 * 6)) ^ 2 / 2 - (1 + (3 / 5 : ℝ) / 6) ^ 2 / 32)) <
          1 / 72 := by norm_num
      have hweak6 : (10 / 3 : ℝ) ^ 5 * (((1 + (3 / 5 : ℝ) / 6) / 2) ^ 7 /
          (7 * ((1 - ((6 : ℝ) + 3) / (4 * 6)) ^ 2 / 2 - (1 + (3 / 5 : ℝ) / 6) ^ 2 / 32))) ^ 2 <
          (2 / 7) ^ 2 := by norm_num
      have hsq : (((1 + 3 / 5 / s) / 2) ^ 7 /
          (7 * ((1 - (s + 3) / (4 * s)) ^ 2 / 2 - (1 + 3 / 5 / s) ^ 2 / 32))) ^ 2 ≤
          (((1 + (3 / 5 : ℝ) / 6) / 2) ^ 7 /
          (7 * ((1 - ((6 : ℝ) + 3) / (4 * 6)) ^ 2 / 2 - (1 + (3 / 5 : ℝ) / 6) ^ 2 / 32))) ^ 2 :=
        pow_le_pow_left₀ hval_nonneg hm 2
      refine ⟨lt_of_le_of_lt hm hcan6, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (10 / 3 : ℝ) ^ 5)
      exact lt_of_le_of_lt hmul hweak6
    · intro hs95
      have hCs_pos : 0 < (1 - (s + 3) / (4 * s)) ^ 2 / 2 - (1 + 3 / 5 / s) ^ 2 / 32 := by
        rw [hfac]
        exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
      have hCs_lt : (1 - (s + 3) / (4 * s)) ^ 2 / 2 - (1 + 3 / 5 / s) ^ 2 / 32 < 1 / 4 := by
        rw [hfac]
        rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 100 * s ^ 2) (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      have hJ_gt : (1 / 2 : ℝ) < (1 + 3 / 5 / s) / 2 := by
        have hpos : (0 : ℝ) < (3 / 5 : ℝ) / s := by positivity
        linarith
      have hJ7_gt : (1 / 2 : ℝ) ^ 7 < ((1 + 3 / 5 / s) / 2) ^ 7 :=
        pow_lt_pow_left₀ hJ_gt (by norm_num) (by norm_num)
      have hstep1 : (1 / 224 : ℝ) = (1 / 2 : ℝ) ^ 7 / (7 * (1 / 4)) := by norm_num
      rw [hstep1]
      have hstep2 : (1 / 2 : ℝ) ^ 7 / (7 * (1 / 4)) <
          ((1 + 3 / 5 / s) / 2) ^ 7 / (7 * (1 / 4)) :=
        div_lt_div_of_pos_right hJ7_gt (by norm_num)
      have hstep3 : ((1 + 3 / 5 / s) / 2) ^ 7 / (7 * (1 / 4)) <
          ((1 + 3 / 5 / s) / 2) ^ 7 /
          (7 * ((1 - (s + 3) / (4 * s)) ^ 2 / 2 - (1 + 3 / 5 / s) ^ 2 / 32)) :=
        div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
      exact lt_trans hstep2 hstep3
  · dsimp only
    set Dval := (8 * u ^ 2 - 5 * J * u + 2 * (alpha * r ^ 2)) / 3
    refine ⟨?_, ?_, ?_, rfl⟩
    · split_ifs with hu0
      · simp [hu0]
      · have hden : a * r ^ 5 * Dval ≠ 0 := mul_ne_zero (mul_ne_zero ha (pow_ne_zero 5 hr)) hD
        have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
        apply mul_right_cancel₀ hden
        rw [mul_assoc, div_mul_cancel₀ _ hden]
        have hTu2 : alpha * r ^ 2 / u ^ 2 * u ^ 2 = alpha * r ^ 2 := div_mul_cancel₀ _ hu2
        have hcalc : u ^ 2 * (2 * (u - 5 * J / 8) ^ 2 - d ^ 2 / 2 - (1 - a) * Q +
            2 / 3 * a * A * (alpha * r ^ 2 / u ^ 2) * (2 * (u * (J - u) - alpha * r ^ 2) - u * (J - u))) =
            u ^ 2 * (2 * (u - 5 * J / 8) ^ 2 - d ^ 2 / 2 - (1 - a) * Q) +
            2 / 3 * a * A * (alpha * r ^ 2) * (2 * (u * (J - u) - alpha * r ^ 2) - u * (J - u)) := by
          calc
            u ^ 2 * (2 * (u - 5 * J / 8) ^ 2 - d ^ 2 / 2 - (1 - a) * Q +
                2 / 3 * a * A * (alpha * r ^ 2 / u ^ 2) * (2 * (u * (J - u) - alpha * r ^ 2) - u * (J - u)))
                = u ^ 2 * (2 * (u - 5 * J / 8) ^ 2 - d ^ 2 / 2 - (1 - a) * Q) +
                  2 / 3 * a * A * (alpha * r ^ 2 / u ^ 2 * u ^ 2) *
                    (2 * (u * (J - u) - alpha * r ^ 2) - u * (J - u)) := by ring
            _ = _ := by rw [hTu2]
        calc
          2 * alpha * a * lam ^ 2 * u * r ^ 6 * Dval *
              (u * (2 * (u - 5 * J / 8) ^ 2 - d ^ 2 / 2 - (1 - a) * Q +
                2 / 3 * a * A * (alpha * r ^ 2 / u ^ 2) *
                  (2 * (u * (J - u) - alpha * r ^ 2) - u * (J - u))))
              = (2 * alpha * lam ^ 2 * r * (a * r ^ 5 * Dval)) *
                (u ^ 2 * (2 * (u - 5 * J / 8) ^ 2 - d ^ 2 / 2 - (1 - a) * Q +
                  2 / 3 * a * A * (alpha * r ^ 2 / u ^ 2) *
                    (2 * (u * (J - u) - alpha * r ^ 2) - u * (J - u)))) := by ring
          _ = 2 * alpha * lam ^ 2 * r *
                (u ^ 2 * (2 * (u - 5 * J / 8) ^ 2 - d ^ 2 / 2 - (1 - a) * Q) +
                  2 / 3 * a * A * (alpha * r ^ 2) *
                    (2 * (u * (J - u) - alpha * r ^ 2) - u * (J - u))) *
                (a * r ^ 5 * Dval) := by rw [hcalc]; ring
    · have hden : 2 * alpha * a * r ^ 6 ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h_alpha) ha) (pow_ne_zero 6 hr)
      apply mul_right_cancel₀ hden
      rw [mul_assoc, div_mul_cancel₀ _ hden]
      ring
    · have hden : a * lam ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hlam)
      apply mul_right_cancel₀ hden
      rw [mul_assoc, div_mul_cancel₀ _ hden]
      ring

/-! ## Section 2: & (Signed Transfers, Block DP, No-Slip Pareto) -/

private lemma cubic_sum_bound_triple (a b c M : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (hM : (1 / 2 : ℝ) ≤ M) (haM : a ≤ M) (hbM : b ≤ M) (hcM : c ≤ M) :
    a ^ 3 + b ^ 3 + c ^ 3 ≤ M ^ 3 + (1 - M) ^ 3 := by
  have hsym : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 →
      x ≤ M → y ≤ M → z ≤ M → z ≤ y → y ≤ x →
      x ^ 3 + y ^ 3 + z ^ 3 ≤ M ^ 3 + (1 - M) ^ 3 := by
    intro x y z hx hy hz hxyz hxM _ _ hzy hyx
    by_cases hbig : 1 - M ≤ x
    · have h1 : x ^ 3 + y ^ 3 + z ^ 3 ≤ x ^ 3 + (y + z) ^ 3 := by
        have : (y + z) ^ 3 - (y ^ 3 + z ^ 3) = 3 * y * z * (y + z) := by ring
        have : 0 ≤ 3 * y * z * (y + z) := by positivity
        linarith
      have hyz : y + z = 1 - x := by linarith
      rw [hyz] at h1
      have h2 : M ^ 3 + (1 - M) ^ 3 - (x ^ 3 + (1 - x) ^ 3) =
          3 * (M - x) * (x + M - 1) := by ring
      have hnn : 0 ≤ 3 * (M - x) * (x + M - 1) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
      linarith
    · push Not at hbig
      have hy2 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy hyx 2
      have hz2 : z ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hz (le_trans hzy hyx) 2
      have h1 : y ^ 3 ≤ x ^ 2 * y := by
        have := mul_le_mul_of_nonneg_right hy2 hy; linarith
      have h2 : z ^ 3 ≤ x ^ 2 * z := by
        have := mul_le_mul_of_nonneg_right hz2 hz; linarith
      have hle : x ^ 3 + y ^ 3 + z ^ 3 ≤ x ^ 2 * (x + y + z) := by linarith
      rw [hxyz, mul_one] at hle
      have hx_sq : x ^ 2 ≤ (1 - M) ^ 2 := pow_le_pow_left₀ hx hbig.le 2
      have hM1 : M ^ 3 + (1 - M) ^ 3 - (1 - M) ^ 2 = M * (2 * M - 1) := by ring
      have hnn : 0 ≤ M * (2 * M - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · have := hsym c b a hc hb ha (by linarith) hcM hbM haM hab hbc; linarith
    · rcases le_total a c with hac | hca
      · have := hsym b c a hb hc ha (by linarith) hbM hcM haM hac hcb; linarith
      · have := hsym b a c hb ha hc (by linarith) hbM haM hcM hca hab; linarith
  · rcases le_total a c with hac | hca
    · have := hsym c a b hc ha hb (by linarith) hcM haM hbM hba hac; linarith
    · rcases le_total b c with hbc | hcb
      · have := hsym a c b ha hc hb (by linarith) haM hcM hbM hbc hca; linarith
      · have := hsym a b c ha hb hc hsum haM hbM hcM hcb hba; linarith

/-- Signed Stretched Transfer Variance Identities, Adjacent-Ratio Sharpness,
3-Cell Universal Lower Bound, Deterministic-vs-DP Separation, Isolated-Cell Floor, and Volume
Transfer Moments:
1. Pair `(h0, h1)`: `12 * S_B = L^3 - Q`, `12 * T_B = L^3 + 2 * Q`, and `T_B / S_B = h0 / h1 + h1 / h0`.
2. Triple `(h0, h1, h2)` with adjacent ratio `≤ rho` (`rho ≥ 1`): `max w_k ≤ rho / (rho + 1)`
   yields `(L^3 + 2 * Q) / (L^3 - Q) ≤ rho + 1 / rho`.
3. Universal 3-cell lower bound on `(eps, 1, eps)`: for any linear-consistent transfer `I` mapping
   the mean-zero cell centers `c = (-(1 + eps) / 2, 0, (1 + eps) / 2)` to the nodal grid
   `x = (-(1 + eps) / 2, -1 / 2, 1 / 2, (1 + eps) / 2)`, the squared `H → W` operator norm satisfies
   `‖x‖_W^2 / ‖c‖_H^2 = 1 / 2 + 1 / (2 * eps * (1 + eps)) > 1 / (2 * eps * (1 + eps))`.
4. deterministic-vs-DP separation on `[1, 1, 1, R, R, R]`: deterministic pair partition
   `([1, 1], [1, R], [R, R])` has block costs `(2, R + 1 / R, 2)` and maximum `R + 1 / R`, while
   the admissible `{2, 3}`-DP triple/triple partition `([1, 1, 1], [R, R, R])` has both block costs
   equal to `11 / 8`, so its maximum `11 / 8` (hence the DP optimum) is strictly below `R + 1 / R`
   for every `R > 0`.
5. isolated-cell global floor: for any complement sum `Q_rem` satisfying
   `0 ≤ Q_rem < (R + S)^3 - R^3` (automatic whenever positive complement widths sum to `S`, since
   `Q_rem ≤ S^3 < (R + S)^3 - R^3`),
   `((R + S)^3 + 2 * (R^3 + Q_rem)) / ((R + S)^3 - (R^3 + Q_rem)) ≥ ((R + S)^3 + 2 * R^3) / ((R + S)^3 - R^3)`.
6. Exact volume-transfer interior moments `M_1` and `M_2` on four widths `(p, l, r, s)`. -/
theorem block_variance_ratio_and_dp_separation
    (h0 h1 h2 rho eps R S Q_rem p l r s x0 : ℝ)
    (hh0 : 0 < h0) (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hrho : 1 ≤ rho)
    (h01 : h0 ≤ rho * h1) (h10 : h1 ≤ rho * h0)
    (h12 : h1 ≤ rho * h2) (h21 : h2 ≤ rho * h1)
    (heps : 0 < eps) (hR : 0 < R) (hS : 0 < S)
    (hQ0 : 0 ≤ Q_rem) (hQlt : Q_rem < (R + S) ^ 3 - R ^ 3)
    (hp : 0 < p) (hl : 0 < l) (hr : 0 < r) (hs : 0 < s) :
    (let L := h0 + h1
     let Q := h0 ^ 3 + h1 ^ 3
     let m := L / 2
     let c0 := h0 / 2
     let c1 := h0 + h1 / 2
     12 * (h0 * (c0 - m) ^ 2 + h1 * (c1 - m) ^ 2) = L ^ 3 - Q ∧
     12 * ((h0 / 2) * (0 - m) ^ 2 + ((h0 + h1) / 2) * (h0 - m) ^ 2 + (h1 / 2) * (L - m) ^ 2) =
       L ^ 3 + 2 * Q ∧
     (L ^ 3 + 2 * Q) / (L ^ 3 - Q) = h0 / h1 + h1 / h0 ∧
     h0 / h1 + h1 / h0 ≤ rho + 1 / rho) ∧
    (let L3 := h0 + h1 + h2
     let Q3 := h0 ^ 3 + h1 ^ 3 + h2 ^ 3
     (L3 ^ 3 + 2 * Q3) / (L3 ^ 3 - Q3) ≤ rho + 1 / rho) ∧
    (let normW_sq := (eps / 2) * (-(1 + eps) / 2) ^ 2 + ((1 + eps) / 2) * (-1 / 2 : ℝ) ^ 2 +
       ((1 + eps) / 2) * (1 / 2 : ℝ) ^ 2 + (eps / 2) * ((1 + eps) / 2) ^ 2
     let normH_sq := eps * (-(1 + eps) / 2) ^ 2 + 1 * (0 : ℝ) ^ 2 + eps * ((1 + eps) / 2) ^ 2
     normW_sq / normH_sq = 1 / 2 + 1 / (2 * eps * (1 + eps)) ∧
     1 / (2 * eps * (1 + eps)) < normW_sq / normH_sq) ∧
    (let c_pair11 := ((1 + 1 : ℝ) ^ 3 + 2 * (1 ^ 3 + 1 ^ 3)) / ((1 + 1) ^ 3 - (1 ^ 3 + 1 ^ 3))
     let c_pair1R := ((1 + R) ^ 3 + 2 * (1 ^ 3 + R ^ 3)) / ((1 + R) ^ 3 - (1 ^ 3 + R ^ 3))
     let c_pairRR := ((R + R) ^ 3 + 2 * (R ^ 3 + R ^ 3)) / ((R + R) ^ 3 - (R ^ 3 + R ^ 3))
     let c_tri111 := ((1 + 1 + 1 : ℝ) ^ 3 + 2 * (1 ^ 3 + 1 ^ 3 + 1 ^ 3)) /
       ((1 + 1 + 1) ^ 3 - (1 ^ 3 + 1 ^ 3 + 1 ^ 3))
     let c_triRRR := ((3 * R) ^ 3 + 2 * (3 * R ^ 3)) / ((3 * R) ^ 3 - (3 * R ^ 3))
     let det_max := max (max c_pair11 c_pair1R) c_pairRR
     let dp_tri_max := max c_tri111 c_triRRR
     c_pair1R = R + 1 / R ∧
     det_max = R + 1 / R ∧
     dp_tri_max = 11 / 8 ∧
     dp_tri_max < det_max) ∧
    (((R + S) ^ 3 + 2 * R ^ 3) / ((R + S) ^ 3 - R ^ 3) ≤
      ((R + S) ^ 3 + 2 * (R ^ 3 + Q_rem)) / ((R + S) ^ 3 - (R ^ 3 + Q_rem))) ∧
    (let xm := x0 - l
     let xp := x0 + r
     let cm1 := xm - p / 2
     let c0v := xm + l / 2
     let c1v := x0 + r / 2
     let c2v := xp + s / 2
     let vL := (p * cm1 + l * c0v) / (p + l)
     let vR := (r * c1v + s * c2v) / (r + s)
     let vL2 := (p * cm1 ^ 2 + l * c0v ^ 2) / (p + l)
     let vR2 := (r * c1v ^ 2 + s * c2v ^ 2) / (r + s)
     let M1 := (p + l + r + s) / (2 * (l + r))
     let M2 := (r ^ 2 + 3 * r * s + s ^ 2 - l ^ 2 - 3 * l * p - p ^ 2) / (4 * (l + r))
     (vR - vL) / (l + r) = M1 ∧
     (vR2 - vL2) / (l + r) = 2 * x0 * M1 + M2) := by
  have hrho_pos : 0 < rho := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    have hden_pos : 0 < (h0 + h1) ^ 3 - (h0 ^ 3 + h1 ^ 3) := by
      have hid : (h0 + h1) ^ 3 - (h0 ^ 3 + h1 ^ 3) = 3 * h0 * h1 * (h0 + h1) := by ring
      rw [hid]; positivity
    refine ⟨by ring, by ring, ?_, ?_⟩
    · field_simp [hden_pos.ne', hh0.ne', hh1.ne']
      ring
    · have hid : (rho + 1 / rho) - (h0 / h1 + h1 / h0) =
          (rho * h1 - h0) * (rho * h0 - h1) / (rho * h0 * h1) := by
        field_simp [hrho_pos.ne', hh0.ne', hh1.ne']
        ring
      have hnn : 0 ≤ (rho * h1 - h0) * (rho * h0 - h1) / (rho * h0 * h1) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
  · dsimp only
    set L3 := h0 + h1 + h2
    set Q3 := h0 ^ 3 + h1 ^ 3 + h2 ^ 3
    have hL3 : 0 < L3 := by dsimp [L3]; linarith
    have hden3 : 0 < L3 ^ 3 - Q3 := by
      have hid : L3 ^ 3 - Q3 = 3 * (h0 + h1) * (h1 + h2) * (h2 + h0) := by dsimp [L3, Q3]; ring
      rw [hid]; positivity
    have hq_bound : (rho + 1) ^ 3 * Q3 ≤ (rho ^ 3 + 1) * L3 ^ 3 := by
      -- Every normalized weight w_i = h_i / L3 obeys w_i ≤ rho / (rho + 1):
      have hw0 : (rho + 1) * h0 ≤ rho * L3 := by dsimp [L3]; nlinarith
      have hw1 : (rho + 1) * h1 ≤ rho * L3 := by dsimp [L3]; nlinarith
      have hw2 : (rho + 1) * h2 ≤ rho * L3 := by dsimp [L3]; nlinarith
      -- Since M := rho/(rho+1) ≥ 1/2, for any x, y, z ≥ 0 with x+y+z=1 and max ≤ M,
      -- M^3 + (1-M)^3 - (x^3+y^3+z^3) = 3*(M-x)*(M-y)*(...) ≥ 0; prove via case split on max!
      have hinst := cubic_sum_bound_triple (h0 / L3) (h1 / L3) (h2 / L3) (rho / (rho + 1))
        (by positivity) (by positivity) (by positivity)
        (by field_simp [hL3.ne']; dsimp [L3])
        (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith)
        (by rw [div_le_div_iff₀ hL3 (by positivity)]; linarith)
        (by rw [div_le_div_iff₀ hL3 (by positivity)]; linarith)
        (by rw [div_le_div_iff₀ hL3 (by positivity)]; linarith)
      have hscale : (L3 * (rho + 1)) ^ 3 > 0 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hinst hscale.le
      have hlhs : ((h0 / L3) ^ 3 + (h1 / L3) ^ 3 + (h2 / L3) ^ 3) * (L3 * (rho + 1)) ^ 3 =
          (rho + 1) ^ 3 * Q3 := by
        dsimp [Q3]; field_simp [hL3.ne']
      have hrhs : ((rho / (rho + 1)) ^ 3 + (1 - rho / (rho + 1)) ^ 3) * (L3 * (rho + 1)) ^ 3 =
          (rho ^ 3 + 1) * L3 ^ 3 := by
        have h1 : 1 - rho / (rho + 1) = 1 / (rho + 1) := by field_simp [(by linarith : rho + 1 ≠ 0)]; ring
        rw [h1]
        field_simp [(by linarith : rho + 1 ≠ 0)]
      linarith
    have hrhs_id : rho + 1 / rho = ((rho + 1) ^ 3 + 2 * (rho ^ 3 + 1)) / ((rho + 1) ^ 3 - (rho ^ 3 + 1)) := by
      have hd : (rho + 1) ^ 3 - (rho ^ 3 + 1) = 3 * rho * (rho + 1) := by ring
      rw [hd]
      field_simp [hrho_pos.ne', (by linarith : rho + 1 ≠ 0)]
      ring
    rw [hrhs_id, div_le_div_iff₀ hden3 (by nlinarith)]
    have hdiff : ((rho + 1) ^ 3 + 2 * (rho ^ 3 + 1)) * (L3 ^ 3 - Q3) -
        (L3 ^ 3 + 2 * Q3) * ((rho + 1) ^ 3 - (rho ^ 3 + 1)) =
        3 * ((rho ^ 3 + 1) * L3 ^ 3 - (rho + 1) ^ 3 * Q3) := by ring
    linarith
  · dsimp only
    have h1pe : (1 + eps : ℝ) ≠ 0 := by linarith
    have hid :
        ((eps / 2) * (-(1 + eps) / 2) ^ 2 + ((1 + eps) / 2) * (-1 / 2 : ℝ) ^ 2 +
          ((1 + eps) / 2) * (1 / 2 : ℝ) ^ 2 + (eps / 2) * ((1 + eps) / 2) ^ 2) /
        (eps * (-(1 + eps) / 2) ^ 2 + 1 * (0 : ℝ) ^ 2 + eps * ((1 + eps) / 2) ^ 2) =
        1 / 2 + 1 / (2 * eps * (1 + eps)) := by
      field_simp [heps.ne', h1pe]
      ring
    exact ⟨hid, by linarith⟩
  · dsimp only
    have h11 : ((1 + 1 : ℝ) ^ 3 + 2 * (1 ^ 3 + 1 ^ 3)) / ((1 + 1) ^ 3 - (1 ^ 3 + 1 ^ 3)) = 2 := by
      norm_num
    have hRR : ((R + R) ^ 3 + 2 * (R ^ 3 + R ^ 3)) / ((R + R) ^ 3 - (R ^ 3 + R ^ 3)) = 2 := by
      have hd : (R + R) ^ 3 - (R ^ 3 + R ^ 3) = 6 * R ^ 3 := by ring
      rw [hd]
      field_simp [hR.ne']
      ring
    have h1R : ((1 + R) ^ 3 + 2 * (1 ^ 3 + R ^ 3)) / ((1 + R) ^ 3 - (1 ^ 3 + R ^ 3)) = R + 1 / R := by
      have hd : (1 + R) ^ 3 - (1 ^ 3 + R ^ 3) = 3 * R * (1 + R) := by ring
      rw [hd]
      field_simp [hR.ne', (by linarith : 1 + R ≠ 0)]
      ring
    have ht1 : ((1 + 1 + 1 : ℝ) ^ 3 + 2 * (1 ^ 3 + 1 ^ 3 + 1 ^ 3)) /
        ((1 + 1 + 1) ^ 3 - (1 ^ 3 + 1 ^ 3 + 1 ^ 3)) = 11 / 8 := by norm_num
    have htR : ((3 * R) ^ 3 + 2 * (3 * R ^ 3)) / ((3 * R) ^ 3 - (3 * R ^ 3)) = 11 / 8 := by
      have hd : (3 * R) ^ 3 - 3 * R ^ 3 = 24 * R ^ 3 := by ring
      rw [hd]
      field_simp [hR.ne']
      ring
    have hamgm : 2 ≤ R + 1 / R := by
      have hdiff : R + 1 / R - 2 = (R - 1) ^ 2 / R := by field_simp [hR.ne']; ring
      have hnn : 0 ≤ (R - 1) ^ 2 / R := div_nonneg (sq_nonneg _) hR.le
      linarith
    rw [h11, hRR, h1R, ht1, htR, max_eq_right hamgm, max_eq_left hamgm, max_self]
    exact ⟨rfl, rfl, rfl, by linarith⟩
  · have hden1 : 0 < (R + S) ^ 3 - R ^ 3 := by
      have hid : (R + S) ^ 3 - R ^ 3 = S * (3 * R ^ 2 + 3 * R * S + S ^ 2) := by ring
      rw [hid]; positivity
    have hden2 : 0 < (R + S) ^ 3 - (R ^ 3 + Q_rem) := by linarith
    rw [div_le_div_iff₀ hden1 hden2]
    have hdiff : ((R + S) ^ 3 + 2 * (R ^ 3 + Q_rem)) * ((R + S) ^ 3 - R ^ 3) -
        ((R + S) ^ 3 + 2 * R ^ 3) * ((R + S) ^ 3 - (R ^ 3 + Q_rem)) =
        3 * (R + S) ^ 3 * Q_rem := by ring
    have hnn : 0 ≤ 3 * (R + S) ^ 3 * Q_rem := by positivity
    linarith
  · dsimp only
    constructor
    · field_simp [(by linarith : p + l ≠ 0), (by linarith : r + s ≠ 0), (by linarith : l + r ≠ 0)]
      ring
    · field_simp [(by linarith : p + l ≠ 0), (by linarith : r + s ≠ 0), (by linarith : l + r ≠ 0)]
      ring

/-- Stretched SBP Narrow-Minus-Wide Factorization, Strong No-Slip MAC Corner
Obstruction, Universal Symmetric-Weight Pareto Identity, Exact Telescoping Law `K_a(x^2) = -A_narrow M`,
Global Smooth-Envelope Rescue, and Cubic Grading Cliff:
1. Exact 3-cell 2/1 stretched SBP narrow-minus-wide variance identity `A_narrow - D^T W D = J^T diag(r) J`.
2. strong-no-slip MAC corner upper bound `3 * eps / (2 * (eps + H) * (1 - eps^3)) < 2 * h` for
   `eps = h^2`, `H = h`, `0 < h ≤ 1 / 8`.
3. universal weight-free symmetric Pareto identity: for EVERY positive `sigma`,
   `Res_0(eps, H) / R_corner(H, eps) = H^3 * (H + eps) * (1 - H^3 / 8) / (3 * eps^2)`, saturated
   identically by the `sigma = (H + eps)^3 / 32` (`3 / 16` vs `1 / 16`).
4. exact 4-cell telescoping identity `K_a(x^2) = -A_narrow M` (`M_i = sigma_i * (h_{i-1} + h_i)`).
5. global smooth-envelope `M_i = alpha * hmax^2 * x_i^2 * (1 - x_i)^2`: coarse-first corner
   coercivity `R_corner(H, eps) ≥ 3 * alpha * (1 - H)^2` (when `eps ≤ H = hmax < 1`), fine-first
   endpoint quadratic residual `Res_0(eps, H) = 2 * alpha * hmax^2 * (1 - eps)^2`, and exact
   cubic node-2 blowup witnesses at `m = 8` (`< -6`) and `m = 16` (`< -14`) on `(h, h^3, h^3, ...)`. -/
theorem narrow_wide_mac_corner_pareto_and_envelope
    (h0 h1 h2 h3 p0 p1 p2 p3 H eps sigma h M1 M2 M3 alpha : ℝ)
    (hh0 : 0 < h0) (hh1 : 0 < h1) (hh2 : 0 < h2) (hh3 : 0 < h3)
    (hH : 0 < H) (hH1 : H < 1) (heps : 0 < eps) (hepsH : eps ≤ H)
    (hsig : 0 < sigma) (hh : 0 < h) (hh8 : h ≤ 1 / 8) (halpha : 0 < alpha) :
    (let a0 := (p1 - p0) / h0
     let a1 := (p2 - p1) / h1
     let a2 := (p3 - p2) / h2
     let d1 := (h0 * a0 + h1 * a1) / (h0 + h1)
     let d2 := (h1 * a1 + h2 * a2) / (h1 + h2)
     (h0 * a0 ^ 2 + h1 * a1 ^ 2 + h2 * a2 ^ 2) -
       ((h0 / 2) * a0 ^ 2 + ((h0 + h1) / 2) * d1 ^ 2 + ((h1 + h2) / 2) * d2 ^ 2 + (h2 / 2) * a2 ^ 2) =
       (h0 * h1 / (2 * (h0 + h1))) * (a1 - a0) ^ 2 +
       (h1 * h2 / (2 * (h1 + h2))) * (a2 - a1) ^ 2) ∧
    (3 * h ^ 2 / (2 * (h ^ 2 + h) * (1 - h ^ 6)) < 2 * h) ∧
    (let Rc := 6 * sigma / (H ^ 3 * (1 - H ^ 3 / 8))
     let Res0 := 2 * sigma * (eps + H) / eps ^ 2
     let sig_rq := (H + eps) ^ 3 / 32
     Res0 / Rc = H ^ 3 * (H + eps) * (1 - H ^ 3 / 8) / (3 * eps ^ 2) ∧
     3 / 16 ≤ 6 * sig_rq / (H ^ 3 * (1 - H ^ 3 / 8)) ∧
     2 * sig_rq * (eps + H) / eps ^ 2 = (H + eps) ^ 4 / (16 * eps ^ 2)) ∧
    (let x0 : ℝ := 0
     let x1 : ℝ := h0
     let x2 : ℝ := h0 + h1
     let x3 : ℝ := h0 + h1 + h2
     let x4 : ℝ := h0 + h1 + h2 + h3
     let s0 := (x1 ^ 2 - x0 ^ 2) / h0
     let s1 := (x2 ^ 2 - x1 ^ 2) / h1
     let s2 := (x3 ^ 2 - x2 ^ 2) / h2
     let s3 := (x4 ^ 2 - x3 ^ 2) / h3
     let j1 := s1 - s0
     let j2 := s2 - s1
     let j3 := s3 - s2
     let sg1 := M1 / (h0 + h1)
     let sg2 := M2 / (h1 + h2)
     let sg3 := M3 / (h2 + h3)
     sg1 * j1 / h0 = M1 / h0 ∧
     (-(sg1 * j1 * (1 / h0 + 1 / h1)) + sg2 * j2 / h1) = (0 - M1) / h0 + (M2 - M1) / h1 ∧
     (sg1 * j1 / h1 - sg2 * j2 * (1 / h1 + 1 / h2) + sg3 * j3 / h2) = (M1 - M2) / h1 + (M3 - M2) / h2 ∧
     (sg2 * j2 / h2 - sg3 * j3 * (1 / h2 + 1 / h3)) = (M2 - M3) / h2 + (0 - M3) / h3 ∧
     sg3 * j3 / h3 = M3 / h3) ∧
    (let sig_c := alpha * H ^ 2 * H ^ 2 * (1 - H) ^ 2 / (H + eps)
     let sig_f := alpha * H ^ 2 * eps ^ 2 * (1 - eps) ^ 2 / (eps + H)
     3 * alpha * (1 - H) ^ 2 ≤ 6 * sig_c / (H ^ 3 * (1 - H ^ 3 / 8)) ∧
     2 * sig_f * (eps + H) / eps ^ 2 = 2 * alpha * H ^ 2 * (1 - eps) ^ 2) ∧
    (let cubicRes := fun m : ℝ =>
       let hm := 1 / m
       let em := hm ^ 3
       let x1 := hm
       let x2 := hm + em
       let x3 := hm + 2 * em
       let x4 := hm + 3 * em
       let m1 := hm ^ 2 * x1 ^ 2 * (1 - x1) ^ 2
       let m2 := hm ^ 2 * x2 ^ 2 * (1 - x2) ^ 2
       let m3 := hm ^ 2 * x3 ^ 2 * (1 - x3) ^ 2
       let n1 := m1 * (0 + x1 + x2)
       let n2 := m2 * (x1 + x2 + x3)
       let n3 := m3 * (x2 + x3 + x4)
       ((n1 - n2) / em + (n3 - n2) / em) / em
     cubicRes 8 < -6 ∧ cubicRes 16 < -14) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by dsimp only; norm_num⟩
  · dsimp only
    field_simp [(by linarith : h0 + h1 ≠ 0), (by linarith : h1 + h2 ≠ 0), hh0.ne', hh1.ne', hh2.ne']
    ring
  · have hh6 : h ^ 6 ≤ (1 / 8 : ℝ) ^ 6 := pow_le_pow_left₀ hh.le hh8 6
    have h1mh6 : (1 / 2 : ℝ) < 1 - h ^ 6 := by nlinarith
    have hden : 0 < 2 * (h ^ 2 + h) * (1 - h ^ 6) := by positivity
    rw [div_lt_iff₀ hden]
    have hstep1 : 2 * h * (2 * (h ^ 2 + h) * (1 - h ^ 6)) > 2 * h * (2 * (h ^ 2 + h) * (7 / 8)) := by
      have h78 : (7 / 8 : ℝ) < 1 - h ^ 6 := by linarith
      have hfac : 0 < 2 * h * (2 * (h ^ 2 + h)) := by positivity
      nlinarith
    have hstep2 : 3 * h ^ 2 < 2 * h * (2 * (h ^ 2 + h) * (7 / 8)) := by
      have : 2 * h * (2 * (h ^ 2 + h) * (7 / 8)) - 3 * h ^ 2 = h ^ 2 * ((7 / 2) * h + 1 / 2) := by ring
      have : 0 < h ^ 2 * ((7 / 2) * h + 1 / 2) := by positivity
      linarith
    linarith
  · dsimp only
    have h1mH : 0 < 1 - H ^ 3 / 8 := by nlinarith [pow_lt_one₀ hH.le hH1 (by norm_num : 3 ≠ 0)]
    have h1mH_le1 : 1 - H ^ 3 / 8 ≤ 1 := by nlinarith [pow_pos hH 3]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hH.ne', h1mH.ne', heps.ne', hsig.ne']
      ring
    · rw [le_div_iff₀ (by positivity)]
      have hH3 : H ^ 3 ≤ (H + eps) ^ 3 := pow_le_pow_left₀ hH.le (by linarith) 3
      have h1 : (3 / 16 : ℝ) * (H ^ 3 * (1 - H ^ 3 / 8)) ≤ (3 / 16) * H ^ 3 := by
        nlinarith [pow_pos hH 3]
      linarith
    · field_simp [heps.ne']
      ring
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hh0.ne', hh1.ne', (by linarith : h0 + h1 ≠ 0)]; ring
    · field_simp [hh0.ne', hh1.ne', hh2.ne', (by linarith : h0 + h1 ≠ 0), (by linarith : h1 + h2 ≠ 0)]; ring
    · field_simp [hh0.ne', hh1.ne', hh2.ne', hh3.ne',
        (by linarith : h0 + h1 ≠ 0), (by linarith : h1 + h2 ≠ 0), (by linarith : h2 + h3 ≠ 0)]; ring
    · field_simp [hh1.ne', hh2.ne', hh3.ne', (by linarith : h1 + h2 ≠ 0), (by linarith : h2 + h3 ≠ 0)]; ring
    · field_simp [hh2.ne', hh3.ne', (by linarith : h2 + h3 ≠ 0)]; ring
  · dsimp only
    have h1mH : 0 < 1 - H ^ 3 / 8 := by nlinarith [pow_lt_one₀ hH.le hH1 (by norm_num : 3 ≠ 0)]
    have h1mH_le1 : 1 - H ^ 3 / 8 ≤ 1 := by nlinarith [pow_pos hH 3]
    constructor
    · have hsimp : 6 * (alpha * H ^ 2 * H ^ 2 * (1 - H) ^ 2 / (H + eps)) / (H ^ 3 * (1 - H ^ 3 / 8)) =
          6 * alpha * H * (1 - H) ^ 2 / ((H + eps) * (1 - H ^ 3 / 8)) := by
        field_simp [hH.ne', h1mH.ne', (by linarith : H + eps ≠ 0)]
      rw [hsimp, le_div_iff₀ (by positivity)]
      have hden_le : (H + eps) * (1 - H ^ 3 / 8) ≤ 2 * H := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hden_le (show 0 ≤ 3 * alpha * (1 - H) ^ 2 by positivity)
      linarith
    · field_simp [heps.ne', (by linarith : eps + H ≠ 0)]

/-! ## Section 3: & (Primal `< 10` Ceiling & Sharp Endpoint Repair) -/

/-- Quartic Primal Profile `w(y) = 5 * y * (1 - y) * (1 + y * (1 - y))` in `a = |1 - 2 * y|`:
`u(a) = (5 / 16) * (1 - a^2) * (5 - a^2)`. -/
noncomputable def quarticU (a : ℝ) : ℝ := (5 / 16 : ℝ) * (1 - a ^ 2) * (5 - a ^ 2)

/-- Derivative magnitude `du(a) = (5 / 2) * a * (3 - a^2)` of `w(y)` on `a ∈ [0, 1]`. -/
noncomputable def quarticDu (a : ℝ) : ℝ := (5 / 2 : ℝ) * a * (3 - a ^ 2)

/-- Tangent majorant `U_m(a) = u(m) + u'(m) * (a - m)` for the concave profile `u`. -/
noncomputable def quarticUTan (m a : ℝ) : ℝ :=
  quarticU m + (5 / 4 : ℝ) * (-3 * m + m ^ 3) * (a - m)

/-- Tangent majorant `DU_m(a) = du(m) + du'(m) * (a - m)` for the concave slope `du`. -/
noncomputable def quarticDuTan (m a : ℝ) : ℝ :=
  quarticDu m + (15 / 2 : ℝ) * (1 - m ^ 2) * (a - m)

/-- Exact Concavity Tangent Factorizations, Normalization Identity, and Exact Quadratic
`t`-Elimination Lemma for the Two-Pattern Spline Relaxation:
1. Antiderivative `F(y) = (5 / 2) * y^2 - (5 / 2) * y^4 + y^5` satisfies `F(0) = 0`, `F(1) = 1`,
   and algebraic derivative identity `F'(y) = 5 * y * (1 - y) * (1 + y * (1 - y))` (hence `∫_0^1 w = 1`).
2. Global concavity tangent majorants on `[0, 1]`:
   `quarticUTan m a - quarticU a = (5 / 16) * (a - m)^2 * (6 - a^2 - 2 * a * m - 3 * m^2) ≥ 0` and
   `quarticDuTan m a - quarticDu a = (5 / 2) * (a - m)^2 * (a + 2 * m) ≥ 0`.
3. Exact `t`-elimination on `t ∈ [0, 1 / 2]` for `P ≥ 0, Q ≥ 0, R0 > 0`:
   if either (`P ≤ 2 * Q ∧ P + Q ≤ R0`) or (`0 < P ∧ 5 * P^2 + 4 * Q^2 ≤ 4 * R0 * P`), then
   `(1 + t - t^2) * P + (1 - 2 * t) * Q ≤ R0`. -/
theorem quartic_primal_concavity_and_t_elimination
    (y a m t P Q R0 : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (ht0 : 0 ≤ t) :
    (let F := fun z : ℝ => (5 / 2 : ℝ) * z ^ 2 - (5 / 2) * z ^ 4 + z ^ 5
     F 0 = 0 ∧ F 1 = 1 ∧
     quarticU 1 = 0 ∧ quarticU 0 = 25 / 16 ∧
     0 ≤ quarticU a ∧ quarticU a ≤ 25 / 16 ∧
     5 * y - 10 * y ^ 3 + 5 * y ^ 4 = 5 * y * (1 - y) * (1 + y * (1 - y)) ∧
     5 * y * (1 - y) * (1 + y * (1 - y)) = quarticU (1 - 2 * y) ∧
     5 * (1 - 2 * y) * (1 + 2 * y * (1 - y)) = quarticDu (1 - 2 * y)) ∧
    (quarticU a ≤ quarticUTan m a ∧ quarticDu a ≤ quarticDuTan m a) ∧
    (((P ≤ 2 * Q ∧ P + Q ≤ R0 ∧ 0 ≤ P) ∨ (0 < P ∧ 5 * P ^ 2 + 4 * Q ^ 2 ≤ 4 * R0 * P)) →
      (1 + t - t ^ 2) * P + (1 - 2 * t) * Q ≤ R0) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [quarticU, quarticDu]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by ring, by ring, by ring⟩
    · have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
      have h2 : 0 ≤ 5 - a ^ 2 := by nlinarith
      positivity
    · have hdiff : (25 / 16 : ℝ) - (5 / 16) * (1 - a ^ 2) * (5 - a ^ 2) =
          (5 / 16) * a ^ 2 * (6 - a ^ 2) := by ring
      have h6 : 0 ≤ 6 - a ^ 2 := by nlinarith
      have hnn : 0 ≤ (5 / 16 : ℝ) * a ^ 2 * (6 - a ^ 2) := by positivity
      linarith
  · constructor
    · have hid : quarticUTan m a - quarticU a =
          (5 / 16 : ℝ) * (a - m) ^ 2 * (6 - a ^ 2 - 2 * a * m - 3 * m ^ 2) := by
        dsimp [quarticUTan, quarticU]; ring
      have hfac : 0 ≤ 6 - a ^ 2 - 2 * a * m - 3 * m ^ 2 := by nlinarith
      have hnn : 0 ≤ (5 / 16 : ℝ) * (a - m) ^ 2 * (6 - a ^ 2 - 2 * a * m - 3 * m ^ 2) := by
        positivity
      linarith
    · have hid : quarticDuTan m a - quarticDu a =
          (5 / 2 : ℝ) * (a - m) ^ 2 * (a + 2 * m) := by
        dsimp [quarticDuTan, quarticDu]; ring
      have hnn : 0 ≤ (5 / 2 : ℝ) * (a - m) ^ 2 * (a + 2 * m) := by positivity
      linarith
  · intro hcase
    rcases hcase with ⟨hPQ, hsum, hP0⟩ | ⟨hPpos, hquad⟩
    · have hid : R0 - ((1 + t - t ^ 2) * P + (1 - 2 * t) * Q) =
          (R0 - P - Q) + t * (2 * Q - P) + t ^ 2 * P := by ring
      have h1 : 0 ≤ t * (2 * Q - P) := mul_nonneg ht0 (by linarith)
      have h2 : 0 ≤ t ^ 2 * P := mul_nonneg (sq_nonneg t) hP0
      linarith
    · have hid : 4 * P * (R0 - ((1 + t - t ^ 2) * P + (1 - 2 * t) * Q)) =
          (2 * P * t - (P - 2 * Q)) ^ 2 + (4 * R0 * P - 5 * P ^ 2 - 4 * Q ^ 2) := by ring
      have hnn : 0 ≤ 4 * P * (R0 - ((1 + t - t ^ 2) * P + (1 - 2 * t) * Q)) := by
        rw [hid]
        nlinarith [sq_nonneg (2 * P * t - (P - 2 * Q))]
      nlinarith

/-- Integer scaled tangent evaluation for `N = 6` (`m_i = (2*i + 1) / 12`, endpoints `a = e / 6`)
used by `two_pattern_relaxation_primal_ceiling_below_ten` (pure kernel `decide`, zero custom axioms).
Scale factor `D = 16 * 12^4 = 331776`:
- `U_scaled(i, e) = 331776 * quarticUTan ((2*i+1)/12) (e/6)`
- `DU_scaled(i, e) = 331776 * quarticDuTan ((2*i+1)/12) (e/6)`. -/
private def uTanScaled6 (i e : ℕ) : ℤ :=
  let m : ℤ := 2 * (i : ℤ) + 1
  let a : ℤ := 2 * (e : ℤ)
  5 * (144 - m ^ 2) * (720 - m ^ 2) + 20 * (-432 * m + m ^ 3) * (a - m)

private def duTanScaled6 (i e : ℕ) : ℤ :=
  let m : ℤ := 2 * (i : ℤ) + 1
  let a : ℤ := 2 * (e : ℤ)
  40 * 12 * m * (432 - m ^ 2) + 120 * 12 * (144 - m ^ 2) * (a - m)

private def cornerCheckPQ (P Q : ℤ) (Rnum Rden scale : ℤ) : Bool :=
  if P ≤ 2 * Q then
    Rden * (P + Q) ≤ Rnum * scale
  else
    Rden * (5 * P * P + 4 * Q * Q) ≤ 4 * Rnum * scale * P

private def wallCheckAll6 : Bool :=
  (List.range 6).all fun i =>
    [i, i + 1].all fun e =>
      let U := uTanScaled6 i e
      let DU := duTanScaled6 i e
      (0 ≤ U) && (0 ≤ DU) &&
      cornerCheckPQ (3 * DU + 2 * U) (3 * U) 199 20 (2 * 331776)

private def bulkCheckAll6 : Bool :=
  (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      [i, i + 1].all fun ea =>
        [j, j + 1].all fun eb =>
          let Ui := uTanScaled6 i ea
          let DUi := duTanScaled6 i ea
          let Uj := uTanScaled6 j eb
          let DUj := duTanScaled6 j eb
          cornerCheckPQ (DUi * Uj + Ui * DUj) (Ui * Uj) 199 20 (331776 * 331776)

private theorem wallCheckAll6_true : wallCheckAll6 = true := by decide
private theorem bulkCheckAll6_true : bulkCheckAll6 = true := by decide

private lemma uTanScaled6_eq (i e : ℕ) :
    ((uTanScaled6 i e : ℤ) : ℝ) = 331776 * quarticUTan ((2 * (i : ℝ) + 1) / 12) ((e : ℝ) / 6) := by
  dsimp [uTanScaled6, quarticUTan, quarticU]
  push_cast
  ring

private lemma duTanScaled6_eq (i e : ℕ) :
    ((duTanScaled6 i e : ℤ) : ℝ) = 331776 * quarticDuTan ((2 * (i : ℝ) + 1) / 12) ((e : ℝ) / 6) := by
  dsimp [duTanScaled6, quarticDuTan, quarticDu]
  push_cast
  ring

private lemma cornerCheckPQ_sound (P Q Rnum Rden scale : ℤ) (t : ℝ)
    (hP0 : (0 : ℝ) ≤ (P : ℝ)) (hQ0 : (0 : ℝ) ≤ (Q : ℝ))
    (hRden : (0 : ℝ) < (Rden : ℝ)) (hscale : (0 : ℝ) < (scale : ℝ))
    (ht0 : 0 ≤ t)
    (hchk : cornerCheckPQ P Q Rnum Rden scale = true) :
    (1 + t - t ^ 2) * ((P : ℝ) / (scale : ℝ)) + (1 - 2 * t) * ((Q : ℝ) / (scale : ℝ)) ≤
      (Rnum : ℝ) / (Rden : ℝ) := by
  have hmain := (quartic_primal_concavity_and_t_elimination
    0 0 0 t ((P : ℝ) / (scale : ℝ)) ((Q : ℝ) / (scale : ℝ)) ((Rnum : ℝ) / (Rden : ℝ))
    le_rfl (by norm_num) le_rfl (by norm_num) ht0).2.2
  apply hmain
  dsimp [cornerCheckPQ] at hchk
  split_ifs at hchk with hle
  · left
    have hle_r : (P : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hle
    have hchk_r : (Rden : ℝ) * ((P : ℝ) + (Q : ℝ)) ≤ (Rnum : ℝ) * (scale : ℝ) := by
      exact_mod_cast (of_decide_eq_true hchk)
    refine ⟨?_, ?_, div_nonneg hP0 hscale.le⟩
    · rw [div_le_iff₀ hscale]
      have hmul : 2 * ((Q : ℝ) / (scale : ℝ)) * (scale : ℝ) = 2 * (Q : ℝ) := by
        rw [mul_assoc, div_mul_cancel₀ _ hscale.ne']
      linarith
    · rw [← add_div, div_le_div_iff₀ hscale hRden]; linarith
  · right
    have hgt_r : 2 * (Q : ℝ) < (P : ℝ) := by
      have : ¬(P ≤ 2 * Q) := hle
      exact_mod_cast (Int.not_le.mp this)
    have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
    have hchk_r : (Rden : ℝ) * (5 * (P : ℝ) * (P : ℝ) + 4 * (Q : ℝ) * (Q : ℝ)) ≤
        4 * (Rnum : ℝ) * (scale : ℝ) * (P : ℝ) := by
      exact_mod_cast (of_decide_eq_true hchk)
    refine ⟨div_pos hPpos hscale, ?_⟩
    have hsc2 : (0 : ℝ) < (scale : ℝ) ^ 2 := sq_pos_of_pos hscale
    have hlhs : 5 * ((P : ℝ) / (scale : ℝ)) ^ 2 + 4 * ((Q : ℝ) / (scale : ℝ)) ^ 2 =
        (5 * (P : ℝ) * (P : ℝ) + 4 * (Q : ℝ) * (Q : ℝ)) / (scale : ℝ) ^ 2 := by
      field_simp [hscale.ne']
    have hrhs : 4 * ((Rnum : ℝ) / (Rden : ℝ)) * ((P : ℝ) / (scale : ℝ)) =
        (4 * (Rnum : ℝ) * (scale : ℝ) * (P : ℝ)) / ((Rden : ℝ) * (scale : ℝ) ^ 2) := by
      field_simp [hRden.ne', hscale.ne']
    rw [hlhs, hrhs, div_le_div_iff₀ hsc2 (mul_pos hRden hsc2)]
    nlinarith

private lemma bilinear_four_corner_le
    (A B la lb U0 U1 DU0 DU1 V0 V1 DV0 DV1 R0 : ℝ)
    (hla0 : 0 ≤ la) (hla1 : la ≤ 1) (hlb0 : 0 ≤ lb) (hlb1 : lb ≤ 1)
    (h00 : A * (DU0 * V0 + U0 * DV0) + B * (U0 * V0) ≤ R0)
    (h01 : A * (DU0 * V1 + U0 * DV1) + B * (U0 * V1) ≤ R0)
    (h10 : A * (DU1 * V0 + U1 * DV0) + B * (U1 * V0) ≤ R0)
    (h11 : A * (DU1 * V1 + U1 * DV1) + B * (U1 * V1) ≤ R0) :
    A * (((1 - la) * DU0 + la * DU1) * ((1 - lb) * V0 + lb * V1) +
        ((1 - la) * U0 + la * U1) * ((1 - lb) * DV0 + lb * DV1)) +
      B * (((1 - la) * U0 + la * U1) * ((1 - lb) * V0 + lb * V1)) ≤ R0 := by
  have hid :
      A * (((1 - la) * DU0 + la * DU1) * ((1 - lb) * V0 + lb * V1) +
          ((1 - la) * U0 + la * U1) * ((1 - lb) * DV0 + lb * DV1)) +
        B * (((1 - la) * U0 + la * U1) * ((1 - lb) * V0 + lb * V1)) =
      (1 - la) * (1 - lb) * (A * (DU0 * V0 + U0 * DV0) + B * (U0 * V0)) +
      (1 - la) * lb * (A * (DU0 * V1 + U0 * DV1) + B * (U0 * V1)) +
      la * (1 - lb) * (A * (DU1 * V0 + U1 * DV0) + B * (U1 * V0)) +
      la * lb * (A * (DU1 * V1 + U1 * DV1) + B * (U1 * V1)) := by ring
  have hw00 : 0 ≤ (1 - la) * (1 - lb) := mul_nonneg (sub_nonneg.mpr hla1) (sub_nonneg.mpr hlb1)
  have hw01 : 0 ≤ (1 - la) * lb := mul_nonneg (sub_nonneg.mpr hla1) hlb0
  have hw10 : 0 ≤ la * (1 - lb) := mul_nonneg hla0 (sub_nonneg.mpr hlb1)
  have hw11 : 0 ≤ la * lb := mul_nonneg hla0 hlb0
  have hm00 := mul_le_mul_of_nonneg_left h00 hw00
  have hm01 := mul_le_mul_of_nonneg_left h01 hw01
  have hm10 := mul_le_mul_of_nonneg_left h10 hw10
  have hm11 := mul_le_mul_of_nonneg_left h11 hw11
  have hsum : (1 - la) * (1 - lb) * R0 + (1 - la) * lb * R0 +
      la * (1 - lb) * R0 + la * lb * R0 = R0 := by ring
  linarith

/-- Unconditional Primal Impossibility Ceiling `< 10` on the Two-Pattern Spline
Relaxation: for EVERY `a, b ∈ [0, 1]` and EVERY `t ∈ [0, 1 / 2]`, the normalized quartic profile
`w(y) = 5 * y * (1 - y) * (1 + y * (1 - y))` (`w(0) = w(1) = 0, w ≥ 0, ∫_0^1 w = 1, W = 25 / 16`)
satisfies BOTH the affine-wall AND paired-bulk expressions strictly below `10`:
- `(1 + t - t^2) * ((3 / 2) * du(a) + u(a)) + (1 - 2 * t) * ((3 / 2) * u(a)) ≤ 199 / 20 < 10`,
- `(1 + t - t^2) * (du(a) * u(b) + u(a) * du(b)) + (1 - 2 * t) * (u(a) * u(b)) ≤ 199 / 20 < 10`.
Hence NO unit-total-weight convex combination (or normalized nonnegative dual multiplier table)
of paired-bulk and affine-wall inequalities at ANY level grid resolution can ever certify
`Lambda_* ≥ 10`! -/
theorem two_pattern_relaxation_primal_ceiling_below_ten
    (a b t : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ((1 + t - t ^ 2) * ((3 / 2) * quarticDu a + quarticU a) +
      (1 - 2 * t) * ((3 / 2) * quarticU a) ≤ 199 / 20) ∧
    ((1 + t - t ^ 2) * (quarticDu a * quarticU b + quarticU a * quarticDu b) +
      (1 - 2 * t) * (quarticU a * quarticU b) ≤ 199 / 20) ∧
    ((199 / 20 : ℝ) < 10) := by
  have hA0 : 0 ≤ 1 + t - t ^ 2 := by nlinarith
  have hB0 : 0 ≤ 1 - 2 * t := by linarith
  have hpart : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∃ i : ℕ, i < 6 ∧ (i : ℝ) / 6 ≤ x ∧ x ≤ ((i + 1 : ℕ) : ℝ) / 6 := by
    intro x hx0 hx1
    by_cases h1 : x ≤ 1 / 6
    · exact ⟨0, by omega, by simpa using hx0, by simpa using h1⟩
    · by_cases h2 : x ≤ 2 / 6
      · exact ⟨1, by omega, by linarith, by push_cast; linarith⟩
      · by_cases h3 : x ≤ 3 / 6
        · exact ⟨2, by omega, by linarith, by push_cast; linarith⟩
        · by_cases h4 : x ≤ 4 / 6
          · exact ⟨3, by omega, by linarith, by push_cast; linarith⟩
          · by_cases h5 : x ≤ 5 / 6
            · exact ⟨4, by omega, by linarith, by push_cast; linarith⟩
            · exact ⟨5, by omega, by linarith, by push_cast; linarith⟩
  have hwall_mem : ∀ i < 6, ∀ e ∈ [i, i + 1],
      0 ≤ uTanScaled6 i e ∧ 0 ≤ duTanScaled6 i e ∧
      cornerCheckPQ (3 * duTanScaled6 i e + 2 * uTanScaled6 i e) (3 * uTanScaled6 i e)
        199 20 (2 * 331776) = true := by
    intro i hi e he
    have h1 := List.all_eq_true.mp wallCheckAll6_true i (List.mem_range.mpr hi)
    have h2 := List.all_eq_true.mp h1 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨h2.1.1, h2.1.2, h2.2⟩
  have hbulk_mem : ∀ i < 6, ∀ j < 6, ∀ ea ∈ [i, i + 1], ∀ eb ∈ [j, j + 1],
      cornerCheckPQ (duTanScaled6 i ea * uTanScaled6 j eb + uTanScaled6 i ea * duTanScaled6 j eb)
        (uTanScaled6 i ea * uTanScaled6 j eb) 199 20 (331776 * 331776) = true := by
    intro i hi j hj ea hea eb heb
    have h1 := List.all_eq_true.mp bulkCheckAll6_true i (List.mem_range.mpr hi)
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
    have h3 := List.all_eq_true.mp h2 ea hea
    exact List.all_eq_true.mp h3 eb heb
  have hlin_comb : ∀ (f : ℝ → ℝ) (c0 c1 : ℝ),
      (∀ x, f x = c0 + c1 * x) →
      ∀ (x0 x1 x : ℝ), x0 ≤ x → x ≤ x1 → x0 < x1 →
      let lam := (x - x0) / (x1 - x0)
      0 ≤ lam ∧ lam ≤ 1 ∧ f x = (1 - lam) * f x0 + lam * f x1 := by
    intro f c0 c1 hf x0 x1 x hx0 hx1 hlt
    have hd : 0 < x1 - x0 := by linarith
    refine ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith), ?_⟩
    rw [hf x, hf x0, hf x1]
    field_simp [hd.ne']
    ring
  rcases hpart a ha0 ha1 with ⟨i, hi, ha_lo, ha_hi⟩
  rcases hpart b hb0 hb1 with ⟨j, hj, hb_lo, hb_hi⟩
  set mi : ℝ := (2 * (i : ℝ) + 1) / 12
  set mj : ℝ := (2 * (j : ℝ) + 1) / 12
  have hmi0 : 0 ≤ mi := by dsimp [mi]; positivity
  have hmi1 : mi ≤ 1 := by
    dsimp [mi]
    have hi5 : (i : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hi
    linarith
  have hmj0 : 0 ≤ mj := by dsimp [mj]; positivity
  have hmj1 : mj ≤ 1 := by
    dsimp [mj]
    have hj5 : (j : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hj
    linarith
  have htan_a := (quartic_primal_concavity_and_t_elimination 0 a mi t 0 0 1 ha0 ha1 hmi0 hmi1 ht0).2.1
  have htan_b := (quartic_primal_concavity_and_t_elimination 0 b mj t 0 0 1 hb0 hb1 hmj0 hmj1 ht0).2.1
  have hUa0 : 0 ≤ quarticU a := by
    dsimp [quarticU]
    have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h2 : 0 ≤ 5 - a ^ 2 := by nlinarith
    positivity
  have hDUa0 : 0 ≤ quarticDu a := by
    dsimp [quarticDu]
    have h1 : 0 ≤ 3 - a ^ 2 := by nlinarith
    positivity
  have hUb0 : 0 ≤ quarticU b := by
    dsimp [quarticU]
    have h1 : 0 ≤ 1 - b ^ 2 := by nlinarith
    have h2 : 0 ≤ 5 - b ^ 2 := by nlinarith
    positivity
  have hDUb0 : 0 ≤ quarticDu b := by
    dsimp [quarticDu]
    have h1 : 0 ≤ 3 - b ^ 2 := by nlinarith
    positivity
  have hstep_i : (i : ℝ) / 6 < ((i + 1 : ℕ) : ℝ) / 6 := by push_cast; linarith
  have hstep_j : (j : ℝ) / 6 < ((j + 1 : ℕ) : ℝ) / 6 := by push_cast; linarith
  set la : ℝ := (a - (i : ℝ) / 6) / (((i + 1 : ℕ) : ℝ) / 6 - (i : ℝ) / 6)
  set lb : ℝ := (b - (j : ℝ) / 6) / (((j + 1 : ℕ) : ℝ) / 6 - (j : ℝ) / 6)
  have hla0 : 0 ≤ la := div_nonneg (by linarith) (by linarith)
  have hla1 : la ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hlb0 : 0 ≤ lb := div_nonneg (by linarith) (by linarith)
  have hlb1 : lb ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hU_lin_a : quarticUTan mi a = (1 - la) * quarticUTan mi ((i : ℝ) / 6) +
      la * quarticUTan mi (((i + 1 : ℕ) : ℝ) / 6) :=
    (hlin_comb (quarticUTan mi) (quarticU mi - (5 / 4) * (-3 * mi + mi ^ 3) * mi)
      ((5 / 4) * (-3 * mi + mi ^ 3)) (fun x => by dsimp [quarticUTan]; ring)
      ((i : ℝ) / 6) (((i + 1 : ℕ) : ℝ) / 6) a ha_lo ha_hi hstep_i).2.2
  have hDU_lin_a : quarticDuTan mi a = (1 - la) * quarticDuTan mi ((i : ℝ) / 6) +
      la * quarticDuTan mi (((i + 1 : ℕ) : ℝ) / 6) :=
    (hlin_comb (quarticDuTan mi) (quarticDu mi - (15 / 2) * (1 - mi ^ 2) * mi)
      ((15 / 2) * (1 - mi ^ 2)) (fun x => by dsimp [quarticDuTan]; ring)
      ((i : ℝ) / 6) (((i + 1 : ℕ) : ℝ) / 6) a ha_lo ha_hi hstep_i).2.2
  have hU_lin_b : quarticUTan mj b = (1 - lb) * quarticUTan mj ((j : ℝ) / 6) +
      lb * quarticUTan mj (((j + 1 : ℕ) : ℝ) / 6) :=
    (hlin_comb (quarticUTan mj) (quarticU mj - (5 / 4) * (-3 * mj + mj ^ 3) * mj)
      ((5 / 4) * (-3 * mj + mj ^ 3)) (fun x => by dsimp [quarticUTan]; ring)
      ((j : ℝ) / 6) (((j + 1 : ℕ) : ℝ) / 6) b hb_lo hb_hi hstep_j).2.2
  have hDU_lin_b : quarticDuTan mj b = (1 - lb) * quarticDuTan mj ((j : ℝ) / 6) +
      lb * quarticDuTan mj (((j + 1 : ℕ) : ℝ) / 6) :=
    (hlin_comb (quarticDuTan mj) (quarticDu mj - (15 / 2) * (1 - mj ^ 2) * mj)
      ((15 / 2) * (1 - mj ^ 2)) (fun x => by dsimp [quarticDuTan]; ring)
      ((j : ℝ) / 6) (((j + 1 : ℕ) : ℝ) / 6) b hb_lo hb_hi hstep_j).2.2
  have hwall_corner : ∀ e ∈ [i, i + 1],
      (1 + t - t ^ 2) * ((3 / 2) * quarticDuTan mi ((e : ℝ) / 6) + quarticUTan mi ((e : ℝ) / 6)) +
        (1 - 2 * t) * ((3 / 2) * quarticUTan mi ((e : ℝ) / 6)) ≤ 199 / 20 := by
    intro e he
    rcases hwall_mem i hi e he with ⟨hU0, hDU0, hchk⟩
    have hU0r : (0 : ℝ) ≤ (uTanScaled6 i e : ℝ) := by exact_mod_cast hU0
    have hDU0r : (0 : ℝ) ≤ (duTanScaled6 i e : ℝ) := by exact_mod_cast hDU0
    have hbd := cornerCheckPQ_sound (3 * duTanScaled6 i e + 2 * uTanScaled6 i e) (3 * uTanScaled6 i e)
      199 20 (2 * 331776) t (by push_cast; linarith) (by push_cast; linarith)
      (by norm_num) (by norm_num) ht0 hchk
    have hUe := uTanScaled6_eq i e
    have hDUe := duTanScaled6_eq i e
    have hPeq : (((3 * duTanScaled6 i e + 2 * uTanScaled6 i e : ℤ) : ℝ) / ((2 * 331776 : ℤ) : ℝ)) =
        (3 / 2) * quarticDuTan mi ((e : ℝ) / 6) + quarticUTan mi ((e : ℝ) / 6) := by
      push_cast; rw [hUe, hDUe]; dsimp [mi]; ring
    have hQeq : (((3 * uTanScaled6 i e : ℤ) : ℝ) / ((2 * 331776 : ℤ) : ℝ)) =
        (3 / 2) * quarticUTan mi ((e : ℝ) / 6) := by
      push_cast; rw [hUe]; dsimp [mi]; ring
    rw [hPeq, hQeq] at hbd
    simpa using hbd
  have hbulk_corner : ∀ ea ∈ [i, i + 1], ∀ eb ∈ [j, j + 1],
      (1 + t - t ^ 2) * (quarticDuTan mi ((ea : ℝ) / 6) * quarticUTan mj ((eb : ℝ) / 6) +
        quarticUTan mi ((ea : ℝ) / 6) * quarticDuTan mj ((eb : ℝ) / 6)) +
      (1 - 2 * t) * (quarticUTan mi ((ea : ℝ) / 6) * quarticUTan mj ((eb : ℝ) / 6)) ≤ 199 / 20 := by
    intro ea hea eb heb
    rcases hwall_mem i hi ea hea with ⟨hUi0, hDUi0, _⟩
    rcases hwall_mem j hj eb heb with ⟨hUj0, hDUj0, _⟩
    have hchk := hbulk_mem i hi j hj ea hea eb heb
    have hUi0r : (0 : ℝ) ≤ (uTanScaled6 i ea : ℝ) := by exact_mod_cast hUi0
    have hDUi0r : (0 : ℝ) ≤ (duTanScaled6 i ea : ℝ) := by exact_mod_cast hDUi0
    have hUj0r : (0 : ℝ) ≤ (uTanScaled6 j eb : ℝ) := by exact_mod_cast hUj0
    have hDUj0r : (0 : ℝ) ≤ (duTanScaled6 j eb : ℝ) := by exact_mod_cast hDUj0
    have hbd := cornerCheckPQ_sound
      (duTanScaled6 i ea * uTanScaled6 j eb + uTanScaled6 i ea * duTanScaled6 j eb)
      (uTanScaled6 i ea * uTanScaled6 j eb)
      199 20 (331776 * 331776) t
      (by push_cast; exact add_nonneg (mul_nonneg hDUi0r hUj0r) (mul_nonneg hUi0r hDUj0r))
      (by push_cast; exact mul_nonneg hUi0r hUj0r)
      (by norm_num) (by norm_num) ht0 hchk
    have hUea := uTanScaled6_eq i ea
    have hDUea := duTanScaled6_eq i ea
    have hUeb := uTanScaled6_eq j eb
    have hDUeb := duTanScaled6_eq j eb
    have hPeq : (((duTanScaled6 i ea * uTanScaled6 j eb + uTanScaled6 i ea * duTanScaled6 j eb : ℤ) : ℝ) /
        ((331776 * 331776 : ℤ) : ℝ)) =
        quarticDuTan mi ((ea : ℝ) / 6) * quarticUTan mj ((eb : ℝ) / 6) +
        quarticUTan mi ((ea : ℝ) / 6) * quarticDuTan mj ((eb : ℝ) / 6) := by
      push_cast; rw [hUea, hDUea, hUeb, hDUeb]; dsimp [mi, mj]; ring
    have hQeq : (((uTanScaled6 i ea * uTanScaled6 j eb : ℤ) : ℝ) /
        ((331776 * 331776 : ℤ) : ℝ)) =
        quarticUTan mi ((ea : ℝ) / 6) * quarticUTan mj ((eb : ℝ) / 6) := by
      push_cast; rw [hUea, hUeb]; dsimp [mi, mj]; ring
    rw [hPeq, hQeq] at hbd
    simpa using hbd
  refine ⟨?_, ?_, by norm_num⟩
  · have hmono : (1 + t - t ^ 2) * ((3 / 2) * quarticDu a + quarticU a) +
        (1 - 2 * t) * ((3 / 2) * quarticU a) ≤
        (1 + t - t ^ 2) * ((3 / 2) * quarticDuTan mi a + quarticUTan mi a) +
        (1 - 2 * t) * ((3 / 2) * quarticUTan mi a) := by
      nlinarith [htan_a.1, htan_a.2]
    have hsplit : (1 + t - t ^ 2) * ((3 / 2) * quarticDuTan mi a + quarticUTan mi a) +
        (1 - 2 * t) * ((3 / 2) * quarticUTan mi a) =
        (1 - la) * ((1 + t - t ^ 2) * ((3 / 2) * quarticDuTan mi ((i : ℝ) / 6) +
          quarticUTan mi ((i : ℝ) / 6)) + (1 - 2 * t) * ((3 / 2) * quarticUTan mi ((i : ℝ) / 6))) +
        la * ((1 + t - t ^ 2) * ((3 / 2) * quarticDuTan mi (((i + 1 : ℕ) : ℝ) / 6) +
          quarticUTan mi (((i + 1 : ℕ) : ℝ) / 6)) +
          (1 - 2 * t) * ((3 / 2) * quarticUTan mi (((i + 1 : ℕ) : ℝ) / 6))) := by
      rw [hU_lin_a, hDU_lin_a]; ring
    have hc0 := hwall_corner i (by simp)
    have hc1 := hwall_corner (i + 1) (by simp)
    have hm0 := mul_le_mul_of_nonneg_left hc0 (show 0 ≤ 1 - la by linarith)
    have hm1 := mul_le_mul_of_nonneg_left hc1 hla0
    linarith
  · have hmono : (1 + t - t ^ 2) * (quarticDu a * quarticU b + quarticU a * quarticDu b) +
        (1 - 2 * t) * (quarticU a * quarticU b) ≤
        (1 + t - t ^ 2) * (quarticDuTan mi a * quarticUTan mj b + quarticUTan mi a * quarticDuTan mj b) +
        (1 - 2 * t) * (quarticUTan mi a * quarticUTan mj b) := by
      have h1 : quarticDu a * quarticU b ≤ quarticDuTan mi a * quarticUTan mj b :=
        mul_le_mul htan_a.2 htan_b.1 hUb0 (le_trans hDUa0 htan_a.2)
      have h2 : quarticU a * quarticDu b ≤ quarticUTan mi a * quarticDuTan mj b :=
        mul_le_mul htan_a.1 htan_b.2 hDUb0 (le_trans hUa0 htan_a.1)
      have h3 : quarticU a * quarticU b ≤ quarticUTan mi a * quarticUTan mj b :=
        mul_le_mul htan_a.1 htan_b.1 hUb0 (le_trans hUa0 htan_a.1)
      have h12 : quarticDu a * quarticU b + quarticU a * quarticDu b ≤
          quarticDuTan mi a * quarticUTan mj b + quarticUTan mi a * quarticDuTan mj b := add_le_add h1 h2
      have hA_mul := mul_le_mul_of_nonneg_left h12 hA0
      have hB_mul := mul_le_mul_of_nonneg_left h3 hB0
      exact add_le_add hA_mul hB_mul
    have hbound : (1 + t - t ^ 2) * (quarticDuTan mi a * quarticUTan mj b +
          quarticUTan mi a * quarticDuTan mj b) +
        (1 - 2 * t) * (quarticUTan mi a * quarticUTan mj b) ≤ 199 / 20 := by
      rw [hU_lin_a, hDU_lin_a, hU_lin_b, hDU_lin_b]
      exact bilinear_four_corner_le (1 + t - t ^ 2) (1 - 2 * t) la lb
        (quarticUTan mi ((i : ℝ) / 6)) (quarticUTan mi (((i + 1 : ℕ) : ℝ) / 6))
        (quarticDuTan mi ((i : ℝ) / 6)) (quarticDuTan mi (((i + 1 : ℕ) : ℝ) / 6))
        (quarticUTan mj ((j : ℝ) / 6)) (quarticUTan mj (((j + 1 : ℕ) : ℝ) / 6))
        (quarticDuTan mj ((j : ℝ) / 6)) (quarticDuTan mj (((j + 1 : ℕ) : ℝ) / 6))
        (199 / 20) hla0 hla1 hlb0 hlb1
        (hbulk_corner i (by simp) j (by simp))
        (hbulk_corner i (by simp) (j + 1) (by simp))
        (hbulk_corner (i + 1) (by simp) j (by simp))
        (hbulk_corner (i + 1) (by simp) (j + 1) (by simp))
    exact le_trans hmono hbound

/-- Constructive 4-piece quartic spline builder: any strictly ordered knots
`0 < r1 < r2 < r3 < 1` and piece fourth derivatives `(m0, m1, m2, m3)` satisfying the four moment
equations `∑ m_k (r_{k+1}^{j+1} - r_k^{j+1}) / (j + 1) = (-1, 0, 0, 0)` define four explicit
quartic piece polynomials `(G0, G1, G2, G3)` on `[0, r1], [r1, r2], [r2, r3], [r3, 1]` with left
jets `(0, 0, 0, 1)` at `0`, exact `C^3` jet matching `(G, G', G'', G''')` across all three
interior knots `r1, r2, r3`, right jets `(0, 0, 0, 0)` at `1`, and constant piece fourth
derivatives `(m0, m1, m2, m3)` bounded in magnitude by `M`. -/
lemma quartic_four_piece_spline_from_moments (r1 r2 r3 m0 m1 m2 m3 M : ℝ)
    (hr0 : 0 < r1) (hr12 : r1 < r2) (hr23 : r2 < r3) (hr31 : r3 < 1)
    (hI0 : m0 * (r1 - 0) + m1 * (r2 - r1) + m2 * (r3 - r2) + m3 * (1 - r3) = -1)
    (hI1 : m0 * (r1 ^ 2 - 0) / 2 + m1 * (r2 ^ 2 - r1 ^ 2) / 2 +
      m2 * (r3 ^ 2 - r2 ^ 2) / 2 + m3 * (1 ^ 2 - r3 ^ 2) / 2 = 0)
    (hI2 : m0 * (r1 ^ 3 - 0) / 3 + m1 * (r2 ^ 3 - r1 ^ 3) / 3 +
      m2 * (r3 ^ 3 - r2 ^ 3) / 3 + m3 * (1 ^ 3 - r3 ^ 3) / 3 = 0)
    (hI3 : m0 * (r1 ^ 4 - 0) / 4 + m1 * (r2 ^ 4 - r1 ^ 4) / 4 +
      m2 * (r3 ^ 4 - r2 ^ 4) / 4 + m3 * (1 ^ 4 - r3 ^ 4) / 4 = 0)
    (hm0 : |m0| ≤ M) (hm1 : |m1| ≤ M) (hm2 : |m2| ≤ M) (hm3 : |m3| ≤ M) :
    let G0 := fun t : ℝ => t ^ 3 / 6 + m0 * t ^ 4 / 24
    let G0' := fun t : ℝ => t ^ 2 / 2 + m0 * t ^ 3 / 6
    let G0'' := fun t : ℝ => t + m0 * t ^ 2 / 2
    let G0''' := fun t : ℝ => 1 + m0 * t
    let G1 := fun t : ℝ => G0 t + (m1 - m0) * (t - r1) ^ 4 / 24
    let G1' := fun t : ℝ => G0' t + (m1 - m0) * (t - r1) ^ 3 / 6
    let G1'' := fun t : ℝ => G0'' t + (m1 - m0) * (t - r1) ^ 2 / 2
    let G1''' := fun t : ℝ => G0''' t + (m1 - m0) * (t - r1)
    let G2 := fun t : ℝ => G1 t + (m2 - m1) * (t - r2) ^ 4 / 24
    let G2' := fun t : ℝ => G1' t + (m2 - m1) * (t - r2) ^ 3 / 6
    let G2'' := fun t : ℝ => G1'' t + (m2 - m1) * (t - r2) ^ 2 / 2
    let G2''' := fun t : ℝ => G1''' t + (m2 - m1) * (t - r2)
    let G3 := fun t : ℝ => G2 t + (m3 - m2) * (t - r3) ^ 4 / 24
    let G3' := fun t : ℝ => G2' t + (m3 - m2) * (t - r3) ^ 3 / 6
    let G3'' := fun t : ℝ => G2'' t + (m3 - m2) * (t - r3) ^ 2 / 2
    let G3''' := fun t : ℝ => G2''' t + (m3 - m2) * (t - r3)
    (0 < r1 ∧ r1 < r2 ∧ r2 < r3 ∧ r3 < 1) ∧
    (G0 0 = 0 ∧ G0' 0 = 0 ∧ G0'' 0 = 0 ∧ G0''' 0 = 1) ∧
    (G1 r1 = G0 r1 ∧ G1' r1 = G0' r1 ∧ G1'' r1 = G0'' r1 ∧ G1''' r1 = G0''' r1) ∧
    (G2 r2 = G1 r2 ∧ G2' r2 = G1' r2 ∧ G2'' r2 = G1'' r2 ∧ G2''' r2 = G1''' r2) ∧
    (G3 r3 = G2 r3 ∧ G3' r3 = G2' r3 ∧ G3'' r3 = G2'' r3 ∧ G3''' r3 = G2''' r3) ∧
    (G3 1 = 0 ∧ G3' 1 = 0 ∧ G3'' 1 = 0 ∧ G3''' 1 = 0) ∧
    (|m0| ≤ M ∧ |m1| ≤ M ∧ |m2| ≤ M ∧ |m3| ≤ M) := by
  dsimp only
  have h1_0 :
      (1 : ℝ) ^ 3 / 6 + m0 * 1 ^ 4 / 24 + (m1 - m0) * (1 - r1) ^ 4 / 24 +
        (m2 - m1) * (1 - r2) ^ 4 / 24 + (m3 - m2) * (1 - r3) ^ 4 / 24 =
      (1 + (m0 * (r1 - 0) + m1 * (r2 - r1) + m2 * (r3 - r2) + m3 * (1 - r3))) / 6 -
      (m0 * (r1 ^ 2 - 0) / 2 + m1 * (r2 ^ 2 - r1 ^ 2) / 2 +
        m2 * (r3 ^ 2 - r2 ^ 2) / 2 + m3 * (1 ^ 2 - r3 ^ 2) / 2) / 2 +
      (m0 * (r1 ^ 3 - 0) / 3 + m1 * (r2 ^ 3 - r1 ^ 3) / 3 +
        m2 * (r3 ^ 3 - r2 ^ 3) / 3 + m3 * (1 ^ 3 - r3 ^ 3) / 3) / 2 -
      (m0 * (r1 ^ 4 - 0) / 4 + m1 * (r2 ^ 4 - r1 ^ 4) / 4 +
        m2 * (r3 ^ 4 - r2 ^ 4) / 4 + m3 * (1 ^ 4 - r3 ^ 4) / 4) / 6 := by ring
  have h1_1 :
      (1 : ℝ) ^ 2 / 2 + m0 * 1 ^ 3 / 6 + (m1 - m0) * (1 - r1) ^ 3 / 6 +
        (m2 - m1) * (1 - r2) ^ 3 / 6 + (m3 - m2) * (1 - r3) ^ 3 / 6 =
      (1 + (m0 * (r1 - 0) + m1 * (r2 - r1) + m2 * (r3 - r2) + m3 * (1 - r3))) / 2 -
      (m0 * (r1 ^ 2 - 0) / 2 + m1 * (r2 ^ 2 - r1 ^ 2) / 2 +
        m2 * (r3 ^ 2 - r2 ^ 2) / 2 + m3 * (1 ^ 2 - r3 ^ 2) / 2) +
      (m0 * (r1 ^ 3 - 0) / 3 + m1 * (r2 ^ 3 - r1 ^ 3) / 3 +
        m2 * (r3 ^ 3 - r2 ^ 3) / 3 + m3 * (1 ^ 3 - r3 ^ 3) / 3) / 2 := by ring
  have h1_2 :
      (1 : ℝ) + m0 * 1 ^ 2 / 2 + (m1 - m0) * (1 - r1) ^ 2 / 2 +
        (m2 - m1) * (1 - r2) ^ 2 / 2 + (m3 - m2) * (1 - r3) ^ 2 / 2 =
      1 + (m0 * (r1 - 0) + m1 * (r2 - r1) + m2 * (r3 - r2) + m3 * (1 - r3)) -
      (m0 * (r1 ^ 2 - 0) / 2 + m1 * (r2 ^ 2 - r1 ^ 2) / 2 +
        m2 * (r3 ^ 2 - r2 ^ 2) / 2 + m3 * (1 ^ 2 - r3 ^ 2) / 2) := by ring
  have h1_3 :
      (1 : ℝ) + m0 * 1 + (m1 - m0) * (1 - r1) + (m2 - m1) * (1 - r2) + (m3 - m2) * (1 - r3) =
      1 + (m0 * (r1 - 0) + m1 * (r2 - r1) + m2 * (r3 - r2) + m3 * (1 - r3)) := by ring
  refine ⟨⟨hr0, hr12, hr23, hr31⟩,
    ⟨by ring, by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring, by ring⟩,
    ⟨by rw [h1_0, hI0, hI1, hI2, hI3]; norm_num,
     by rw [h1_1, hI0, hI1, hI2]; norm_num,
     by rw [h1_2, hI0, hI1]; norm_num,
     by rw [h1_3, hI0]; norm_num⟩,
    ⟨hm0, hm1, hm2, hm3⟩⟩

/-- Certified Universal `W^{4, \infty}` Endpoint-Repair Cubic Dual Lower Bounds,
Constructive 4-Piece `C^3` Quartic Spline Witnesses Beating `16`, and Single-Piece Third-Jet
Identities:
1. Certified cubic dual lower bounds (under the Hölder-dual moment premise `1 = |∫_0^1 Q h'| ≤ M * ‖Q‖_{L^1}`
   for any one-sided `C^3([0, delta])` repair with `g_delta^{(0..2)}(0^+) = 0`, `g_delta'''(0^+) = J_3`,
   `g_delta^{(0..3)}(delta^-) = 0` extended by zero for `t ≥ delta`, i.e., `∫_0^1 u^k h' = (-1, 0, 0, 0)`):
   - roots `(3/10, 5/8, 9/10)`: `Q(0) = -1`, `‖Q‖_{L^1([0,1])} = 124789 / 864000`, giving
     `M ≥ 864000 / 124789 > 6.923`;
   - tighter roots `(3/10, 9/14, 9/10)`: `Q_t(0) = -1`, `‖Q_t‖_{L^1([0,1])} = 401203 / 2778300`, giving
     `M ≥ 2778300 / 401203 > 864000 / 124789`.
2. Explicit 4-piece `C^3` quartic spline repairs constructed via [`quartic_four_piece_spline_from_moments`],
   each verified to satisfy the four moment equations, left endpoint jets `(0, 0, 0, 1)` at `0`,
   exact `C^3` jet matching across all three interior knots, right endpoint jets `(0, 0, 0, 0)` at
   `1`, and constant piece fourth derivatives bounded in magnitude by:
   - `25/3 < 16` at dyadic knots `(1/4, 1/2, 3/4)`;
   - `317/45` (`> 2.27x` below `16`) at reference knots `(3/10, 5/8, 9/10)`;
   - `7 < 317/45` at tighter knots `(3/10, 9/14, 9/10)`.
3. single-piece degree-11/13/15 third-jet cancellation sums (`= -3 / 2`) and wall
   `P(t) = t/4 + 3*t^3/4` (`P(0) = 0, P'(0) = 1/4, P(1) = 1`). -/
theorem endpoint_repair_dual_lower_and_quartic_upper :
    (let F := fun u : ℝ =>
       -u + (272 / 90 : ℝ) * u ^ 2 - (292 / 81) * u ^ 3 + (40 / 27) * u ^ 4
     let Q := fun u : ℝ =>
       -(1 - (10 / 3 : ℝ) * u) * (1 - (8 / 5) * u) * (1 - (10 / 9) * u)
     let L1Q := -((F (3 / 10) - F 0)) + (F (5 / 8) - F (3 / 10)) -
       (F (9 / 10) - F (5 / 8)) + (F 1 - F (9 / 10))
     let Ft := fun u : ℝ =>
       -u + 3 * u ^ 2 - (860 / 243 : ℝ) * u ^ 3 + (350 / 243) * u ^ 4
     let Qt := fun u : ℝ =>
       -(1 - (10 / 3 : ℝ) * u) * (1 - (14 / 9) * u) * (1 - (10 / 9) * u)
     let L1Qt := -((Ft (3 / 10) - Ft 0)) + (Ft (9 / 14) - Ft (3 / 10)) -
       (Ft (9 / 10) - Ft (9 / 14)) + (Ft 1 - Ft (9 / 10))
     Q 0 = -1 ∧
     L1Q = 124789 / 864000 ∧
     (∀ u : ℝ, -1 + (544 / 90 : ℝ) * u - (292 / 27) * u ^ 2 + (160 / 27) * u ^ 3 = Q u) ∧
     (∀ I0 I1 I2 I3 : ℝ, I0 = -1 → I1 = 0 → I2 = 0 → I3 = 0 →
       -1 * I0 + (544 / 90 : ℝ) * I1 - (292 / 27) * I2 + (160 / 27) * I3 = 1) ∧
     (∀ u : ℝ, (0 ≤ u ∧ u ≤ 3 / 10 → Q u ≤ 0) ∧
       (3 / 10 ≤ u ∧ u ≤ 5 / 8 → 0 ≤ Q u) ∧
       (5 / 8 ≤ u ∧ u ≤ 9 / 10 → Q u ≤ 0) ∧
       (9 / 10 ≤ u ∧ u ≤ 1 → 0 ≤ Q u)) ∧
     (∀ M : ℝ, 1 ≤ M * L1Q → 864000 / 124789 ≤ M) ∧
     (6923 / 1000 : ℝ) < 864000 / 124789 ∧
     Qt 0 = -1 ∧
     L1Qt = 401203 / 2778300 ∧
     (∀ u : ℝ, -1 + 6 * u - (860 / 81 : ℝ) * u ^ 2 + (1400 / 243) * u ^ 3 = Qt u) ∧
     (∀ u : ℝ, (0 ≤ u ∧ u ≤ 3 / 10 → Qt u ≤ 0) ∧
       (3 / 10 ≤ u ∧ u ≤ 9 / 14 → 0 ≤ Qt u) ∧
       (9 / 14 ≤ u ∧ u ≤ 9 / 10 → Qt u ≤ 0) ∧
       (9 / 10 ≤ u ∧ u ≤ 1 → 0 ≤ Qt u)) ∧
     (∀ M : ℝ, 1 ≤ M * L1Qt → 2778300 / 401203 ≤ M) ∧
     (864000 / 124789 : ℝ) < 2778300 / 401203) ∧
    (let r1 : ℝ := 1 / 4; let r2 : ℝ := 1 / 2; let r3 : ℝ := 3 / 4
     let m0 : ℝ := -25 / 3; let m1 : ℝ := 23 / 3; let m2 : ℝ := -13 / 3; let m3 : ℝ := 1
     let G0 := fun t : ℝ => t ^ 3 / 6 + m0 * t ^ 4 / 24
     let G0' := fun t : ℝ => t ^ 2 / 2 + m0 * t ^ 3 / 6
     let G0'' := fun t : ℝ => t + m0 * t ^ 2 / 2
     let G0''' := fun t : ℝ => 1 + m0 * t
     let G1 := fun t : ℝ => G0 t + (m1 - m0) * (t - r1) ^ 4 / 24
     let G1' := fun t : ℝ => G0' t + (m1 - m0) * (t - r1) ^ 3 / 6
     let G1'' := fun t : ℝ => G0'' t + (m1 - m0) * (t - r1) ^ 2 / 2
     let G1''' := fun t : ℝ => G0''' t + (m1 - m0) * (t - r1)
     let G2 := fun t : ℝ => G1 t + (m2 - m1) * (t - r2) ^ 4 / 24
     let G2' := fun t : ℝ => G1' t + (m2 - m1) * (t - r2) ^ 3 / 6
     let G2'' := fun t : ℝ => G1'' t + (m2 - m1) * (t - r2) ^ 2 / 2
     let G2''' := fun t : ℝ => G1''' t + (m2 - m1) * (t - r2)
     let G3 := fun t : ℝ => G2 t + (m3 - m2) * (t - r3) ^ 4 / 24
     let G3' := fun t : ℝ => G2' t + (m3 - m2) * (t - r3) ^ 3 / 6
     let G3'' := fun t : ℝ => G2'' t + (m3 - m2) * (t - r3) ^ 2 / 2
     let G3''' := fun t : ℝ => G2''' t + (m3 - m2) * (t - r3)
     (G0 0 = 0 ∧ G0' 0 = 0 ∧ G0'' 0 = 0 ∧ G0''' 0 = 1) ∧
     (G1 r1 = G0 r1 ∧ G1' r1 = G0' r1 ∧ G1'' r1 = G0'' r1 ∧ G1''' r1 = G0''' r1) ∧
     (G2 r2 = G1 r2 ∧ G2' r2 = G1' r2 ∧ G2'' r2 = G1'' r2 ∧ G2''' r2 = G1''' r2) ∧
     (G3 r3 = G2 r3 ∧ G3' r3 = G2' r3 ∧ G3'' r3 = G2'' r3 ∧ G3''' r3 = G2''' r3) ∧
     (G3 1 = 0 ∧ G3' 1 = 0 ∧ G3'' 1 = 0 ∧ G3''' 1 = 0) ∧
     (|m0| ≤ 25 / 3 ∧ |m1| ≤ 25 / 3 ∧ |m2| ≤ 25 / 3 ∧ |m3| ≤ 25 / 3) ∧
     (25 / 3 : ℝ) < 16) ∧
    (let r1 : ℝ := 3 / 10; let r2 : ℝ := 5 / 8; let r3 : ℝ := 9 / 10
     let s0 : ℝ := -317 / 45; let s1 : ℝ := 27403 / 4095
     let s2 : ℝ := -4295 / 693; let s3 : ℝ := 45 / 7
     let G0 := fun t : ℝ => t ^ 3 / 6 + s0 * t ^ 4 / 24
     let G0' := fun t : ℝ => t ^ 2 / 2 + s0 * t ^ 3 / 6
     let G0'' := fun t : ℝ => t + s0 * t ^ 2 / 2
     let G0''' := fun t : ℝ => 1 + s0 * t
     let G1 := fun t : ℝ => G0 t + (s1 - s0) * (t - r1) ^ 4 / 24
     let G1' := fun t : ℝ => G0' t + (s1 - s0) * (t - r1) ^ 3 / 6
     let G1'' := fun t : ℝ => G0'' t + (s1 - s0) * (t - r1) ^ 2 / 2
     let G1''' := fun t : ℝ => G0''' t + (s1 - s0) * (t - r1)
     let G2 := fun t : ℝ => G1 t + (s2 - s1) * (t - r2) ^ 4 / 24
     let G2' := fun t : ℝ => G1' t + (s2 - s1) * (t - r2) ^ 3 / 6
     let G2'' := fun t : ℝ => G1'' t + (s2 - s1) * (t - r2) ^ 2 / 2
     let G2''' := fun t : ℝ => G1''' t + (s2 - s1) * (t - r2)
     let G3 := fun t : ℝ => G2 t + (s3 - s2) * (t - r3) ^ 4 / 24
     let G3' := fun t : ℝ => G2' t + (s3 - s2) * (t - r3) ^ 3 / 6
     let G3'' := fun t : ℝ => G2'' t + (s3 - s2) * (t - r3) ^ 2 / 2
     let G3''' := fun t : ℝ => G2''' t + (s3 - s2) * (t - r3)
     (G0 0 = 0 ∧ G0' 0 = 0 ∧ G0'' 0 = 0 ∧ G0''' 0 = 1) ∧
     (G1 r1 = G0 r1 ∧ G1' r1 = G0' r1 ∧ G1'' r1 = G0'' r1 ∧ G1''' r1 = G0''' r1) ∧
     (G2 r2 = G1 r2 ∧ G2' r2 = G1' r2 ∧ G2'' r2 = G1'' r2 ∧ G2''' r2 = G1''' r2) ∧
     (G3 r3 = G2 r3 ∧ G3' r3 = G2' r3 ∧ G3'' r3 = G2'' r3 ∧ G3''' r3 = G2''' r3) ∧
     (G3 1 = 0 ∧ G3' 1 = 0 ∧ G3'' 1 = 0 ∧ G3''' 1 = 0) ∧
     (|s0| ≤ 317 / 45 ∧ |s1| ≤ 317 / 45 ∧ |s2| ≤ 317 / 45 ∧ |s3| ≤ 317 / 45) ∧
     (317 / 45 : ℝ) * (227 / 100) < 16) ∧
    (let q1 : ℝ := 3 / 10; let q2 : ℝ := 9 / 14; let q3 : ℝ := 9 / 10
     let t0 : ℝ := -7; let t1 : ℝ := 179 / 28
     let t2 : ℝ := -2188 / 315; let t3 : ℝ := 243 / 35
     let G0 := fun t : ℝ => t ^ 3 / 6 + t0 * t ^ 4 / 24
     let G0' := fun t : ℝ => t ^ 2 / 2 + t0 * t ^ 3 / 6
     let G0'' := fun t : ℝ => t + t0 * t ^ 2 / 2
     let G0''' := fun t : ℝ => 1 + t0 * t
     let G1 := fun t : ℝ => G0 t + (t1 - t0) * (t - q1) ^ 4 / 24
     let G1' := fun t : ℝ => G0' t + (t1 - t0) * (t - q1) ^ 3 / 6
     let G1'' := fun t : ℝ => G0'' t + (t1 - t0) * (t - q1) ^ 2 / 2
     let G1''' := fun t : ℝ => G0''' t + (t1 - t0) * (t - q1)
     let G2 := fun t : ℝ => G1 t + (t2 - t1) * (t - q2) ^ 4 / 24
     let G2' := fun t : ℝ => G1' t + (t2 - t1) * (t - q2) ^ 3 / 6
     let G2'' := fun t : ℝ => G1'' t + (t2 - t1) * (t - q2) ^ 2 / 2
     let G2''' := fun t : ℝ => G1''' t + (t2 - t1) * (t - q2)
     let G3 := fun t : ℝ => G2 t + (t3 - t2) * (t - q3) ^ 4 / 24
     let G3' := fun t : ℝ => G2' t + (t3 - t2) * (t - q3) ^ 3 / 6
     let G3'' := fun t : ℝ => G2'' t + (t3 - t2) * (t - q3) ^ 2 / 2
     let G3''' := fun t : ℝ => G2''' t + (t3 - t2) * (t - q3)
     (G0 0 = 0 ∧ G0' 0 = 0 ∧ G0'' 0 = 0 ∧ G0''' 0 = 1) ∧
     (G1 q1 = G0 q1 ∧ G1' q1 = G0' q1 ∧ G1'' q1 = G0'' q1 ∧ G1''' q1 = G0''' q1) ∧
     (G2 q2 = G1 q2 ∧ G2' q2 = G1' q2 ∧ G2'' q2 = G1'' q2 ∧ G2''' q2 = G1''' q2) ∧
     (G3 q3 = G2 q3 ∧ G3' q3 = G2' q3 ∧ G3'' q3 = G2'' q3 ∧ G3''' q3 = G2''' q3) ∧
     (G3 1 = 0 ∧ G3' 1 = 0 ∧ G3'' 1 = 0 ∧ G3''' 1 = 0) ∧
     (|t0| ≤ 7 ∧ |t1| ≤ 7 ∧ |t2| ≤ 7 ∧ |t3| ≤ 7) ∧
     (7 : ℝ) < 317 / 45) ∧
    (((15 / 16 : ℝ) + 15 / 16 + (-27 / 8) = -3 / 2) ∧
     ((1 : ℝ) + (-25 / 32) + 43 / 8 + (-227 / 32) = -3 / 2) ∧
     ((37 / 32 : ℝ) + 31 / 16 + (-235 / 32) + 305 / 16 + (-261 / 16) = -3 / 2) ∧
     ((0 : ℝ) / 4 + 3 * 0 ^ 3 / 4 = 0 ∧ (1 : ℝ) / 4 + 3 * 1 ^ 3 / 4 = 1 ∧
      (1 / 4 : ℝ) + 9 * 0 ^ 2 / 4 = 1 / 4)) := by
  have hsp1 := quartic_four_piece_spline_from_moments (1 / 4) (1 / 2) (3 / 4)
    (-25 / 3) (23 / 3) (-13 / 3) 1 (25 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsp2 := quartic_four_piece_spline_from_moments (3 / 10) (5 / 8) (9 / 10)
    (-317 / 45) (27403 / 4095) (-4295 / 693) (45 / 7) (317 / 45)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsp3 := quartic_four_piece_spline_from_moments (3 / 10) (9 / 14) (9 / 10)
    (-7) (179 / 28) (-2188 / 315) (243 / 35) 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ⟨hsp1.2.1, hsp1.2.2.1, hsp1.2.2.2.1, hsp1.2.2.2.2.1, hsp1.2.2.2.2.2.1, hsp1.2.2.2.2.2.2, by norm_num⟩,
    ⟨hsp2.2.1, hsp2.2.2.1, hsp2.2.2.2.1, hsp2.2.2.2.2.1, hsp2.2.2.2.2.2.1, hsp2.2.2.2.2.2.2, by norm_num⟩,
    ⟨hsp3.2.1, hsp3.2.2.1, hsp3.2.2.2.1, hsp3.2.2.2.2.1, hsp3.2.2.2.2.2.1, hsp3.2.2.2.2.2.2, by norm_num⟩,
    by norm_num⟩
  dsimp only
  have hL1 : -(-((3 / 10 : ℝ)) + 272 / 90 * (3 / 10) ^ 2 - 292 / 81 * (3 / 10) ^ 3 +
      40 / 27 * (3 / 10) ^ 4 - (-0 + 272 / 90 * 0 ^ 2 - 292 / 81 * 0 ^ 3 + 40 / 27 * 0 ^ 4)) +
      (-((5 / 8 : ℝ)) + 272 / 90 * (5 / 8) ^ 2 - 292 / 81 * (5 / 8) ^ 3 + 40 / 27 * (5 / 8) ^ 4 -
        (-((3 / 10 : ℝ)) + 272 / 90 * (3 / 10) ^ 2 - 292 / 81 * (3 / 10) ^ 3 + 40 / 27 * (3 / 10) ^ 4)) -
      (-((9 / 10 : ℝ)) + 272 / 90 * (9 / 10) ^ 2 - 292 / 81 * (9 / 10) ^ 3 + 40 / 27 * (9 / 10) ^ 4 -
        (-((5 / 8 : ℝ)) + 272 / 90 * (5 / 8) ^ 2 - 292 / 81 * (5 / 8) ^ 3 + 40 / 27 * (5 / 8) ^ 4)) +
      (-1 + 272 / 90 * 1 ^ 2 - 292 / 81 * 1 ^ 3 + 40 / 27 * 1 ^ 4 -
        (-((9 / 10 : ℝ)) + 272 / 90 * (9 / 10) ^ 2 - 292 / 81 * (9 / 10) ^ 3 + 40 / 27 * (9 / 10) ^ 4)) =
      124789 / 864000 := by norm_num
  have hL1t : -(-((3 / 10 : ℝ)) + 3 * (3 / 10) ^ 2 - 860 / 243 * (3 / 10) ^ 3 +
      350 / 243 * (3 / 10) ^ 4 - (-0 + 3 * 0 ^ 2 - 860 / 243 * 0 ^ 3 + 350 / 243 * 0 ^ 4)) +
      (-((9 / 14 : ℝ)) + 3 * (9 / 14) ^ 2 - 860 / 243 * (9 / 14) ^ 3 + 350 / 243 * (9 / 14) ^ 4 -
        (-((3 / 10 : ℝ)) + 3 * (3 / 10) ^ 2 - 860 / 243 * (3 / 10) ^ 3 + 350 / 243 * (3 / 10) ^ 4)) -
      (-((9 / 10 : ℝ)) + 3 * (9 / 10) ^ 2 - 860 / 243 * (9 / 10) ^ 3 + 350 / 243 * (9 / 10) ^ 4 -
        (-((9 / 14 : ℝ)) + 3 * (9 / 14) ^ 2 - 860 / 243 * (9 / 14) ^ 3 + 350 / 243 * (9 / 14) ^ 4)) +
      (-1 + 3 * 1 ^ 2 - 860 / 243 * 1 ^ 3 + 350 / 243 * 1 ^ 4 -
        (-((9 / 10 : ℝ)) + 3 * (9 / 10) ^ 2 - 860 / 243 * (9 / 10) ^ 3 + 350 / 243 * (9 / 10) ^ 4)) =
      401203 / 2778300 := by norm_num
  refine ⟨by norm_num, hL1, fun u => by ring, fun _ _ _ _ h0 h1 h2 h3 => by rw [h0, h1, h2, h3]; norm_num,
    ?_, fun M hM => by rw [hL1] at hM; linarith, by norm_num,
    by norm_num, hL1t, fun u => by ring, ?_, fun M hM => by rw [hL1t] at hM; linarith, by norm_num⟩
  · intro u
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨_, hhi⟩
      have hp : 0 ≤ (1 - (10 / 3 : ℝ) * u) * (1 - (8 / 5) * u) * (1 - (10 / 9) * u) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    · intro ⟨hlo, hhi⟩
      have hp : 0 ≤ ((10 / 3 : ℝ) * u - 1) * (1 - (8 / 5) * u) * (1 - (10 / 9) * u) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    · intro ⟨hlo, hhi⟩
      have hp : 0 ≤ ((10 / 3 : ℝ) * u - 1) * ((8 / 5) * u - 1) * (1 - (10 / 9) * u) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    · intro ⟨hlo, _⟩
      have hp : 0 ≤ ((10 / 3 : ℝ) * u - 1) * ((8 / 5) * u - 1) * ((10 / 9) * u - 1) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
  · intro u
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨_, hhi⟩
      have hp : 0 ≤ (1 - (10 / 3 : ℝ) * u) * (1 - (14 / 9) * u) * (1 - (10 / 9) * u) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    · intro ⟨hlo, hhi⟩
      have hp : 0 ≤ ((10 / 3 : ℝ) * u - 1) * (1 - (14 / 9) * u) * (1 - (10 / 9) * u) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    · intro ⟨hlo, hhi⟩
      have hp : 0 ≤ ((10 / 3 : ℝ) * u - 1) * ((14 / 9) * u - 1) * (1 - (10 / 9) * u) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    · intro ⟨hlo, _⟩
      have hp : 0 ≤ ((10 / 3 : ℝ) * u - 1) * ((14 / 9) * u - 1) * ((10 / 9) * u - 1) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith

end StretchedShockSplineFrontiers
end Mhd
