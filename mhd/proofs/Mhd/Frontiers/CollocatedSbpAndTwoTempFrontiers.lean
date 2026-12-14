import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CollocatedSbpTwoTemp and In-House Frontier Theorems

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (CollocatedSbpTwoTemp H1a/H1b & Two-Temperature Sonic-Obstruction Trichotomy,
   Small-`a` Collapse & Curved-Wedge Real-Root Obstruction)**
   - `completed_square_identity`
   - `sonic_obstruction_regime1`
   - `weak_material_specialization`
   - `sonic_obstruction_regime2_boundary_minimum`
   - `small_a_collapse_for_all_shocks`
   - `curved_wedge_real_root_obstruction`
2. **Section 2 (CollocatedSbpTwoTemp H3a/H3b & Trace-Free 3x3 Jacobian Envelopes,
   Width-4 Quadratic C^2 Parity Rigidity, and Degree-9 `B9` Exact Algebraic Identities)**
   - `trace_free_diagonal_bounds`
   - `trace_free_3x3_envelopes`
   - `width4_c2_quadratic_parity_rigidity`
   - `b9_1_1_exact_algebraic_identities`
   - `b9_1_54_exact_algebraic_identities`
3. **Section 3 (CollocatedSbpTwoTemp H4 & Collocated SBP Exact Two-Point Maxwell Stress,
   Normal-Only Wall Traction, Work Balance, Midpoint Helicity Conservation, Assembled All-`n`
   SBP 4/2 Interior Injectivity, and 3D Tensor-Product Divergence 8D Checkerboard Cokernel No-Go)**
   - `two_point_maxwell_stress_identity`
   - `normal_only_wall_traction`
   - `work_balance_and_midpoint_identities`
   - `midpoint_helicity_conservation`
   - `sbp_curl_conducting_wall_self_adjoint`
   - `sbp_conducting_wall_midpoint_helicity`
   - `sbp42_assembled_interior_injectivity`
   - `universal_collocated_sbp_3d_checkerboard_nogo`
-/

namespace Mhd
namespace CollocatedSbpAndTwoTempFrontiers

open scoped BigOperators

/-! ## Section 1: CollocatedSbpTwoTemp H1a/H1b & (2T Sonic Trichotomy & Wedge Obstruction) -/

/-- The general `(a, alpha)` sonic-compatibility quadratic evaluated at `u` for a 2T shock
with momentum flux `J` and full shock velocity jump `d = u_- - u_+` (half-width `d/2`,
endpoints `u_+/- = 5J/8 -/+ d/2`):
`C_{a,alpha}(u) = d^2/2 - 2(u - 5J/8)^2 - (2/3) a alpha (5J/2 - 4u)(7u - 4J)`.
At `(a = 1/2, alpha = 5/2)` this reproduces CollocatedSbpTwoTemp's exact
`C(u) = (64/3)(u - 305J/512)^2 + d^2/2 - (75/4096) J^2`. -/
noncomputable def sonicCompatQuad (a alpha J d u : ℝ) : ℝ :=
  d ^ 2 / 2 - 2 * (u - 5 * J / 8) ^ 2 - (2 / 3) * a * alpha * (5 * J / 2 - 4 * u) * (7 * u - 4 * J)

/-- exact cleared-denominator completed-square identity for the sonic-compatibility
margin `C_{a,alpha}(u) - (1 - a) d^2 / 2`. -/
theorem completed_square_identity (a alpha J d u : ℝ) :
    96 * (28 * a * alpha - 3) * (sonicCompatQuad a alpha J d u - (1 - a) * d ^ 2 / 2) =
      (8 * (28 * a * alpha - 3) * u - (134 * a * alpha - 15) * J) ^ 2 +
        12 * a * (4 * (28 * a * alpha - 3) * d ^ 2 - 3 * a * alpha ^ 2 * J ^ 2) := by
  unfold sonicCompatQuad
  ring

/-- Regime 1 (`a * alpha > 3/22`, hence `28 a alpha > 3`):
if `a > 0`, `a * alpha > 3/22`, and `4 (28 a alpha - 3) d^2 > 3 a alpha^2 J^2`, then
`C_{a,alpha}(u) > (1 - a) d^2 / 2` for EVERY `u : ℝ` (all-`lambda` smooth-shock exclusion). -/
theorem sonic_obstruction_regime1
    (a alpha J d u : ℝ)
    (ha : 0 < a)
    (hreg : (3 / 22 : ℝ) < a * alpha)
    (hgap : 3 * a * alpha ^ 2 * J ^ 2 < 4 * (28 * a * alpha - 3) * d ^ 2) :
    (1 - a) * d ^ 2 / 2 < sonicCompatQuad a alpha J d u := by
  have hpos : 0 < 28 * a * alpha - 3 := by linarith
  have hsq : 0 ≤ (8 * (28 * a * alpha - 3) * u - (134 * a * alpha - 15) * J) ^ 2 :=
    sq_nonneg _
  have hprod : 0 < 12 * a * (4 * (28 * a * alpha - 3) * d ^ 2 - 3 * a * alpha ^ 2 * J ^ 2) := by
    have h1 : 0 < 12 * a := by linarith
    have h2 : 0 < 4 * (28 * a * alpha - 3) * d ^ 2 - 3 * a * alpha ^ 2 * J ^ 2 := by linarith
    exact mul_pos h1 h2
  have hlhs : 0 < 96 * (28 * a * alpha - 3) *
      (sonicCompatQuad a alpha J d u - (1 - a) * d ^ 2 / 2) := by
    rw [completed_square_identity]
    linarith
  have hcoeff : 0 < 96 * (28 * a * alpha - 3) := by linarith
  nlinarith

/-- Unconditional CollocatedSbpTwoTemp weak-material specialization (`a = 1/2, alpha = 5/2`):
1. For ALL `J, d, u : ℝ`, `C(u) = (64/3)(u - 305J/512)^2 + d^2/2 - (75/4096) J^2`.
2. The Regime-1 strict-gap inequality specializes identically to `75 J^2 < 1024 d^2`.
3. At `s = 2` (`J = 13/10, d = 3/8`), the gap equals `69/16384 > 0`. -/
theorem weak_material_specialization (J d u : ℝ) :
    (sonicCompatQuad (1 / 2) (5 / 2) J d u =
      (64 / 3) * (u - 305 * J / 512) ^ 2 + d ^ 2 / 2 - (75 / 4096) * J ^ 2) ∧
    ((3 * (1 / 2 : ℝ) * (5 / 2) ^ 2 * J ^ 2 < 4 * (28 * (1 / 2) * (5 / 2) - 3) * d ^ 2) ↔
      (75 * J ^ 2 < 1024 * d ^ 2)) ∧
    ((3 / 8 : ℝ) ^ 2 / 4 - (75 / 4096 : ℝ) * (13 / 10 : ℝ) ^ 2 = 69 / 16384) := by
  refine ⟨?_, ?_, by norm_num⟩
  · unfold sonicCompatQuad
    ring
  · constructor <;> intro h <;> linarith

/-- Regime 2 (`a * alpha <= 3/22`): on the entire admissible interval `u in [J/2, 5J/8]`,
the sonic-compatibility quadratic attains its minimum at the left positivity boundary `u = J/2`.
Hence `48 a d^2 > (3 - 16 a alpha) J^2` is necessary and sufficient for `C_{a,alpha}(u) > (1-a)d^2/2`
across `[J/2, 5J/8]`. -/
theorem sonic_obstruction_regime2_boundary_minimum
    (a alpha J d u : ℝ)
    (hreg : a * alpha ≤ 3 / 22)
    (hu_lo : J / 2 ≤ u)
    (hu_hi : u ≤ 5 * J / 8) :
    sonicCompatQuad a alpha J d (J / 2) ≤ sonicCompatQuad a alpha J d u ∧
    (sonicCompatQuad a alpha J d (J / 2) - (1 - a) * d ^ 2 / 2 =
      (48 * a * d ^ 2 - (3 - 16 * a * alpha) * J ^ 2) / 96) := by
  constructor
  · have hx0 : 0 ≤ u - J / 2 := by linarith
    have hy0 : 0 ≤ 5 * J / 8 - u := by linarith
    set x : ℝ := u - J / 2
    set y : ℝ := 5 * J / 8 - u
    have hx : 0 ≤ x := hx0
    have hy : 0 ≤ y := hy0
    have hdiff : sonicCompatQuad a alpha J d u - sonicCompatQuad a alpha J d (J / 2) =
        (2 / 3) * x * ((3 - 16 * a * alpha) * x + (6 - 44 * a * alpha) * y) := by
      unfold sonicCompatQuad
      simp only [x, y]
      ring
    have hc1 : 0 ≤ 3 - 16 * a * alpha := by linarith
    have hc2 : 0 ≤ 6 - 44 * a * alpha := by linarith
    have hnonneg : 0 ≤ (2 / 3) * x * ((3 - 16 * a * alpha) * x + (6 - 44 * a * alpha) * y) := by
      positivity
    linarith
  · unfold sonicCompatQuad
    ring

/-- Regime 3 (Small-`a` Collapse Theorem): since every `s > 1` shock satisfies
`0 <= d < (3/4) J`, whenever `0 < a` and `a * (27 + 16 * alpha) <= 3` (e.g., `a <= 3/67`
for weak Spitzer `alpha = 5/2` or `a <= 3/43` for canonical `alpha = 1`), the boundary margin
at `u = J/2` is strictly negative, so the all-`lambda` sonic-compatibility obstruction collapses
completely for ALL shock strengths `s > 1`. -/
theorem small_a_collapse_for_all_shocks
    (a alpha J d : ℝ)
    (ha : 0 < a)
    (hJ : 0 < J)
    (hd0 : 0 ≤ d)
    (hd : d < (3 / 4) * J)
    (hsmall : a * (27 + 16 * alpha) ≤ 3) :
    sonicCompatQuad a alpha J d (J / 2) < (1 - a) * d ^ 2 / 2 := by
  have hval : sonicCompatQuad a alpha J d (J / 2) - (1 - a) * d ^ 2 / 2 =
      (48 * a * d ^ 2 - (3 - 16 * a * alpha) * J ^ 2) / 96 := by
    unfold sonicCompatQuad
    ring
  have hd2 : d ^ 2 < (9 / 16) * J ^ 2 := by
    have h1 : d ^ 2 < ((3 / 4) * J) ^ 2 := by nlinarith
    linarith
  have h48 : 48 * a * d ^ 2 < 27 * a * J ^ 2 := by
    have h48a : 0 < 48 * a := by linarith
    nlinarith
  have hsmallJ : 27 * a * J ^ 2 ≤ (3 - 16 * a * alpha) * J ^ 2 := by
    have hJ2 : 0 < J ^ 2 := sq_pos_of_pos hJ
    nlinarith
  linarith

/-- Curved-Wedge Real-Root Obstruction:
On CollocatedSbpTwoTemp's curved-wedge lower boundary `G(u, z) = u^2 + (10/3) a T z = 0` with `T = theta + p z`
(`a > 0`, `T > 0`), eliminating `z` yields `10 a T^2 - 10 a theta T + 3 p u^2 = 0`, whose real
discriminant requires `5 a theta^2 >= 6 p u^2`.
- At `s = 19/15` (`d = 3/19`), `v = 4/7`: `6 p u^2 / (5 theta^2) = 1/5` exactly, ruling out
  any real `G = 0` lower boundary for `a < 1/5` (in particular at `a = 1/10`).
- At `s = 6/5` (`d = 1/8`), `v = 1/2`: `6 p u^2 / (5 theta^2) = 16/135 > 1/10`. -/
theorem curved_wedge_real_root_obstruction
    (a u z T theta p : ℝ)
    (ha : 0 < a)
    (hG : u ^ 2 + (10 / 3) * a * T * z = 0)
    (hstate : T = theta + p * z) :
    6 * p * u ^ 2 ≤ 5 * a * theta ^ 2 ∧
    (let d1 : ℝ := 3 / 19
     let v1 : ℝ := 4 / 7
     let u1 : ℝ := 1 - d1 + d1 * v1
     let j1 : ℝ := (8 - 4 * d1) / 5
     let p1 : ℝ := 2 * (1 - u1) * (u1 - 1 + d1)
     let th1 : ℝ := u1 * (j1 - u1) / 2
     (6 * p1 * u1 ^ 2) / (5 * th1 ^ 2) = 1 / 5) ∧
    (let d2 : ℝ := 1 / 8
     let v2 : ℝ := 1 / 2
     let u2 : ℝ := 1 - d2 + d2 * v2
     let j2 : ℝ := (8 - 4 * d2) / 5
     let p2 : ℝ := 2 * (1 - u2) * (u2 - 1 + d2)
     let th2 : ℝ := u2 * (j2 - u2) / 2
     (6 * p2 * u2 ^ 2) / (5 * th2 ^ 2) = 16 / 135 ∧ (1 / 10 : ℝ) < 16 / 135) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have hquad : 10 * a * T ^ 2 - 10 * a * theta * T + 3 * p * u ^ 2 = 0 := by
    have hmul : 10 * a * T * (T - theta) = 10 * a * T * (p * z) := by
      rw [hstate]; ring
    have hG3 : 3 * u ^ 2 + 10 * a * T * z = 0 := by linarith
    have hG3p : 3 * p * u ^ 2 + 10 * a * T * (p * z) = 0 := by
      calc
        3 * p * u ^ 2 + 10 * a * T * (p * z) = p * (3 * u ^ 2 + 10 * a * T * z) := by ring
        _ = 0 := by rw [hG3]; ring
    linarith
  have hsq : 0 ≤ (2 * T - theta) ^ 2 := sq_nonneg _
  have hdisc : 5 * a * (2 * T - theta) ^ 2 = 5 * a * theta ^ 2 - 6 * p * u ^ 2 := by
    linarith
  have hnn : 0 ≤ 5 * a * (2 * T - theta) ^ 2 := by positivity
  linarith

/-! ## Section 2: CollocatedSbpTwoTemp H3a/H3b & (Trace-Free Envelopes, Parity Rigidity & B9) -/

/-- Scalar diagonal helper for `trace_free_3x3_envelopes`:
for any trace-free triple `(a, b, c)` (`a + b + c = 0`) with entry cap `|a|, |b|, |c| <= m`,
`|a| + |b| + |c| <= 2 m` and `a^2 + b^2 + c^2 <= 2 m^2` (sharp at `(m, -m, 0)`). -/
theorem trace_free_diagonal_bounds
    (a b c m : ℝ)
    (htr : a + b + c = 0)
    (ha : |a| ≤ m) (hb : |b| ≤ m) (hc : |c| ≤ m) :
    (|a| + |b| + |c| ≤ 2 * m) ∧
    (a ^ 2 + b ^ 2 + c ^ 2 ≤ 2 * m ^ 2) := by
  have hha := abs_le.mp ha
  have hhb := abs_le.mp hb
  have hhc := abs_le.mp hc
  constructor
  · rcases le_total 0 a with ha0 | ha0 <;>
    rcases le_total 0 b with hb0 | hb0 <;>
    rcases le_total 0 c with hc0 | hc0 <;>
    simp [abs_of_nonneg, abs_of_nonpos, ha0, hb0, hc0] <;> linarith
  · rcases le_total 0 a with ha0 | ha0 <;>
    rcases le_total 0 b with hb0 | hb0 <;>
    rcases le_total 0 c with hc0 | hc0 <;>
    nlinarith [htr, hha.1, hha.2, hhb.1, hhb.2, hhc.1, hhc.2]

/-- CollocatedSbpTwoTemp H3a exact `3 x 3` trace-free matrix Jacobian envelopes:
1. Under uniform entry cap `|A_{ij}| <= m` with `A_{00} + A_{11} + A_{22} = 0`:
   `sum_{i,j} |A_{ij}| <= 8 m` and `sum_{i,j} A_{ij}^2 <= 8 m^2`.
2. Under row `L^1` cap `sum_j |A_{ij}| <= U` (for every row `i`):
   `sum_{i,j} |A_{ij}| <= 3 U` and `sum_{i,j} A_{ij}^2 <= 3 U^2`. -/
theorem trace_free_3x3_envelopes
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ m : ℝ, A 0 0 + A 1 1 + A 2 2 = 0 → (∀ i j, |A i j| ≤ m) →
      (∑ i : Fin 3, ∑ j : Fin 3, |A i j| ≤ 8 * m) ∧
      (∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2 ≤ 8 * m ^ 2)) ∧
    (∀ U : ℝ, (∀ i : Fin 3, ∑ j : Fin 3, |A i j| ≤ U) →
      (∑ i : Fin 3, ∑ j : Fin 3, |A i j| ≤ 3 * U) ∧
      (∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2 ≤ 3 * U ^ 2)) := by
  constructor
  · intro m htr hcap
    have hdiag := trace_free_diagonal_bounds (A 0 0) (A 1 1) (A 2 2) m htr
      (hcap 0 0) (hcap 1 1) (hcap 2 2)
    have hsq : ∀ i j : Fin 3, (A i j) ^ 2 ≤ m ^ 2 := by
      intro i j
      have h := abs_le.mp (hcap i j)
      nlinarith
    simp only [Fin.sum_univ_three]
    refine ⟨?_, ?_⟩
    · linarith [hdiag.1, hcap 0 1, hcap 0 2, hcap 1 0, hcap 1 2, hcap 2 0, hcap 2 1]
    · linarith [hdiag.2, hsq 0 1, hsq 0 2, hsq 1 0, hsq 1 2, hsq 2 0, hsq 2 1]
  · intro U hrow
    have hrow_sq : ∀ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2 ≤ U ^ 2 := by
      intro i
      have hr := hrow i
      simp only [Fin.sum_univ_three] at hr ⊢
      have ha0 : 0 ≤ |A i 0| := abs_nonneg _
      have ha1 : 0 ≤ |A i 1| := abs_nonneg _
      have ha2 : 0 ≤ |A i 2| := abs_nonneg _
      have hsum_nn : 0 ≤ |A i 0| + |A i 1| + |A i 2| := by linarith
      have hsq_le : (|A i 0| + |A i 1| + |A i 2|) ^ 2 ≤ U ^ 2 := by nlinarith
      have hcross : (A i 0) ^ 2 + (A i 1) ^ 2 + (A i 2) ^ 2 ≤
          (|A i 0| + |A i 1| + |A i 2|) ^ 2 := by
        have hs0 : (A i 0) ^ 2 = |A i 0| ^ 2 := (sq_abs _).symm
        have hs1 : (A i 1) ^ 2 = |A i 1| ^ 2 := (sq_abs _).symm
        have hs2 : (A i 2) ^ 2 = |A i 2| ^ 2 := (sq_abs _).symm
        rw [hs0, hs1, hs2]
        nlinarith [mul_nonneg ha0 ha1, mul_nonneg ha1 ha2, mul_nonneg ha2 ha0]
      linarith
    simp only [Fin.sum_univ_three]
    refine ⟨?_, ?_⟩
    · have r0 := hrow 0; have r1 := hrow 1; have r2 := hrow 2
      simp only [Fin.sum_univ_three] at r0 r1 r2
      linarith
    · have q0 := hrow_sq 0; have q1 := hrow_sq 1; have q2 := hrow_sq 2
      simp only [Fin.sum_univ_three] at q0 q1 q2
      linarith

/-- Width-4 Quadratic `C^2` Parity Rigidity Theorem (proved directly from degree `<= 9`
coefficients and the 6 `C^2` endpoint value/derivative vanishing conditions):
1. Any 4-node bulk perturbation `(d_0, d_1, d_2, d_3)` annihilating quadratic moments
   (`sum_{j=0}^3 (j - 1)^m d_j = 0` for `m = 0, 1, 2`) satisfies
   `(d_0, d_1, d_2, d_3) = (g, -3 g, 3 g, -g)` with `g = d_0`.
2. Any degree `<= 9` polynomial `p(t) = sum_{k=0}^9 a_k t^k` satisfying the 6 `C^2` endpoint
   conditions `p(0) = p'(0) = p''(0) = 0` and `p(1) = p'(1) = p''(1) = 0` factors identically as
   `p(t) = t^3 * (1 - t)^3 * (b_0 + b_1 s + b_2 s^2 + b_3 s^3)` (`s = 2t - 1`) with `b_3 = -a_9 / 8`.
3. Under reflection symmetry `p(1 - t) = -p(t)` (equivalent to `d_3(1 - t) = d_0(t)` for
   `(p, -3p, 3p, -p)`), `b_0 = 0` and `b_2 = 0` identically.
4. Consequently, for EVERY reflection-symmetric `C^2` degree `<= 8` perturbation (`a_9 = 0`),
   `b_3 = 0` as well, so `p(t) = b_1 * t^3 * (1 - t)^3 * (2t - 1)` (degree `<= 7`), proving
   that degree 6 and degree 8 add ZERO reflection-symmetric `C^2` freedom. -/
theorem width4_c2_quadratic_parity_rigidity :
    (∀ d0 d1 d2 d3 : ℝ,
      d0 + d1 + d2 + d3 = 0 →
      (-1) * d0 + 0 * d1 + 1 * d2 + 2 * d3 = 0 →
      1 * d0 + 0 * d1 + 1 * d2 + 4 * d3 = 0 →
      d1 = -3 * d0 ∧ d2 = 3 * d0 ∧ d3 = -d0) ∧
    (∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ,
      let p : ℝ → ℝ := fun t =>
        a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4 + a5 * t ^ 5 +
        a6 * t ^ 6 + a7 * t ^ 7 + a8 * t ^ 8 + a9 * t ^ 9
      let dp : ℝ → ℝ := fun t =>
        a1 + 2 * a2 * t + 3 * a3 * t ^ 2 + 4 * a4 * t ^ 3 + 5 * a5 * t ^ 4 +
        6 * a6 * t ^ 5 + 7 * a7 * t ^ 6 + 8 * a8 * t ^ 7 + 9 * a9 * t ^ 8
      let d2p : ℝ → ℝ := fun t =>
        2 * a2 + 6 * a3 * t + 12 * a4 * t ^ 2 + 20 * a5 * t ^ 3 +
        30 * a6 * t ^ 4 + 42 * a7 * t ^ 5 + 56 * a8 * t ^ 6 + 72 * a9 * t ^ 7
      p 0 = 0 → dp 0 = 0 → d2p 0 = 0 →
      p 1 = 0 → dp 1 = 0 → d2p 1 = 0 →
      ∃ b0 b1 b2 b3 : ℝ,
        b3 = -a9 / 8 ∧
        (∀ t : ℝ, p t = t ^ 3 * (1 - t) ^ 3 *
          (b0 + b1 * (2 * t - 1) + b2 * (2 * t - 1) ^ 2 + b3 * (2 * t - 1) ^ 3)) ∧
        ((∀ t : ℝ, p (1 - t) = -p t) →
          b0 = 0 ∧ b2 = 0 ∧
          (a9 = 0 → ∀ t : ℝ, p t = b1 * t ^ 3 * (1 - t) ^ 3 * (2 * t - 1)))) := by
  constructor
  · intro d0 d1 d2 d3 h0 h1 h2
    refine ⟨by linarith, by linarith, by linarith⟩
  · intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 p dp d2p hp0 hdp0 hd2p0 hp1 hdp1 hd2p1
    have ha0 : a0 = 0 := by dsimp only [p] at hp0; linarith
    have ha1 : a1 = 0 := by dsimp only [dp] at hdp0; linarith
    have ha2 : a2 = 0 := by dsimp only [d2p] at hd2p0; linarith
    have h1 : a3 + a4 + a5 + a6 + a7 + a8 + a9 = 0 := by
      dsimp only [p] at hp1; linarith
    have h2 : 3 * a3 + 4 * a4 + 5 * a5 + 6 * a6 + 7 * a7 + 8 * a8 + 9 * a9 = 0 := by
      dsimp only [dp] at hdp1; linarith
    have h3 : 6 * a3 + 12 * a4 + 20 * a5 + 30 * a6 + 42 * a7 + 56 * a8 + 72 * a9 = 0 := by
      dsimp only [d2p] at hd2p1; linarith
    let d3 : ℝ := -a9
    let d2 : ℝ := -a8 - 3 * a9
    let d1 : ℝ := -a7 - 3 * a8 - 6 * a9
    let d0 : ℝ := -a6 - 3 * a7 - 6 * a8 - 10 * a9
    have ha3 : a3 = d0 := by dsimp only [d0]; linarith
    have ha4 : a4 = d1 - 3 * d0 := by dsimp only [d0, d1]; linarith
    have ha5 : a5 = d2 - 3 * d1 + 3 * d0 := by dsimp only [d0, d1, d2]; linarith
    refine ⟨d0 + d1 / 2 + d2 / 4 + d3 / 8,
            d1 / 2 + d2 / 2 + 3 * d3 / 8,
            d2 / 4 + 3 * d3 / 8,
            d3 / 8, rfl, ?_, ?_⟩
    · intro t
      dsimp only [p]
      rw [ha0, ha1, ha2, ha3, ha4, ha5]
      dsimp only [d0, d1, d2, d3]
      ring
    · intro hsym
      have hfac : ∀ t : ℝ, p t = t ^ 3 * (1 - t) ^ 3 *
          ((d0 + d1 / 2 + d2 / 4 + d3 / 8) +
           (d1 / 2 + d2 / 2 + 3 * d3 / 8) * (2 * t - 1) +
           (d2 / 4 + 3 * d3 / 8) * (2 * t - 1) ^ 2 +
           (d3 / 8) * (2 * t - 1) ^ 3) := by
        intro t
        dsimp only [p]
        rw [ha0, ha1, ha2, ha3, ha4, ha5]
        dsimp only [d0, d1, d2, d3]
        ring
      have hmid := hsym (1 / 2)
      have hqtr := hsym (1 / 4)
      rw [hfac, hfac] at hmid hqtr
      have hb0 : d0 + d1 / 2 + d2 / 4 + d3 / 8 = 0 := by linarith
      have hb2 : d2 / 4 + 3 * d3 / 8 = 0 := by linarith
      refine ⟨hb0, hb2, ?_⟩
      intro ha9 t
      have hd3 : d3 = 0 := by dsimp only [d3]; linarith
      rw [hfac t, hb0, hb2, hd3]
      ring

/-- Baseline `B5` bulk nodal basis (bulk scale `2`). -/
noncomputable def b5_bulk_phi (j : Fin 4) (t : ℝ) : ℝ :=
  match j with
  | ⟨0, _⟩ => (-t + t ^ 2 + 3 * t ^ 3 - 5 * t ^ 4 + 2 * t ^ 5) / 2
  | ⟨1, _⟩ => (2 - 2 * t ^ 2 - 9 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5) / 2
  | ⟨2, _⟩ => (t + t ^ 2 + 9 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) / 2
  | ⟨3, _⟩ => (-3 * t ^ 3 + 5 * t ^ 4 - 2 * t ^ 5) / 2

/-- Width-4 quadratic-annihilating perturbation weights `(1, -3, 3, -1)`. -/
def width4PertCoeff (j : Fin 4) : ℝ :=
  match j with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -3
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => -1

/-- Bulk nodal basis of our brand-new degree-9 spline `B9(eta1 = 1, eta3 = 1)` (bulk scale `2`,
reusing the untouched `B5` wall cell):
`p_j(t) = B5_j(t) + c_j * t^3 * (t - 1)^3 * ((2t - 1) + (2t - 1)^3)`. -/
noncomputable def b9_1_1_phi (j : Fin 4) (t : ℝ) : ℝ :=
  match j with
  | ⟨0, _⟩ => (-t + t ^ 2 + 7 * t ^ 3 - 33 * t ^ 4 + 86 * t ^ 5 - 140 * t ^ 6 + 136 * t ^ 7 - 72 * t ^ 8 + 16 * t ^ 9) / 2
  | ⟨1, _⟩ => (2 - 2 * t ^ 2 - 21 * t ^ 3 + 99 * t ^ 4 - 258 * t ^ 5 + 420 * t ^ 6 - 408 * t ^ 7 + 216 * t ^ 8 - 48 * t ^ 9) / 2
  | ⟨2, _⟩ => (t + t ^ 2 + 21 * t ^ 3 - 99 * t ^ 4 + 258 * t ^ 5 - 420 * t ^ 6 + 408 * t ^ 7 - 216 * t ^ 8 + 48 * t ^ 9) / 2
  | ⟨3, _⟩ => (-7 * t ^ 3 + 33 * t ^ 4 - 86 * t ^ 5 + 140 * t ^ 6 - 136 * t ^ 7 + 72 * t ^ 8 - 16 * t ^ 9) / 2

/-- exact algebraic certification of `B9(1, 1)` (bulk denominator `2`):
exact quadratic reproduction (`m = 0, 1, 2`) for ALL `t : ℝ`, reflection symmetry
`phi_3(1 - t) = phi_0(t)` and `phi_2(1 - t) = phi_1(t)`, cardinal endpoints at `t = 0`,
and exact `C^2` perturbation factorization against `B5` for ALL FOUR nodes `j : Fin 4`:
`b9_1_1_phi j t - b5_bulk_phi j t = c_j * t^3 * (t - 1)^3 * ((2t - 1) + (2t - 1)^3)`.
Because every node's perturbation vanishes to order 3 at `t = 0` and `t = 1`, `B9(1, 1)`
inherits the `C^2` seam continuity of `b5_bulk_phi` whenever `b5_bulk_phi` matches its
adjacent wall cell. Note: the global Bernstein upper bound (`< 11.879 < 12`) is certified
externally by exact integer branch-and-bound (`spline_tensor.cpp`), not here. -/
theorem b9_1_1_exact_algebraic_identities (t : ℝ) :
    (b9_1_1_phi 0 t + b9_1_1_phi 1 t + b9_1_1_phi 2 t + b9_1_1_phi 3 t = 1) ∧
    ((-1) * b9_1_1_phi 0 t + 0 * b9_1_1_phi 1 t + 1 * b9_1_1_phi 2 t + 2 * b9_1_1_phi 3 t = t) ∧
    (1 * b9_1_1_phi 0 t + 0 * b9_1_1_phi 1 t + 1 * b9_1_1_phi 2 t + 4 * b9_1_1_phi 3 t = t ^ 2) ∧
    (b9_1_1_phi 3 (1 - t) = b9_1_1_phi 0 t ∧ b9_1_1_phi 2 (1 - t) = b9_1_1_phi 1 t) ∧
    (b9_1_1_phi 0 0 = 0 ∧ b9_1_1_phi 1 0 = 1 ∧ b9_1_1_phi 2 0 = 0 ∧ b9_1_1_phi 3 0 = 0) ∧
    (∀ j : Fin 4, b9_1_1_phi j t - b5_bulk_phi j t =
      width4PertCoeff j * t ^ 3 * (t - 1) ^ 3 * ((2 * t - 1) + (2 * t - 1) ^ 3)) := by
  refine ⟨by unfold b9_1_1_phi; ring, by unfold b9_1_1_phi; ring, by unfold b9_1_1_phi; ring,
    ⟨by unfold b9_1_1_phi; ring, by unfold b9_1_1_phi; ring⟩,
    ⟨by unfold b9_1_1_phi; norm_num, by unfold b9_1_1_phi; norm_num,
     by unfold b9_1_1_phi; norm_num, by unfold b9_1_1_phi; norm_num⟩, ?_⟩
  intro j
  fin_cases j <;> simp only [b9_1_1_phi, b5_bulk_phi, width4PertCoeff] <;> ring

/-- Bulk nodal basis of our sharper degree-9 spline `B9(eta1 = 1, eta3 = 5/4)` (bulk scale `4`,
reusing the untouched `B5` wall cell). -/
noncomputable def b9_1_54_phi (j : Fin 4) (t : ℝ) : ℝ :=
  match j with
  | ⟨0, _⟩ => (-2 * t + 2 * t ^ 2 + 15 * t ^ 3 - 75 * t ^ 4 + 205 * t ^ 5 - 343 * t ^ 6 + 338 * t ^ 7 - 180 * t ^ 8 + 40 * t ^ 9) / 4
  | ⟨1, _⟩ => (4 - 4 * t ^ 2 - 45 * t ^ 3 + 225 * t ^ 4 - 615 * t ^ 5 + 1029 * t ^ 6 - 1014 * t ^ 7 + 540 * t ^ 8 - 120 * t ^ 9) / 4
  | ⟨2, _⟩ => (2 * t + 2 * t ^ 2 + 45 * t ^ 3 - 225 * t ^ 4 + 615 * t ^ 5 - 1029 * t ^ 6 + 1014 * t ^ 7 - 540 * t ^ 8 + 120 * t ^ 9) / 4
  | ⟨3, _⟩ => (-15 * t ^ 3 + 75 * t ^ 4 - 205 * t ^ 5 + 343 * t ^ 6 - 338 * t ^ 7 + 180 * t ^ 8 - 40 * t ^ 9) / 4

/-- exact algebraic certification of `B9(1, 5/4)` (bulk denominator `4`):
exact quadratic reproduction (`m = 0, 1, 2`) for ALL `t : ℝ`, reflection symmetry,
cardinal endpoints, and exact `C^2` perturbation factorization against `b5_bulk_phi`
for ALL FOUR nodes `j : Fin 4` (so `B9(1, 5/4)` inherits `C^2` seam continuity wherever
`b5_bulk_phi` matches its adjacent wall cell). Note: the dyadic global Bernstein upper bound
(`198432235 / 16777216 < 11.828 < 12`) is certified externally by exact integer
branch-and-bound (`spline_tensor.cpp`), not here. -/
theorem b9_1_54_exact_algebraic_identities (t : ℝ) :
    (b9_1_54_phi 0 t + b9_1_54_phi 1 t + b9_1_54_phi 2 t + b9_1_54_phi 3 t = 1) ∧
    ((-1) * b9_1_54_phi 0 t + 0 * b9_1_54_phi 1 t + 1 * b9_1_54_phi 2 t + 2 * b9_1_54_phi 3 t = t) ∧
    (1 * b9_1_54_phi 0 t + 0 * b9_1_54_phi 1 t + 1 * b9_1_54_phi 2 t + 4 * b9_1_54_phi 3 t = t ^ 2) ∧
    (b9_1_54_phi 3 (1 - t) = b9_1_54_phi 0 t ∧ b9_1_54_phi 2 (1 - t) = b9_1_54_phi 1 t) ∧
    (b9_1_54_phi 0 0 = 0 ∧ b9_1_54_phi 1 0 = 1 ∧ b9_1_54_phi 2 0 = 0 ∧ b9_1_54_phi 3 0 = 0) ∧
    (∀ j : Fin 4, b9_1_54_phi j t - b5_bulk_phi j t =
      width4PertCoeff j * t ^ 3 * (t - 1) ^ 3 * ((2 * t - 1) + (5 / 4) * (2 * t - 1) ^ 3)) := by
  refine ⟨by unfold b9_1_54_phi; ring, by unfold b9_1_54_phi; ring, by unfold b9_1_54_phi; ring,
    ⟨by unfold b9_1_54_phi; ring, by unfold b9_1_54_phi; ring⟩,
    ⟨by unfold b9_1_54_phi; norm_num, by unfold b9_1_54_phi; norm_num,
     by unfold b9_1_54_phi; norm_num, by unfold b9_1_54_phi; norm_num⟩, ?_⟩
  intro j
  fin_cases j <;> simp only [b9_1_54_phi, b5_bulk_phi, width4PertCoeff] <;> ring

/-! ## Section 3: CollocatedSbpTwoTemp H4 & (Collocated SBP Maxwell Stress, Work, Helicity & No-Go) -/

/-- Symmetric two-point Maxwell stress flux `T_{ij}(a, c) = (a_j c_i + c_j a_i - delta_{ij} (a . c)) / 2`. -/
noncomputable def twoPointMaxwellFlux (i j : Fin 3) (a c : Fin 3 → ℝ) : ℝ :=
  (a j * c i + c j * a i - (if i = j then (a 0 * c 0 + a 1 * c 1 + a 2 * c 2) else 0)) / 2

/-- CollocatedSbpTwoTemp H4 exact pointwise two-point Maxwell stress identity:
for ANY linear directional derivative functionals `dx, dy, dz` (in particular any diagonal-norm
collocated SBP box operator on ANY stretched tensor-product grid!), if `b_p` is the field at
node `p` and `db_j` is the derivative along axis `j` (with `sum_q D_{pq}^j = 0` so constants
differentiate to zero), then the discrete Lorentz force plus magnetic monopole term equals
`2 * sum_j D_j [ T_{ij}(b_p, b_.) ]` identically! -/
theorem two_point_maxwell_stress_identity
    (b dx dy dz : Fin 3 → ℝ) :
    let j0 : ℝ := dy 2 - dz 1
    let j1 : ℝ := dz 0 - dx 2
    let j2 : ℝ := dx 1 - dy 0
    let divb : ℝ := dx 0 + dy 1 + dz 2
    let f0 : ℝ := j1 * b 2 - j2 * b 1
    let f1 : ℝ := j2 * b 0 - j0 * b 2
    let f2 : ℝ := j0 * b 1 - j1 * b 0
    (f0 + b 0 * divb =
      2 * twoPointMaxwellFlux 0 0 b dx + 2 * twoPointMaxwellFlux 0 1 b dy + 2 * twoPointMaxwellFlux 0 2 b dz) ∧
    (f1 + b 1 * divb =
      2 * twoPointMaxwellFlux 1 0 b dx + 2 * twoPointMaxwellFlux 1 1 b dy + 2 * twoPointMaxwellFlux 1 2 b dz) ∧
    (f2 + b 2 * divb =
      2 * twoPointMaxwellFlux 2 0 b dx + 2 * twoPointMaxwellFlux 2 1 b dy + 2 * twoPointMaxwellFlux 2 2 b dz) := by
  simp [twoPointMaxwellFlux]
  refine ⟨by ring, by ring, by ring⟩

/-- CollocatedSbpTwoTemp H4 normal-only wall traction theorem:
On any conducting wall face perpendicular to axis `j`, `b_j = 0` implies that EVERY tangential
component (`i ≠ j`) of the diagonal two-point Maxwell flux `T_{ij}(b, b)` vanishes identically! -/
theorem normal_only_wall_traction
    (i j : Fin 3) (b : Fin 3 → ℝ) (hne : i ≠ j) (hwall : b j = 0) :
    twoPointMaxwellFlux i j b b = 0 := by
  simp [twoPointMaxwellFlux, hne, hwall]

/-- 3D vector cross product helper. -/
def vec3Cross (x y : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  match k with
  | ⟨0, _⟩ => x 1 * y 2 - x 2 * y 1
  | ⟨1, _⟩ => x 2 * y 0 - x 0 * y 2
  | ⟨2, _⟩ => x 0 * y 1 - x 1 * y 0

/-- 3D vector dot product helper. -/
def vec3Dot (x y : Fin 3 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- CollocatedSbpTwoTemp H4 pointwise work-balance and midpoint telescoping algebraic identities:
1. `u . (j x b) = j . (b x u)` (pointwise work balance `<u, f>_W = <j, E>_W`).
2. `b . (b x u) = 0` (exact pointwise orthogonality `B . E = 0`).
3. Midpoint telescoping identity: for `a_mid = (a1 + a0)/2`, `b_mid = (b1 + b0)/2`,
   `a_mid . (b1 - b0) + (a1 - a0) . b_mid = a1 . b1 - a0 . b0`. -/
theorem work_balance_and_midpoint_identities
    (u j b a0 a1 b0 b1 : Fin 3 → ℝ) :
    let f := vec3Cross j b
    let e := vec3Cross b u
    let amid : Fin 3 → ℝ := fun k => (a1 k + a0 k) / 2
    let bmid : Fin 3 → ℝ := fun k => (b1 k + b0 k) / 2
    let da : Fin 3 → ℝ := fun k => a1 k - a0 k
    let db : Fin 3 → ℝ := fun k => b1 k - b0 k
    (vec3Dot u f = vec3Dot j e) ∧
    (vec3Dot b e = 0) ∧
    (vec3Dot amid db + vec3Dot da bmid = vec3Dot a1 b1 - vec3Dot a0 b0) := by
  simp only [vec3Dot, vec3Cross]
  refine ⟨by ring, by ring, by ring⟩

/-- Midpoint algebraic helper for discrete magnetic helicity conservation:
over any finite index type `ι` with quadrature weights `W : ι → ℝ`, if `a1 - a0 = -dt * eMid`,
`b1 - b0 = -dt * curlE`, `eMid = bMid x uMid`, and `<aMid, curlE>_W = <eMid, bMid>_W`,
then `sum_p W_p * (a1_p . b1_p) = sum_p W_p * (a0_p . b0_p)`.
See `sbp_conducting_wall_midpoint_helicity` below for the full H4 theorem deriving
`hcurl_pair` from the 3D collocated SBP curl, `bMid = curl aMid`, and `n x eMid = 0` on all
6 conducting walls. -/
theorem midpoint_helicity_conservation
    {ι : Type*} [Fintype ι] (W : ι → ℝ) (dt : ℝ)
    (a0 a1 b0 b1 uMid curlE : ι → Fin 3 → ℝ)
    (ha_step : ∀ p k, a1 p k - a0 p k =
      -dt * vec3Cross (fun j => (b1 p j + b0 p j) / 2) (uMid p) k)
    (hb_step : ∀ p k, b1 p k - b0 p k = -dt * curlE p k)
    (hcurl_pair :
      ∑ p : ι, W p * vec3Dot (fun k => (a1 p k + a0 p k) / 2) (curlE p) =
      ∑ p : ι, W p * vec3Dot (vec3Cross (fun k => (b1 p k + b0 p k) / 2) (uMid p))
        (fun k => (b1 p k + b0 p k) / 2)) :
    (∑ p : ι, W p * vec3Dot (a1 p) (b1 p)) =
      ∑ p : ι, W p * vec3Dot (a0 p) (b0 p) := by
  have hdiff :
      (∑ p : ι, W p * vec3Dot (a1 p) (b1 p)) -
        (∑ p : ι, W p * vec3Dot (a0 p) (b0 p)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    have htele : ∀ p : ι,
        W p * vec3Dot (a1 p) (b1 p) - W p * vec3Dot (a0 p) (b0 p) =
        -dt * (W p * vec3Dot (fun k => (a1 p k + a0 p k) / 2) (curlE p)) +
        -dt * (W p * vec3Dot (vec3Cross (fun k => (b1 p k + b0 p k) / 2) (uMid p))
          (fun k => (b1 p k + b0 p k) / 2)) := by
      intro p
      have ha0 := ha_step p 0; have ha1 := ha_step p 1; have ha2 := ha_step p 2
      have hb0 := hb_step p 0; have hb1 := hb_step p 1; have hb2 := hb_step p 2
      have hsub : vec3Dot (a1 p) (b1 p) - vec3Dot (a0 p) (b0 p) =
          vec3Dot (fun k => (a1 p k + a0 p k) / 2) (fun k => b1 p k - b0 p k) +
          vec3Dot (fun k => a1 p k - a0 p k) (fun k => (b1 p k + b0 p k) / 2) := by
        simp only [vec3Dot]
        ring
      have hterm1 : vec3Dot (fun k => (a1 p k + a0 p k) / 2) (fun k => b1 p k - b0 p k) =
          -dt * vec3Dot (fun k => (a1 p k + a0 p k) / 2) (curlE p) := by
        simp only [vec3Dot, hb0, hb1, hb2]
        ring
      have hterm2 : vec3Dot (fun k => a1 p k - a0 p k) (fun k => (b1 p k + b0 p k) / 2) =
          -dt * vec3Dot (vec3Cross (fun k => (b1 p k + b0 p k) / 2) (uMid p))
            (fun k => (b1 p k + b0 p k) / 2) := by
        simp only [vec3Dot, ha0, ha1, ha2]
        ring
      calc
        W p * vec3Dot (a1 p) (b1 p) - W p * vec3Dot (a0 p) (b0 p)
            = W p * (vec3Dot (a1 p) (b1 p) - vec3Dot (a0 p) (b0 p)) := by ring
        _ = W p * (-dt * vec3Dot (fun k => (a1 p k + a0 p k) / 2) (curlE p) +
              -dt * vec3Dot (vec3Cross (fun k => (b1 p k + b0 p k) / 2) (uMid p))
                (fun k => (b1 p k + b0 p k) / 2)) := by rw [hsub, hterm1, hterm2]
        _ = -dt * (W p * vec3Dot (fun k => (a1 p k + a0 p k) / 2) (curlE p)) +
            -dt * (W p * vec3Dot (vec3Cross (fun k => (b1 p k + b0 p k) / 2) (uMid p))
              (fun k => (b1 p k + b0 p k) / 2)) := by ring
    simp_rw [htele, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcurl_pair]
    have hzero :
        ∑ p : ι, W p * vec3Dot (vec3Cross (fun k => (b1 p k + b0 p k) / 2) (uMid p))
          (fun k => (b1 p k + b0 p k) / 2) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      have horth : vec3Dot (vec3Cross (fun k => (b1 p k + b0 p k) / 2) (uMid p))
          (fun k => (b1 p k + b0 p k) / 2) = 0 := by
        simp only [vec3Dot, vec3Cross]
        ring
      rw [horth, mul_zero]
    rw [hzero]
    ring
  linarith

/-- 3D tensor-product collocated curl built from arbitrary 1D nodal derivative maps
`Dx, Dy, Dz` on the 6-wall box `Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1)`. -/
def collocatedCurl3D {nx ny nz : ℕ}
    (Dx : (Fin (nx + 1) → ℝ) → (Fin (nx + 1) → ℝ))
    (Dy : (Fin (ny + 1) → ℝ) → (Fin (ny + 1) → ℝ))
    (Dz : (Fin (nz + 1) → ℝ) → (Fin (nz + 1) → ℝ))
    (F : Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1) → Fin 3 → ℝ)
    (p : Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1)) (c : Fin 3) : ℝ :=
  match c with
  | ⟨0, _⟩ =>
    Dy (fun j => F (p.1, j, p.2.2) 2) p.2.1 - Dz (fun k => F (p.1, p.2.1, k) 1) p.2.2
  | ⟨1, _⟩ =>
    Dz (fun k => F (p.1, p.2.1, k) 0) p.2.2 - Dx (fun i => F (i, p.2.1, p.2.2) 2) p.1
  | ⟨2, _⟩ =>
    Dx (fun i => F (i, p.2.1, p.2.2) 1) p.1 - Dy (fun j => F (p.1, j, p.2.2) 0) p.2.1

/-- CollocatedSbpTwoTemp H4 3D collocated SBP curl self-adjointness under conducting-wall tangential electric
boundary conditions (`n x E = 0` on all 6 faces):
for ANY 1D SBP derivative operators `Dx, Dy, Dz` with diagonal quadrature weights `wx, wy, wz`
satisfying `sum_i w_i (f_i (D g)_i + (D f)_i g_i) = f_last g_last - f_0 g_0`, every pair of
nodal 3D fields `A, E` with `E_tang = 0` on all 6 box faces satisfies
`<A, curl E>_W = <E, curl A>_W` identically. -/
theorem sbp_curl_conducting_wall_self_adjoint
    {nx ny nz : ℕ}
    (wx : Fin (nx + 1) → ℝ) (wy : Fin (ny + 1) → ℝ) (wz : Fin (nz + 1) → ℝ)
    (Dx : (Fin (nx + 1) → ℝ) → (Fin (nx + 1) → ℝ))
    (Dy : (Fin (ny + 1) → ℝ) → (Fin (ny + 1) → ℝ))
    (Dz : (Fin (nz + 1) → ℝ) → (Fin (nz + 1) → ℝ))
    (hSbpX : ∀ f g : Fin (nx + 1) → ℝ,
      ∑ i : Fin (nx + 1), wx i * (f i * Dx g i + Dx f i * g i) =
        f ⟨nx, Nat.lt_succ_self nx⟩ * g ⟨nx, Nat.lt_succ_self nx⟩ -
        f ⟨0, Nat.zero_lt_succ nx⟩ * g ⟨0, Nat.zero_lt_succ nx⟩)
    (hSbpY : ∀ f g : Fin (ny + 1) → ℝ,
      ∑ j : Fin (ny + 1), wy j * (f j * Dy g j + Dy f j * g j) =
        f ⟨ny, Nat.lt_succ_self ny⟩ * g ⟨ny, Nat.lt_succ_self ny⟩ -
        f ⟨0, Nat.zero_lt_succ ny⟩ * g ⟨0, Nat.zero_lt_succ ny⟩)
    (hSbpZ : ∀ f g : Fin (nz + 1) → ℝ,
      ∑ k : Fin (nz + 1), wz k * (f k * Dz g k + Dz f k * g k) =
        f ⟨nz, Nat.lt_succ_self nz⟩ * g ⟨nz, Nat.lt_succ_self nz⟩ -
        f ⟨0, Nat.zero_lt_succ nz⟩ * g ⟨0, Nat.zero_lt_succ nz⟩)
    (A E : Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1) → Fin 3 → ℝ)
    (hWallX : ∀ j k,
      E (⟨0, Nat.zero_lt_succ nx⟩, j, k) 1 = 0 ∧ E (⟨0, Nat.zero_lt_succ nx⟩, j, k) 2 = 0 ∧
      E (⟨nx, Nat.lt_succ_self nx⟩, j, k) 1 = 0 ∧ E (⟨nx, Nat.lt_succ_self nx⟩, j, k) 2 = 0)
    (hWallY : ∀ i k,
      E (i, ⟨0, Nat.zero_lt_succ ny⟩, k) 0 = 0 ∧ E (i, ⟨0, Nat.zero_lt_succ ny⟩, k) 2 = 0 ∧
      E (i, ⟨ny, Nat.lt_succ_self ny⟩, k) 0 = 0 ∧ E (i, ⟨ny, Nat.lt_succ_self ny⟩, k) 2 = 0)
    (hWallZ : ∀ i j,
      E (i, j, ⟨0, Nat.zero_lt_succ nz⟩) 0 = 0 ∧ E (i, j, ⟨0, Nat.zero_lt_succ nz⟩) 1 = 0 ∧
      E (i, j, ⟨nz, Nat.lt_succ_self nz⟩) 0 = 0 ∧ E (i, j, ⟨nz, Nat.lt_succ_self nz⟩) 1 = 0) :
    (∑ p : Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1),
      (wx p.1 * wy p.2.1 * wz p.2.2) * vec3Dot (A p) (collocatedCurl3D Dx Dy Dz E p)) =
    (∑ p : Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1),
      (wx p.1 * wy p.2.1 * wz p.2.2) * vec3Dot (E p) (collocatedCurl3D Dx Dy Dz A p)) := by
  let W : Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1) → ℝ := fun p => wx p.1 * wy p.2.1 * wz p.2.2
  have hdiff :
      (∑ p, W p * vec3Dot (A p) (collocatedCurl3D Dx Dy Dz E p)) -
      (∑ p, W p * vec3Dot (E p) (collocatedCurl3D Dx Dy Dz A p)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    let tx : Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1) → ℝ := fun p =>
      W p * ((A p 2 * Dx (fun i => E (i, p.2.1, p.2.2) 1) p.1 +
              Dx (fun i => A (i, p.2.1, p.2.2) 2) p.1 * E p 1) -
             (A p 1 * Dx (fun i => E (i, p.2.1, p.2.2) 2) p.1 +
              Dx (fun i => A (i, p.2.1, p.2.2) 1) p.1 * E p 2))
    let ty : Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1) → ℝ := fun p =>
      W p * ((A p 0 * Dy (fun j => E (p.1, j, p.2.2) 2) p.2.1 +
              Dy (fun j => A (p.1, j, p.2.2) 0) p.2.1 * E p 2) -
             (A p 2 * Dy (fun j => E (p.1, j, p.2.2) 0) p.2.1 +
              Dy (fun j => A (p.1, j, p.2.2) 2) p.2.1 * E p 0))
    let tz : Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1) → ℝ := fun p =>
      W p * ((A p 1 * Dz (fun k => E (p.1, p.2.1, k) 0) p.2.2 +
              Dz (fun k => A (p.1, p.2.1, k) 1) p.2.2 * E p 0) -
             (A p 0 * Dz (fun k => E (p.1, p.2.1, k) 1) p.2.2 +
              Dz (fun k => A (p.1, p.2.1, k) 0) p.2.2 * E p 1))
    have hsplit : ∀ p,
        W p * vec3Dot (A p) (collocatedCurl3D Dx Dy Dz E p) -
        W p * vec3Dot (E p) (collocatedCurl3D Dx Dy Dz A p) = tx p + ty p + tz p := by
      intro p
      simp only [tx, ty, tz, vec3Dot, collocatedCurl3D]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hSx : ∑ p, tx p = 0 := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hinner :
          ∑ i : Fin (nx + 1), tx (i, j, k) =
            wy j * wz k *
              ((∑ i : Fin (nx + 1), wx i *
                  (A (i, j, k) 2 * Dx (fun i' => E (i', j, k) 1) i +
                   Dx (fun i' => A (i', j, k) 2) i * E (i, j, k) 1)) -
               (∑ i : Fin (nx + 1), wx i *
                  (A (i, j, k) 1 * Dx (fun i' => E (i', j, k) 2) i +
                   Dx (fun i' => A (i', j, k) 1) i * E (i, j, k) 2))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [tx, W]
        ring
      rw [hinner, hSbpX, hSbpX]
      rcases hWallX j k with ⟨h01, h02, hn1, hn2⟩
      rw [h01, h02, hn1, hn2]
      ring
    have hSy : ∑ p, ty p = 0 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hinner :
          ∑ j : Fin (ny + 1), ty (i, j, k) =
            wx i * wz k *
              ((∑ j : Fin (ny + 1), wy j *
                  (A (i, j, k) 0 * Dy (fun j' => E (i, j', k) 2) j +
                   Dy (fun j' => A (i, j', k) 0) j * E (i, j, k) 2)) -
               (∑ j : Fin (ny + 1), wy j *
                  (A (i, j, k) 2 * Dy (fun j' => E (i, j', k) 0) j +
                   Dy (fun j' => A (i, j', k) 2) j * E (i, j, k) 0))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [ty, W]
        ring
      rw [hinner, hSbpY, hSbpY]
      rcases hWallY i k with ⟨h00, h02, hn0, hn2⟩
      rw [h00, h02, hn0, hn2]
      ring
    have hSz : ∑ p, tz p = 0 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hinner :
          ∑ k : Fin (nz + 1), tz (i, j, k) =
            wx i * wy j *
              ((∑ k : Fin (nz + 1), wz k *
                  (A (i, j, k) 1 * Dz (fun k' => E (i, j, k') 0) k +
                   Dz (fun k' => A (i, j, k') 1) k * E (i, j, k) 0)) -
               (∑ k : Fin (nz + 1), wz k *
                  (A (i, j, k) 0 * Dz (fun k' => E (i, j, k') 1) k +
                   Dz (fun k' => A (i, j, k') 0) k * E (i, j, k) 1))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [tz, W]
        ring
      rw [hinner, hSbpZ, hSbpZ]
      rcases hWallZ i j with ⟨h00, h01, hn0, hn1⟩
      rw [h00, h01, hn0, hn1]
      ring
    rw [hSx, hSy, hSz]
    ring
  linarith

/-- CollocatedSbpTwoTemp H4 end-to-end 3D collocated SBP conducting-wall implicit-midpoint helicity conservation:
derives the curl-pairing cancellation directly from the 1D weighted SBP identities along `x, y, z`,
`bMid = collocatedCurl3D Dx Dy Dz aMid`, `curlE = collocatedCurl3D Dx Dy Dz eMid`, and the
conducting-wall tangential electric conditions `n x eMid = 0` on all 6 faces, concluding exact
weighted endpoint helicity conservation `sum_p W_p (a1_p . b1_p) = sum_p W_p (a0_p . b0_p)`. -/
theorem sbp_conducting_wall_midpoint_helicity
    {nx ny nz : ℕ}
    (wx : Fin (nx + 1) → ℝ) (wy : Fin (ny + 1) → ℝ) (wz : Fin (nz + 1) → ℝ)
    (Dx : (Fin (nx + 1) → ℝ) → (Fin (nx + 1) → ℝ))
    (Dy : (Fin (ny + 1) → ℝ) → (Fin (ny + 1) → ℝ))
    (Dz : (Fin (nz + 1) → ℝ) → (Fin (nz + 1) → ℝ))
    (hSbpX : ∀ f g : Fin (nx + 1) → ℝ,
      ∑ i : Fin (nx + 1), wx i * (f i * Dx g i + Dx f i * g i) =
        f ⟨nx, Nat.lt_succ_self nx⟩ * g ⟨nx, Nat.lt_succ_self nx⟩ -
        f ⟨0, Nat.zero_lt_succ nx⟩ * g ⟨0, Nat.zero_lt_succ nx⟩)
    (hSbpY : ∀ f g : Fin (ny + 1) → ℝ,
      ∑ j : Fin (ny + 1), wy j * (f j * Dy g j + Dy f j * g j) =
        f ⟨ny, Nat.lt_succ_self ny⟩ * g ⟨ny, Nat.lt_succ_self ny⟩ -
        f ⟨0, Nat.zero_lt_succ ny⟩ * g ⟨0, Nat.zero_lt_succ ny⟩)
    (hSbpZ : ∀ f g : Fin (nz + 1) → ℝ,
      ∑ k : Fin (nz + 1), wz k * (f k * Dz g k + Dz f k * g k) =
        f ⟨nz, Nat.lt_succ_self nz⟩ * g ⟨nz, Nat.lt_succ_self nz⟩ -
        f ⟨0, Nat.zero_lt_succ nz⟩ * g ⟨0, Nat.zero_lt_succ nz⟩)
    (dt : ℝ)
    (a0 a1 b0 b1 uMid : Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1) → Fin 3 → ℝ)
    (hb_curl : ∀ p c,
      (b1 p c + b0 p c) / 2 =
        collocatedCurl3D Dx Dy Dz (fun q k => (a1 q k + a0 q k) / 2) p c)
    (ha_step : ∀ p c, a1 p c - a0 p c =
      -dt * vec3Cross (fun j => (b1 p j + b0 p j) / 2) (uMid p) c)
    (hb_step : ∀ p c, b1 p c - b0 p c =
      -dt * collocatedCurl3D Dx Dy Dz
        (fun q => vec3Cross (fun j => (b1 q j + b0 q j) / 2) (uMid q)) p c)
    (hWallX : ∀ j k,
      let eMid := fun q => vec3Cross (fun c => (b1 q c + b0 q c) / 2) (uMid q)
      eMid (⟨0, Nat.zero_lt_succ nx⟩, j, k) 1 = 0 ∧ eMid (⟨0, Nat.zero_lt_succ nx⟩, j, k) 2 = 0 ∧
      eMid (⟨nx, Nat.lt_succ_self nx⟩, j, k) 1 = 0 ∧ eMid (⟨nx, Nat.lt_succ_self nx⟩, j, k) 2 = 0)
    (hWallY : ∀ i k,
      let eMid := fun q => vec3Cross (fun c => (b1 q c + b0 q c) / 2) (uMid q)
      eMid (i, ⟨0, Nat.zero_lt_succ ny⟩, k) 0 = 0 ∧ eMid (i, ⟨0, Nat.zero_lt_succ ny⟩, k) 2 = 0 ∧
      eMid (i, ⟨ny, Nat.lt_succ_self ny⟩, k) 0 = 0 ∧ eMid (i, ⟨ny, Nat.lt_succ_self ny⟩, k) 2 = 0)
    (hWallZ : ∀ i j,
      let eMid := fun q => vec3Cross (fun c => (b1 q c + b0 q c) / 2) (uMid q)
      eMid (i, j, ⟨0, Nat.zero_lt_succ nz⟩) 0 = 0 ∧ eMid (i, j, ⟨0, Nat.zero_lt_succ nz⟩) 1 = 0 ∧
      eMid (i, j, ⟨nz, Nat.lt_succ_self nz⟩) 0 = 0 ∧ eMid (i, j, ⟨nz, Nat.lt_succ_self nz⟩) 1 = 0) :
    (∑ p : Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1),
      (wx p.1 * wy p.2.1 * wz p.2.2) * vec3Dot (a1 p) (b1 p)) =
    (∑ p : Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1),
      (wx p.1 * wy p.2.1 * wz p.2.2) * vec3Dot (a0 p) (b0 p)) := by
  let aMid := fun q k => (a1 q k + a0 q k) / 2
  let bMid := fun q k => (b1 q k + b0 q k) / 2
  let eMid := fun q => vec3Cross (bMid q) (uMid q)
  have hpair_raw := sbp_curl_conducting_wall_self_adjoint
    wx wy wz Dx Dy Dz hSbpX hSbpY hSbpZ aMid eMid hWallX hWallY hWallZ
  have hcurl_eq : collocatedCurl3D Dx Dy Dz aMid = bMid := by
    funext p c
    exact (hb_curl p c).symm
  rw [hcurl_eq] at hpair_raw
  exact midpoint_helicity_conservation
    (fun p => wx p.1 * wy p.2.1 * wz p.2.2) dt a0 a1 b0 b1 uMid
    (collocatedCurl3D Dx Dy Dz eMid) ha_step hb_step hpair_raw

/-- Assembled 1D SBP 4/2 derivative action `(D v)_i` on `n + 1` nodes (`n >= 8`). -/
noncomputable def sbp42Action (n : ℕ) (hn : 8 ≤ n) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  let m := i.val
  if h0 : m = 0 then
    (-24 / 17 : ℝ) * v ⟨0, by omega⟩ + (59 / 34) * v ⟨1, by omega⟩ -
      (4 / 17) * v ⟨2, by omega⟩ - (3 / 34) * v ⟨3, by omega⟩
  else if h1 : m = 1 then
    (-1 / 2 : ℝ) * v ⟨0, by omega⟩ + (1 / 2) * v ⟨2, by omega⟩
  else if h2 : m = 2 then
    (4 / 43 : ℝ) * v ⟨0, by omega⟩ - (59 / 86) * v ⟨1, by omega⟩ +
      (59 / 86) * v ⟨3, by omega⟩ - (4 / 43) * v ⟨4, by omega⟩
  else if h3 : m = 3 then
    (3 / 98 : ℝ) * v ⟨0, by omega⟩ - (59 / 98) * v ⟨2, by omega⟩ +
      (32 / 49) * v ⟨4, by omega⟩ - (4 / 49) * v ⟨5, by omega⟩
  else if hr0 : m = n then
    (24 / 17 : ℝ) * v ⟨n, by omega⟩ - (59 / 34) * v ⟨n - 1, by omega⟩ +
      (4 / 17) * v ⟨n - 2, by omega⟩ + (3 / 34) * v ⟨n - 3, by omega⟩
  else if hr1 : m = n - 1 then
    (1 / 2 : ℝ) * v ⟨n, by omega⟩ - (1 / 2) * v ⟨n - 2, by omega⟩
  else if hr2 : m = n - 2 then
    (-4 / 43 : ℝ) * v ⟨n, by omega⟩ + (59 / 86) * v ⟨n - 1, by omega⟩ -
      (59 / 86) * v ⟨n - 3, by omega⟩ + (4 / 43) * v ⟨n - 4, by omega⟩
  else if hr3 : m = n - 3 then
    (-3 / 98 : ℝ) * v ⟨n, by omega⟩ + (59 / 98) * v ⟨n - 2, by omega⟩ -
      (32 / 49) * v ⟨n - 4, by omega⟩ + (4 / 49) * v ⟨n - 5, by omega⟩
  else
    (1 / 12 : ℝ) * v ⟨m - 2, by omega⟩ - (2 / 3) * v ⟨m - 1, by omega⟩ +
      (2 / 3) * v ⟨m + 1, by omega⟩ - (1 / 12) * v ⟨m + 2, by omega⟩

private lemma sbp42Action_neg (n : ℕ) (hn : 8 ≤ n) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    sbp42Action n hn (fun k => -v k) i = -sbp42Action n hn v i := by
  dsimp only [sbp42Action]
  split_ifs <;> ring

/-- Helper for `sbp42_assembled_interior_injectivity`: if `v 0 = 0`, `v n = 0`,
`sbp42Action n hn v = 0`, and `0 < v 1`, then `v k` grows exponentially for `3 <= k <= n - 2`,
contradicting `v (n - 2) = 0`. -/
private lemma sbp42_no_pos_v1 (n : ℕ) (hn : 8 ≤ n) (v : Fin (n + 1) → ℝ)
    (h0 : v ⟨0, by omega⟩ = 0) (hn0 : v ⟨n, by omega⟩ = 0)
    (hD : ∀ i, sbp42Action n hn v i = 0)
    (hv1 : 0 < v ⟨1, by omega⟩) : False := by
  have row0 : (-24 / 17 : ℝ) * v ⟨0, by omega⟩ + (59 / 34) * v ⟨1, by omega⟩ -
      (4 / 17) * v ⟨2, by omega⟩ - (3 / 34) * v ⟨3, by omega⟩ = 0 := by
    simpa [sbp42Action] using hD ⟨0, by omega⟩
  have row1 : (-1 / 2 : ℝ) * v ⟨0, by omega⟩ + (1 / 2) * v ⟨2, by omega⟩ = 0 := by
    simpa [sbp42Action] using hD ⟨1, by omega⟩
  have row2 : (4 / 43 : ℝ) * v ⟨0, by omega⟩ - (59 / 86) * v ⟨1, by omega⟩ +
      (59 / 86) * v ⟨3, by omega⟩ - (4 / 43) * v ⟨4, by omega⟩ = 0 := by
    simpa [sbp42Action] using hD ⟨2, by omega⟩
  have row3 : (3 / 98 : ℝ) * v ⟨0, by omega⟩ - (59 / 98) * v ⟨2, by omega⟩ +
      (32 / 49) * v ⟨4, by omega⟩ - (4 / 49) * v ⟨5, by omega⟩ = 0 := by
    simpa [sbp42Action] using hD ⟨3, by omega⟩
  have row_rm1 : (1 / 2 : ℝ) * v ⟨n, by omega⟩ - (1 / 2) * v ⟨n - 2, by omega⟩ = 0 := by
    have hspec := hD ⟨n - 1, by omega⟩
    unfold sbp42Action at hspec
    have hnot0 : n - 1 ≠ 0 := by omega
    have hnot1 : n - 1 ≠ 1 := by omega
    have hnot2 : n - 1 ≠ 2 := by omega
    have hnot3 : n - 1 ≠ 3 := by omega
    have hnotn : n - 1 ≠ n := by omega
    simp only [hnot0, hnot1, hnot2, hnot3, hnotn, ↓reduceDIte] at hspec
    exact hspec
  have hv2 : v ⟨2, by omega⟩ = 0 := by linarith
  have hv3 : v ⟨3, by omega⟩ = (59 / 3 : ℝ) * v ⟨1, by omega⟩ := by linarith
  have hv4 : v ⟨4, by omega⟩ = (413 / 3 : ℝ) * v ⟨1, by omega⟩ := by linarith
  have hv5 : v ⟨5, by omega⟩ = (3304 / 3 : ℝ) * v ⟨1, by omega⟩ := by linarith
  have hv_nm2 : v ⟨n - 2, by omega⟩ = 0 := by linarith
  have hgrow : ∀ k : ℕ, (hk_lo : 4 ≤ k) → (hk_hi : k ≤ n - 2) →
      0 < v ⟨k, by omega⟩ ∧ 7 * v ⟨k - 1, by omega⟩ ≤ v ⟨k, by omega⟩ ∧
      0 ≤ v ⟨k - 2, by omega⟩ ∧ 7 * v ⟨k - 2, by omega⟩ ≤ v ⟨k - 1, by omega⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk_lo hk_hi
      by_cases hk4 : k = 4
      · subst hk4
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · by_cases hk5 : k = 5
        · subst hk5
          refine ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have hk_ge6 : 6 ≤ k := by omega
          have ⟨hvm_pos, hvm_7, hvm2_nn, h7_m2⟩ := ih (k - 1) (by omega) (by omega) (by omega)
          have hrow := hD ⟨k - 2, by omega⟩
          unfold sbp42Action at hrow
          have hc0 : k - 2 ≠ 0 := by omega
          have hc1 : k - 2 ≠ 1 := by omega
          have hc2 : k - 2 ≠ 2 := by omega
          have hc3 : k - 2 ≠ 3 := by omega
          have hcn : k - 2 ≠ n := by omega
          have hcn1 : k - 2 ≠ n - 1 := by omega
          have hcn2 : k - 2 ≠ n - 2 := by omega
          have hcn3 : k - 2 ≠ n - 3 := by omega
          simp only [hc0, hc1, hc2, hc3, hcn, hcn1, hcn2, hcn3, ↓reduceDIte] at hrow
          have hidx_4 : (⟨k - 2 - 2, by omega⟩ : Fin (n + 1)) = ⟨k - 4, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hidx_3 : (⟨k - 2 - 1, by omega⟩ : Fin (n + 1)) = ⟨k - 3, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hidx_1 : (⟨k - 2 + 1, by omega⟩ : Fin (n + 1)) = ⟨k - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hidx_0 : (⟨k - 2 + 2, by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx_4, hidx_3, hidx_1, hidx_0] at hrow
          have hvm4_nn : 0 ≤ v ⟨k - 4, by omega⟩ := by
            by_cases hk6 : k = 6
            · subst hk6; linarith
            · have ⟨_, _, hnn', _⟩ := ih (k - 2) (by omega) (by omega) (by omega)
              have hfin : (⟨k - 2 - 2, by omega⟩ : Fin (n + 1)) = ⟨k - 4, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              simpa [hfin] using hnn'
          have hfin3 : (⟨k - 1 - 2, by omega⟩ : Fin (n + 1)) = ⟨k - 3, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hfin2 : (⟨k - 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨k - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin2] at hvm_7 h7_m2
          rw [hfin3] at hvm2_nn h7_m2
          have hstep : v ⟨k, by omega⟩ =
              8 * v ⟨k - 1, by omega⟩ - 8 * v ⟨k - 3, by omega⟩ + v ⟨k - 4, by omega⟩ := by
            linarith
          have h7 : 7 * v ⟨k - 1, by omega⟩ ≤ v ⟨k, by omega⟩ := by linarith
          have hpos : 0 < v ⟨k, by omega⟩ := by linarith
          have hvm2_nn' : 0 ≤ v ⟨k - 2, by omega⟩ := by linarith
          exact ⟨hpos, h7, hvm2_nn', hvm_7⟩
  have ⟨hcontra, _, _, _⟩ := hgrow (n - 2) (by omega) (le_refl _)
  linarith

/-- CollocatedSbpTwoTemp H4 exact SBP 4/2 boundary row bounds (`59/17`, `42/17`) AND full assembled
all-`n >= 8` interior injectivity: for EVERY `n >= 8` and EVERY `v : Fin (n + 1) → ℝ`
vanishing at both walls (`v 0 = 0`, `v n = 0`) and annihilated by all rows of `sbp42Action`,
`v` is identically zero on all `n + 1` nodes! -/
theorem sbp42_assembled_interior_injectivity :
    (|(-24 / 17 : ℝ)| + |(59 / 34 : ℝ)| + |(-4 / 17 : ℝ)| + |(-3 / 34 : ℝ)| = 59 / 17) ∧
    (|(59 / 34 : ℝ)| * 1 + |(-4 / 17 : ℝ)| * 2 + |(-3 / 34 : ℝ)| * 3 = 42 / 17) ∧
    (∀ (n : ℕ) (hn : 8 ≤ n) (v : Fin (n + 1) → ℝ),
      v ⟨0, by omega⟩ = 0 →
      v ⟨n, by omega⟩ = 0 →
      (∀ i, sbp42Action n hn v i = 0) →
      ∀ i, v i = 0) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n hn v h0 hn0 hD
  have hv1 : v ⟨1, by omega⟩ = 0 := by
    rcases lt_trichotomy (v ⟨1, by omega⟩) 0 with hneg | hzero | hpos
    · exfalso
      apply sbp42_no_pos_v1 n hn (fun i => -v i) (by linarith) (by linarith)
      · intro i
        rw [sbp42Action_neg, hD i, neg_zero]
      · linarith
    · exact hzero
    · exact False.elim (sbp42_no_pos_v1 n hn v h0 hn0 hD hpos)
  have row0 : (-24 / 17 : ℝ) * v ⟨0, by omega⟩ + (59 / 34) * v ⟨1, by omega⟩ -
      (4 / 17) * v ⟨2, by omega⟩ - (3 / 34) * v ⟨3, by omega⟩ = 0 := by
    simpa [sbp42Action] using hD ⟨0, by omega⟩
  have row1 : (-1 / 2 : ℝ) * v ⟨0, by omega⟩ + (1 / 2) * v ⟨2, by omega⟩ = 0 := by
    simpa [sbp42Action] using hD ⟨1, by omega⟩
  have row2 : (4 / 43 : ℝ) * v ⟨0, by omega⟩ - (59 / 86) * v ⟨1, by omega⟩ +
      (59 / 86) * v ⟨3, by omega⟩ - (4 / 43) * v ⟨4, by omega⟩ = 0 := by
    simpa [sbp42Action] using hD ⟨2, by omega⟩
  have row3 : (3 / 98 : ℝ) * v ⟨0, by omega⟩ - (59 / 98) * v ⟨2, by omega⟩ +
      (32 / 49) * v ⟨4, by omega⟩ - (4 / 49) * v ⟨5, by omega⟩ = 0 := by
    simpa [sbp42Action] using hD ⟨3, by omega⟩
  have hv2 : v ⟨2, by omega⟩ = 0 := by linarith
  have hv3 : v ⟨3, by omega⟩ = 0 := by linarith
  have hv4 : v ⟨4, by omega⟩ = 0 := by linarith
  have hv5 : v ⟨5, by omega⟩ = 0 := by linarith
  have hzero_upto : ∀ k : ℕ, (hk : k ≤ n - 2) → v ⟨k, by omega⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hm5 : m ≤ 5
      · interval_cases m <;> assumption
      · have hm_ge6 : 6 ≤ m := by omega
        have hrow := hD ⟨m - 2, by omega⟩
        unfold sbp42Action at hrow
        have hc0 : m - 2 ≠ 0 := by omega
        have hc1 : m - 2 ≠ 1 := by omega
        have hc2 : m - 2 ≠ 2 := by omega
        have hc3 : m - 2 ≠ 3 := by omega
        have hcn : m - 2 ≠ n := by omega
        have hcn1 : m - 2 ≠ n - 1 := by omega
        have hcn2 : m - 2 ≠ n - 2 := by omega
        have hcn3 : m - 2 ≠ n - 3 := by omega
        simp only [hc0, hc1, hc2, hc3, hcn, hcn1, hcn2, hcn3, ↓reduceDIte] at hrow
        have z1 := ih (m - 4) (by omega) (by omega)
        have z2 := ih (m - 3) (by omega) (by omega)
        have z3 := ih (m - 1) (by omega) (by omega)
        have hf1 : (⟨m - 2 - 2, by omega⟩ : Fin (n + 1)) = ⟨m - 4, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hf2 : (⟨m - 2 - 1, by omega⟩ : Fin (n + 1)) = ⟨m - 3, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hf3 : (⟨m - 2 + 1, by omega⟩ : Fin (n + 1)) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hf4 : (⟨m - 2 + 2, by omega⟩ : Fin (n + 1)) = ⟨m, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hf1, hf2, hf3, hf4, z1, z2, z3] at hrow
        linarith
  have hv_nm1 : v ⟨n - 1, by omega⟩ = 0 := by
    have hrow := hD ⟨n, by omega⟩
    unfold sbp42Action at hrow
    have hc0 : n ≠ 0 := by omega
    have hc1 : n ≠ 1 := by omega
    have hc2 : n ≠ 2 := by omega
    have hc3 : n ≠ 3 := by omega
    simp only [hc0, hc1, hc2, hc3, ↓reduceDIte] at hrow
    have z2 := hzero_upto (n - 2) (by omega)
    have z3 := hzero_upto (n - 3) (by omega)
    rw [hn0, z2, z3] at hrow
    linarith
  intro i
  rcases i with ⟨m, hm⟩
  by_cases hle : m ≤ n - 2
  · exact hzero_upto m hle
  · by_cases hnm1 : m = n - 1
    · subst hnm1; exact hv_nm1
    · have hmn : m = n := by omega
      subst hmn; exact hn0

/-- 1D rank-nullity lemma: any injective interior nodal derivative
`L : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)` (`n >= 2`) has exact 2-dimensional dual kernel. -/
private lemma sbp_1d_dual_ker_finrank
    (n : ℕ) (hn : 2 ≤ n)
    (L : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hinj : Function.Injective L) :
    Module.finrank ℝ (LinearMap.ker L.dualMap) = 2 := by
  have hsurj : Function.Surjective L.dualMap :=
    LinearMap.dualMap_surjective_of_injective hinj
  have hrn := LinearMap.finrank_range_add_finrank_ker L.dualMap
  have hrange : LinearMap.range L.dualMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top] at hrn
  have hdom : Module.finrank ℝ (Module.Dual ℝ (Fin (n + 1) → ℝ)) = n + 1 := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
  have hcod : Module.finrank ℝ (Module.Dual ℝ (Fin (n - 1) → ℝ)) = n - 1 := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
  rw [hdom, hcod] at hrn
  omega

/-- Actual 3D collocated box divergence operator on conducting-wall fields
`(b_x, b_y, b_z)` whose normal components vanish on the walls (`b_x` on `Fin (nx - 1)`,
`b_y` on `Fin (ny - 1)`, `b_z` on `Fin (nz - 1)`), built from any three 1D nodal derivative
operators `(Lx, Ly, Lz)`. -/
def collocatedBoxDiv3D
    {nx ny nz : ℕ}
    (Lx : (Fin (nx - 1) → ℝ) →ₗ[ℝ] (Fin (nx + 1) → ℝ))
    (Ly : (Fin (ny - 1) → ℝ) →ₗ[ℝ] (Fin (ny + 1) → ℝ))
    (Lz : (Fin (nz - 1) → ℝ) →ₗ[ℝ] (Fin (nz + 1) → ℝ)) :
    ((Fin (nx - 1) × Fin (ny + 1) × Fin (nz + 1) → ℝ) ×
     (Fin (nx + 1) × Fin (ny - 1) × Fin (nz + 1) → ℝ) ×
     (Fin (nx + 1) × Fin (ny + 1) × Fin (nz - 1) → ℝ)) →ₗ[ℝ]
    (Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1) → ℝ) where
  toFun b p :=
    Lx (fun i => b.1 (i, p.2.1, p.2.2)) p.1 +
    Ly (fun j => b.2.1 (p.1, j, p.2.2)) p.2.1 +
    Lz (fun k => b.2.2 (p.1, p.2.1, k)) p.2.2
  map_add' b₁ b₂ := by
    ext ⟨i, j, k⟩
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    have hx : (fun i' => b₁.1 (i', j, k) + b₂.1 (i', j, k)) =
        (fun i' => b₁.1 (i', j, k)) + (fun i' => b₂.1 (i', j, k)) := rfl
    have hy : (fun j' => b₁.2.1 (i, j', k) + b₂.2.1 (i, j', k)) =
        (fun j' => b₁.2.1 (i, j', k)) + (fun j' => b₂.2.1 (i, j', k)) := rfl
    have hz : (fun k' => b₁.2.2 (i, j, k') + b₂.2.2 (i, j, k')) =
        (fun k' => b₁.2.2 (i, j, k')) + (fun k' => b₂.2.2 (i, j, k')) := rfl
    rw [hx, hy, hz, map_add, map_add, map_add]
    simp only [Pi.add_apply]
    ring
  map_smul' r b := by
    ext ⟨i, j, k⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hx : (fun i' => r * b.1 (i', j, k)) = r • (fun i' => b.1 (i', j, k)) := rfl
    have hy : (fun j' => r * b.2.1 (i, j', k)) = r • (fun j' => b.2.1 (i, j', k)) := rfl
    have hz : (fun k' => r * b.2.2 (i, j, k')) = r • (fun k' => b.2.2 (i, j, k')) := rfl
    rw [hx, hy, hz, map_smul, map_smul, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Tensor product of three 1D dual functionals on a 3D nodal grid. -/
def dualTensor3D {nx ny nz : ℕ}
    (fx : Module.Dual ℝ (Fin (nx + 1) → ℝ))
    (fy : Module.Dual ℝ (Fin (ny + 1) → ℝ))
    (fz : Module.Dual ℝ (Fin (nz + 1) → ℝ)) :
    Module.Dual ℝ (Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1) → ℝ) where
  toFun p := ∑ i : Fin (nx + 1), ∑ j : Fin (ny + 1), ∑ k : Fin (nz + 1),
    fx (Pi.single i 1) * fy (Pi.single j 1) * fz (Pi.single k 1) * p (i, j, k)
  map_add' p q := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r p := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring

/-- Every 1D functional `f` expands in the standard basis as `f v = ∑ i, f (Pi.single i 1) * v i`. -/
private lemma dual_eval_fin_sum {m : ℕ} (f : Module.Dual ℝ (Fin m → ℝ)) (v : Fin m → ℝ) :
    f v = ∑ i : Fin m, f (Pi.single i 1) * v i := by
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- On a rank-1 tensor grid field `(i, j, k) ↦ u i * v j * w k`, `dualTensor3D fx fy fz`
factors cleanly as `fx u * fy v * fz w`. -/
private lemma dualTensor3D_rank1 {nx ny nz : ℕ}
    (fx : Module.Dual ℝ (Fin (nx + 1) → ℝ))
    (fy : Module.Dual ℝ (Fin (ny + 1) → ℝ))
    (fz : Module.Dual ℝ (Fin (nz + 1) → ℝ))
    (u : Fin (nx + 1) → ℝ) (v : Fin (ny + 1) → ℝ) (w : Fin (nz + 1) → ℝ) :
    dualTensor3D fx fy fz (fun p => u p.1 * v p.2.1 * w p.2.2) = fx u * fy v * fz w := by
  unfold dualTensor3D
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [dual_eval_fin_sum fx u, dual_eval_fin_sum fy v, dual_eval_fin_sum fz w]
  calc
    ∑ i : Fin (nx + 1), ∑ j : Fin (ny + 1), ∑ k : Fin (nz + 1),
        fx (Pi.single i 1) * fy (Pi.single j 1) * fz (Pi.single k 1) * (u i * v j * w k)
      = ∑ i : Fin (nx + 1), (fx (Pi.single i 1) * u i) *
          (∑ j : Fin (ny + 1), (fy (Pi.single j 1) * v j) *
            (∑ k : Fin (nz + 1), fz (Pi.single k 1) * w k)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ i : Fin (nx + 1), fx (Pi.single i 1) * u i) *
        (∑ j : Fin (ny + 1), fy (Pi.single j 1) * v j) *
        (∑ k : Fin (nz + 1), fz (Pi.single k 1) * w k) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]

/-- If `fx ∈ ker Lx.dualMap`, `fy ∈ ker Ly.dualMap`, `fz ∈ ker Lz.dualMap`, then
`dualTensor3D fx fy fz` annihilates the entire 3D collocated divergence operator `collocatedBoxDiv3D`. -/
private lemma dualTensor3D_mem_ker_div3D
    {nx ny nz : ℕ}
    (Lx : (Fin (nx - 1) → ℝ) →ₗ[ℝ] (Fin (nx + 1) → ℝ))
    (Ly : (Fin (ny - 1) → ℝ) →ₗ[ℝ] (Fin (ny + 1) → ℝ))
    (Lz : (Fin (nz - 1) → ℝ) →ₗ[ℝ] (Fin (nz + 1) → ℝ))
    (fx : Module.Dual ℝ (Fin (nx + 1) → ℝ))
    (fy : Module.Dual ℝ (Fin (ny + 1) → ℝ))
    (fz : Module.Dual ℝ (Fin (nz + 1) → ℝ))
    (hfx : fx ∈ LinearMap.ker Lx.dualMap)
    (hfy : fy ∈ LinearMap.ker Ly.dualMap)
    (hfz : fz ∈ LinearMap.ker Lz.dualMap) :
    dualTensor3D fx fy fz ∈ LinearMap.ker (collocatedBoxDiv3D Lx Ly Lz).dualMap := by
  rw [LinearMap.mem_ker] at hfx hfy hfz ⊢
  refine LinearMap.ext fun b => ?_
  change dualTensor3D fx fy fz (collocatedBoxDiv3D Lx Ly Lz b) = 0
  unfold dualTensor3D collocatedBoxDiv3D
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ i j k,
      fx (Pi.single i 1) * fy (Pi.single j 1) * fz (Pi.single k 1) *
        (Lx (fun i' => b.1 (i', j, k)) i + Ly (fun j' => b.2.1 (i, j', k)) j +
         Lz (fun k' => b.2.2 (i, j, k')) k) =
      (fy (Pi.single j 1) * fz (Pi.single k 1)) * (fx (Pi.single i 1) * Lx (fun i' => b.1 (i', j, k)) i) +
      (fx (Pi.single i 1) * fz (Pi.single k 1)) * (fy (Pi.single j 1) * Ly (fun j' => b.2.1 (i, j', k)) j) +
      (fx (Pi.single i 1) * fy (Pi.single j 1)) * (fz (Pi.single k 1) * Lz (fun k' => b.2.2 (i, j, k')) k) := by
    intro i j k; ring
  simp_rw [h1, Finset.sum_add_distrib]
  have hx0 : ∑ i : Fin (nx + 1), ∑ j : Fin (ny + 1), ∑ k : Fin (nz + 1),
      fy (Pi.single j 1) * fz (Pi.single k 1) *
        (fx (Pi.single i 1) * Lx (fun i' => b.1 (i', j, k)) i) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum, ← dual_eval_fin_sum fx]
    have hx_eval : fx (Lx (fun i' => b.1 (i', j, k))) = 0 := by
      have := LinearMap.congr_fun hfx (fun i' => b.1 (i', j, k))
      simpa [LinearMap.dualMap_apply] using this
    rw [hx_eval, mul_zero]
  have hy0 : ∑ i : Fin (nx + 1), ∑ j : Fin (ny + 1), ∑ k : Fin (nz + 1),
      fx (Pi.single i 1) * fz (Pi.single k 1) *
        (fy (Pi.single j 1) * Ly (fun j' => b.2.1 (i, j', k)) j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum, ← dual_eval_fin_sum fy]
    have hy_eval : fy (Ly (fun j' => b.2.1 (i, j', k))) = 0 := by
      have := LinearMap.congr_fun hfy (fun j' => b.2.1 (i, j', k))
      simpa [LinearMap.dualMap_apply] using this
    rw [hy_eval, mul_zero]
  have hz0 : ∑ i : Fin (nx + 1), ∑ j : Fin (ny + 1), ∑ k : Fin (nz + 1),
      fx (Pi.single i 1) * fy (Pi.single j 1) *
        (fz (Pi.single k 1) * Lz (fun k' => b.2.2 (i, j, k')) k) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, ← dual_eval_fin_sum fz]
    have hz_eval : fz (Lz (fun k' => b.2.2 (i, j, k'))) = 0 := by
      have := LinearMap.congr_fun hfz (fun k' => b.2.2 (i, j, k'))
      simpa [LinearMap.dualMap_apply] using this
    rw [hz_eval, mul_zero]
  linarith

/-- Helper: extract 2 linearly independent functionals from any 2-dimensional subspace of a
finite-dimensional real vector space. -/
private lemma exists_two_lin_indep {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V) (hdim : Module.finrank ℝ S = 2) :
    ∃ f : Fin 2 → V, (∀ a, f a ∈ S) ∧ LinearIndependent ℝ f := by
  have heq : Module.finrank ℝ (Fin 2 → ℝ) = Module.finrank ℝ S := by
    rw [Module.finrank_fin_fun, hdim]
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] S := LinearEquiv.ofFinrankEq (Fin 2 → ℝ) S heq
  refine ⟨fun a => (e (Pi.single a 1)).1, fun a => (e (Pi.single a 1)).2, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hgS : e (∑ a : Fin 2, g a • Pi.single a (1 : ℝ)) = 0 := by
    rw [map_sum]
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
    simpa only [map_smul, SetLike.val_smul] using hg
  have hg0 : ∑ a : Fin 2, g a • Pi.single a (1 : ℝ) = 0 := e.injective (by simpa using hgS)
  intro a
  have hcoord := congrFun hg0 a
  simpa [Finset.sum_apply, Pi.single_apply] using hcoord

/-- 3D Collocated SBP Tensor-Product Divergence Annihilator Lower Bound:
For ANY three grid sizes `nx, ny, nz >= 2` and ANY three injective 1D interior nodal derivatives
`Lx, Ly, Lz`, the 3D tensor-product divergence `collocatedBoxDiv3D Lx Ly Lz` has an AT LEAST
8-dimensional left-annihilator (pressure checkerboard / boundary-echo cokernel):
`8 <= Module.finrank ℝ (LinearMap.ker (collocatedBoxDiv3D Lx Ly Lz).dualMap)`.
Note: the further identification of 1D interior injectivity with vanishing discrete de Rham
cohomology (`dim H^2 = 0` on the 6-wall box) is external (CollocatedSbpTwoTemp's cohomology theorem), not
re-proved here. -/
theorem universal_collocated_sbp_3d_checkerboard_nogo
    (nx ny nz : ℕ) (hnx : 2 ≤ nx) (hny : 2 ≤ ny) (hnz : 2 ≤ nz)
    (Lx : (Fin (nx - 1) → ℝ) →ₗ[ℝ] (Fin (nx + 1) → ℝ))
    (Ly : (Fin (ny - 1) → ℝ) →ₗ[ℝ] (Fin (ny + 1) → ℝ))
    (Lz : (Fin (nz - 1) → ℝ) →ₗ[ℝ] (Fin (nz + 1) → ℝ))
    (hinjx : Function.Injective Lx)
    (hinjy : Function.Injective Ly)
    (hinjz : Function.Injective Lz) :
    8 ≤ Module.finrank ℝ (LinearMap.ker (collocatedBoxDiv3D Lx Ly Lz).dualMap) := by
  have ⟨fx, hfx_mem, hfx_li⟩ :=
    exists_two_lin_indep (LinearMap.ker Lx.dualMap) (sbp_1d_dual_ker_finrank nx hnx Lx hinjx)
  have ⟨fy, hfy_mem, hfy_li⟩ :=
    exists_two_lin_indep (LinearMap.ker Ly.dualMap) (sbp_1d_dual_ker_finrank ny hny Ly hinjy)
  have ⟨fz, hfz_mem, hfz_li⟩ :=
    exists_two_lin_indep (LinearMap.ker Lz.dualMap) (sbp_1d_dual_ker_finrank nz hnz Lz hinjz)
  let embAmb : (Fin 2 × Fin 2 × Fin 2 → ℝ) →ₗ[ℝ]
      Module.Dual ℝ (Fin (nx + 1) × Fin (ny + 1) × Fin (nz + 1) → ℝ) :=
    { toFun := fun c =>
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ d : Fin 2,
          c (a, b, d) • dualTensor3D (fx a) (fy b) (fz d)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hrange_le : LinearMap.range embAmb ≤ LinearMap.ker (collocatedBoxDiv3D Lx Ly Lz).dualMap := by
    set K := LinearMap.ker (collocatedBoxDiv3D Lx Ly Lz).dualMap
    rintro _ ⟨c, rfl⟩
    refine K.sum_mem fun a _ => K.sum_mem fun b _ => K.sum_mem fun d _ => K.smul_mem _ ?_
    exact dualTensor3D_mem_ker_div3D Lx Ly Lz _ _ _ (hfx_mem a) (hfy_mem b) (hfz_mem d)
  have hemb_inj : Function.Injective embAmb := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hval : ∀ u v w,
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ d : Fin 2,
          c (a, b, d) * (fx a u * fy b v * fz d w) = 0 := by
      intro u v w
      have h0 : (embAmb c) (fun p => u p.1 * v p.2.1 * w p.2.2) = 0 := by
        rw [hc]; rfl
      dsimp only [embAmb, LinearMap.coe_mk, AddHom.coe_mk] at h0
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        dualTensor3D_rank1] at h0
      exact h0
    have h_lin_x : ∀ v w, ∀ a : Fin 2,
        ∑ b : Fin 2, ∑ d : Fin 2, c (a, b, d) * (fy b v * fz d w) = 0 := by
      intro v w
      have hcomb : ∑ a : Fin 2,
          (∑ b : Fin 2, ∑ d : Fin 2, c (a, b, d) * (fy b v * fz d w)) • fx a = 0 := by
        refine LinearMap.ext fun u => ?_
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
        have hrew : ∑ a : Fin 2,
            (∑ b : Fin 2, ∑ d : Fin 2, c (a, b, d) * (fy b v * fz d w)) * fx a u =
            ∑ a : Fin 2, ∑ b : Fin 2, ∑ d : Fin 2,
              c (a, b, d) * (fx a u * fy b v * fz d w) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
        rw [hrew, hval u v w]
      exact Fintype.linearIndependent_iff.mp hfx_li _ hcomb
    have h_lin_y : ∀ w, ∀ a b : Fin 2,
        ∑ d : Fin 2, c (a, b, d) * fz d w = 0 := by
      intro w a
      have hcomb : ∑ b : Fin 2, (∑ d : Fin 2, c (a, b, d) * fz d w) • fy b = 0 := by
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
        have hrew : ∑ b : Fin 2, (∑ d : Fin 2, c (a, b, d) * fz d w) * fy b v =
            ∑ b : Fin 2, ∑ d : Fin 2, c (a, b, d) * (fy b v * fz d w) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by ring
        rw [hrew, h_lin_x v w a]
      exact Fintype.linearIndependent_iff.mp hfy_li _ hcomb
    funext ⟨a, b, d⟩
    have hcomb : ∑ d' : Fin 2, c (a, b, d') • fz d' = 0 := by
      refine LinearMap.ext fun w => ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
      exact h_lin_y w a b
    exact Fintype.linearIndependent_iff.mp hfz_li _ hcomb d
  have hle1 : Module.finrank ℝ (LinearMap.range embAmb) ≤
      Module.finrank ℝ (LinearMap.ker (collocatedBoxDiv3D Lx Ly Lz).dualMap) :=
    Submodule.finrank_mono hrange_le
  have hle2 : Module.finrank ℝ (Fin 2 × Fin 2 × Fin 2 → ℝ) =
      Module.finrank ℝ (LinearMap.range embAmb) :=
    (LinearEquiv.ofInjective embAmb hemb_inj).finrank_eq
  have h8 : Module.finrank ℝ (Fin 2 × Fin 2 × Fin 2 → ℝ) = 8 := by
    rw [Module.finrank_fintype_fun_eq_card]
    decide
  omega

end CollocatedSbpAndTwoTempFrontiers
end Mhd
