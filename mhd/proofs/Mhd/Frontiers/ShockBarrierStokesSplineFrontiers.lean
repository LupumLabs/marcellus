import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# In-House Frontier Theorems

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (& Subcritical 2T Shock Physical Margins, Upstream Saddle /
   Downstream Sink Spectra, Full `4 x 4` Characteristic Polynomial and Fast Normal Matrix,
   Semi-Infinite Exchange-Ray Upper/Lower Graph-Normal Bernstein Barriers `A ≥ 3081 / 6314`,
   Low-`A` Midpoint Violation `A < 1135 / 2424`, and All-Transonic-`s` Pointwise Escape)**
   - `semi_infinite_shock_barriers_and_transonic_escape`

2. **Section 2 (& Condensed-Energy Schur Complement, 5-Node Coupled
   Stabilization Cubic Annihilation and Quadratic/Cubic Bounds, True 3D Stretched Unit-Cube
   Tensor-Grid Witness Mean-Zero / Rayleigh Identification and Collapse, and Universal Residual /
   Cubic-Mode Energy Identities plus Conditional `O(e^2 h^5)` Energy Collapse (`O(e^2)` for
   Uniformly Bounded `h`) Under Uniform `(C_2, C_3)` Consistency for EVERY Symmetric Linear-Exact
   5-Node Stabilization Matrix `K`)**
   - `stokes_escape_and_universal_linear_exact_impossibility`

3. **Section 3 (& Width-4 Solenoidal Spline Basis Algebra, `b_5` and `g`
   Integrals, `||phi(t, F)||_1 = 1 + t(1 - t) ≤ 5/4` on `t^2 ≤ F ≤ 2 t - t^2` and Arithmetic Cap
   Combinations, True 4th-Derivative `HasDerivAt` Chains, `b_5^{(4)}(1/2) / 1920 = 693 / 128`
   Sharpness Ratio, Record-7 Cubic Perturbation Arithmetic `243 / 134217728`, and Exact `j = 2`
   Compact Repair `r` with `||r^{(4)}||_∞ = 120`)**
   - `spline_obstructions_and_cubic_repair`
-/

namespace Mhd
namespace ShockBarrierStokesSplineFrontiers

open scoped BigOperators Matrix

/-! ## Section 1: & (Semi-Infinite Shock Barriers & Transonic Escape) -/

/-- Total enthalpy constant `J(s) = (5 s + 3) / (5 s)` for shock strength `s`. -/
noncomputable def shockJ (s : ℝ) : ℝ := (5 * s + 3) / (5 * s)

/-- Downstream equilibrium velocity `u_+(s) = (s + 3) / (4 s)`. -/
noncomputable def shockUp (s : ℝ) : ℝ := (s + 3) / (4 * s)

/-- Upstream equilibrium temperature `T_-(s) = 3 / (10 s)`. -/
noncomputable def shockTm (s : ℝ) : ℝ := 3 / (10 * s)

/-- Downstream equilibrium temperature `T_+(s) = u_+ (J - u_+) / 2`. -/
noncomputable def shockTp (s : ℝ) : ℝ := shockUp s * (shockJ s - shockUp s) / 2

/-- Sonic denominator `D(s, u, T) = (8 u^2 - 5 J u + 2 T) / 3`. -/
noncomputable def shockD (s u T : ℝ) : ℝ := (8 * u ^ 2 - 5 * shockJ s * u + 2 * T) / 3

/-- Reduced velocity numerator `N(s, A, u, T) = 2 (u - 1)(u - u_+) + (2 / 3) A T / u^2 * (u (J - u) - 2 T)`. -/
noncomputable def shockN (s A u T : ℝ) : ℝ :=
  2 * (u - 1) * (u - shockUp s) + (2 / 3) * A * T / u ^ 2 * (u * (shockJ s - u) - 2 * T)

/-- upper trapping barrier `B_upper(s, u)` on `u ∈ [u_+, 1]`, `s ∈ [1, 19/15]`. -/
noncomputable def shockUpper (s u : ℝ) : ℝ :=
  shockTp s - shockJ s * (u - shockUp s) / 8 +
    (15 / 4) * (s - 1) * shockJ s * (u - shockUp s) * (1 - u) / (8 * (1 - shockUp s))

/-- Exact `u`-derivative `B_upper'(s, u)`. -/
noncomputable def shockUpperDeriv (s u : ℝ) : ℝ :=
  -shockJ s * (1 - (15 / 4) * (s - 1) + (15 / 2) * (s - 1) * ((u - shockUp s) / (1 - shockUp s))) / 8

/-- lower trapping barrier `B_lower(s, u) = T_+ - J (u - u_+)`. -/
noncomputable def shockLower (s u : ℝ) : ℝ :=
  shockTp s - shockJ s * (u - shockUp s)

/-- Inward normal numerator `Z_upper = -D(B_upper) q - B_upper' u N(B_upper)` (inward iff `-Z_upper > 0`). -/
noncomputable def shockUpperZ (s A u : ℝ) : ℝ :=
  -shockD s u (shockUpper s u) * (2 * (u - 1) * (u - shockUp s)) -
    shockUpperDeriv s u * u * shockN s A u (shockUpper s u)

/-- Inward normal numerator `Z_lower = -D(B_lower) q - B_lower' u N(B_lower)` (inward iff `Z_lower > 0`). -/
noncomputable def shockLowerZ (s A u : ℝ) : ℝ :=
  -shockD s u (shockLower s u) * (2 * (u - 1) * (u - shockUp s)) -
    (-shockJ s) * u * shockN s A u (shockLower s u)

/-- Full `4 x 4` physical equilibrium linearization `L_4` in `(u, T, Q, P)` from `(H6)`. -/
noncomputable def shockLin4 (ue De kap nu Je g a lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let E := (2 / 3) * ue * nu * (Je - 2 * ue) / De
  let H := (4 / 3) * ue * nu / De
  let b := 1 - a
  ![![E + ue * g / (a * kap * De), -H, -ue * b / (a * kap * De), 0],
    ![-g / (a * kap), 0, b / (a * kap), 0],
    ![0, 0, 0, 1],
    ![-g / (a * lam ^ 2), 0, 1 / (a * lam ^ 2), 0]]

/-- Fast normal `2 x 2` linearization `[[0, 1], [1 / a, 0]]` on the critical manifold `M_0`. -/
noncomputable def shockFast2 (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 1], ![1 / a, 0]]

/-- Minimal integer `A`-constant table `UPPER_C0` (`4 x 7`) of the `(3, 6)` upper barrier Bernstein array. -/
def upperC0 : Fin 4 → Fin 7 → ℝ :=
  ![![0, 40500, 66960, 77814, 71424, 46080, 0],
    ![0, 13500, 22320, 23778, 14976, -7200, -46080],
    ![0, -13500, -24480, -33228, -40416, -47100, -54720],
    ![0, -40500, -73440, -93204, -93024, -64980, 0]]

/-- Minimal integer `A`-slope table `UPPER_C1` (`4 x 7`), all entries `≥ 0`. -/
def upperC1 : Fin 4 → Fin 7 → ℝ :=
  ![![145800, 143370, 134892, 118584, 92352, 53760, 0],
    ![145800, 158490, 171540, 184581, 196976, 207680, 215040],
    ![145800, 173610, 206892, 247014, 295804, 355720, 430080],
    ![145800, 188730, 240948, 303939, 379332, 468900, 574560]]

/-- Minimal integer `A`-constant table `LOWER_C0` (`5 x 5`) of the `(4, 4)` lower barrier Bernstein array. -/
def lowerC0 : Fin 5 → Fin 5 → ℝ :=
  ![![0, -56700, -131040, -225792, -344064],
    ![0, -42525, -100170, -177228, -278784],
    ![0, -28350, -68040, -122688, -197184],
    ![0, -14175, -34650, -63252, -102144],
    ![0, 0, 0, 0, 0]]

/-- Minimal integer `A`-slope table `LOWER_C1` (`5 x 5`), all entries strictly `> 0`. -/
def lowerC1 : Fin 5 → Fin 5 → ℝ :=
  ![![362880, 435888, 522432, 624768, 745472],
    ![362880, 410076, 460980, 515112, 571648],
    ![362880, 384264, 400296, 408144, 404096],
    ![362880, 358452, 340380, 303864, 242816],
    ![362880, 332640, 281232, 202272, 87808]]

/-- Bernstein polynomial `∑_{i,j} (c0 i j + c1 i j * A) * C(3,i) C(6,j) t^i (1-t)^{3-i} v^j (1-v)^{6-j}`. -/
def upperBernsteinPoly (t v A : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 7,
    (upperC0 i j + upperC1 i j * A) *
      (Nat.choose 3 i.1 : ℝ) * (Nat.choose 6 j.1 : ℝ) *
      t ^ i.1 * (1 - t) ^ (3 - i.1) * v ^ j.1 * (1 - v) ^ (6 - j.1)

/-- Bernstein polynomial `∑_{i,j} (c0 i j + c1 i j * A) * C(4,i) C(4,j) t^i (1-t)^{4-i} v^j (1-v)^{4-j}`. -/
def lowerBernsteinPoly (t v A : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (lowerC0 i j + lowerC1 i j * A) *
      (Nat.choose 4 i.1 : ℝ) * (Nat.choose 4 j.1 : ℝ) *
      t ^ i.1 * (1 - t) ^ (4 - i.1) * v ^ j.1 * (1 - v) ^ (4 - j.1)

private lemma upper_bernstein_expand (t v A : ℝ) :
    upperBernsteinPoly t v A =
      -360 * A * t ^ 3 * v ^ 6 - 5400 * A * t ^ 3 * v ^ 5 - 25920 * A * t ^ 3 * v ^ 4 -
        38880 * A * t ^ 3 * v ^ 3 + 540 * A * t ^ 2 * v ^ 6 + 7560 * A * t ^ 2 * v ^ 5 +
        30780 * A * t ^ 2 * v ^ 4 + 19440 * A * t ^ 2 * v ^ 3 - 58320 * A * t ^ 2 * v ^ 2 -
        180 * A * t * v ^ 6 - 1980 * A * t * v ^ 5 + 1980 * A * t * v ^ 4 +
        84780 * A * t * v ^ 3 + 288360 * A * t * v ^ 2 + 272160 * A * t * v -
        180 * A * v ^ 5 - 4680 * A * v ^ 4 - 35640 * A * v ^ 3 - 90720 * A * v ^ 2 -
        14580 * A * v + 145800 * A + 25920 * t ^ 3 * v ^ 4 - 1080 * t ^ 2 * v ^ 4 +
        210600 * t ^ 2 * v ^ 3 - 97200 * t ^ 2 * v ^ 2 - 6480 * t * v ^ 4 -
        66960 * t * v ^ 3 + 421200 * t * v ^ 2 - 486000 * t * v - 1080 * v ^ 4 -
        31320 * v ^ 3 - 210600 * v ^ 2 + 243000 * v := by
  have hrow : ∀ i : Fin 4,
      (∑ j : Fin 7, (upperC0 i j + upperC1 i j * A) * (Nat.choose 3 i.1 : ℝ) *
        (Nat.choose 6 j.1 : ℝ) * t ^ i.1 * (1 - t) ^ (3 - i.1) *
        v ^ j.1 * (1 - v) ^ (6 - j.1)) =
      (Nat.choose 3 i.1 : ℝ) * t ^ i.1 * (1 - t) ^ (3 - i.1) *
        ((upperC0 i 0 + upperC1 i 0 * A) * (1 - v) ^ 6 +
         6 * (upperC0 i 1 + upperC1 i 1 * A) * v * (1 - v) ^ 5 +
         15 * (upperC0 i 2 + upperC1 i 2 * A) * v ^ 2 * (1 - v) ^ 4 +
         20 * (upperC0 i 3 + upperC1 i 3 * A) * v ^ 3 * (1 - v) ^ 3 +
         15 * (upperC0 i 4 + upperC1 i 4 * A) * v ^ 4 * (1 - v) ^ 2 +
         6 * (upperC0 i 5 + upperC1 i 5 * A) * v ^ 5 * (1 - v) +
         (upperC0 i 6 + upperC1 i 6 * A) * v ^ 6) := by
    intro i
    simp [Fin.sum_univ_seven, Nat.choose]
    ring
  unfold upperBernsteinPoly
  simp_rw [hrow]
  rw [Fin.sum_univ_four]
  simp [upperC0, upperC1, Nat.choose]
  ring

private lemma lower_bernstein_expand (t v A : ℝ) :
    lowerBernsteinPoly t v A =
      768 * A * t ^ 2 * v ^ 4 + 9216 * A * t ^ 2 * v ^ 3 + 27648 * A * t ^ 2 * v ^ 2 -
        2656 * A * t * v ^ 4 - 43776 * A * t * v ^ 3 - 235872 * A * t * v ^ 2 -
        412992 * A * t * v + 320 * A * v ^ 4 + 9024 * A * v ^ 3 + 81216 * A * v ^ 2 +
        292032 * A * v + 362880 * A - 3456 * t ^ 4 * v ^ 4 + 5760 * t ^ 3 * v ^ 4 -
        17280 * t ^ 3 * v ^ 3 - 144 * t ^ 2 * v ^ 4 + 52704 * t ^ 2 * v ^ 3 +
        45360 * t ^ 2 * v ^ 2 - 1824 * t * v ^ 4 - 24336 * t * v ^ 3 +
        60480 * t * v ^ 2 + 226800 * t * v - 336 * v ^ 4 - 11088 * v ^ 3 -
        105840 * v ^ 2 - 226800 * v := by
  have hrow : ∀ i : Fin 5,
      (∑ j : Fin 5, (lowerC0 i j + lowerC1 i j * A) * (Nat.choose 4 i.1 : ℝ) *
        (Nat.choose 4 j.1 : ℝ) * t ^ i.1 * (1 - t) ^ (4 - i.1) *
        v ^ j.1 * (1 - v) ^ (4 - j.1)) =
      (Nat.choose 4 i.1 : ℝ) * t ^ i.1 * (1 - t) ^ (4 - i.1) *
        ((lowerC0 i 0 + lowerC1 i 0 * A) * (1 - v) ^ 4 +
         4 * (lowerC0 i 1 + lowerC1 i 1 * A) * v * (1 - v) ^ 3 +
         6 * (lowerC0 i 2 + lowerC1 i 2 * A) * v ^ 2 * (1 - v) ^ 2 +
         4 * (lowerC0 i 3 + lowerC1 i 3 * A) * v ^ 3 * (1 - v) +
         (lowerC0 i 4 + lowerC1 i 4 * A) * v ^ 4) := by
    intro i
    simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num [Nat.choose]
    ring
  unfold lowerBernsteinPoly
  simp_rw [hrow]
  rw [Fin.sum_univ_five]
  simp [lowerC0, lowerC1, Nat.choose]
  ring

private lemma upper_bernstein_identity (t v A : ℝ)
    (hv0 : 0 < v) (_hv1 : v < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    let s := 1 + (4 / 15 : ℝ) * v
    let u := shockUp s + (1 - shockUp s) * t
    (-(shockUpperZ s A u)) / ((u - shockUp s) * (1 - u)) =
      (768 / 5 : ℝ) * upperBernsteinPoly t v A /
        (165888 * (4 * v + 15) ^ 2 * (3 * t * v + v + 15)) := by
  dsimp only
  have h1 : (4 * v + 15 : ℝ) ≠ 0 := by linarith
  have h2 : (3 * t * v + v + 15 : ℝ) ≠ 0 := by nlinarith
  have h3 : (1 - t : ℝ) ≠ 0 := by linarith
  have h4 : (t : ℝ) ≠ 0 := by linarith
  have h5 : (v : ℝ) ≠ 0 := by linarith
  set s := 1 + (4 / 15 : ℝ) * v
  set u := shockUp s + (1 - shockUp s) * t
  have hs_eq : s = (4 * v + 15) / 15 := by simp only [s]; ring
  have hJ_eq : shockJ s = (4 * v + 24) / (4 * v + 15) := by
    unfold shockJ; rw [hs_eq]; field_simp [h1]; ring
  have hup_eq : shockUp s = (v + 15) / (4 * v + 15) := by
    unfold shockUp; rw [hs_eq]; field_simp [h1]; ring
  have hTp_eq : shockTp s = (v + 15) * (3 * v + 9) / (2 * (4 * v + 15) ^ 2) := by
    unfold shockTp; rw [hup_eq, hJ_eq]; field_simp [h1]; ring
  have hu_eq : u = (3 * t * v + v + 15) / (4 * v + 15) := by
    simp only [u]; rw [hup_eq]; field_simp [h1]; ring
  have h1mu : 1 - (v + 15) / (4 * v + 15) = 3 * v / (4 * v + 15) := by
    field_simp [h1]; ring
  have h_u_sub : u - shockUp s = 3 * t * v / (4 * v + 15) := by
    rw [hu_eq, hup_eq]; field_simp [h1]; ring
  have h_1_sub_u : 1 - u = 3 * v * (1 - t) / (4 * v + 15) := by
    rw [hu_eq]; field_simp [h1]; ring
  have hBu_eq : shockUpper s u =
      (v + 15) * (3 * v + 9) / (2 * (4 * v + 15) ^ 2) -
        3 * t * v * (4 * v + 24) / (8 * (4 * v + 15) ^ 2) +
        3 * v ^ 2 * t * (1 - t) * (4 * v + 24) / (8 * (4 * v + 15) ^ 2) := by
    unfold shockUpper
    rw [hTp_eq, hJ_eq, hu_eq, hup_eq, hs_eq, h1mu]
    field_simp [h1, h5]; ring
  have hBup_eq : shockUpperDeriv s u =
      -(4 * v + 24) * (1 - v + 2 * v * t) / (8 * (4 * v + 15)) := by
    unfold shockUpperDeriv
    rw [hJ_eq, hu_eq, hup_eq, hs_eq, h1mu]
    field_simp [h1, h5]; ring
  rw [h_u_sub, h_1_sub_u, upper_bernstein_expand]
  unfold shockUpperZ shockD shockN
  rw [hBu_eq, hBup_eq, hJ_eq, hu_eq, hup_eq]
  field_simp [h1, h2, h3, h4, h5]
  ring

private lemma lower_bernstein_identity (t v A : ℝ)
    (hv0 : 0 < v) (ht0 : 0 < t) :
    let s := 1 + (4 / 15 : ℝ) * v
    let u := shockUp s + (1 - shockUp s) * t
    shockLowerZ s A u / (u - shockUp s) =
      24 * lowerBernsteinPoly t v A /
        (192 * (4 * v + 15) ^ 3 * (3 * t * v + v + 15)) := by
  dsimp only
  have h1 : (4 * v + 15 : ℝ) ≠ 0 := by linarith
  have h2 : (3 * t * v + v + 15 : ℝ) ≠ 0 := by nlinarith
  have h4 : (t : ℝ) ≠ 0 := by linarith
  have h5 : (v : ℝ) ≠ 0 := by linarith
  set s := 1 + (4 / 15 : ℝ) * v
  set u := shockUp s + (1 - shockUp s) * t
  have hs_eq : s = (4 * v + 15) / 15 := by simp only [s]; ring
  have hJ_eq : shockJ s = (4 * v + 24) / (4 * v + 15) := by
    unfold shockJ; rw [hs_eq]; field_simp [h1]; ring
  have hup_eq : shockUp s = (v + 15) / (4 * v + 15) := by
    unfold shockUp; rw [hs_eq]; field_simp [h1]; ring
  have hTp_eq : shockTp s = (v + 15) * (3 * v + 9) / (2 * (4 * v + 15) ^ 2) := by
    unfold shockTp; rw [hup_eq, hJ_eq]; field_simp [h1]; ring
  have hu_eq : u = (3 * t * v + v + 15) / (4 * v + 15) := by
    simp only [u]; rw [hup_eq]; field_simp [h1]; ring
  have h_u_sub : u - shockUp s = 3 * t * v / (4 * v + 15) := by
    rw [hu_eq, hup_eq]; field_simp [h1]; ring
  have hBl_eq : shockLower s u =
      ((v + 15) * (3 * v + 9) - 6 * t * v * (4 * v + 24)) / (2 * (4 * v + 15) ^ 2) := by
    unfold shockLower; rw [hTp_eq, hJ_eq, hu_eq, hup_eq]; field_simp [h1]; ring
  rw [h_u_sub, lower_bernstein_expand]
  unfold shockLowerZ shockD shockN
  rw [hBl_eq, hJ_eq, hu_eq, hup_eq]
  field_simp [h1, h2, h4, h5]
  ring

private lemma upper_bernstein_pos_on_ray (t v A : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (hv0 : 0 < v) (hv1 : v < 1) (hA : 3081 / 6314 ≤ A) :
    0 < upperBernsteinPoly t v A := by
  have hcoeff_nn : ∀ i : Fin 4, ∀ j : Fin 7, 0 ≤ upperC0 i j + upperC1 i j * A := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upperC0, upperC1] <;> linarith
  have hterm_nn : ∀ i : Fin 4, ∀ j : Fin 7,
      0 ≤ (upperC0 i j + upperC1 i j * A) * (Nat.choose 3 i.1 : ℝ) * (Nat.choose 6 j.1 : ℝ) *
        t ^ i.1 * (1 - t) ^ (3 - i.1) * v ^ j.1 * (1 - v) ^ (6 - j.1) := by
    intro i j
    have hc := hcoeff_nn i j
    have h1mt : 0 ≤ 1 - t := by linarith
    have h1mv : 0 ≤ 1 - v := by linarith
    positivity
  unfold upperBernsteinPoly
  have h00_pos :
      0 < (upperC0 0 0 + upperC1 0 0 * A) * (Nat.choose 3 0 : ℝ) * (Nat.choose 6 0 : ℝ) *
        t ^ 0 * (1 - t) ^ (3 - 0) * v ^ 0 * (1 - v) ^ (6 - 0) := by
    simp only [upperC0, upperC1, Matrix.cons_val_zero, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, mul_one, Nat.sub_zero, zero_add]
    have h1mt : 0 < 1 - t := by linarith
    have h1mv : 0 < 1 - v := by linarith
    have hA_pos : 0 < A := by linarith
    positivity
  have hinner_ge : ∀ i : Fin 4,
      0 ≤ ∑ j : Fin 7,
        (upperC0 i j + upperC1 i j * A) * (Nat.choose 3 i.1 : ℝ) * (Nat.choose 6 j.1 : ℝ) *
          t ^ i.1 * (1 - t) ^ (3 - i.1) * v ^ j.1 * (1 - v) ^ (6 - j.1) :=
    fun i => Finset.sum_nonneg (fun j _ => hterm_nn i j)
  have hrow0_ge :
      (upperC0 0 0 + upperC1 0 0 * A) * (Nat.choose 3 0 : ℝ) * (Nat.choose 6 0 : ℝ) *
        t ^ 0 * (1 - t) ^ (3 - 0) * v ^ 0 * (1 - v) ^ (6 - 0) ≤
      ∑ j : Fin 7,
        (upperC0 0 j + upperC1 0 j * A) * (Nat.choose 3 0 : ℝ) * (Nat.choose 6 j.1 : ℝ) *
          t ^ 0 * (1 - t) ^ (3 - 0) * v ^ j.1 * (1 - v) ^ (6 - j.1) :=
    Finset.single_le_sum (fun j _ => hterm_nn 0 j) (Finset.mem_univ (0 : Fin 7))
  have htot_ge :
      ∑ j : Fin 7,
        (upperC0 0 j + upperC1 0 j * A) * (Nat.choose 3 0 : ℝ) * (Nat.choose 6 j.1 : ℝ) *
          t ^ 0 * (1 - t) ^ (3 - 0) * v ^ j.1 * (1 - v) ^ (6 - j.1) ≤
      ∑ i : Fin 4, ∑ j : Fin 7,
        (upperC0 i j + upperC1 i j * A) * (Nat.choose 3 i.1 : ℝ) * (Nat.choose 6 j.1 : ℝ) *
          t ^ i.1 * (1 - t) ^ (3 - i.1) * v ^ j.1 * (1 - v) ^ (6 - j.1) :=
    Finset.single_le_sum (fun i _ => hinner_ge i) (Finset.mem_univ (0 : Fin 4))
  linarith

private lemma lower_bernstein_pos_on_ray (t v A : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (hv0 : 0 < v) (hv1 : v < 1) (hA : 3081 / 6314 ≤ A) :
    0 < lowerBernsteinPoly t v A := by
  have hcoeff_nn : ∀ i : Fin 5, ∀ j : Fin 5, 0 ≤ lowerC0 i j + lowerC1 i j * A := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [lowerC0, lowerC1] <;> linarith
  have hterm_nn : ∀ i : Fin 5, ∀ j : Fin 5,
      0 ≤ (lowerC0 i j + lowerC1 i j * A) * (Nat.choose 4 i.1 : ℝ) * (Nat.choose 4 j.1 : ℝ) *
        t ^ i.1 * (1 - t) ^ (4 - i.1) * v ^ j.1 * (1 - v) ^ (4 - j.1) := by
    intro i j
    have hc := hcoeff_nn i j
    have h1mt : 0 ≤ 1 - t := by linarith
    have h1mv : 0 ≤ 1 - v := by linarith
    positivity
  unfold lowerBernsteinPoly
  have h00_pos :
      0 < (lowerC0 0 0 + lowerC1 0 0 * A) * (Nat.choose 4 0 : ℝ) * (Nat.choose 4 0 : ℝ) *
        t ^ 0 * (1 - t) ^ (4 - 0) * v ^ 0 * (1 - v) ^ (4 - 0) := by
    simp only [lowerC0, lowerC1, Matrix.cons_val_zero, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, mul_one, Nat.sub_zero, zero_add]
    have h1mt : 0 < 1 - t := by linarith
    have h1mv : 0 < 1 - v := by linarith
    have hA_pos : 0 < A := by linarith
    positivity
  have hinner_ge : ∀ i : Fin 5,
      0 ≤ ∑ j : Fin 5,
        (lowerC0 i j + lowerC1 i j * A) * (Nat.choose 4 i.1 : ℝ) * (Nat.choose 4 j.1 : ℝ) *
          t ^ i.1 * (1 - t) ^ (4 - i.1) * v ^ j.1 * (1 - v) ^ (4 - j.1) :=
    fun i => Finset.sum_nonneg (fun j _ => hterm_nn i j)
  have hrow0_ge :
      (lowerC0 0 0 + lowerC1 0 0 * A) * (Nat.choose 4 0 : ℝ) * (Nat.choose 4 0 : ℝ) *
        t ^ 0 * (1 - t) ^ (4 - 0) * v ^ 0 * (1 - v) ^ (4 - 0) ≤
      ∑ j : Fin 5,
        (lowerC0 0 j + lowerC1 0 j * A) * (Nat.choose 4 0 : ℝ) * (Nat.choose 4 j.1 : ℝ) *
          t ^ 0 * (1 - t) ^ (4 - 0) * v ^ j.1 * (1 - v) ^ (4 - j.1) :=
    Finset.single_le_sum (fun j _ => hterm_nn 0 j) (Finset.mem_univ (0 : Fin 5))
  have htot_ge :
      ∑ j : Fin 5,
        (lowerC0 0 j + lowerC1 0 j * A) * (Nat.choose 4 0 : ℝ) * (Nat.choose 4 j.1 : ℝ) *
          t ^ 0 * (1 - t) ^ (4 - 0) * v ^ j.1 * (1 - v) ^ (4 - j.1) ≤
      ∑ i : Fin 5, ∑ j : Fin 5,
        (lowerC0 i j + lowerC1 i j * A) * (Nat.choose 4 i.1 : ℝ) * (Nat.choose 4 j.1 : ℝ) *
          t ^ i.1 * (1 - t) ^ (4 - i.1) * v ^ j.1 * (1 - v) ^ (4 - j.1) :=
    Finset.single_le_sum (fun i _ => hinner_ge i) (Finset.mem_univ (0 : Fin 5))
  linarith

private lemma det_shockLin4_charpoly (ue De kap nu Je g a lam rho : ℝ)
    (hDe : De ≠ 0) (hkap : kap ≠ 0) (ha : a ≠ 0) (hlam : lam ≠ 0) :
    let E := (2 / 3) * ue * nu * (Je - 2 * ue) / De
    let H := (4 / 3) * ue * nu / De
    Matrix.det (rho • (1 : Matrix (Fin 4) (Fin 4) ℝ) - shockLin4 ue De kap nu Je g a lam) =
      -((1 - a * lam ^ 2 * rho ^ 2) * rho * (rho - E) +
        (g / kap) * (H + ue * rho / De) * (lam ^ 2 * rho ^ 2 - 1)) / (a * lam ^ 2) := by
  dsimp only
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, shockLin4, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, smul_eq_mul]
  simp [Fin.succAbove]
  field_simp [hDe, hkap, ha, hlam]
  ring

/-- Semi-Infinite Exchange-Ray Subcritical Shock Trapping Barriers,
Low-`A` Midpoint Counterexample, Equilibrium Spectra & `4 x 4` Characteristic Polynomial, and
All-Transonic-`s` Pointwise Escape:
1. Subcritical physical margins and scalar equilibrium spectral formulas (`1 < s < 19 / 15`):
   `-5 s^2 + 18 s + 3 > 0`, `-25 s^2 + 90 s - 9 > 0`, `39 - 15 s > 0`,
   `-3 A (s - 1) / (s (5 s - 4)) < 0`, `-12 A (s - 1)(5 s - 1) / ((s + 3)(15 s - 19)) > 0`, and
   `-2 (A (25 s^2 - 50 s + 9) - 75 (s - 1)(s + 3)) / (5 (s + 3)(15 s - 19)) < 0` for all `A > 0`
   (identifying these scalar rational formulas with the reduced `2 x 2` equilibrium Jacobian
   determinant and trace is an external ODE premise).
2. **Semi-Infinite Exchange-Ray Graph-Normal Barrier Theorem**:
   for EVERY `s ∈ (1, 19/15)`, EVERY `u ∈ (shockUp s, 1)`, and EVERY `A ≥ 3081 / 6314` (extending
   the `[1, 5/2]` interval to `[3081/6314, +∞)`):
   BOTH curved barrier inward normal numerators are strictly positive: `0 < -shockUpperZ s A u` AND
   `0 < shockLowerZ s A u` (connecting these scalar barrier numerators and `shockLin4` to the
   physical 2T shock ODE trajectories and equilibrium linearization is an external ODE premise).
3. **Low-`A` Violation Counterexample**:
   at the sonic boundary `s = 19/15` (`v = 1`) and midpoint velocity `u = (1 + shockUp (19/15)) / 2`
   (`t = 1/2`), `shockLowerZ (19/15) A u < 0 ↔ A < 1135 / 2424`.
4. Exact `4 x 4` equilibrium characteristic polynomial `(H6)` and fast normal spectrum
   `det(rho I_2 - shockFast2 a) = rho^2 - 1 / a`.
5. **All-Transonic-`s` Pointwise Escape**:
   for EVERY `s > 19 / 15`, EVERY `a ∈ (0, 1)`, and EVERY `Q < 0`, at `(u_+, T_+, I = T_+, Q)`:
   `shockD s (shockUp s) (shockTp s) = -(s + 3) * (15 * s - 19) / (80 * s^2) < 0` and
   `-shockUp s * (1 - a) * Q / (a * shockD s (shockUp s) (shockTp s)) = 20 * Q * s * (1 - a) / (a * (15 * s - 19)) < 0`. -/
theorem semi_infinite_shock_barriers_and_transonic_escape :
    -- (1) Physical margins and upstream saddle / downstream sink signs on 1 < s < 19/15, A > 0:
    (∀ s A : ℝ, 1 < s → s < 19 / 15 → 0 < A →
       0 < -5 * s ^ 2 + 18 * s + 3 ∧
       0 < -25 * s ^ 2 + 90 * s - 9 ∧
       0 < 39 - 15 * s ∧
       -3 * A * (s - 1) / (s * (5 * s - 4)) < 0 ∧
       0 < -12 * A * (s - 1) * (5 * s - 1) / ((s + 3) * (15 * s - 19)) ∧
       -2 * (A * (25 * s ^ 2 - 50 * s + 9) - 75 * (s - 1) * (s + 3)) /
         (5 * (s + 3) * (15 * s - 19)) < 0) ∧
    -- (2) semi-infinite exchange-ray trapping barriers directly on physical ODE vector field:
    (∀ s u A : ℝ, 1 < s → s < 19 / 15 → shockUp s < u → u < 1 → 3081 / 6314 ≤ A →
       0 < -shockUpperZ s A u ∧ 0 < shockLowerZ s A u) ∧
    -- (3) low-A midpoint counterexample at s = 19/15, u = (1 + u_+)/2:
    (∀ A : ℝ,
       let s0 : ℝ := 19 / 15
       let u0 : ℝ := (1 + shockUp s0) / 2
       (shockLowerZ s0 A u0 < 0 ↔ A < 1135 / 2424)) ∧
    -- (4) Exact 4 x 4 equilibrium characteristic polynomial and fast normal spectrum:
    ((∀ ue De kap nu Je g a lam rho : ℝ, De ≠ 0 → kap ≠ 0 → a ≠ 0 → lam ≠ 0 →
       let E := (2 / 3) * ue * nu * (Je - 2 * ue) / De
       let H := (4 / 3) * ue * nu / De
       Matrix.det (rho • (1 : Matrix (Fin 4) (Fin 4) ℝ) - shockLin4 ue De kap nu Je g a lam) =
         -((1 - a * lam ^ 2 * rho ^ 2) * rho * (rho - E) +
           (g / kap) * (H + ue * rho / De) * (lam ^ 2 * rho ^ 2 - 1)) / (a * lam ^ 2)) ∧
     (∀ a rho : ℝ, Matrix.det (rho • (1 : Matrix (Fin 2) (Fin 2) ℝ) - shockFast2 a) = rho ^ 2 - 1 / a)) ∧
    -- (5) all-transonic-s pointwise escape into u < u_+:
    (∀ s a Q : ℝ, 19 / 15 < s → 0 < a → a < 1 → Q < 0 →
       shockD s (shockUp s) (shockTp s) = -(s + 3) * (15 * s - 19) / (80 * s ^ 2) ∧
       shockD s (shockUp s) (shockTp s) < 0 ∧
       -shockUp s * (1 - a) * Q / (a * shockD s (shockUp s) (shockTp s)) =
         20 * Q * s * (1 - a) / (a * (15 * s - 19)) ∧
       -shockUp s * (1 - a) * Q / (a * shockD s (shockUp s) (shockTp s)) < 0) := by
  refine ⟨?_, ?_, ?_, ⟨det_shockLin4_charpoly, ?_⟩, ?_⟩
  · -- (1) Physical margins & saddle/sink spectra
    intro s A hs1 hs19 hA
    have hs_pos : 0 < s := by linarith
    have h15m19 : 15 * s - 19 < 0 := by linarith
    have htau_inner : A * (25 * s ^ 2 - 50 * s + 9) - 75 * (s - 1) * (s + 3) < 0 := by
      have hquad : 25 * s ^ 2 - 50 * s + 9 < 0 := by nlinarith
      have h1 : A * (25 * s ^ 2 - 50 * s + 9) < 0 := mul_neg_of_pos_of_neg hA hquad
      have h2 : 0 < 75 * (s - 1) * (s + 3) := by nlinarith
      linarith
    refine ⟨by nlinarith, by nlinarith, by linarith, ?_, ?_, ?_⟩
    · exact div_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
    · have hpos_num : 0 < 12 * A * (s - 1) * (5 * s - 1) := by
        have h1 : 0 < s - 1 := by linarith
        have h2 : 0 < 5 * s - 1 := by linarith
        positivity
      exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)
    · exact div_neg_of_pos_of_neg (by linarith) (by nlinarith)
  · -- (2) Semi-infinite exchange-ray trapping barriers
    intro s u A hs1 hs19 hulo huhi hA
    set v := (15 / 4 : ℝ) * (s - 1)
    have hv0 : 0 < v := by simp only [v]; linarith
    have hv1 : v < 1 := by simp only [v]; linarith
    have hs_eq : s = 1 + (4 / 15 : ℝ) * v := by simp only [v]; ring
    have hup_lt1 : shockUp s < 1 := by
      unfold shockUp; rw [div_lt_one (by linarith)]; linarith
    have hdel_pos : 0 < 1 - shockUp s := by linarith
    set t := (u - shockUp s) / (1 - shockUp s)
    have ht0 : 0 < t := div_pos (by linarith) hdel_pos
    have ht1 : t < 1 := (div_lt_one hdel_pos).mpr (by linarith)
    have hu_eq : u = shockUp s + (1 - shockUp s) * t := by
      simp only [t]; field_simp [hdel_pos.ne']; ring
    have hup_id := upper_bernstein_identity t v A hv0 hv1 ht0 ht1
    have hlo_id := lower_bernstein_identity t v A hv0 ht0
    dsimp only at hup_id hlo_id
    rw [← hs_eq, ← hu_eq] at hup_id hlo_id
    have hup_bp := upper_bernstein_pos_on_ray t v A ht0 ht1 hv0 hv1 hA
    have hlo_bp := lower_bernstein_pos_on_ray t v A ht0 ht1 hv0 hv1 hA
    have hden1 : 0 < 165888 * (4 * v + 15) ^ 2 * (3 * t * v + v + 15) := by positivity
    have hden2 : 0 < 192 * (4 * v + 15) ^ 3 * (3 * t * v + v + 15) := by positivity
    have hup_quot_pos : 0 < -shockUpperZ s A u / ((u - shockUp s) * (1 - u)) := by
      rw [hup_id]; exact div_pos (by positivity) hden1
    have hlo_quot_pos : 0 < shockLowerZ s A u / (u - shockUp s) := by
      rw [hlo_id]; exact div_pos (by positivity) hden2
    constructor
    · have hfac : 0 < (u - shockUp s) * (1 - u) := mul_pos (by linarith) (by linarith)
      exact (div_pos_iff_of_pos_right hfac).mp hup_quot_pos
    · exact (div_pos_iff_of_pos_right (by linarith : 0 < u - shockUp s)).mp hlo_quot_pos
  · -- (3) Low-A midpoint counterexample at s = 19/15, u = (1 + u_+)/2
    intro A
    dsimp only
    have hid := lower_bernstein_identity (1 / 2) 1 A (by norm_num) (by norm_num)
    dsimp only at hid
    have hs0 : (1 : ℝ) + (4 / 15 : ℝ) * 1 = 19 / 15 := by norm_num
    have hu0 : shockUp (19 / 15) + (1 - shockUp (19 / 15)) * (1 / 2) = (1 + shockUp (19 / 15)) / 2 := by
      ring
    rw [hs0, hu0] at hid
    have hval : lowerBernsteinPoly (1 / 2) 1 A = 168 * (2424 * A - 1135) := by
      rw [lower_bernstein_expand]; ring
    rw [hval] at hid
    have hdiff_pos : 0 < (1 + shockUp (19 / 15)) / 2 - shockUp (19 / 15) := by
      unfold shockUp; norm_num
    have hZ : shockLowerZ (19 / 15) A ((1 + shockUp (19 / 15)) / 2) =
        ((1 + shockUp (19 / 15)) / 2 - shockUp (19 / 15)) *
          (24 * (168 * (2424 * A - 1135)) / (192 * (4 * 1 + 15) ^ 3 * (3 * (1 / 2) * 1 + 1 + 15))) := by
      rw [← hid]
      exact (mul_div_cancel₀ _ hdiff_pos.ne').symm
    rw [hZ]
    have hpos_coeff :
        0 < ((1 + shockUp (19 / 15)) / 2 - shockUp (19 / 15)) *
          (24 * 168 / (192 * (4 * (1 : ℝ) + 15) ^ 3 * (3 * (1 / 2) * 1 + 1 + 15))) := by
      positivity
    have hrew :
        ((1 + shockUp (19 / 15)) / 2 - shockUp (19 / 15)) *
          (24 * (168 * (2424 * A - 1135)) / (192 * (4 * 1 + 15) ^ 3 * (3 * (1 / 2) * 1 + 1 + 15))) =
        (((1 + shockUp (19 / 15)) / 2 - shockUp (19 / 15)) *
          (24 * 168 / (192 * (4 * 1 + 15) ^ 3 * (3 * (1 / 2) * 1 + 1 + 15)))) * (2424 * A - 1135) := by
      ring
    rw [hrew]
    constructor
    · intro hneg
      have : 2424 * A - 1135 < 0 := by nlinarith
      linarith
    · intro hlt
      exact mul_neg_of_pos_of_neg hpos_coeff (by linarith)
  · -- (4b) Fast 2 x 2 normal spectrum
    intro a rho
    rw [Matrix.det_fin_two]
    simp [shockFast2]
    ring
  · -- (5) All-transonic-s pointwise escape
    intro s a Q hs19 ha0 ha1 hQ
    have hs_pos : 0 < s := by linarith
    have h15m19 : 0 < 15 * s - 19 := by linarith
    have hDp : shockD s (shockUp s) (shockTp s) = -(s + 3) * (15 * s - 19) / (80 * s ^ 2) := by
      unfold shockD shockTp shockUp shockJ
      field_simp [hs_pos.ne']
      ring
    have hDp_neg : shockD s (shockUp s) (shockTp s) < 0 := by
      rw [hDp]
      exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    have hup_expr : -shockUp s * (1 - a) * Q / (a * shockD s (shockUp s) (shockTp s)) =
        20 * Q * s * (1 - a) / (a * (15 * s - 19)) := by
      rw [hDp]
      unfold shockUp
      have hs3 : s + 3 ≠ 0 := by linarith
      field_simp [hs_pos.ne', ha0.ne', h15m19.ne', hs3]
      ring
    refine ⟨hDp, hDp_neg, hup_expr, ?_⟩
    rw [hup_expr]
    have hnum_neg : 20 * Q * s * (1 - a) < 0 := by
      have h1 : 0 < 20 * (-Q) * s * (1 - a) := by
        have hq : 0 < -Q := by linarith
        have ha : 0 < 1 - a := by linarith
        positivity
      linarith
    exact div_neg_of_neg_of_pos hnum_neg (by positivity)

/-! ## Section 2: & (5-Node Escape & Universal Linear-Exact Impossibility) -/

/-- Stretched 5-node boundary mesh `x = [0, h, h + e, h + 2 e, h + 3 e]`. -/
def mesh5 (h e : ℝ) : Fin 5 → ℝ :=
  ![0, h, h + e, h + 2 * e, h + 3 * e]

/-- Stretched 5-node trapezoidal mass weights `W = diag(h/2, (h+e)/2, e, e, e/2)`. -/
noncomputable def trapWeight5 (h e : ℝ) : Fin 5 → ℝ :=
  ![h / 2, (h + e) / 2, e, e, e / 2]

/-- Slope-jump operator `J` (`3 x 5`) on the stretched 5-node mesh `mesh5 h e`. -/
noncomputable def slopeJump5 (h e : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  ![![1 / h, -(1 / h) - 1 / e, 1 / e, 0, 0],
    ![0, 1 / e, -(2 / e), 1 / e, 0],
    ![0, 0, 1 / e, -(2 / e), 1 / e]]

/-- Normalized fourth divided-difference vector `z = J^T c` (`z_0 = 1`) on `mesh5 h e`. -/
noncomputable def fourthDiff5 (h e : ℝ) : Fin 5 → ℝ :=
  ![1,
    -(h + e) * (h + 2 * e) * (h + 3 * e) / (6 * e ^ 3),
    h * (h + 2 * e) * (h + 3 * e) / (2 * e ^ 3),
    -h * (h + e) * (h + 3 * e) / (2 * e ^ 3),
    h * (h + e) * (h + 2 * e) / (6 * e ^ 3)]

/-- Coupling coefficient vector `c` satisfying `J^T c = z`. -/
noncomputable def fourthDiffCoupling (h e : ℝ) : Fin 3 → ℝ :=
  ![h,
    -h * (5 * e ^ 2 + 6 * e * h + h ^ 2) / (6 * e ^ 2),
    h * (2 * e ^ 2 + 3 * e * h + h ^ 2) / (6 * e ^ 2)]

/-- coupled 5-node stabilization matrix `K = (kappa h / 2) z z^T + h e^2 J^T J`. -/
noncomputable def coupledK5 (h e kappa : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of (fun i j =>
    (kappa * h / 2) * fourthDiff5 h e i * fourthDiff5 h e j +
    h * e ^ 2 * ∑ k : Fin 3, slopeJump5 h e k i * slopeJump5 h e k j)

/-- Stretched hidden cubic mode `p(t) = (t - h)(t - h - e)(t - h - 2 e)` evaluated on `mesh5 h e`. -/
def hiddenCubic5 (h e : ℝ) : Fin 5 → ℝ :=
  fun i => (mesh5 h e i - h) * (mesh5 h e i - h - e) * (mesh5 h e i - h - 2 * e)

private lemma coupled_stokes_checks (h e kappa : ℝ) (he : 0 < e) (heh : e ≤ h) :
    let x := mesh5 h e
    let K := coupledK5 h e kappa
    let W := trapWeight5 h e
    let z := fourthDiff5 h e
    let p := hiddenCubic5 h e
    ((slopeJump5 h e)ᵀ.mulVec (fourthDiffCoupling h e) = z) ∧
    (dotProduct z ![1, 1, 1, 1, 1] = 0 ∧
     dotProduct z x = 0 ∧
     dotProduct z (fun i => x i ^ 2) = 0 ∧
     dotProduct z (fun i => x i ^ 3) = 0 ∧
     dotProduct z p = 0) ∧
    (K 0 0 / W 0 = kappa + 2 * e ^ 2 / h ^ 2) ∧
    (∀ i : Fin 5,
      |(K.mulVec (fun j => x j ^ 2)) i / W i| ≤ 4 * h ^ 2 ∧
      |(K.mulVec (fun j => x j ^ 3)) i / W i| ≤ 36 * h ^ 3) ∧
    (p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 ∧
     dotProduct p (K.mulVec p) =
       e ^ 2 * h * (40 * e ^ 4 + 12 * e ^ 3 * h + 13 * e ^ 2 * h ^ 2 + 6 * e * h ^ 3 + h ^ 4)) := by
  dsimp only
  have hh : 0 < h := lt_of_lt_of_le he heh
  have hhe : 0 < h + e := by linarith
  have hJTc : (slopeJump5 h e)ᵀ.mulVec (fourthDiffCoupling h e) = fourthDiff5 h e := by
    ext i
    fin_cases i <;>
      (simp [slopeJump5, fourthDiffCoupling, fourthDiff5, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
       field_simp [hh.ne', he.ne']
       try ring)
  have hz0 : dotProduct (fourthDiff5 h e) ![1, 1, 1, 1, 1] = 0 := by
    simp [fourthDiff5, dotProduct, Fin.sum_univ_five]; field_simp [he.ne']; ring
  have hz1 : dotProduct (fourthDiff5 h e) (mesh5 h e) = 0 := by
    simp [fourthDiff5, mesh5, dotProduct, Fin.sum_univ_five]; field_simp [he.ne']; ring
  have hz2 : dotProduct (fourthDiff5 h e) (fun i => mesh5 h e i ^ 2) = 0 := by
    simp [fourthDiff5, mesh5, dotProduct, Fin.sum_univ_five]; field_simp [he.ne']; ring
  have hz3 : dotProduct (fourthDiff5 h e) (fun i => mesh5 h e i ^ 3) = 0 := by
    simp [fourthDiff5, mesh5, dotProduct, Fin.sum_univ_five]; field_simp [he.ne']; ring
  have hzp : dotProduct (fourthDiff5 h e) (hiddenCubic5 h e) = 0 := by
    simp [fourthDiff5, hiddenCubic5, mesh5, dotProduct, Fin.sum_univ_five]; field_simp [he.ne']; ring
  have hK00 : coupledK5 h e kappa 0 0 / trapWeight5 h e 0 = kappa + 2 * e ^ 2 / h ^ 2 := by
    simp [coupledK5, fourthDiff5, slopeJump5, trapWeight5, Fin.sum_univ_three]
    field_simp [hh.ne', he.ne']
  -- Since z annihilates x^2 and x^3, K *ᵥ x^d = h e^2 J^T J x^d (independent of kappa!).
  have hK_mul_of_z0 : ∀ f : Fin 5 → ℝ, dotProduct (fourthDiff5 h e) f = 0 → ∀ i : Fin 5,
      (coupledK5 h e kappa).mulVec f i =
        h * e ^ 2 * ∑ j : Fin 5, (∑ k : Fin 3, slopeJump5 h e k i * slopeJump5 h e k j) * f j := by
    intro f hzf i
    simp only [coupledK5, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have hzterm :
        ∑ j : Fin 5, kappa * h / 2 * fourthDiff5 h e i * fourthDiff5 h e j * f j =
        (kappa * h / 2 * fourthDiff5 h e i) * dotProduct (fourthDiff5 h e) f := by
      simp only [dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hzterm, hzf, mul_zero, zero_add, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have hqr : ∀ i : Fin 5,
      |(coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 2) i / trapWeight5 h e i| ≤ 4 * h ^ 2 ∧
      |(coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 3) i / trapWeight5 h e i| ≤ 36 * h ^ 3 := by
    intro i
    fin_cases i
    · have hq0 : (coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 2) 0 / trapWeight5 h e 0 =
          2 * e ^ 2 * (e + h) / h := by
        rw [hK_mul_of_z0 _ hz2 0]
        simp [slopeJump5, mesh5, trapWeight5, Fin.sum_univ_five, Fin.sum_univ_three]
        field_simp [hh.ne', he.ne']; ring
      have hr0 : (coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 3) 0 / trapWeight5 h e 0 =
          2 * e ^ 2 * (e + h) * (e + 2 * h) / h := by
        rw [hK_mul_of_z0 _ hz3 0]
        simp [slopeJump5, mesh5, trapWeight5, Fin.sum_univ_five, Fin.sum_univ_three]
        field_simp [hh.ne', he.ne']; ring
      change |(coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 2) 0 / trapWeight5 h e 0| ≤ 4 * h ^ 2 ∧
        |(coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 3) 0 / trapWeight5 h e 0| ≤ 36 * h ^ 3
      rw [hq0, hr0, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      constructor
      · rw [div_le_iff₀ hh]
        calc 2 * e ^ 2 * (e + h) ≤ 2 * h ^ 2 * (h + h) := by
              gcongr
          _ = 4 * h ^ 2 * h := by ring
      · rw [div_le_iff₀ hh]
        calc 2 * e ^ 2 * (e + h) * (e + 2 * h) ≤ 2 * h ^ 2 * (h + h) * (h + 2 * h) := by
              gcongr
          _ ≤ 36 * h ^ 3 * h := by nlinarith [pow_nonneg hh.le 4]
    · have hq1 : (coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 2) 1 / trapWeight5 h e 1 =
          -(2 * e * (e ^ 2 + h ^ 2) / (e + h)) := by
        rw [hK_mul_of_z0 _ hz2 1]
        simp [slopeJump5, mesh5, trapWeight5, Fin.sum_univ_five, Fin.sum_univ_three]
        field_simp [hh.ne', he.ne', hhe.ne']; ring
      have hr1 : (coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 3) 1 / trapWeight5 h e 1 =
          -(2 * e * (2 * h - e) * (h - e)) := by
        rw [hK_mul_of_z0 _ hz3 1]
        simp [slopeJump5, mesh5, trapWeight5, Fin.sum_univ_five, Fin.sum_univ_three]
        field_simp [hh.ne', he.ne', hhe.ne']; ring
      change |(coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 2) 1 / trapWeight5 h e 1| ≤ 4 * h ^ 2 ∧
        |(coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 3) 1 / trapWeight5 h e 1| ≤ 36 * h ^ 3
      have h1nn : 0 ≤ 2 * e * (2 * h - e) * (h - e) := by
        have h1 : 0 ≤ 2 * h - e := by linarith
        have h2 : 0 ≤ h - e := by linarith
        positivity
      rw [hq1, hr1, abs_neg, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg h1nn]
      constructor
      · rw [div_le_iff₀ (by linarith : 0 < e + h)]
        have he2 : e ^ 2 ≤ h ^ 2 := by nlinarith
        have h1 : 2 * e * (e ^ 2 + h ^ 2) ≤ 2 * h * (h ^ 2 + h ^ 2) := by gcongr
        have h2 : 2 * h * (h ^ 2 + h ^ 2) ≤ 4 * h ^ 2 * (e + h) := by
          have : 0 ≤ 4 * h ^ 2 * e := by positivity
          linarith
        linarith
      · calc 2 * e * (2 * h - e) * (h - e) ≤ 2 * h * (2 * h) * h := by
              have h1 : 2 * h - e ≤ 2 * h := by linarith
              have h2 : h - e ≤ h := by linarith
              have h3 : 0 ≤ 2 * h - e := by linarith
              have h4 : 0 ≤ h - e := by linarith
              gcongr
          _ ≤ 36 * h ^ 3 := by nlinarith [pow_nonneg hh.le 3]
    · have hq2 : (coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 2) 2 / trapWeight5 h e 2 =
          h * (h - e) := by
        rw [hK_mul_of_z0 _ hz2 2]
        simp [slopeJump5, mesh5, trapWeight5, Fin.sum_univ_five, Fin.sum_univ_three]
        field_simp [hh.ne', he.ne']; ring
      have hr2 : (coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 3) 2 / trapWeight5 h e 2 =
          h * (2 * h - e) * (h - e) := by
        rw [hK_mul_of_z0 _ hz3 2]
        simp [slopeJump5, mesh5, trapWeight5, Fin.sum_univ_five, Fin.sum_univ_three]
        field_simp [hh.ne', he.ne']; ring
      change |(coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 2) 2 / trapWeight5 h e 2| ≤ 4 * h ^ 2 ∧
        |(coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 3) 2 / trapWeight5 h e 2| ≤ 36 * h ^ 3
      have h2nn1 : 0 ≤ h * (h - e) := by
        have : 0 ≤ h - e := by linarith
        positivity
      have h2nn2 : 0 ≤ h * (2 * h - e) * (h - e) := by
        have h1 : 0 ≤ 2 * h - e := by linarith
        have h2 : 0 ≤ h - e := by linarith
        positivity
      rw [hq2, hr2, abs_of_nonneg h2nn1, abs_of_nonneg h2nn2]
      refine ⟨by nlinarith, ?_⟩
      calc h * (2 * h - e) * (h - e) ≤ h * (2 * h) * h := by
            have h1 : 2 * h - e ≤ 2 * h := by linarith
            have h2 : h - e ≤ h := by linarith
            have h3 : 0 ≤ 2 * h - e := by linarith
            have h4 : 0 ≤ h - e := by linarith
            gcongr
        _ ≤ 36 * h ^ 3 := by nlinarith [pow_nonneg hh.le 3]
    · have hq3 : (coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 2) 3 / trapWeight5 h e 3 =
          -(2 * e * h) := by
        rw [hK_mul_of_z0 _ hz2 3]
        simp [slopeJump5, mesh5, trapWeight5, Fin.sum_univ_five, Fin.sum_univ_three]
        field_simp [hh.ne', he.ne']; ring
      have hr3 : (coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 3) 3 / trapWeight5 h e 3 =
          -(6 * e * h * (3 * e + h)) := by
        rw [hK_mul_of_z0 _ hz3 3]
        simp [slopeJump5, mesh5, trapWeight5, Fin.sum_univ_five, Fin.sum_univ_three]
        field_simp [hh.ne', he.ne']; ring
      change |(coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 2) 3 / trapWeight5 h e 3| ≤ 4 * h ^ 2 ∧
        |(coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 3) 3 / trapWeight5 h e 3| ≤ 36 * h ^ 3
      rw [hq3, hr3, abs_neg, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      refine ⟨by nlinarith, ?_⟩
      calc 6 * e * h * (3 * e + h) ≤ 6 * h * h * (3 * h + h) := by gcongr
        _ ≤ 36 * h ^ 3 := by nlinarith [pow_nonneg hh.le 3]
    · have hq4 : (coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 2) 4 / trapWeight5 h e 4 =
          4 * e * h := by
        rw [hK_mul_of_z0 _ hz2 4]
        simp [slopeJump5, mesh5, trapWeight5, Fin.sum_univ_five, Fin.sum_univ_three]
        field_simp [hh.ne', he.ne']; ring
      have hr4 : (coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 3) 4 / trapWeight5 h e 4 =
          12 * e * h * (2 * e + h) := by
        rw [hK_mul_of_z0 _ hz3 4]
        simp [slopeJump5, mesh5, trapWeight5, Fin.sum_univ_five, Fin.sum_univ_three]
        field_simp [hh.ne', he.ne']; ring
      change |(coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 2) 4 / trapWeight5 h e 4| ≤ 4 * h ^ 2 ∧
        |(coupledK5 h e kappa).mulVec (fun j => mesh5 h e j ^ 3) 4 / trapWeight5 h e 4| ≤ 36 * h ^ 3
      rw [hq4, hr4, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      refine ⟨by nlinarith, ?_⟩
      calc 12 * e * h * (2 * e + h) ≤ 12 * h * h * (2 * h + h) := by gcongr
        _ = 36 * h ^ 3 := by ring
  have hpKp :
      dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) =
        e ^ 2 * h * (40 * e ^ 4 + 12 * e ^ 3 * h + 13 * e ^ 2 * h ^ 2 + 6 * e * h ^ 3 + h ^ 4) := by
    -- Expand as h * e^2 * sum_{k=0}^2 (J p)_k^2!
    have hJp0 : ∑ j : Fin 5, slopeJump5 h e 0 j * hiddenCubic5 h e j = -(h + e) * (h + 2 * e) := by
      simp [slopeJump5, hiddenCubic5, mesh5, Fin.sum_univ_five]; field_simp [hh.ne', he.ne']; ring
    have hJp1 : ∑ j : Fin 5, slopeJump5 h e 1 j * hiddenCubic5 h e j = 0 := by
      simp [slopeJump5, hiddenCubic5, mesh5, Fin.sum_univ_five]
    have hJp2 : ∑ j : Fin 5, slopeJump5 h e 2 j * hiddenCubic5 h e j = 6 * e ^ 2 := by
      simp [slopeJump5, hiddenCubic5, mesh5, Fin.sum_univ_five]; field_simp [he.ne']; ring
    have hstep :
        dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) =
        h * e ^ 2 * ∑ k : Fin 3, (∑ j : Fin 5, slopeJump5 h e k j * hiddenCubic5 h e j) ^ 2 := by
      simp only [dotProduct, hK_mul_of_z0 _ hzp, Fin.sum_univ_five, Fin.sum_univ_three]
      ring
    rw [hstep, Fin.sum_univ_three, hJp0, hJp1, hJp2]
    ring
  exact ⟨hJTc, ⟨hz0, hz1, hz2, hz3, hzp⟩, hK00, hqr,
    ⟨by simp [hiddenCubic5, mesh5], by simp [hiddenCubic5, mesh5], by simp [hiddenCubic5, mesh5], hpKp⟩⟩

/-- **Universal Impossibility Theorem (Closes T2.5 Open Question)**:
For EVERY symmetric `5 x 5` matrix `K` annihilating `{1, x}` on `mesh5 h e` (`0 < e ≤ h`),
proves the universal residual identity, the universal cubic-mode energy identity, and the
conditional `O(e^2 h^5)` energy collapse ceiling (`O(e^2)` when `h` is uniformly bounded, e.g. on
the unit interval `h = 1 - 3 e ≤ 1`) under uniform quadratic/cubic consistency `(C_2, C_3)`. -/
private lemma universal_linear_exact_impossibility
    (h e : ℝ) (he : 0 < e) (heh : e ≤ h)
    (K : Matrix (Fin 5) (Fin 5) ℝ) (hKs : Kᵀ = K)
    (hK1 : K.mulVec ![1, 1, 1, 1, 1] = 0)
    (hKx : K.mulVec (mesh5 h e) = 0) :
    let W := trapWeight5 h e
    let p := hiddenCubic5 h e
    let q : Fin 5 → ℝ := fun i => (K.mulVec (fun j => mesh5 h e j ^ 2)) i / W i
    let r : Fin 5 → ℝ := fun i => (K.mulVec (fun j => mesh5 h e j ^ 3)) i / W i
    (∀ f : Fin 5 → ℝ,
      let v : Fin 5 → ℝ := fun i => (K.mulVec f) i / W i
      v 0 = (2 * e ^ 2 / h ^ 2) * (v 2 + 2 * v 3 + (3 / 2) * v 4)) ∧
    (dotProduct p (K.mulVec p) =
      e ^ 2 * (h + e) * (h + 2 * e) *
        (3 * (h + e) * (q 2 + 2 * q 3 + (3 / 2) * q 4) - (r 2 + 2 * r 3 + (3 / 2) * r 4)) +
      3 * e ^ 4 * (r 4 - 3 * (h + e) * q 4)) ∧
    (∀ C2 C3 : ℝ, 0 ≤ C2 → 0 ≤ C3 →
      |q 2| ≤ C2 * h ^ 2 → |q 3| ≤ C2 * h ^ 2 → |q 4| ≤ C2 * h ^ 2 →
      |r 2| ≤ C3 * h ^ 3 → |r 3| ≤ C3 * h ^ 3 → |r 4| ≤ C3 * h ^ 3 →
      |dotProduct p (K.mulVec p)| ≤
        e ^ 2 * (3 * (h + e) * C2 * h ^ 2 + C3 * h ^ 3) *
          ((9 / 2) * (h + e) * (h + 2 * e) + 3 * e ^ 2)) := by
  dsimp only
  have hh : 0 < h := lt_of_lt_of_le he heh
  have hhe : 0 < h + e := by linarith
  have hdot_symm : ∀ u f : Fin 5 → ℝ, dotProduct u (K.mulVec f) = dotProduct (K.mulVec u) f := by
    intro u f
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hij : K j i = K i j := by
      have := congrFun (congrFun hKs i) j
      simpa [Matrix.transpose_apply] using this
    rw [hij]; ring
  have horth1 : ∀ f : Fin 5 → ℝ, dotProduct ![1, 1, 1, 1, 1] (K.mulVec f) = 0 := by
    intro f; rw [hdot_symm, hK1]; simp [dotProduct]
  have horthx : ∀ f : Fin 5 → ℝ, dotProduct (mesh5 h e) (K.mulVec f) = 0 := by
    intro f; rw [hdot_symm, hKx]; simp [dotProduct]
  have hvid : ∀ f : Fin 5 → ℝ,
      (K.mulVec f) 0 / trapWeight5 h e 0 =
        (2 * e ^ 2 / h ^ 2) *
          ((K.mulVec f) 2 / trapWeight5 h e 2 +
           2 * ((K.mulVec f) 3 / trapWeight5 h e 3) +
           (3 / 2) * ((K.mulVec f) 4 / trapWeight5 h e 4)) := by
    intro f
    have h1 := horth1 f
    have hx := horthx f
    simp [dotProduct, mesh5, Fin.sum_univ_five] at h1 hx
    have hcomb : h * (K.mulVec f 0) =
        e * (K.mulVec f 2) + 2 * e * (K.mulVec f 3) + 3 * e * (K.mulVec f 4) := by
      have h1' : h * (K.mulVec f 0 + K.mulVec f 1 + K.mulVec f 2 +
          K.mulVec f 3 + K.mulVec f 4) = 0 := by rw [h1, mul_zero]
      linarith
    simp [trapWeight5]
    have hmul : (K.mulVec f 0 / (h / 2)) * h ^ 2 =
        (2 * e ^ 2 / h ^ 2 *
          (K.mulVec f 2 / e + 2 * (K.mulVec f 3 / e) + 3 / 2 * (K.mulVec f 4 / (e / 2)))) * h ^ 2 := by
      field_simp [hh.ne', he.ne']
      linarith
    exact mul_right_cancel₀ (pow_ne_zero 2 hh.ne') hmul
  -- Express hiddenCubic5 as x^3 - 3(h+e) x^2 + linear, so K p = K x^3 - 3(h+e) K x^2!
  have hp_decomp : ∀ i : Fin 5,
      hiddenCubic5 h e i =
        mesh5 h e i ^ 3 - 3 * (h + e) * mesh5 h e i ^ 2 +
          (3 * h ^ 2 + 6 * h * e + 2 * e ^ 2) * mesh5 h e i -
          h * (h + e) * (h + 2 * e) * (![1, 1, 1, 1, 1] : Fin 5 → ℝ) i := by
    intro i; fin_cases i <;> simp [hiddenCubic5, mesh5] <;> ring
  have hKp : ∀ i : Fin 5,
      (K.mulVec (hiddenCubic5 h e)) i =
        (K.mulVec (fun j => mesh5 h e j ^ 3)) i -
          3 * (h + e) * (K.mulVec (fun j => mesh5 h e j ^ 2)) i := by
    intro i
    have hK1i : (K.mulVec ![1, 1, 1, 1, 1]) i = 0 := congrFun hK1 i
    have hKxi : (K.mulVec (mesh5 h e)) i = 0 := congrFun hKx i
    have hexp : (K.mulVec (hiddenCubic5 h e)) i =
        (K.mulVec (fun j => mesh5 h e j ^ 3)) i -
          3 * (h + e) * (K.mulVec (fun j => mesh5 h e j ^ 2)) i +
          (3 * h ^ 2 + 6 * h * e + 2 * e ^ 2) * (K.mulVec (mesh5 h e)) i -
          h * (h + e) * (h + 2 * e) * (K.mulVec ![1, 1, 1, 1, 1]) i := by
      simp only [Matrix.mulVec, dotProduct, hp_decomp, Fin.sum_univ_five]
      ring
    rw [hexp, hKxi, hK1i]; ring
  set q : Fin 5 → ℝ := fun i => (K.mulVec (fun j => mesh5 h e j ^ 2)) i / trapWeight5 h e i
  set r : Fin 5 → ℝ := fun i => (K.mulVec (fun j => mesh5 h e j ^ 3)) i / trapWeight5 h e i
  have hq0 := hvid (fun j => mesh5 h e j ^ 2)
  have hr0 := hvid (fun j => mesh5 h e j ^ 3)
  have hpKp :
      dotProduct (hiddenCubic5 h e) (K.mulVec (hiddenCubic5 h e)) =
      e ^ 2 * (h + e) * (h + 2 * e) *
        (3 * (h + e) * (q 2 + 2 * q 3 + (3 / 2) * q 4) - (r 2 + 2 * r 3 + (3 / 2) * r 4)) +
      3 * e ^ 4 * (r 4 - 3 * (h + e) * q 4) := by
    have h0_eq : (K.mulVec (fun j => mesh5 h e j ^ 2)) 0 = (h / 2) * q 0 := by
      simp only [q, trapWeight5, Matrix.cons_val_zero]; field_simp [hh.ne']
    have h0_req : (K.mulVec (fun j => mesh5 h e j ^ 3)) 0 = (h / 2) * r 0 := by
      simp only [r, trapWeight5, Matrix.cons_val_zero]; field_simp [hh.ne']
    have h4_eq : (K.mulVec (fun j => mesh5 h e j ^ 2)) 4 = (e / 2) * q 4 := by
      simp [q, trapWeight5]; field_simp [he.ne']
    have h4_req : (K.mulVec (fun j => mesh5 h e j ^ 3)) 4 = (e / 2) * r 4 := by
      simp [r, trapWeight5]; field_simp [he.ne']
    simp only [dotProduct, Fin.sum_univ_five, hKp]
    have hp0 : hiddenCubic5 h e 0 = -h * (h + e) * (h + 2 * e) := by simp [hiddenCubic5, mesh5]; ring
    have hp1 : hiddenCubic5 h e 1 = 0 := by simp [hiddenCubic5, mesh5]
    have hp2 : hiddenCubic5 h e 2 = 0 := by simp [hiddenCubic5, mesh5]
    have hp3 : hiddenCubic5 h e 3 = 0 := by simp [hiddenCubic5, mesh5]
    have hp4 : hiddenCubic5 h e 4 = 6 * e ^ 3 := by simp [hiddenCubic5, mesh5]; ring
    rw [hp0, hp1, hp2, hp3, hp4, h0_eq, h0_req, h4_eq, h4_req]
    change
      -h * (h + e) * (h + 2 * e) * (h / 2 * r 0 - 3 * (h + e) * (h / 2 * q 0)) + 0 * _ + 0 * _ +
        0 * _ + 6 * e ^ 3 * (e / 2 * r 4 - 3 * (h + e) * (e / 2 * q 4)) = _
    have hq0' : q 0 = (2 * e ^ 2 / h ^ 2) * (q 2 + 2 * q 3 + (3 / 2) * q 4) := hq0
    have hr0' : r 0 = (2 * e ^ 2 / h ^ 2) * (r 2 + 2 * r 3 + (3 / 2) * r 4) := hr0
    rw [hq0', hr0']
    field_simp [hh.ne']
    ring
  refine ⟨hvid, hpKp, ?_⟩
  intro C2 C3 hC2 hC3 hq2 hq3 hq4 hr2 hr3 hr4
  rw [hpKp]
  set B := 3 * (h + e) * C2 * h ^ 2 + C3 * h ^ 3
  have hB_nn : 0 ≤ B := by positivity
  have h1 : |3 * (h + e) * (q 2 + 2 * q 3 + 3 / 2 * q 4) - (r 2 + 2 * r 3 + 3 / 2 * r 4)| ≤
      (9 / 2) * B := by
    have hqsum : |q 2 + 2 * q 3 + 3 / 2 * q 4| ≤ (9 / 2) * (C2 * h ^ 2) := by
      have ha1 := abs_add_le (q 2 + 2 * q 3) (3 / 2 * q 4)
      have ha2 := abs_add_le (q 2) (2 * q 3)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at ha1
      linarith
    have hrsum : |r 2 + 2 * r 3 + 3 / 2 * r 4| ≤ (9 / 2) * (C3 * h ^ 3) := by
      have ha1 := abs_add_le (r 2 + 2 * r 3) (3 / 2 * r 4)
      have ha2 := abs_add_le (r 2) (2 * r 3)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at ha1
      linarith
    have hsub := abs_sub (3 * (h + e) * (q 2 + 2 * q 3 + 3 / 2 * q 4)) (r 2 + 2 * r 3 + 3 / 2 * r 4)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * (h + e))] at hsub
    have hmq : 3 * (h + e) * |q 2 + 2 * q 3 + 3 / 2 * q 4| ≤
        3 * (h + e) * ((9 / 2) * (C2 * h ^ 2)) :=
      mul_le_mul_of_nonneg_left hqsum (by positivity)
    simp only [B]; linarith
  have h2 : |r 4 - 3 * (h + e) * q 4| ≤ B := by
    have hsub := abs_sub (r 4) (3 * (h + e) * q 4)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * (h + e))] at hsub
    have hmq : 3 * (h + e) * |q 4| ≤ 3 * (h + e) * (C2 * h ^ 2) :=
      mul_le_mul_of_nonneg_left hq4 (by positivity)
    simp only [B]; linarith
  have htri := abs_add_le
    (e ^ 2 * (h + e) * (h + 2 * e) *
      (3 * (h + e) * (q 2 + 2 * q 3 + 3 / 2 * q 4) - (r 2 + 2 * r 3 + 3 / 2 * r 4)))
    (3 * e ^ 4 * (r 4 - 3 * (h + e) * q 4))
  rw [abs_mul, abs_of_pos (by positivity : 0 < e ^ 2 * (h + e) * (h + 2 * e)),
    abs_mul, abs_of_pos (by positivity : 0 < 3 * e ^ 4)] at htri
  have hm1 : e ^ 2 * (h + e) * (h + 2 * e) *
      |3 * (h + e) * (q 2 + 2 * q 3 + 3 / 2 * q 4) - (r 2 + 2 * r 3 + 3 / 2 * r 4)| ≤
      e ^ 2 * (h + e) * (h + 2 * e) * ((9 / 2) * B) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hm2 : 3 * e ^ 4 * |r 4 - 3 * (h + e) * q 4| ≤ 3 * e ^ 4 * B :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hrhs :
      e ^ 2 * (h + e) * (h + 2 * e) * ((9 / 2) * B) + 3 * e ^ 4 * B =
      e ^ 2 * B * ((9 / 2) * (h + e) * (h + 2 * e) + 3 * e ^ 2) := by ring
  linarith

private lemma unit_cube_tensor_rayleigh (e kappa : ℝ) (he0 : 0 < e) (he4 : e < 1 / 4) :
    let h := 1 - 3 * e
    let K := coupledK5 h e kappa
    let W := trapWeight5 h e
    let p := hiddenCubic5 h e
    let Ep := dotProduct p (K.mulVec p)
    let N := ∑ i : Fin 5, W i * p i ^ 2
    let m := ∑ i : Fin 5, W i * p i
    let q3 : Fin 5 → Fin 5 → Fin 5 → ℝ := fun i j _ => p i * p j - m ^ 2
    let E3 : ℝ :=
      (∑ j : Fin 5, ∑ k : Fin 5, W j * W k *
        dotProduct (fun i => q3 i j k) (K.mulVec (fun i => q3 i j k))) +
      (∑ i : Fin 5, ∑ k : Fin 5, W i * W k *
        dotProduct (fun j => q3 i j k) (K.mulVec (fun j => q3 i j k))) +
      (∑ i : Fin 5, ∑ j : Fin 5, W i * W j *
        dotProduct (fun k => q3 i j k) (K.mulVec (fun k => q3 i j k)))
    let L2_3 : ℝ := ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, W i * W j * W k * q3 i j k ^ 2
    (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, W i * W j * W k * q3 i j k = 0) ∧
    (L2_3 = N ^ 2 - m ^ 4) ∧
    (E3 = 2 * Ep * N) ∧
    0 < L2_3 ∧
    E3 / L2_3 ≤ 16 * (e ^ 2 / h ^ 2) := by
  dsimp only
  set h := 1 - 3 * e
  have hh : 1 / 4 < h := by simp only [h]; linarith
  have heh : e ≤ h := by simp only [h]; linarith
  have hEp := (coupled_stokes_checks h e kappa he0 heh).2.2.2.2.2.2.2
  have hN : ∑ i : Fin 5, trapWeight5 h e i * hiddenCubic5 h e i ^ 2 =
      (36 * e ^ 7 + 4 * e ^ 4 * h ^ 3 + 12 * e ^ 3 * h ^ 4 + 13 * e ^ 2 * h ^ 5 +
        6 * e * h ^ 6 + h ^ 7) / 2 := by
    simp [trapWeight5, hiddenCubic5, mesh5, Fin.sum_univ_five]; ring
  have hm : ∑ i : Fin 5, trapWeight5 h e i * hiddenCubic5 h e i =
      -((h - e) * (6 * e ^ 3 + 6 * e ^ 2 * h + 4 * e * h ^ 2 + h ^ 3)) / 2 := by
    simp [trapWeight5, hiddenCubic5, mesh5, Fin.sum_univ_five]; ring
  have hN_ge : h ^ 3 * (h + e) ^ 2 * (h + 2 * e) ^ 2 / 2 ≤
      ∑ i : Fin 5, trapWeight5 h e i * hiddenCubic5 h e i ^ 2 := by
    rw [hN]
    have hdiff :
        (36 * e ^ 7 + 4 * e ^ 4 * h ^ 3 + 12 * e ^ 3 * h ^ 4 + 13 * e ^ 2 * h ^ 5 +
          6 * e * h ^ 6 + h ^ 7) / 2 - h ^ 3 * (h + e) ^ 2 * (h + 2 * e) ^ 2 / 2 =
        18 * e ^ 7 := by ring
    have hpos : 0 ≤ 18 * e ^ 7 := by positivity
    linarith
  have hm_exact :
      ∑ i : Fin 5, trapWeight5 h e i * hiddenCubic5 h e i =
      -(h ^ 2 * (h + e) * (h + 2 * e) - 6 * e ^ 4) / 2 := by
    rw [hm]; ring
  have hm_le : |∑ i : Fin 5, trapWeight5 h e i * hiddenCubic5 h e i| ≤
      h ^ 2 * (h + e) * (h + 2 * e) / 2 := by
    rw [hm_exact, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpos_m : 0 ≤ h ^ 2 * (h + e) * (h + 2 * e) - 6 * e ^ 4 := by
      have : (h - e) * (6 * e ^ 3 + 6 * e ^ 2 * h + 4 * e * h ^ 2 + h ^ 3) =
          h ^ 2 * (h + e) * (h + 2 * e) - 6 * e ^ 4 := by ring
      rw [← this]
      have hme : 0 ≤ h - e := by linarith
      positivity
    rw [abs_of_nonneg hpos_m]
    have : 0 ≤ 6 * e ^ 4 := by positivity
    linarith
  have hm2_le : (∑ i : Fin 5, trapWeight5 h e i * hiddenCubic5 h e i) ^ 2 ≤
      h ^ 4 * (h + e) ^ 2 * (h + 2 * e) ^ 2 / 4 := by
    have h1 : (∑ i : Fin 5, trapWeight5 h e i * hiddenCubic5 h e i) ^ 2 ≤
        (h ^ 2 * (h + e) * (h + 2 * e) / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hm_le 2
    calc (∑ i : Fin 5, trapWeight5 h e i * hiddenCubic5 h e i) ^ 2
        ≤ (h ^ 2 * (h + e) * (h + 2 * e) / 2) ^ 2 := h1
      _ = h ^ 4 * (h + e) ^ 2 * (h + 2 * e) ^ 2 / 4 := by ring
  set Nval := ∑ i : Fin 5, trapWeight5 h e i * hiddenCubic5 h e i ^ 2
  set mval := ∑ i : Fin 5, trapWeight5 h e i * hiddenCubic5 h e i
  have hN_pos : 0 < Nval := lt_of_lt_of_le (by positivity) hN_ge
  have hh_lt1 : h < 1 := by simp only [h]; linarith
  have hm2_halfN : mval ^ 2 ≤ Nval / 2 := by
    have h1 : h ^ 4 * (h + e) ^ 2 * (h + 2 * e) ^ 2 / 4 ≤
        (h ^ 3 * (h + e) ^ 2 * (h + 2 * e) ^ 2 / 2) / 2 := by
      have hfac : 0 ≤ h ^ 3 * (h + e) ^ 2 * (h + 2 * e) ^ 2 / 4 := by positivity
      have hrew1 : h ^ 4 * (h + e) ^ 2 * (h + 2 * e) ^ 2 / 4 =
          h * (h ^ 3 * (h + e) ^ 2 * (h + 2 * e) ^ 2 / 4) := by ring
      have hrew2 : (h ^ 3 * (h + e) ^ 2 * (h + 2 * e) ^ 2 / 2) / 2 =
          1 * (h ^ 3 * (h + e) ^ 2 * (h + 2 * e) ^ 2 / 4) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_right hh_lt1.le hfac
    linarith
  have hm4_le : mval ^ 4 ≤ Nval ^ 2 / 4 := by
    have hm2_nn : 0 ≤ mval ^ 2 := sq_nonneg mval
    have hsq : (mval ^ 2) ^ 2 ≤ (Nval / 2) ^ 2 := by nlinarith
    linarith
  have hden_ge : (3 / 4 : ℝ) * Nval ^ 2 ≤ Nval ^ 2 - mval ^ 4 := by linarith
  have hden_pos : 0 < Nval ^ 2 - mval ^ 4 := by
    have : 0 < (3 / 4 : ℝ) * Nval ^ 2 := by positivity
    linarith
  have hEp_le : h ^ 2 * dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) ≤
      6 * e ^ 2 * Nval := by
    rw [hEp]
    have hN' : 6 * Nval = 3 * (36 * e ^ 7 + 4 * e ^ 4 * h ^ 3 + 12 * e ^ 3 * h ^ 4 +
        13 * e ^ 2 * h ^ 5 + 6 * e * h ^ 6 + h ^ 7) := by
      rw [hN]; ring
    have hdiff :
        3 * (36 * e ^ 7 + 4 * e ^ 4 * h ^ 3 + 12 * e ^ 3 * h ^ 4 +
          13 * e ^ 2 * h ^ 5 + 6 * e * h ^ 6 + h ^ 7) -
        h ^ 3 * (40 * e ^ 4 + 12 * e ^ 3 * h + 13 * e ^ 2 * h ^ 2 + 6 * e * h ^ 3 + h ^ 4) =
        108 * e ^ 7 + 24 * e ^ 3 * h ^ 3 * (h - e) + 4 * e ^ 2 * h ^ 3 * (h ^ 2 - e ^ 2) +
          22 * e ^ 2 * h ^ 5 + 12 * e * h ^ 6 + 2 * h ^ 7 := by ring
    have hnonneg :
        0 ≤ 108 * e ^ 7 + 24 * e ^ 3 * h ^ 3 * (h - e) + 4 * e ^ 2 * h ^ 3 * (h ^ 2 - e ^ 2) +
          22 * e ^ 2 * h ^ 5 + 12 * e * h ^ 6 + 2 * h ^ 7 := by
      have h1 : 0 ≤ h - e := by linarith
      have h2 : 0 ≤ h ^ 2 - e ^ 2 := by nlinarith
      positivity
    have hineq :
        h ^ 3 * (40 * e ^ 4 + 12 * e ^ 3 * h + 13 * e ^ 2 * h ^ 2 + 6 * e * h ^ 3 + h ^ 4) ≤
        6 * Nval := by linarith
    have hmul := mul_le_mul_of_nonneg_left hineq (sq_nonneg e)
    linarith
  have hWsum : ∑ i : Fin 5, trapWeight5 h e i = 1 := by
    simp [trapWeight5, Fin.sum_univ_five, h]; ring
  have hKsymm : ∀ a b : Fin 5, coupledK5 h e kappa a b = coupledK5 h e kappa b a := by
    intro a b
    simp only [coupledK5, Matrix.of_apply]
    have h1 :
        ∑ x : Fin 3, slopeJump5 h e x a * slopeJump5 h e x b =
        ∑ x : Fin 3, slopeJump5 h e x b * slopeJump5 h e x a :=
      Finset.sum_congr rfl (fun x _ => mul_comm _ _)
    rw [h1]; ring
  have hJ1 : ∀ k : Fin 3, ((slopeJump5 h e).mulVec (fun _ => (1 : ℝ))) k = 0 := by
    intro k
    fin_cases k <;>
      simp [slopeJump5, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
      field_simp [hh.ne', he0.ne'] <;> ring
  have hz1_0 : dotProduct (fourthDiff5 h e) (fun _ => (1 : ℝ)) = 0 := by
    have hz0 := (coupled_stokes_checks h e kappa he0 heh).2.1.1
    convert hz0 using 2
    ext j; fin_cases j <;> rfl
  have hK1 : ∀ i : Fin 5, ((coupledK5 h e kappa).mulVec (fun _ => (1 : ℝ))) i = 0 := by
    intro i
    have hstep :
        ((coupledK5 h e kappa).mulVec (fun _ => (1 : ℝ))) i =
        (kappa * h / 2) * fourthDiff5 h e i * dotProduct (fourthDiff5 h e) (fun _ => (1 : ℝ)) +
        h * e ^ 2 * ∑ k : Fin 3, slopeJump5 h e k i *
          ((slopeJump5 h e).mulVec (fun _ => (1 : ℝ))) k := by
      simp only [coupledK5, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hsplit :
          ∑ j : Fin 5,
            ((kappa * h / 2 * fourthDiff5 h e i * fourthDiff5 h e j +
              h * e ^ 2 * ∑ k : Fin 3, slopeJump5 h e k i * slopeJump5 h e k j) * 1) =
          (∑ j : Fin 5, kappa * h / 2 * fourthDiff5 h e i * fourthDiff5 h e j * 1) +
          (∑ j : Fin 5, ∑ k : Fin 3,
            h * e ^ 2 * (slopeJump5 h e k i * slopeJump5 h e k j) * 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [add_mul, Finset.mul_sum, Finset.sum_mul]
      rw [hsplit]
      congr 1
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      · rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
    rw [hstep, hz1_0]
    simp [hJ1]
  have hKconst : ∀ c : ℝ, ∀ i : Fin 5,
      ((coupledK5 h e kappa).mulVec (fun _ => c)) i = 0 := by
    intro c i
    have hlin : ((coupledK5 h e kappa).mulVec (fun _ => c)) i =
        c * ((coupledK5 h e kappa).mulVec (fun _ => (1 : ℝ))) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hlin, hK1 i, mul_zero]
  have hKlin : ∀ a b : ℝ, ∀ i : Fin 5,
      ((coupledK5 h e kappa).mulVec (fun s => a * hiddenCubic5 h e s - b)) i =
        a * ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) i := by
    intro a b i
    have hsplit : ((coupledK5 h e kappa).mulVec (fun s => a * hiddenCubic5 h e s - b)) i =
        a * ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) i -
          ((coupledK5 h e kappa).mulVec (fun _ => b)) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsplit, hKconst b i, sub_zero]
  have h1Kp : dotProduct (fun _ : Fin 5 => (1 : ℝ))
      ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) = 0 := by
    have hsw : dotProduct (fun _ : Fin 5 => (1 : ℝ))
        ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) =
        dotProduct ((coupledK5 h e kappa).mulVec (fun _ => (1 : ℝ))) (hiddenCubic5 h e) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [hKsymm j i]; ring
    rw [hsw]
    simp [dotProduct, hK1]
  have hdot_lin : ∀ a b : ℝ,
      dotProduct (fun s => a * hiddenCubic5 h e s - b)
        ((coupledK5 h e kappa).mulVec (fun s => a * hiddenCubic5 h e s - b)) =
      a ^ 2 * dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) := by
    intro a b
    have hmv : (coupledK5 h e kappa).mulVec (fun s => a * hiddenCubic5 h e s - b) =
        fun i => a * ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) i :=
      funext (hKlin a b)
    rw [hmv]
    have hsplit : dotProduct (fun s => a * hiddenCubic5 h e s - b)
          (fun i => a * ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) i) =
        a ^ 2 * dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) -
        a * b * dotProduct (fun _ : Fin 5 => (1 : ℝ))
          ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsplit, h1Kp]; ring
  have hprod3 : ∀ (f g : Fin 5 → ℝ),
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        trapWeight5 h e i * trapWeight5 h e j * trapWeight5 h e k * (f i * g j) =
      (∑ i : Fin 5, trapWeight5 h e i * f i) * (∑ j : Fin 5, trapWeight5 h e j * g j) := by
    intro f g
    calc ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
            trapWeight5 h e i * trapWeight5 h e j * trapWeight5 h e k * (f i * g j)
        = ∑ i : Fin 5, ∑ j : Fin 5,
            (trapWeight5 h e i * f i) * (trapWeight5 h e j * g j) * (∑ k : Fin 5, trapWeight5 h e k) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ i : Fin 5, (trapWeight5 h e i * f i) * (∑ j : Fin 5, trapWeight5 h e j * g j) := by
          simp_rw [hWsum, mul_one, ← Finset.mul_sum]
      _ = (∑ i : Fin 5, trapWeight5 h e i * f i) * (∑ j : Fin 5, trapWeight5 h e j * g j) := by
          rw [← Finset.sum_mul]
  have hmean0 :
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        trapWeight5 h e i * trapWeight5 h e j * trapWeight5 h e k *
          (hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2) = 0 := by
    have hsplit :
        ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          trapWeight5 h e i * trapWeight5 h e j * trapWeight5 h e k *
            (hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2) =
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          trapWeight5 h e i * trapWeight5 h e j * trapWeight5 h e k *
            (hiddenCubic5 h e i * hiddenCubic5 h e j)) -
        mval ^ 2 * (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          trapWeight5 h e i * trapWeight5 h e j * trapWeight5 h e k * ((1 : ℝ) * 1)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hsplit, hprod3 (hiddenCubic5 h e) (hiddenCubic5 h e), hprod3 (fun _ => 1) (fun _ => 1)]
    simp only [mul_one, hWsum]; dsimp only [mval]; ring
  have hL2_id :
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        trapWeight5 h e i * trapWeight5 h e j * trapWeight5 h e k *
          (hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2) ^ 2 = Nval ^ 2 - mval ^ 4 := by
    have hsplit :
        ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          trapWeight5 h e i * trapWeight5 h e j * trapWeight5 h e k *
            (hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2) ^ 2 =
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          trapWeight5 h e i * trapWeight5 h e j * trapWeight5 h e k *
            (hiddenCubic5 h e i ^ 2 * hiddenCubic5 h e j ^ 2)) -
        2 * mval ^ 2 * (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          trapWeight5 h e i * trapWeight5 h e j * trapWeight5 h e k *
            (hiddenCubic5 h e i * hiddenCubic5 h e j)) +
        mval ^ 4 * (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          trapWeight5 h e i * trapWeight5 h e j * trapWeight5 h e k * ((1 : ℝ) * 1)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hsplit,
      hprod3 (fun i => hiddenCubic5 h e i ^ 2) (fun j => hiddenCubic5 h e j ^ 2),
      hprod3 (hiddenCubic5 h e) (hiddenCubic5 h e),
      hprod3 (fun _ => 1) (fun _ => 1)]
    simp only [mul_one, hWsum]; dsimp only [Nval, mval]; ring
  have hEx :
      ∑ j : Fin 5, ∑ k : Fin 5, trapWeight5 h e j * trapWeight5 h e k *
        dotProduct (fun i => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2)
          ((coupledK5 h e kappa).mulVec
            (fun i => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2)) =
      dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) * Nval := by
    have hinner : ∀ j : Fin 5,
        dotProduct (fun i => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2)
          ((coupledK5 h e kappa).mulVec
            (fun i => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2)) =
        hiddenCubic5 h e j ^ 2 *
          dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) := by
      intro j
      have heq : (fun i => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2) =
          (fun i => hiddenCubic5 h e j * hiddenCubic5 h e i - mval ^ 2) := by
        funext i; ring
      rw [heq]; exact hdot_lin (hiddenCubic5 h e j) (mval ^ 2)
    simp only [hinner]
    calc ∑ j : Fin 5, ∑ k : Fin 5, trapWeight5 h e j * trapWeight5 h e k *
            (hiddenCubic5 h e j ^ 2 *
              dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)))
        = ∑ j : Fin 5, (dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) *
            (trapWeight5 h e j * hiddenCubic5 h e j ^ 2)) * (∑ k : Fin 5, trapWeight5 h e k) := by
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _; ring
      _ = (∑ j : Fin 5, dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) *
            (trapWeight5 h e j * hiddenCubic5 h e j ^ 2)) * (∑ k : Fin 5, trapWeight5 h e k) := by
          rw [← Finset.sum_mul]
      _ = dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) * Nval := by
          rw [← Finset.mul_sum, hWsum, mul_one]
  have hEy :
      ∑ i : Fin 5, ∑ k : Fin 5, trapWeight5 h e i * trapWeight5 h e k *
        dotProduct (fun j => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2)
          ((coupledK5 h e kappa).mulVec
            (fun j => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2)) =
      dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) * Nval := by
    have hinner : ∀ i : Fin 5,
        dotProduct (fun j => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2)
          ((coupledK5 h e kappa).mulVec
            (fun j => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2)) =
        hiddenCubic5 h e i ^ 2 *
          dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) := by
      intro i
      exact hdot_lin (hiddenCubic5 h e i) (mval ^ 2)
    simp only [hinner]
    calc ∑ i : Fin 5, ∑ k : Fin 5, trapWeight5 h e i * trapWeight5 h e k *
            (hiddenCubic5 h e i ^ 2 *
              dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)))
        = ∑ i : Fin 5, (dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) *
            (trapWeight5 h e i * hiddenCubic5 h e i ^ 2)) * (∑ k : Fin 5, trapWeight5 h e k) := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _; ring
      _ = (∑ i : Fin 5, dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) *
            (trapWeight5 h e i * hiddenCubic5 h e i ^ 2)) * (∑ k : Fin 5, trapWeight5 h e k) := by
          rw [← Finset.sum_mul]
      _ = dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) * Nval := by
          rw [← Finset.mul_sum, hWsum, mul_one]
  have hEz :
      ∑ i : Fin 5, ∑ j : Fin 5, trapWeight5 h e i * trapWeight5 h e j *
        dotProduct (fun _ => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2)
          ((coupledK5 h e kappa).mulVec
            (fun _ => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2)) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    have hmv : (coupledK5 h e kappa).mulVec
        (fun _ => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2) = 0 :=
      funext (hKconst _)
    simp [hmv]
  have hE3_id :
      (∑ j : Fin 5, ∑ k : Fin 5, trapWeight5 h e j * trapWeight5 h e k *
        dotProduct (fun i => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2)
          ((coupledK5 h e kappa).mulVec
            (fun i => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2))) +
      (∑ i : Fin 5, ∑ k : Fin 5, trapWeight5 h e i * trapWeight5 h e k *
        dotProduct (fun j => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2)
          ((coupledK5 h e kappa).mulVec
            (fun j => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2))) +
      (∑ i : Fin 5, ∑ j : Fin 5, trapWeight5 h e i * trapWeight5 h e j *
        dotProduct (fun _ => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2)
          ((coupledK5 h e kappa).mulVec
            (fun _ => hiddenCubic5 h e i * hiddenCubic5 h e j - mval ^ 2))) =
      2 * dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) * Nval := by
    rw [hEx, hEy, hEz]; ring
  refine ⟨hmean0, hL2_id, hE3_id, ?_, ?_⟩
  · rw [hL2_id]; exact hden_pos
  · rw [hL2_id, hE3_id, div_le_iff₀ hden_pos]
    have hdiv : dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) ≤
        6 * (e ^ 2 / h ^ 2) * Nval := by
      rw [show 6 * (e ^ 2 / h ^ 2) * Nval = (6 * e ^ 2 * Nval) / h ^ 2 by ring,
        le_div_iff₀ (by positivity), mul_comm]
      exact hEp_le
    have hstep1 : 2 * dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) * Nval ≤
        12 * (e ^ 2 / h ^ 2) * Nval ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * Nval)
      have hrew1 : 2 * Nval * dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) =
          2 * dotProduct (hiddenCubic5 h e) ((coupledK5 h e kappa).mulVec (hiddenCubic5 h e)) * Nval := by ring
      have hrew2 : 2 * Nval * (6 * (e ^ 2 / h ^ 2) * Nval) = 12 * (e ^ 2 / h ^ 2) * Nval ^ 2 := by ring
      rwa [hrew1, hrew2] at hmul
    have hstep2 : 12 * (e ^ 2 / h ^ 2) * Nval ^ 2 ≤ 16 * (e ^ 2 / h ^ 2) * (Nval ^ 2 - mval ^ 4) := by
      have hc : 0 ≤ 16 * (e ^ 2 / h ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hden_ge hc
      have hrew : 16 * (e ^ 2 / h ^ 2) * (3 / 4 * Nval ^ 2) = 12 * (e ^ 2 / h ^ 2) * Nval ^ 2 := by ring
      rwa [hrew] at hmul
    exact le_trans hstep1 hstep2

/-- Condensed-Energy Schur Complement, 5-Node Coupled Stabilization Escape,
True 3D Stretched Unit-Cube Tensor-Grid Rayleigh Identification and Collapse, and Universal
`O(e^2 h^5)` Impossibility Theorem:
1. Exact condensed-energy Schur identity: for `A_zz > 0`,
   `A_00 * x^2 + 2 C x z + A_zz * z^2 = (A_00 - C^2 / A_zz) * x^2 + A_zz * (z + C / A_zz * x)^2`,
   together with the companion T2.1 positive-definite obstruction witness
   (`A_00 = A_zz = A_D = 1, C = 9 / 10, theta = 1 / 2`): the enriched form
   `x^2 + 2 (9 / 10) x z + z^2` is strictly positive definite while its condensed coefficient is
   `1 - (9 / 10)^2 / 1 = 19 / 100 < (1 / 2) * 1 = theta * A_D`.
2. 5-node coupled stabilization `coupledK5 h e kappa` (`0 < e ≤ h`):
   `J^T c = z`, `z` annihilates `{1, x, x^2, x^3}` and `hiddenCubic5`, exact boundary diagonal
   ratio identity `K_00 / W_00 = kappa + 2 e^2 / h^2` (which gives positive boundary coercivity
   when `kappa > 0`, matching the companion Rust contract), uniform residuals `|q_i| ≤ 4 h^2`,
   `|r_i| ≤ 36 h^3`, and exact hidden cubic energy
   `E_p = e^2 h (40 e^4 + 12 e^3 h + 13 e^2 h^2 + 6 e h^3 + h^4)`.
3. True 3D stretched unit-cube (`h = 1 - 3 e`, `0 < e < 1 / 4`) tensor-grid witness
   `q(i, j, k) = p_i p_j - m^2` on `Fin 5 × Fin 5 × Fin 5` with product trapezoidal weights
   `W_i W_j W_k`: proves `q` is mean-zero, its weighted `L^2` norm squared equals `N^2 - m^4 > 0`,
   its lifted 3D stabilization energy `E_x + E_y + E_z` equals `2 E_p N`, and its Rayleigh quotient
   satisfies `(E_x + E_y + E_z) / (N^2 - m^4) = 2 E_p N / (N^2 - m^4) ≤ 16 * (e^2 / h^2)`.
4. **Universal Impossibility Theorem (closes T2.5 open question)**:
   for EVERY symmetric `5 x 5` matrix `K` (`Kᵀ = K`, `K 1 = 0`, `K x = 0`) on `mesh5 h e` (`0 < e ≤ h`):
   - universal residual identity `v_0 = (2 e^2 / h^2) (v_2 + 2 v_3 + (3/2) v_4)` for ANY `f : Fin 5 → ℝ`;
   - universal cubic-mode energy identity in terms of fine-layer `(q_2, q_3, q_4, r_2, r_3, r_4)`;
   - conditional `O(e^2 h^5)` energy collapse ceiling under uniform quadratic/cubic consistency
     `C_2, C_3` (which specializes to `O(e^2)` whenever `h` is uniformly bounded, e.g. `h ≤ 1`). -/
theorem stokes_escape_and_universal_linear_exact_impossibility :
    -- (1) Condensed-energy Schur complement and T2.1 positive-definite obstruction witness:
    ((∀ A00 Azz C x z : ℝ, 0 < Azz →
       A00 * x ^ 2 + 2 * C * x * z + Azz * z ^ 2 =
         (A00 - C ^ 2 / Azz) * x ^ 2 + Azz * (z + C / Azz * x) ^ 2) ∧
     (∀ x z : ℝ, (x ≠ 0 ∨ z ≠ 0) → 0 < x ^ 2 + 2 * (9 / 10) * x * z + z ^ 2) ∧
     (1 - (9 / 10 : ℝ) ^ 2 / 1 = 19 / 100 ∧ (19 / 100 : ℝ) < (1 / 2) * 1)) ∧
    -- (2) 5-node coupled stabilization factorization, bounds, and exact cubic energy:
    (∀ h e kappa : ℝ, 0 < e → e ≤ h →
       let x := mesh5 h e
       let K := coupledK5 h e kappa
       let W := trapWeight5 h e
       let z := fourthDiff5 h e
       let p := hiddenCubic5 h e
       ((slopeJump5 h e)ᵀ.mulVec (fourthDiffCoupling h e) = z) ∧
       (dotProduct z ![1, 1, 1, 1, 1] = 0 ∧
        dotProduct z x = 0 ∧
        dotProduct z (fun i => x i ^ 2) = 0 ∧
        dotProduct z (fun i => x i ^ 3) = 0 ∧
        dotProduct z p = 0) ∧
       (K 0 0 / W 0 = kappa + 2 * e ^ 2 / h ^ 2) ∧
       (∀ i : Fin 5,
         |(K.mulVec (fun j => x j ^ 2)) i / W i| ≤ 4 * h ^ 2 ∧
         |(K.mulVec (fun j => x j ^ 3)) i / W i| ≤ 36 * h ^ 3) ∧
       (p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 ∧
        dotProduct p (K.mulVec p) =
          e ^ 2 * h * (40 * e ^ 4 + 12 * e ^ 3 * h + 13 * e ^ 2 * h ^ 2 + 6 * e * h ^ 3 + h ^ 4))) ∧
    -- (3) True 3D stretched unit-cube tensor-grid witness identification & Rayleigh collapse on h = 1 - 3 e:
    (∀ e kappa : ℝ, 0 < e → e < 1 / 4 →
       let h := 1 - 3 * e
       let K := coupledK5 h e kappa
       let W := trapWeight5 h e
       let p := hiddenCubic5 h e
       let Ep := dotProduct p (K.mulVec p)
       let N := ∑ i : Fin 5, W i * p i ^ 2
       let m := ∑ i : Fin 5, W i * p i
       let q3 : Fin 5 → Fin 5 → Fin 5 → ℝ := fun i j _ => p i * p j - m ^ 2
       let E3 : ℝ :=
         (∑ j : Fin 5, ∑ k : Fin 5, W j * W k *
           dotProduct (fun i => q3 i j k) (K.mulVec (fun i => q3 i j k))) +
         (∑ i : Fin 5, ∑ k : Fin 5, W i * W k *
           dotProduct (fun j => q3 i j k) (K.mulVec (fun j => q3 i j k))) +
         (∑ i : Fin 5, ∑ j : Fin 5, W i * W j *
           dotProduct (fun k => q3 i j k) (K.mulVec (fun k => q3 i j k)))
       let L2_3 : ℝ := ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, W i * W j * W k * q3 i j k ^ 2
       (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, W i * W j * W k * q3 i j k = 0) ∧
       (L2_3 = N ^ 2 - m ^ 4) ∧
       (E3 = 2 * Ep * N) ∧
       0 < L2_3 ∧
       E3 / L2_3 ≤ 16 * (e ^ 2 / h ^ 2)) ∧
    -- (4) universal impossibility for EVERY symmetric linear-exact 5 x 5 matrix K:
    (∀ h e : ℝ, 0 < e → e ≤ h →
       ∀ K : Matrix (Fin 5) (Fin 5) ℝ, Kᵀ = K →
       K.mulVec ![1, 1, 1, 1, 1] = 0 →
       K.mulVec (mesh5 h e) = 0 →
       let W := trapWeight5 h e
       let p := hiddenCubic5 h e
       let q : Fin 5 → ℝ := fun i => (K.mulVec (fun j => mesh5 h e j ^ 2)) i / W i
       let r : Fin 5 → ℝ := fun i => (K.mulVec (fun j => mesh5 h e j ^ 3)) i / W i
       (∀ f : Fin 5 → ℝ,
         let v : Fin 5 → ℝ := fun i => (K.mulVec f) i / W i
         v 0 = (2 * e ^ 2 / h ^ 2) * (v 2 + 2 * v 3 + (3 / 2) * v 4)) ∧
       (dotProduct p (K.mulVec p) =
         e ^ 2 * (h + e) * (h + 2 * e) *
           (3 * (h + e) * (q 2 + 2 * q 3 + (3 / 2) * q 4) - (r 2 + 2 * r 3 + (3 / 2) * r 4)) +
         3 * e ^ 4 * (r 4 - 3 * (h + e) * q 4)) ∧
       (∀ C2 C3 : ℝ, 0 ≤ C2 → 0 ≤ C3 →
         |q 2| ≤ C2 * h ^ 2 → |q 3| ≤ C2 * h ^ 2 → |q 4| ≤ C2 * h ^ 2 →
         |r 2| ≤ C3 * h ^ 3 → |r 3| ≤ C3 * h ^ 3 → |r 4| ≤ C3 * h ^ 3 →
         |dotProduct p (K.mulVec p)| ≤
           e ^ 2 * (3 * (h + e) * C2 * h ^ 2 + C3 * h ^ 3) *
             ((9 / 2) * (h + e) * (h + 2 * e) + 3 * e ^ 2))) := by
  refine ⟨⟨?_, ?_, by norm_num⟩, coupled_stokes_checks, unit_cube_tensor_rayleigh, universal_linear_exact_impossibility⟩
  · intro A00 Azz C x z hAzz
    field_simp [hAzz.ne']; ring
  · intro x z hne
    have hsq : x ^ 2 + 2 * (9 / 10 : ℝ) * x * z + z ^ 2 =
        (19 / 100 : ℝ) * x ^ 2 + (z + (9 / 10) * x) ^ 2 := by ring
    rw [hsq]
    rcases hne with hx | hz
    · have h1 : 0 < (19 / 100 : ℝ) * x ^ 2 := by positivity
      have h2 : 0 ≤ (z + (9 / 10 : ℝ) * x) ^ 2 := sq_nonneg _
      linarith
    · by_cases hx : x = 0
      · subst hx; simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add]
        exact sq_pos_of_ne_zero hz
      · have h1 : 0 < (19 / 100 : ℝ) * x ^ 2 := by positivity
        have h2 : 0 ≤ (z + (9 / 10 : ℝ) * x) ^ 2 := sq_nonneg _
        linarith

/-! ## Section 3: & (Width-4 Spline Obstructions & Cubic Repair) -/

/-- Exact degree-10 `C^4` bump polynomial `b_5(t) = 2772 t^5 (1 - t)^5`. -/
def b5Poly (t : ℝ) : ℝ := 2772 * t ^ 5 * (1 - t) ^ 5

/-- Exact first through third derivatives of `b_5(t) = 2772 t^5 (1 - t)^5`. -/
def b5Deriv1 (t : ℝ) : ℝ :=
  13860 * t ^ 4 - 83160 * t ^ 5 + 194040 * t ^ 6 - 221760 * t ^ 7 + 124740 * t ^ 8 - 27720 * t ^ 9

def b5Deriv2 (t : ℝ) : ℝ :=
  55440 * t ^ 3 - 415800 * t ^ 4 + 1164240 * t ^ 5 - 1552320 * t ^ 6 + 997920 * t ^ 7 - 249480 * t ^ 8

def b5Deriv3 (t : ℝ) : ℝ :=
  166320 * t ^ 2 - 1663200 * t ^ 3 + 5821200 * t ^ 4 - 9313920 * t ^ 5 + 6985440 * t ^ 6 - 1995840 * t ^ 7

/-- Fourth derivative `b_5^{(4)}(t) = -332640 t (t - 1) (42 t^4 - 84 t^3 + 56 t^2 - 14 t + 1)`. -/
def b5Deriv4 (t : ℝ) : ℝ :=
  -332640 * t * (t - 1) * (42 * t ^ 4 - 84 * t ^ 3 + 56 * t ^ 2 - 14 * t + 1)

/-- Endpoint-jet shaping polynomial `g(t) = t (1 - t)^5 (1 + 5 t)`. -/
def gJetPoly (t : ℝ) : ℝ := t * (1 - t) ^ 5 * (1 + 5 * t)

/-- Exact `j = 2` compact second-jet repair polynomial `r(t) = (1 / 2) t^2 (1 - t)^4 (1 + 4 t)`. -/
noncomputable def rRepairPoly (t : ℝ) : ℝ := (1 / 2) * t ^ 2 * (1 - t) ^ 4 * (1 + 4 * t)

/-- Exact first through third derivatives of `r(t) = (1 / 2) t^2 (1 - t)^4 (1 + 4 t)`. -/
def rRepairDeriv1 (t : ℝ) : ℝ :=
  t - 20 * t ^ 3 + 50 * t ^ 4 - 45 * t ^ 5 + 14 * t ^ 6

def rRepairDeriv2 (t : ℝ) : ℝ :=
  1 - 60 * t ^ 2 + 200 * t ^ 3 - 225 * t ^ 4 + 84 * t ^ 5

def rRepairDeriv3 (t : ℝ) : ℝ :=
  -120 * t + 600 * t ^ 2 - 900 * t ^ 3 + 420 * t ^ 4

/-- Fourth derivative `r^{(4)}(t) = -120 + 60 t (20 - 45 t + 28 t^2)`. -/
def rRepairDeriv4 (t : ℝ) : ℝ := -120 + 60 * t * (20 - 45 * t + 28 * t ^ 2)

private lemma b5_has_deriv4 (t : ℝ) :
    HasDerivAt b5Poly (b5Deriv1 t) t ∧
    HasDerivAt b5Deriv1 (b5Deriv2 t) t ∧
    HasDerivAt b5Deriv2 (b5Deriv3 t) t ∧
    HasDerivAt b5Deriv3 (b5Deriv4 t) t := by
  have hb5_eq : b5Poly = fun s =>
      2772 * s ^ 5 - 13860 * s ^ 6 + 27720 * s ^ 7 - 27720 * s ^ 8 + 13860 * s ^ 9 - 2772 * s ^ 10 := by
    funext s; unfold b5Poly; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb5_eq]
    have h := ((((((hasDerivAt_pow 5 t).const_mul (2772 : ℝ)).sub
      ((hasDerivAt_pow 6 t).const_mul (13860 : ℝ))).add
      ((hasDerivAt_pow 7 t).const_mul (27720 : ℝ))).sub
      ((hasDerivAt_pow 8 t).const_mul (27720 : ℝ))).add
      ((hasDerivAt_pow 9 t).const_mul (13860 : ℝ))).sub
      ((hasDerivAt_pow 10 t).const_mul (2772 : ℝ))
    exact h.congr_deriv (by unfold b5Deriv1; ring)
  · unfold b5Deriv1
    have h := ((((((hasDerivAt_pow 4 t).const_mul (13860 : ℝ)).sub
      ((hasDerivAt_pow 5 t).const_mul (83160 : ℝ))).add
      ((hasDerivAt_pow 6 t).const_mul (194040 : ℝ))).sub
      ((hasDerivAt_pow 7 t).const_mul (221760 : ℝ))).add
      ((hasDerivAt_pow 8 t).const_mul (124740 : ℝ))).sub
      ((hasDerivAt_pow 9 t).const_mul (27720 : ℝ))
    exact h.congr_deriv (by unfold b5Deriv2; ring)
  · unfold b5Deriv2
    have h := ((((((hasDerivAt_pow 3 t).const_mul (55440 : ℝ)).sub
      ((hasDerivAt_pow 4 t).const_mul (415800 : ℝ))).add
      ((hasDerivAt_pow 5 t).const_mul (1164240 : ℝ))).sub
      ((hasDerivAt_pow 6 t).const_mul (1552320 : ℝ))).add
      ((hasDerivAt_pow 7 t).const_mul (997920 : ℝ))).sub
      ((hasDerivAt_pow 8 t).const_mul (249480 : ℝ))
    exact h.congr_deriv (by unfold b5Deriv3; ring)
  · unfold b5Deriv3
    have h := ((((((hasDerivAt_pow 2 t).const_mul (166320 : ℝ)).sub
      ((hasDerivAt_pow 3 t).const_mul (1663200 : ℝ))).add
      ((hasDerivAt_pow 4 t).const_mul (5821200 : ℝ))).sub
      ((hasDerivAt_pow 5 t).const_mul (9313920 : ℝ))).add
      ((hasDerivAt_pow 6 t).const_mul (6985440 : ℝ))).sub
      ((hasDerivAt_pow 7 t).const_mul (1995840 : ℝ))
    exact h.congr_deriv (by unfold b5Deriv4; ring)

private lemma rRepair_has_deriv4 (t : ℝ) :
    HasDerivAt rRepairPoly (rRepairDeriv1 t) t ∧
    HasDerivAt rRepairDeriv1 (rRepairDeriv2 t) t ∧
    HasDerivAt rRepairDeriv2 (rRepairDeriv3 t) t ∧
    HasDerivAt rRepairDeriv3 (rRepairDeriv4 t) t := by
  have hr_eq : rRepairPoly = fun s =>
      (1 / 2 : ℝ) * s ^ 2 - 5 * s ^ 4 + 10 * s ^ 5 - (15 / 2 : ℝ) * s ^ 6 + 2 * s ^ 7 := by
    funext s; unfold rRepairPoly; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr_eq]
    have h := (((((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).sub
      ((hasDerivAt_pow 4 t).const_mul (5 : ℝ))).add
      ((hasDerivAt_pow 5 t).const_mul (10 : ℝ))).sub
      ((hasDerivAt_pow 6 t).const_mul (15 / 2 : ℝ))).add
      ((hasDerivAt_pow 7 t).const_mul (2 : ℝ))
    exact h.congr_deriv (by unfold rRepairDeriv1; ring)
  · unfold rRepairDeriv1
    have h := (((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).const_mul (20 : ℝ))).add
      ((hasDerivAt_pow 4 t).const_mul (50 : ℝ))).sub
      ((hasDerivAt_pow 5 t).const_mul (45 : ℝ))).add
      ((hasDerivAt_pow 6 t).const_mul (14 : ℝ)))
    exact h.congr_deriv (by unfold rRepairDeriv2; ring)
  · unfold rRepairDeriv2
    have h := (((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).const_mul (60 : ℝ))).add
      ((hasDerivAt_pow 3 t).const_mul (200 : ℝ))).sub
      ((hasDerivAt_pow 4 t).const_mul (225 : ℝ))).add
      ((hasDerivAt_pow 5 t).const_mul (84 : ℝ)))
    exact h.congr_deriv (by unfold rRepairDeriv3; ring)
  · unfold rRepairDeriv3
    have h := ((((hasDerivAt_id t).const_mul (-120 : ℝ)).add
      ((hasDerivAt_pow 2 t).const_mul (600 : ℝ))).sub
      ((hasDerivAt_pow 3 t).const_mul (900 : ℝ))).add
      ((hasDerivAt_pow 4 t).const_mul (420 : ℝ))
    exact h.congr_deriv (by unfold rRepairDeriv4; ring)

/-- Width-4 Solenoidal Spline Basis Algebra, `b_5` and `g` Integrals,
`||phi(t, F)||_1 ≤ 5/4` on `t^2 ≤ F ≤ 2 t - t^2` and Arithmetic Cap Combinations, True
4th-Derivative `HasDerivAt` Chains, `b_5^{(4)}(1/2) / 1920 = 693 / 128` Sharpness Ratio, Record-7
Cubic Perturbation Arithmetic `243 / 134217728`, and Exact `j = 2` Compact Repair `r` with
Endpoint Jets and `||r^{(4)}||_∞ = 120`.
External premises (matching the companion Rust contract `spline_obstructions.rs`):
- The 300-face conducting-box LP primal-dual check and `(S20)/(S22)` Lipschitz remainder live in
  the companion Rust kernel; sharp `W^{4,inf}` Peano-kernel compactness bounds are external to this
  module.
- Clause (2) proves `||phi(t, F)||_1 = 1 + t(1 - t) ≤ 5/4` for every `t ∈ [0, 1]` and every
  `t^2 ≤ F ≤ 2 t - t^2`, together with the arithmetic triangle-sum combinations
  `1 + 5/4 + 5/4 = 7/2` and `1 + (5/4)(2 + 2) = 6`; the derivation linking literal and glued-jet
  sample functionals to those component bounds is an external premise.
- Clause (3) proves `∫_0^1 z(1 - 5 z) = 0` and evaluates `(9/8) * delta(1/4) * delta(3/4)^2 = 243 / 134217728`
  assuming the external Record 7 circulation stencil contraction prefactor `9/8` (which is `0` for
  the zero circulation). -/
theorem spline_obstructions_and_cubic_repair :
    -- (1) Exact width-4 basis partition of unity, quadratic reproduction, and true HasDerivAt de Rham derivatives under F' = w:
    (∀ (F : ℝ → ℝ) (t w : ℝ), HasDerivAt F w t →
       let phi0 : ℝ → ℝ := fun s => F s / 4 - s / 2 + s ^ 2 / 4
       let phi1 : ℝ → ℝ := fun s => 1 - s ^ 2 / 4 - 3 * F s / 4
       let phi2 : ℝ → ℝ := fun s => s / 2 - s ^ 2 / 4 + 3 * F s / 4
       let phi3 : ℝ → ℝ := fun s => s ^ 2 / 4 - F s / 4
       let psi0 := (1 - t) / 2 - w / 4
       let psi1 := (1 + w) / 2
       let psi2 := t / 2 - w / 4
       phi0 t + phi1 t + phi2 t + phi3 t = 1 ∧
       (-1 : ℝ) * phi0 t + 0 * phi1 t + 1 * phi2 t + 2 * phi3 t = t ∧
       (-1 : ℝ) ^ 2 * phi0 t + 0 ^ 2 * phi1 t + 1 ^ 2 * phi2 t + 2 ^ 2 * phi3 t = t ^ 2 ∧
       (HasDerivAt phi0 (-psi0) t ∧
        HasDerivAt phi1 (psi0 - psi1) t ∧
        HasDerivAt phi2 (psi1 - psi2) t ∧
        HasDerivAt phi3 psi2 t)) ∧
    -- (2) Finite-sample C^4 countermask b_5, ||phi(t, F)||_1 <= 5/4 on t^2 <= F <= 2 t - t^2, arithmetic cap sums (external sample derivations), true b_5^(4), & 693/128:
    ((∫ t in (0 : ℝ)..1, b5Poly t = 1) ∧
     (∀ t : ℝ, b5Poly (1 - t) = b5Poly t) ∧
     (∫ t in (0 : ℝ)..1, gJetPoly t = 3 / 56) ∧
     (∀ t F : ℝ, 0 ≤ t → t ≤ 1 → t ^ 2 ≤ F → F ≤ 2 * t - t ^ 2 →
       let ph0 := F / 4 - t / 2 + t ^ 2 / 4
       let ph1 := 1 - t ^ 2 / 4 - 3 * F / 4
       let ph2 := t / 2 - t ^ 2 / 4 + 3 * F / 4
       let ph3 := t ^ 2 / 4 - F / 4
       |ph0| + |ph1| + |ph2| + |ph3| = 1 + t * (1 - t) ∧
       1 + t * (1 - t) ≤ 5 / 4) ∧
     ((1 : ℝ) + 5 / 4 + 5 / 4 = 7 / 2 ∧ (1 : ℝ) + (5 / 4) * (2 + 2) = 6) ∧
     (∀ ell : ℝ, 0 < ell → ell ≤ 1 → 0 < 1 - 3 * ell / 28) ∧
     (∀ t : ℝ,
       HasDerivAt b5Poly (b5Deriv1 t) t ∧
       HasDerivAt b5Deriv1 (b5Deriv2 t) t ∧
       HasDerivAt b5Deriv2 (b5Deriv3 t) t ∧
       HasDerivAt b5Deriv3 (b5Deriv4 t) t) ∧
     (b5Deriv4 (1 / 2) = 10395 ∧ (10395 : ℝ) / 1920 = 693 / 128)) ∧
    -- (3) Zero-mean perturbation integral and Record-7 cubic coefficient arithmetic 243 / 134217728 (assuming external 9/8 stencil contraction):
    ((∫ t in (0 : ℝ)..1, t * (1 - t) * (1 - 5 * t * (1 - t)) = 0) ∧
     ((9 / 8 : ℝ) * ((1 / 4 : ℝ) * (3 / 4) * (1 - 5 * (1 / 4) * (3 / 4))) *
       ((3 / 4 : ℝ) * (1 / 4) * (1 - 5 * (3 / 4) * (1 / 4))) ^ 2 = 243 / 134217728)) ∧
    -- (4) Exact j = 2 compact repair polynomial r(t) with true 4th derivative, endpoint jets, & ||r^(4)||_inf = 120:
    ((∫ t in (0 : ℝ)..1, rRepairPoly t = 1 / 84) ∧
     (∀ t : ℝ,
       HasDerivAt rRepairPoly (rRepairDeriv1 t) t ∧
       HasDerivAt rRepairDeriv1 (rRepairDeriv2 t) t ∧
       HasDerivAt rRepairDeriv2 (rRepairDeriv3 t) t ∧
       HasDerivAt rRepairDeriv3 (rRepairDeriv4 t) t) ∧
     (rRepairPoly 0 = 0 ∧ rRepairDeriv1 0 = 0 ∧ rRepairDeriv2 0 = 1 ∧ rRepairDeriv3 0 = 0 ∧
      rRepairPoly 1 = 0 ∧ rRepairDeriv1 1 = 0 ∧ rRepairDeriv2 1 = 0 ∧ rRepairDeriv3 1 = 0) ∧
     rRepairDeriv4 0 = -120 ∧
     (∀ t : ℝ, 0 ≤ t → t ≤ 1 → -120 ≤ rRepairDeriv4 t ∧ rRepairDeriv4 t ≤ 120)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F t w hF
    dsimp only
    refine ⟨by ring, by ring, by ring, ?_, ?_, ?_, ?_⟩
    · have h := ((hF.div_const (4 : ℝ)).sub ((hasDerivAt_id t).div_const (2 : ℝ))).add
        ((hasDerivAt_pow 2 t).div_const (4 : ℝ))
      exact h.congr_deriv (by ring)
    · have h := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const (4 : ℝ))).sub
        ((hF.const_mul (3 : ℝ)).div_const (4 : ℝ))
      exact h.congr_deriv (by ring)
    · have h := (((hasDerivAt_id t).div_const (2 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const (4 : ℝ))).add ((hF.const_mul (3 : ℝ)).div_const (4 : ℝ))
      exact h.congr_deriv (by ring)
    · have h := ((hasDerivAt_pow 2 t).div_const (4 : ℝ)).sub (hF.div_const (4 : ℝ))
      exact h.congr_deriv (by ring)
  · refine ⟨?_, fun t => by unfold b5Poly; ring, ?_, ?_, by norm_num, fun ell _ h1 => by linarith,
      b5_has_deriv4, ?_⟩
    · have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => 462 * s ^ 6 - 1980 * s ^ 7 + 3465 * s ^ 8 - 3080 * s ^ 9 +
            1386 * s ^ 10 - 252 * s ^ 11) (b5Poly x) x := by
        intro x _
        have h := ((((((hasDerivAt_pow 6 x).const_mul (462 : ℝ)).sub
          ((hasDerivAt_pow 7 x).const_mul (1980 : ℝ))).add
          ((hasDerivAt_pow 8 x).const_mul (3465 : ℝ))).sub
          ((hasDerivAt_pow 9 x).const_mul (3080 : ℝ))).add
          ((hasDerivAt_pow 10 x).const_mul (1386 : ℝ))).sub
          ((hasDerivAt_pow 11 x).const_mul (252 : ℝ))
        exact h.congr_deriv (by unfold b5Poly; ring)
      have hcont : Continuous b5Poly := by unfold b5Poly; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      norm_num
    · have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => s ^ 2 / 2 - (15 / 4 : ℝ) * s ^ 4 + 8 * s ^ 5 -
            (15 / 2 : ℝ) * s ^ 6 + (24 / 7 : ℝ) * s ^ 7 - (5 / 8 : ℝ) * s ^ 8) (gJetPoly x) x := by
        intro x _
        have h := ((((((hasDerivAt_pow 2 x).div_const (2 : ℝ)).sub
          ((hasDerivAt_pow 4 x).const_mul (15 / 4 : ℝ))).add
          ((hasDerivAt_pow 5 x).const_mul (8 : ℝ))).sub
          ((hasDerivAt_pow 6 x).const_mul (15 / 2 : ℝ))).add
          ((hasDerivAt_pow 7 x).const_mul (24 / 7 : ℝ))).sub
          ((hasDerivAt_pow 8 x).const_mul (5 / 8 : ℝ))
        exact h.congr_deriv (by unfold gJetPoly; ring)
      have hcont : Continuous gJetPoly := by unfold gJetPoly; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      norm_num
    · intro t F ht0 ht1 hFlo hFhi
      dsimp only
      have h0 : F / 4 - t / 2 + t ^ 2 / 4 ≤ 0 := by linarith
      have h1 : 0 ≤ 1 - t ^ 2 / 4 - 3 * F / 4 := by nlinarith
      have h2 : 0 ≤ t / 2 - t ^ 2 / 4 + 3 * F / 4 := by nlinarith
      have h3 : t ^ 2 / 4 - F / 4 ≤ 0 := by linarith
      rw [abs_of_nonpos h0, abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonpos h3]
      exact ⟨by ring, by nlinarith [sq_nonneg (t - 1 / 2)]⟩
    · unfold b5Deriv4; norm_num
  · refine ⟨?_, by norm_num⟩
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s ^ 2 / 2 - 2 * s ^ 3 + (5 / 2 : ℝ) * s ^ 4 - s ^ 5)
          (x * (1 - x) * (1 - 5 * x * (1 - x))) x := by
      intro x _
      have h := ((((hasDerivAt_pow 2 x).div_const (2 : ℝ)).sub
        ((hasDerivAt_pow 3 x).const_mul (2 : ℝ))).add
        ((hasDerivAt_pow 4 x).const_mul (5 / 2 : ℝ))).sub
        (hasDerivAt_pow 5 x)
      exact h.congr_deriv (by ring)
    have hcont : Continuous (fun s : ℝ => s * (1 - s) * (1 - 5 * s * (1 - s))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    norm_num
  · refine ⟨?_, rRepair_has_deriv4,
      by unfold rRepairPoly rRepairDeriv1 rRepairDeriv2 rRepairDeriv3; norm_num,
      by unfold rRepairDeriv4; norm_num, ?_⟩
    · have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => s ^ 3 / 6 - s ^ 5 + (5 / 3 : ℝ) * s ^ 6 -
            (15 / 14 : ℝ) * s ^ 7 + s ^ 8 / 4) (rRepairPoly x) x := by
        intro x _
        have h := (((((hasDerivAt_pow 3 x).div_const (6 : ℝ)).sub
          (hasDerivAt_pow 5 x)).add
          ((hasDerivAt_pow 6 x).const_mul (5 / 3 : ℝ))).sub
          ((hasDerivAt_pow 7 x).const_mul (15 / 14 : ℝ))).add
          ((hasDerivAt_pow 8 x).div_const (4 : ℝ))
        exact h.congr_deriv (by unfold rRepairPoly; ring)
      have hcont : Continuous rRepairPoly := by unfold rRepairPoly; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      norm_num
    · intro t ht0 ht1
      unfold rRepairDeriv4
      constructor
      · have hq : 0 ≤ 20 - 45 * t + 28 * t ^ 2 := by
          have : 28 * (20 - 45 * t + 28 * t ^ 2) = (28 * t - 45 / 2) ^ 2 + 215 / 4 := by ring
          nlinarith [sq_nonneg (28 * t - 45 / 2)]
        nlinarith
      · by_cases hhalf : t ≤ 1 / 2
        · -- Left half [0, 1/2]: q = 2 t in [0, 1], Bernstein coeffs [4, 2/3, 13/12, 7/4] >= 0!
          set q := 2 * t
          have hq0 : 0 ≤ q := by simp only [q]; linarith
          have hq1 : 0 ≤ 1 - q := by simp only [q]; linarith
          have hid : 120 - (-120 + 60 * t * (20 - 45 * t + 28 * t ^ 2)) =
              60 * (4 * (1 - q) ^ 3 + 2 * q * (1 - q) ^ 2 + (13 / 4) * q ^ 2 * (1 - q) +
                (7 / 4) * q ^ 3) := by
            simp only [q]; ring
          have hnn : 0 ≤ 60 * (4 * (1 - q) ^ 3 + 2 * q * (1 - q) ^ 2 +
              (13 / 4) * q ^ 2 * (1 - q) + (7 / 4) * q ^ 3) := by positivity
          linarith
        · -- Right half [1/2, 1]: q = 2 t - 1 in [0, 1], Bernstein coeffs [7/4, 29/12, 10/3, 1] >= 0!
          set q := 2 * t - 1
          have hq0 : 0 ≤ q := by simp only [q]; linarith
          have hq1 : 0 ≤ 1 - q := by simp only [q]; linarith
          have hid : 120 - (-120 + 60 * t * (20 - 45 * t + 28 * t ^ 2)) =
              60 * ((7 / 4) * (1 - q) ^ 3 + (29 / 4) * q * (1 - q) ^ 2 +
                10 * q ^ 2 * (1 - q) + q ^ 3) := by
            simp only [q]; ring
          have hnn : 0 ≤ 60 * ((7 / 4) * (1 - q) ^ 3 + (29 / 4) * q * (1 - q) ^ 2 +
              10 * q ^ 2 * (1 - q) + q ^ 3) := by positivity
          linarith

end ShockBarrierStokesSplineFrontiers
end Mhd
