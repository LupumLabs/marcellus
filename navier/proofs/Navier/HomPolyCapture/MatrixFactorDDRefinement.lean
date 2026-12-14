/-
  Navier.HomPolyCapture.MatrixFactorDDRefinement

  End-to-end refinement of the Charon/Aeneas-extracted homogeneous matrix
  factor-plus-diagonally-dominant PSD certificate kernel
  (`hom_poly.kernel.check_hom_matrix_factor_dd`).

  Mathematical guarantee proved:
  Whenever `check_hom_matrix_factor_dd dim degree scale target_hom_upper rows`
  returns `HomStatus.Ok`, the following hold:
  1. `0 < dim.val`, `dim.val ≤ 8`, `degree.val ≤ 16`, `0 < i256Val scale`, and
     every validated factor row has strictly positive integer weight and
     homogeneous degree bound `2 * row.degree + row.u_pow + row.one_minus_u_pow ≤ degree`.
  2. Exact polynomial-matrix decomposition over `ℝ`: for every vector `x : ℕ → ℝ`
     and every real `u : ℝ`,
       `(i256Val scale : ℝ) * matQuadForm dim.val degree.val target_hom_upper x u`
       `= resQuadForm dim.val degree.val residual x u`
       `  + ∑ r ∈ Finset.range rows.val.length, rowQuadForm dim.val rows[r] x u`,
     where every homogeneous slice of `residual` is symmetric and weakly
     diagonally dominant with nonnegative diagonal, and every factor term is
     `w_r * u^{a_r} * (1 - u)^{b_r} * (∑_{c < dim} x_c f_{r,c}(u))^2`.
  3. Global positive semidefiniteness on `[0, 1]`: for every `x : ℕ → ℝ` and
     every `u : ℝ` with `0 ≤ u ∧ u ≤ 1`,
       `0 ≤ matQuadForm dim.val degree.val target_hom_upper x u`.

  All exported theorems depend strictly on Lean's standard three-axiom core
  `{propext, Classical.choice, Quot.sound}`.
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Navier.HomPolyCapture.DyadicAddRefinement

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Error
open NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness
open Navier.HomPolyCapture.Refinement
open Navier.HomPolyCapture.ArithRefinement
open Navier.HomPolyCapture.ElevateRefinement
open Navier.HomPolyCapture.I320ElevateEqualRefinement
open Navier.HomPolyCapture.MulDerivRefinement
open Navier.HomPolyCapture.LinearWronskianRefinement
open Navier.HomPolyCapture.DeCasteljauRefinement
open Navier.HomPolyCapture.DyadicAddRefinement

namespace Navier.HomPolyCapture.MatrixFactorDDRefinement

set_option autoImplicit false
set_option exponentiation.threshold 520
set_option maxHeartbeats 1600000

/-! ## 1. Pure Mathematical Definitions and Index Geometry -/

/-- Upper-triangular slot index for `a ≤ b`: `b * (b + 1) / 2 + a`. -/
def upperSlot (a b : ℕ) : ℕ := b * (b + 1) / 2 + a

/-- Symmetric triangular slot index for any `(a, b)`. -/
def symSlot (a b : ℕ) : ℕ := if a ≤ b then upperSlot a b else upperSlot b a

/-- Flat storage index into the 612-entry `slice × upper-slot` array (`HOM_MAT_TRI = 36`). -/
def matIdx (slice slot : ℕ) : ℕ := slice * 36 + slot

/-- Flat storage index into a 72-entry factor row array (`HOM_MAT_MAX_DIM = 8`). -/
def rowIdx (k col : ℕ) : ℕ := k * 8 + col

/-- Total accessor into the 612-entry `I256` target array. -/
def matTargetAt (arr : Array hom_poly.kernel.I256 612#usize) (idx : ℕ) : hom_poly.kernel.I256 :=
  arr.val[idx]?.getD hom_poly.kernel.I256_ZERO

/-- Total accessor into the 612-entry `I320` residual array. -/
def matResAt (arr : Array hom_poly.kernel.I320 612#usize) (idx : ℕ) : hom_poly.kernel.I320 :=
  arr.val[idx]?.getD hom_poly.kernel.I320_ZERO

/-- Total accessor into the 72-entry `I256` factor row coefficient array. -/
def matRowCoeffAt (arr : Array hom_poly.kernel.I256 72#usize) (idx : ℕ) : hom_poly.kernel.I256 :=
  arr.val[idx]?.getD hom_poly.kernel.I256_ZERO

/-- Total accessor into a 17-entry `U64` Pascal row array. -/
def u64At17 (arr : Array U64 17#usize) (idx : ℕ) : ℕ :=
  (arr.val[idx]?.map (fun x => x.val)).getD 0

/-- Integer entry `(a, b)` of slice `s` in the symmetric target matrix. -/
def targetEntryVal (target : Array hom_poly.kernel.I256 612#usize) (s a b : ℕ) : ℤ :=
  i256Val (matTargetAt target (matIdx s (symSlot a b)))

/-- Integer entry `(a, b)` of slice `s` in the symmetric residual matrix. -/
def resEntryVal (res : Array hom_poly.kernel.I320 612#usize) (s a b : ℕ) : ℤ :=
  i320Val (matResAt res (matIdx s (symSlot a b)))

/-- Integer coefficient `(k, col)` of a factor row. -/
def rowEntryVal (row : hom_poly.kernel.HomMatrixFactorRow) (k col : ℕ) : ℤ :=
  i256Val (matRowCoeffAt row.coeffs (rowIdx k col))

/-- Homogeneous polynomial evaluation of target matrix entry `(a, b)` at `u : ℝ`. -/
def matPolyEntryEval (deg : ℕ) (target : Array hom_poly.kernel.I256 612#usize)
    (a b : ℕ) (u : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (deg + 1),
    (targetEntryVal target s a b : ℝ) * u ^ s * (1 - u) ^ (deg - s)

/-- Quadratic form `x^T M(u) x` of the symmetric target matrix polynomial. -/
def matQuadForm (dim deg : ℕ) (target : Array hom_poly.kernel.I256 612#usize)
    (x : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ a ∈ Finset.range dim, ∑ b ∈ Finset.range dim,
    x a * x b * matPolyEntryEval deg target a b u

/-- Homogeneous polynomial evaluation of a single upper-triangle residual slot `sl`. -/
def resSlotPolyEval (deg : ℕ) (res : Array hom_poly.kernel.I320 612#usize)
    (sl : ℕ) (u : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (deg + 1),
    (i320Val (matResAt res (matIdx s sl)) : ℝ) * u ^ s * (1 - u) ^ (deg - s)

/-- Quadratic form `x^T R_s x` of a single residual slice `s`. -/
def resSliceQuadForm (dim : ℕ) (res : Array hom_poly.kernel.I320 612#usize)
    (s : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range dim, ∑ b ∈ Finset.range dim,
    x a * x b * (resEntryVal res s a b : ℝ)

/-- Quadratic form `x^T R(u) x` of the residual matrix polynomial. -/
def resQuadForm (dim deg : ℕ) (res : Array hom_poly.kernel.I320 612#usize)
    (x : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (deg + 1),
    resSliceQuadForm dim res s x * u ^ s * (1 - u) ^ (deg - s)

/-- Homogeneous polynomial evaluation of column `c` of a factor row at `u : ℝ`. -/
def rowPolyEval (row : hom_poly.kernel.HomMatrixFactorRow) (c : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (row.degree.val + 1),
    (rowEntryVal row k c : ℝ) * u ^ k * (1 - u) ^ (row.degree.val - k)

/-- Weighted rank-1 quadratic form `w * u^a * (1 - u)^b * (x^T f(u))^2` of a factor row. -/
def rowQuadForm (dim : ℕ) (row : hom_poly.kernel.HomMatrixFactorRow)
    (x : ℕ → ℝ) (u : ℝ) : ℝ :=
  (i256Val row.weight : ℝ) * u ^ row.u_pow.val * (1 - u) ^ row.one_minus_u_pow.val *
    (∑ c ∈ Finset.range dim, x c * rowPolyEval row c u) ^ 2

/-- Structural degree and positive-weight validity of a factor row used by
    row subtraction. Full input canonicality and zero-padding invariants are
    additionally proved by `hom_mat_validate_row_spec`. -/
def ValidFactorRow (deg : ℕ) (row : hom_poly.kernel.HomMatrixFactorRow) : Prop :=
  row.u_pow.val ≤ 1 ∧
  row.one_minus_u_pow.val ≤ 1 ∧
  row.degree.val ≤ 8 ∧
  2 * row.degree.val + row.u_pow.val + row.one_minus_u_pow.val ≤ deg ∧
  0 < i256Val row.weight

/-! ## 2. Pure Arithmetic, Degree Elevation, and Diagonally Dominant PSD Lemmas -/

private theorem two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide), mul_add, ih]

private theorem upperSlot_lt_tri {a b dim : ℕ} (hab : a ≤ b) (hb : b < dim) :
    upperSlot a b < dim * (dim + 1) / 2 := by
  unfold upperSlot
  have h1 := two_mul_tri b
  have h2 := two_mul_tri dim
  have hle : b + 1 ≤ dim := hb
  nlinarith

private theorem upperSlot_inj {a1 b1 a2 b2 : ℕ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    (heq : upperSlot a1 b1 = upperSlot a2 b2) : a1 = a2 ∧ b1 = b2 := by
  by_cases hlt : b1 < b2
  · exfalso
    have h := upperSlot_lt_tri h1 hlt
    unfold upperSlot at h heq
    omega
  · by_cases hgt : b2 < b1
    · exfalso
      have h := upperSlot_lt_tri h2 hgt
      unfold upperSlot at h heq
      omega
    · have hb : b1 = b2 := by omega
      subst hb
      unfold upperSlot at heq
      exact ⟨by omega, rfl⟩

private theorem symSlot_comm (a b : ℕ) : symSlot a b = symSlot b a := by
  unfold symSlot
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · have heq : a = b := by omega
      subst heq; simp
    · simp [h1, h2]
  · have h2 : b ≤ a := by omega
    simp [h1, h2]

private theorem symSlot_of_le {a b : ℕ} (h : a ≤ b) : symSlot a b = upperSlot a b := by
  unfold symSlot; simp [h]

private theorem symSlot_lt_tri {a b dim : ℕ} (ha : a < dim) (hb : b < dim) :
    symSlot a b < dim * (dim + 1) / 2 := by
  unfold symSlot
  split_ifs with h
  · exact upperSlot_lt_tri h hb
  · exact upperSlot_lt_tri (by omega) ha

private theorem tri_le_36 {dim : ℕ} (hdim : dim ≤ 8) : dim * (dim + 1) / 2 ≤ 36 := by
  have h := two_mul_tri dim
  nlinarith

private theorem matIdx_lt_612 {s slot : ℕ} (hs : s ≤ 16) (hslot : slot < 36) :
    matIdx s slot < 612 := by
  unfold matIdx; omega

private theorem matIdx_inj {s1 slot1 s2 slot2 : ℕ}
    (h1 : slot1 < 36) (h2 : slot2 < 36) (heq : matIdx s1 slot1 = matIdx s2 slot2) :
    s1 = s2 ∧ slot1 = slot2 := by
  unfold matIdx at heq; omega

private theorem rowIdx_lt_72 {k col : ℕ} (hk : k ≤ 8) (hcol : col < 8) :
    rowIdx k col < 72 := by
  unfold rowIdx; omega

private theorem choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    calc Nat.choose n k
      _ ≤ ∑ j ∈ Finset.range (n + 1), Nat.choose n j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

/-- Exact homogeneous degree-elevation identity:
    `∑_{e=0}^{elev} C(elev, e) u^{base + e} (1 - u)^{deg - (base + e)} = u^{base} (1 - u)^{deg - elev - base}`. -/
theorem hom_degree_elevation_sum_eq (deg base elev : ℕ) (hbe : base + elev ≤ deg) (u : ℝ) :
    ∑ e ∈ Finset.range (elev + 1),
      (Nat.choose elev e : ℝ) * u ^ (base + e) * (1 - u) ^ (deg - (base + e)) =
    u ^ base * (1 - u) ^ (deg - elev - base) := by
  have hbinom :
      ∑ e ∈ Finset.range (elev + 1),
        (Nat.choose elev e : ℝ) * u ^ e * (1 - u) ^ (elev - e) = 1 := by
    have h := add_pow u (1 - u) elev
    have h1 : (u + (1 - u)) ^ elev = (1 : ℝ) := by
      have : u + (1 - u) = 1 := by ring
      rw [this, one_pow]
    calc
      ∑ e ∈ Finset.range (elev + 1),
          (Nat.choose elev e : ℝ) * u ^ e * (1 - u) ^ (elev - e)
        = ∑ m ∈ Finset.range (elev + 1), u ^ m * (1 - u) ^ (elev - m) * (Nat.choose elev m : ℝ) := by
          refine Finset.sum_congr rfl fun e _ => ?_; ring
      _ = (u + (1 - u)) ^ elev := h.symm
      _ = 1 := h1
  calc
    ∑ e ∈ Finset.range (elev + 1),
        (Nat.choose elev e : ℝ) * u ^ (base + e) * (1 - u) ^ (deg - (base + e))
      = ∑ e ∈ Finset.range (elev + 1),
          (u ^ base * (1 - u) ^ (deg - elev - base)) *
            ((Nat.choose elev e : ℝ) * u ^ e * (1 - u) ^ (elev - e)) := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he_le : e ≤ elev := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
        have hsub : deg - (base + e) = (deg - elev - base) + (elev - e) := by omega
        rw [pow_add, hsub, pow_add]
        ring
    _ = (u ^ base * (1 - u) ^ (deg - elev - base)) *
          ∑ e ∈ Finset.range (elev + 1),
            (Nat.choose elev e : ℝ) * u ^ e * (1 - u) ^ (elev - e) := by
        rw [← Finset.mul_sum]
    _ = u ^ base * (1 - u) ^ (deg - elev - base) := by
        rw [hbinom, mul_one]

/-- Every real symmetric weakly diagonally dominant matrix is positive semidefinite. -/
theorem symm_dd_quadForm_nonneg (dim : ℕ) (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ)
    (hsymm : ∀ a < dim, ∀ b < dim, M a b = M b a)
    (hdd : ∀ a < dim, ∑ b ∈ (Finset.range dim).erase a, |M a b| ≤ M a a) :
    0 ≤ ∑ a ∈ Finset.range dim, ∑ b ∈ Finset.range dim, x a * x b * M a b := by
  have h2 :
      0 ≤ 2 * ∑ a ∈ Finset.range dim, ∑ b ∈ Finset.range dim, x a * x b * M a b := by
    have hsplit :
        2 * ∑ a ∈ Finset.range dim, ∑ b ∈ Finset.range dim, x a * x b * M a b =
          (2 * ∑ a ∈ Finset.range dim, x a ^ 2 * M a a) +
          ∑ a ∈ Finset.range dim, ∑ b ∈ (Finset.range dim).erase a, (2 * x a * x b * M a b) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.add_sum_erase _ _ ha, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun b _ => ?_; ring
    rw [hsplit]
    have hpt :
        ∀ a b : ℕ, -(|M a b| * (x a ^ 2 + x b ^ 2)) ≤ 2 * x a * x b * M a b := by
      intro a b
      have hsq : 0 ≤ (|x a| - |x b|) ^ 2 := sq_nonneg _
      have hab : 2 * |x a| * |x b| ≤ x a ^ 2 + x b ^ 2 := by
        have h1 : |x a| ^ 2 = x a ^ 2 := sq_abs _
        have h2 : |x b| ^ 2 = x b ^ 2 := sq_abs _
        nlinarith
      have hprod : |2 * x a * x b * M a b| ≤ |M a b| * (x a ^ 2 + x b ^ 2) := by
        calc |2 * x a * x b * M a b|
          _ = |M a b| * (2 * |x a| * |x b|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              ring
          _ ≤ |M a b| * (x a ^ 2 + x b ^ 2) :=
              mul_le_mul_of_nonneg_left hab (abs_nonneg _)
      have hneg := neg_abs_le (2 * x a * x b * M a b)
      linarith
    have hsum_ge :
        -(∑ a ∈ Finset.range dim, ∑ b ∈ (Finset.range dim).erase a, |M a b| * (x a ^ 2 + x b ^ 2)) ≤
        ∑ a ∈ Finset.range dim, ∑ b ∈ (Finset.range dim).erase a, (2 * x a * x b * M a b) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun b _ => hpt a b
    have hoff_eq :
        ∑ a ∈ Finset.range dim, ∑ b ∈ (Finset.range dim).erase a, |M a b| * (x a ^ 2 + x b ^ 2) =
          2 * ∑ a ∈ Finset.range dim, x a ^ 2 * ∑ b ∈ (Finset.range dim).erase a, |M a b| := by
      have hdist :
          ∑ a ∈ Finset.range dim, ∑ b ∈ (Finset.range dim).erase a, |M a b| * (x a ^ 2 + x b ^ 2) =
            (∑ a ∈ Finset.range dim, ∑ b ∈ (Finset.range dim).erase a, x a ^ 2 * |M a b|) +
            (∑ a ∈ Finset.range dim, ∑ b ∈ (Finset.range dim).erase a, x b ^ 2 * |M a b|) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      have hswap :
          ∑ a ∈ Finset.range dim, ∑ b ∈ (Finset.range dim).erase a, x b ^ 2 * |M a b| =
          ∑ b ∈ Finset.range dim, ∑ a ∈ (Finset.range dim).erase b, x b ^ 2 * |M b a| := by
        have h1 :
            ∑ a ∈ Finset.range dim, ∑ b ∈ (Finset.range dim).erase a, x b ^ 2 * |M a b| =
            ∑ a ∈ Finset.range dim, ∑ b ∈ Finset.range dim, if b = a then 0 else x b ^ 2 * |M a b| := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [← Finset.add_sum_erase _ _ ha]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [if_neg (Finset.ne_of_mem_erase hb)]
        have h2 :
            ∑ b ∈ Finset.range dim, ∑ a ∈ (Finset.range dim).erase b, x b ^ 2 * |M b a| =
            ∑ b ∈ Finset.range dim, ∑ a ∈ Finset.range dim, if a = b then 0 else x b ^ 2 * |M b a| := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [← Finset.add_sum_erase _ _ hb]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [if_neg (Finset.ne_of_mem_erase ha)]
        rw [h1, h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
        by_cases hab : a = b
        · subst hab; simp
        · have hba : b ≠ a := Ne.symm hab
          rw [if_neg hba, if_neg hab, hsymm a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)]
      rw [hdist, hswap, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]
    have hdiag_ge :
        2 * ∑ a ∈ Finset.range dim, x a ^ 2 * ∑ b ∈ (Finset.range dim).erase a, |M a b| ≤
        2 * ∑ a ∈ Finset.range dim, x a ^ 2 * M a a := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine Finset.sum_le_sum fun a ha => ?_
      exact mul_le_mul_of_nonneg_left (hdd a (Finset.mem_range.mp ha)) (sq_nonneg _)
    linarith
  linarith

/-- Every validated factor row contributes a nonnegative quadratic form on `[0, 1]`. -/
theorem rowQuadForm_nonneg (dim deg : ℕ) (row : hom_poly.kernel.HomMatrixFactorRow)
    (hvalid : ValidFactorRow deg row) (x : ℕ → ℝ) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ rowQuadForm dim row x u := by
  unfold rowQuadForm
  have hw : (0 : ℝ) ≤ (i256Val row.weight : ℝ) := by
    have := hvalid.2.2.2.2
    exact_mod_cast le_of_lt this
  have h1u : 0 ≤ 1 - u := by linarith
  positivity

private theorem resQuadForm_eq_sum_resSlotPolyEval
    (dim deg : ℕ) (res : Array hom_poly.kernel.I320 612#usize) (x : ℕ → ℝ) (u : ℝ) :
    resQuadForm dim deg res x u =
      ∑ a ∈ Finset.range dim, ∑ b ∈ Finset.range dim,
        x a * x b * resSlotPolyEval deg res (symSlot a b) u := by
  unfold resQuadForm resSliceQuadForm resSlotPolyEval resEntryVal
  calc
    ∑ s ∈ Finset.range (deg + 1),
        (∑ a ∈ Finset.range dim, ∑ b ∈ Finset.range dim,
          x a * x b * (i320Val (matResAt res (matIdx s (symSlot a b))) : ℝ)) *
          u ^ s * (1 - u) ^ (deg - s)
      = ∑ s ∈ Finset.range (deg + 1),
          ∑ a ∈ Finset.range dim, ∑ b ∈ Finset.range dim,
            x a * x b *
              ((i320Val (matResAt res (matIdx s (symSlot a b))) : ℝ) *
                u ^ s * (1 - u) ^ (deg - s)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = ∑ a ∈ Finset.range dim,
          ∑ s ∈ Finset.range (deg + 1),
            ∑ b ∈ Finset.range dim,
              x a * x b *
                ((i320Val (matResAt res (matIdx s (symSlot a b))) : ℝ) *
                  u ^ s * (1 - u) ^ (deg - s)) := Finset.sum_comm
    _ = ∑ a ∈ Finset.range dim, ∑ b ∈ Finset.range dim,
          x a * x b *
            ∑ s ∈ Finset.range (deg + 1),
              (i320Val (matResAt res (matIdx s (symSlot a b))) : ℝ) *
                u ^ s * (1 - u) ^ (deg - s) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum]

private theorem abs_i320Val_eq_mag5 (e : hom_poly.kernel.I320) :
    |(i320Val e : ℝ)| = (mag5Val e.limbs : ℝ) := by
  unfold i320Val
  have hnn : (0 : ℝ) ≤ (mag5Val e.limbs : ℝ) := Nat.cast_nonneg _
  cases e.negative <;> simp [abs_of_nonneg hnn]

private theorem isHomOk_eq_false {st : hom_poly.kernel.HomStatus}
    (h : st ≠ hom_poly.kernel.HomStatus.Ok) : isHomOk st = false := by
  cases st <;> simp_all [isHomOk]

/-! ## 3. Aeneas Constant, Array Access, and Index Helper Specifications -/

private theorem usize_add_one_spec (k : Usize) (hk : k.val + 1 ≤ Usize.max) :
    k + 1#usize ⦃ k' => k'.val = k.val + 1 ⦄ := by
  have h1 : (1#usize).val = 1 := rfl
  exact Usize.add_spec (x := k) (y := 1#usize) (by omega)

private theorem hom_mat_max_dim_eq : hom_poly.kernel.HOM_MAT_MAX_DIM = 8#usize := by
  unfold hom_poly.kernel.HOM_MAT_MAX_DIM; rfl

private theorem hom_mat_max_deg_eq : hom_poly.kernel.HOM_MAT_MAX_DEG = 16#usize := by
  unfold hom_poly.kernel.HOM_MAT_MAX_DEG; rfl

private theorem hom_mat_tri_eq : hom_poly.kernel.HOM_MAT_TRI = ok 36#usize := by
  unfold hom_poly.kernel.HOM_MAT_TRI hom_poly.kernel.HOM_MAT_MAX_DIM
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists (Usize.add_spec (x := 8#usize) (y := 1#usize) (by scalar_tac))
  rw [hi, bind_tc_ok]
  obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists (Usize.mul_spec (x := 8#usize) (y := i) (by scalar_tac))
  rw [hi1, bind_tc_ok]
  obtain ⟨i2, hi2, hi2v⟩ := spec_imp_exists (Usize.div_spec (x := i1) (y := 2#usize) (by decide))
  rw [hi2]
  congr 1
  exact UScalar.eq_of_val_eq (by scalar_tac)

private theorem hom_mat_slots_eq : hom_poly.kernel.HOM_MAT_SLOTS = ok 17#usize := by
  unfold hom_poly.kernel.HOM_MAT_SLOTS hom_poly.kernel.HOM_MAT_MAX_DEG
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists (Usize.add_spec (x := 16#usize) (y := 1#usize) (by scalar_tac))
  rw [hi]
  congr 1
  exact UScalar.eq_of_val_eq (by scalar_tac)

private theorem hom_mat_row_deg_eq : hom_poly.kernel.HOM_MAT_ROW_DEG = ok 8#usize := by
  unfold hom_poly.kernel.HOM_MAT_ROW_DEG hom_poly.kernel.HOM_MAT_MAX_DEG
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists (Usize.div_spec (x := 16#usize) (y := 2#usize) (by decide))
  rw [hi]
  congr 1
  exact UScalar.eq_of_val_eq (by scalar_tac)

private theorem hom_mat_row_slots_eq : hom_poly.kernel.HOM_MAT_ROW_SLOTS = ok 9#usize := by
  unfold hom_poly.kernel.HOM_MAT_ROW_SLOTS
  rw [hom_mat_row_deg_eq, bind_tc_ok]
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists (Usize.add_spec (x := 8#usize) (y := 1#usize) (by scalar_tac))
  rw [hi]
  congr 1
  exact UScalar.eq_of_val_eq (by scalar_tac)

private theorem hom_mat_row_total_eq : hom_poly.kernel.HOM_MAT_ROW_TOTAL = ok 72#usize := by
  unfold hom_poly.kernel.HOM_MAT_ROW_TOTAL hom_poly.kernel.HOM_MAT_MAX_DIM
  rw [hom_mat_row_slots_eq, bind_tc_ok]
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists (Usize.mul_spec (x := 9#usize) (y := 8#usize) (by scalar_tac))
  rw [hi]
  congr 1
  exact UScalar.eq_of_val_eq (by scalar_tac)

private theorem hom_mat_max_rows_eq : hom_poly.kernel.HOM_MAT_MAX_ROWS = ok 72#usize := by
  unfold hom_poly.kernel.HOM_MAT_MAX_ROWS
  exact hom_mat_row_total_eq

private theorem matTargetAt_eq_getElem (arr : Array hom_poly.kernel.I256 612#usize) {idx : ℕ}
    (h : idx < arr.val.length) : matTargetAt arr idx = arr.val[idx]'h := by
  unfold matTargetAt; rw [List.getElem?_eq_getElem h]; rfl

private theorem matResAt_eq_getElem (arr : Array hom_poly.kernel.I320 612#usize) {idx : ℕ}
    (h : idx < arr.val.length) : matResAt arr idx = arr.val[idx]'h := by
  unfold matResAt; rw [List.getElem?_eq_getElem h]; rfl

private theorem matResAt_set_same (a a' : Array hom_poly.kernel.I320 612#usize)
    {idx : ℕ} {v : hom_poly.kernel.I320} (h : idx < a.val.length) (hset : a'.val = a.val.set idx v) :
    matResAt a' idx = v := by
  unfold matResAt
  rw [hset, List.getElem?_set_self h]
  rfl

private theorem matResAt_set_ne (a a' : Array hom_poly.kernel.I320 612#usize)
    {idx j : ℕ} {v : hom_poly.kernel.I320} (hne : j ≠ idx) (hset : a'.val = a.val.set idx v) :
    matResAt a' j = matResAt a j := by
  unfold matResAt
  rw [hset, List.getElem?_set_ne (Ne.symm hne)]

private theorem matRowCoeffAt_eq_getElem (arr : Array hom_poly.kernel.I256 72#usize) {idx : ℕ}
    (h : idx < arr.val.length) : matRowCoeffAt arr idx = arr.val[idx]'h := by
  unfold matRowCoeffAt; rw [List.getElem?_eq_getElem h]; rfl

private theorem u64At17_eq_getElem (arr : Array U64 17#usize) {idx : ℕ}
    (h : idx < arr.val.length) : u64At17 arr idx = (arr.val[idx]'h).val := by
  unfold u64At17; rw [List.getElem?_eq_getElem h]; rfl

private theorem u64At17_set_same (a a' : Array U64 17#usize) {idx : ℕ} {v : U64}
    (h : idx < a.val.length) (hset : a'.val = a.val.set idx v) :
    u64At17 a' idx = v.val := by
  unfold u64At17
  rw [hset, List.getElem?_set_self h]
  rfl

private theorem u64At17_set_ne (a a' : Array U64 17#usize) {idx j : ℕ} {v : U64}
    (hne : j ≠ idx) (hset : a'.val = a.val.set idx v) :
    u64At17 a' j = u64At17 a j := by
  unfold u64At17
  rw [hset, List.getElem?_set_ne (Ne.symm hne)]

private theorem slice_index_usize_eq {α : Type} (s : Slice α) (i : Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]'hi) := by
  have hspec := Slice.index_usize_spec (v := s) (i := i) (by scalar_tac)
  obtain ⟨x, hx_call, hx_eq⟩ := spec_imp_exists hspec
  rw [hx_call]; congr 1

@[step]
theorem hom_mat_upper_slot_spec (a b : Usize) (ha : a.val ≤ 8) (hb : b.val ≤ 8) :
    hom_poly.kernel.hom_mat_upper_slot a b ⦃ r => r.val = upperSlot a.val b.val ⦄ := by
  unfold hom_poly.kernel.hom_mat_upper_slot upperSlot
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists (usize_add_one_spec b (by scalar_tac))
  rw [hi, bind_tc_ok]
  have hmul_le : b.val * i.val ≤ 72 := by nlinarith
  obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists (Usize.mul_spec (x := b) (y := i) (by scalar_tac))
  rw [hi1, bind_tc_ok]
  obtain ⟨i2, hi2, hi2v⟩ := spec_imp_exists (Usize.div_spec (x := i1) (y := 2#usize) (by decide))
  rw [hi2, bind_tc_ok]
  have h2 : (2#usize).val = 2 := rfl
  have hi2_eq : i2.val = b.val * (b.val + 1) / 2 := by rw [hi2v, hi1v, hiv, h2]
  have hi2_le : i2.val ≤ 36 := by
    rw [hi2_eq]; exact tri_le_36 hb
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (Usize.add_spec (x := i2) (y := a) (by scalar_tac))
  rw [hr, WP.spec_ok]
  omega

@[step]
theorem hom_mat_sym_slot_spec (a b : Usize) (ha : a.val ≤ 8) (hb : b.val ≤ 8) :
    hom_poly.kernel.hom_mat_sym_slot a b ⦃ r => r.val = symSlot a.val b.val ⦄ := by
  unfold hom_poly.kernel.hom_mat_sym_slot symSlot
  by_cases hle : a <= b
  · rw [if_pos hle]
    have hnat : a.val ≤ b.val := (UScalar.le_equiv _ _).mp hle
    rw [if_pos hnat]
    exact hom_mat_upper_slot_spec a b ha hb
  · rw [if_neg hle]
    have hnat : ¬ a.val ≤ b.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
    rw [if_neg hnat]
    exact hom_mat_upper_slot_spec b a hb ha

@[step]
theorem hom_mat_row_index_spec (k col : Usize) (hk : k.val ≤ 9) (hcol : col.val ≤ 8) :
    hom_poly.kernel.hom_mat_row_index k col ⦃ r => r.val = rowIdx k.val col.val ⦄ := by
  unfold hom_poly.kernel.hom_mat_row_index rowIdx
  rw [hom_mat_max_dim_eq]
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists (Usize.mul_spec (x := k) (y := 8#usize) (by scalar_tac))
  rw [hi, bind_tc_ok]
  have h8 : (8#usize).val = 8 := rfl
  rw [h8] at hiv
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := col) (by scalar_tac))
  rw [hr, WP.spec_ok]
  omega

/-! ## 4. Exact Refinement of `hom_pascal_row_16` -/

private theorem hom_pascal_row_16_loop0_loop0_spec
    (i : Usize) (hi1 : 1 ≤ i.val) (hi16 : i.val ≤ 16)
    (row : Array U64 17#usize)
    (hprev : ∀ k ≤ i.val - 1, u64At17 row k = Nat.choose (i.val - 1) k)
    (hzero : ∀ k, i.val - 1 < k → k < 17 → u64At17 row k = 0) :
    hom_poly.kernel.hom_pascal_row_16_loop0_loop0 row i ⦃ row' =>
      (∀ k ≤ i.val, u64At17 row' k = Nat.choose i.val k) ∧
      (∀ k, i.val < k → k < 17 → u64At17 row' k = 0) ⦄ := by
  unfold hom_poly.kernel.hom_pascal_row_16_loop0_loop0
  refine loop.spec_decr_nat
    (measure := fun ((_, j) : Array U64 17#usize × Usize) => j.val)
    (inv := fun ((cur, j) : Array U64 17#usize × Usize) =>
      j.val ≤ i.val ∧
      (∀ k ≤ j.val, u64At17 cur k = Nat.choose (i.val - 1) k) ∧
      (∀ k, j.val < k → k ≤ i.val → u64At17 cur k = Nat.choose i.val k) ∧
      (∀ k, i.val < k → k < 17 → u64At17 cur k = 0))
    (post := fun (row' : Array U64 17#usize) =>
      (∀ k ≤ i.val, u64At17 row' k = Nat.choose i.val k) ∧
      (∀ k, i.val < k → k < 17 → u64At17 row' k = 0))
    _ (row, i) ?_ ?_
  · rintro ⟨cur, j⟩ ⟨hj_le, hold, hnew, htail⟩
    unfold hom_poly.kernel.hom_pascal_row_16_loop0_loop0.body
    dsimp only
    have hlen : cur.val.length = 17 := by have := cur.property; scalar_tac
    by_cases hgt : j > 0#usize
    · rw [if_pos hgt]
      have hj_pos : 0 < j.val := (UScalar.lt_equiv _ _).mp hgt
      obtain ⟨jm1, hjm1_call, hjm1_val⟩ := spec_imp_exists
        (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
      rw [hjm1_call, bind_tc_ok]
      have hjm1_eq : jm1.val = j.val - 1 := by scalar_tac
      rw [array_index_usize_eq cur jm1 (by omega), bind_tc_ok]
      rw [array_index_usize_eq cur j (by omega), bind_tc_ok]
      set v1 := cur.val[jm1.val]'(by omega)
      set v2 := cur.val[j.val]'(by omega)
      have hv1_eq : v1.val = Nat.choose (i.val - 1) (j.val - 1) := by
        have h := hold (j.val - 1) (by omega)
        rw [u64At17_eq_getElem cur (by omega)] at h
        simpa [v1, hjm1_eq] using h
      have hv2_eq : v2.val = Nat.choose (i.val - 1) j.val := by
        have h := hold j.val (le_refl _)
        rw [u64At17_eq_getElem cur (by omega)] at h
        simpa [v2] using h
      have hsum_val : v2.val + v1.val = Nat.choose i.val j.val := by
        rw [hv1_eq, hv2_eq]
        have him1 : i.val = (i.val - 1) + 1 := by omega
        have hjm1' : j.val = (j.val - 1).succ := by omega
        conv_rhs => rw [him1, hjm1', Nat.choose_succ_succ]
        rw [← hjm1']
        omega
      have hsum_le : v2.val + v1.val ≤ U64.max := by
        have hch : Nat.choose i.val j.val ≤ 2 ^ 16 :=
          le_trans (choose_le_two_pow i.val j.val) (Nat.pow_le_pow_right (by decide) hi16)
        have hmax : (2 ^ 16 : ℕ) ≤ U64.max := by scalar_tac
        omega
      obtain ⟨v3, hv3_call, hv3_val⟩ := spec_imp_exists
        (U64.add_spec (x := v2) (y := v1) hsum_le)
      rw [hv3_call, bind_tc_ok]
      obtain ⟨cur1, hupd_call, hupd_set⟩ := array_update_eq cur j v3 (by omega)
      rw [hupd_call, bind_tc_ok, WP.spec_ok]; dsimp only
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
      · intro k hk
        rw [u64At17_set_ne cur cur1 (by omega) hupd_set]
        exact hold k (by omega)
      · intro k hjk hki
        by_cases hkj : k = j.val
        · subst hkj
          rw [u64At17_set_same cur cur1 (by omega) hupd_set]
          omega
        · rw [u64At17_set_ne cur cur1 hkj hupd_set]
          exact hnew k (by omega) hki
      · intro k hik hk17
        rw [u64At17_set_ne cur cur1 (by omega) hupd_set]
        exact htail k hik hk17
    · rw [if_neg hgt, WP.spec_ok]
      dsimp only
      have hj0 : j.val = 0 := by
        have : ¬ 0 < j.val := fun h => hgt ((UScalar.lt_equiv _ _).mpr h)
        omega
      refine ⟨?_, htail⟩
      intro k hki
      by_cases hk0 : k = 0
      · subst hk0
        have := hold 0 (by omega)
        simpa [Nat.choose_zero_right] using this
      · exact hnew k (by omega) hki
  · refine ⟨le_refl _, ?_, fun k h1 h2 => by omega, ?_⟩
    · intro k hk
      by_cases hki : k ≤ i.val - 1
      · exact hprev k hki
      · have hkeq : k = i.val := by omega
        subst hkeq
        rw [hzero i.val (by omega) (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    · intro k hik hk17
      exact hzero k (by omega) hk17

@[step]
theorem hom_pascal_row_16_spec (n : Usize) (hn : n.val ≤ 16) :
    hom_poly.kernel.hom_pascal_row_16 n ⦃ row =>
      ∀ k ≤ n.val, u64At17 row k = Nat.choose n.val k ⦄ := by
  unfold hom_poly.kernel.hom_pascal_row_16
  rw [hom_mat_max_deg_eq]
  have hngt : ¬ (n > 16#usize) := by
    intro h
    have : 16 < n.val := (UScalar.lt_equiv _ _).mp h
    omega
  rw [if_neg hngt]
  set row0 : Array U64 17#usize := Array.repeat 17#usize 0#u64
  have hlen0 : row0.val.length = 17 := by have := row0.property; scalar_tac
  obtain ⟨row1, hupd0, hset0⟩ := array_update_eq row0 0#usize 1#u64 (by scalar_tac)
  rw [hupd0, bind_tc_ok]
  unfold hom_poly.kernel.hom_pascal_row_16_loop0
  refine loop.spec_decr_nat
    (measure := fun ((_, i) : Array U64 17#usize × Usize) => n.val + 1 - i.val)
    (inv := fun ((cur, i) : Array U64 17#usize × Usize) =>
      1 ≤ i.val ∧ i.val ≤ n.val + 1 ∧
      (∀ k ≤ i.val - 1, u64At17 cur k = Nat.choose (i.val - 1) k) ∧
      (∀ k, i.val - 1 < k → k < 17 → u64At17 cur k = 0))
    (post := fun (row : Array U64 17#usize) =>
      ∀ k ≤ n.val, u64At17 row k = Nat.choose n.val k)
    _ (row1, 1#usize) ?_ ?_
  · rintro ⟨cur, i⟩ ⟨hi1, hi_le, hprev, hzero⟩
    unfold hom_poly.kernel.hom_pascal_row_16_loop0.body
    dsimp only
    by_cases hle : i <= n
    · rw [if_pos hle]
      have hi_n : i.val ≤ n.val := (UScalar.le_equiv _ _).mp hle
      obtain ⟨cur1, hinner_call, hinner_post⟩ := spec_imp_exists
        (hom_pascal_row_16_loop0_loop0_spec i hi1 (by omega) cur hprev hzero)
      rw [hinner_call, bind_tc_ok]
      obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists (usize_add_one_spec i (by scalar_tac))
      rw [hi1_call, bind_tc_ok, WP.spec_ok]; dsimp only
      refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
      · intro k hk
        have hsub : i1.val - 1 = i.val := by omega
        rw [hsub] at hk ⊢
        exact hinner_post.1 k hk
      · intro k hk1 hk17
        have hsub : i1.val - 1 = i.val := by omega
        rw [hsub] at hk1
        exact hinner_post.2 k hk1 hk17
    · rw [if_neg hle, WP.spec_ok]
      dsimp only
      have hi_eq : i.val - 1 = n.val := by
        have : ¬ i.val ≤ n.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro k hk
      rw [← hi_eq] at hk ⊢
      exact hprev k hk
  · refine ⟨by scalar_tac, by scalar_tac, ?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := by scalar_tac
      subst hk0
      have h0 : (0#usize).val = 0 := rfl
      rw [← h0, u64At17_set_same row0 row1 (by omega) hset0]
      rfl
    · intro k hk1 hk17
      have hne : k ≠ (0#usize).val := by scalar_tac
      rw [u64At17_set_ne row0 row1 hne hset0]
      unfold u64At17 row0 Array.repeat
      have h17 : (17#usize).val = 17 := rfl
      simp only [h17, List.getElem?_replicate, hk17, ↓reduceIte, Option.map_some, Option.getD_some]
      rfl

/-! ## 5. Exact Refinement of Target and Factor-Row Validation -/

private theorem i256Val_eq_zero_of_mag_zero {c : hom_poly.kernel.I256}
    (hz : mag4Val c.limbs = 0) : i256Val c = 0 := by
  unfold i256Val
  rw [hz]
  cases c.negative <;> simp

private theorem hom_mat_validate_target_loop0_loop0_spec
    (degree : Usize) (target : Array hom_poly.kernel.I256 612#usize)
    (active_tri status slice : _) (hs : slice.val < 17) :
    hom_poly.kernel.hom_mat_validate_target_loop0_loop0 degree target active_tri status slice 0#usize
      ⦃ st =>
        st = hom_poly.kernel.HomStatus.Ok →
          status = hom_poly.kernel.HomStatus.Ok ∧
          ∀ slot < 36,
            let c := matTargetAt target (matIdx slice.val slot)
            i256Canonical c ∧ ((degree.val < slice.val ∨ active_tri.val ≤ slot) → i256Val c = 0) ⦄ := by
  unfold hom_poly.kernel.hom_mat_validate_target_loop0_loop0
  have hlen : target.val.length = 612 := by have := target.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, slot) : hom_poly.kernel.HomStatus × Usize) => 36 - slot.val)
    (inv := fun ((st, slot) : hom_poly.kernel.HomStatus × Usize) =>
      slot.val ≤ 36 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        status = hom_poly.kernel.HomStatus.Ok ∧
        ∀ sl < slot.val,
          let c := matTargetAt target (matIdx slice.val sl)
          i256Canonical c ∧ ((degree.val < slice.val ∨ active_tri.val ≤ sl) → i256Val c = 0)))
    (post := fun st =>
      st = hom_poly.kernel.HomStatus.Ok →
        status = hom_poly.kernel.HomStatus.Ok ∧
        ∀ slot < 36,
          let c := matTargetAt target (matIdx slice.val slot)
          i256Canonical c ∧ ((degree.val < slice.val ∨ active_tri.val ≤ slot) → i256Val c = 0))
    _ (status, 0#usize) ?_ ⟨by scalar_tac, fun hok => ⟨hok, fun _ h => by scalar_tac⟩⟩
  rintro ⟨st, slot⟩ ⟨hslot_le, hinv⟩
  unfold hom_poly.kernel.hom_mat_validate_target_loop0_loop0.body
  dsimp only
  rw [hom_mat_tri_eq, bind_tc_ok]
  by_cases hlt : slot < 36#usize
  · rw [if_pos hlt]
    have hslot_lt : slot.val < 36 := (UScalar.lt_equiv _ _).mp hlt
    obtain ⟨slot1, hslot1_call, hslot1_val⟩ := spec_imp_exists
      (usize_add_one_spec slot (by scalar_tac))
    by_cases hst : st = hom_poly.kernel.HomStatus.Ok
    · subst hst
      obtain ⟨hstatus_ok, hprev⟩ := hinv rfl
      rw [homStatus_eq_ok_spec, bind_tc_ok]
      simp only [isHomOk, ↓reduceIte]
      obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists
        (Usize.mul_spec (x := slice) (y := 36#usize) (by scalar_tac))
      rw [hi1_call, bind_tc_ok]
      have h36 : (36#usize).val = 36 := rfl
      rw [h36] at hi1_val
      obtain ⟨i2, hi2_call, hi2_val⟩ := spec_imp_exists
        (Usize.add_spec (x := i1) (y := slot) (by scalar_tac))
      rw [hi2_call, bind_tc_ok]
      have hi2_eq : i2.val = matIdx slice.val slot.val := by
        unfold matIdx; omega
      rw [array_index_usize_eq target i2 (by omega), bind_tc_ok]
      set c := target.val[i2.val]'(by omega)
      have hc_eq : matTargetAt target (matIdx slice.val slot.val) = c := by
        rw [← hi2_eq]; exact matTargetAt_eq_getElem target (by omega)
      obtain ⟨b1, hb1_call, hb1_iff⟩ := spec_imp_exists (i256_is_canonical_spec c)
      rw [hb1_call, bind_tc_ok]
      cases b1 with
      | false =>
        rw [if_neg (by decide), bind_tc_ok, hslot1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
      | true =>
        rw [if_pos rfl]
        have hc_can : i256Canonical c := hb1_iff.mp rfl
        by_cases hgt : slice > degree
        · rw [if_pos hgt]
          obtain ⟨b2, hb2_call, hb2_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec c)
          rw [hb2_call, bind_tc_ok]
          cases b2 with
          | false =>
            rw [if_neg (by decide), bind_tc_ok, hslot1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
          | true =>
            rw [if_pos rfl]
            have hc_zero : i256Val c = 0 := i256Val_eq_zero_of_mag_zero (hb2_iff.mp rfl)
            by_cases hge : slot >= active_tri
            · rw [if_pos hge, if_pos rfl, bind_tc_ok, hslot1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              refine ⟨⟨by omega, fun _ => ⟨hstatus_ok, fun sl hsl => ?_⟩⟩, by omega⟩
              by_cases hsl_eq : sl = slot.val
              · subst hsl_eq; rw [hc_eq]; exact ⟨hc_can, fun _ => hc_zero⟩
              · exact hprev sl (by omega)
            · rw [if_neg hge, bind_tc_ok, hslot1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              refine ⟨⟨by omega, fun _ => ⟨hstatus_ok, fun sl hsl => ?_⟩⟩, by omega⟩
              by_cases hsl_eq : sl = slot.val
              · subst hsl_eq; rw [hc_eq]; exact ⟨hc_can, fun _ => hc_zero⟩
              · exact hprev sl (by omega)
        · rw [if_neg hgt]
          have hs_le : slice.val ≤ degree.val := by
            have : ¬ degree.val < slice.val := fun h => hgt ((UScalar.lt_equiv _ _).mpr h)
            omega
          by_cases hge : slot >= active_tri
          · rw [if_pos hge]
            obtain ⟨b2, hb2_call, hb2_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec c)
            rw [hb2_call, bind_tc_ok]
            cases b2 with
            | false =>
              rw [if_neg (by decide), bind_tc_ok, hslot1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
            | true =>
              rw [if_pos rfl, bind_tc_ok, hslot1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              have hc_zero : i256Val c = 0 := i256Val_eq_zero_of_mag_zero (hb2_iff.mp rfl)
              refine ⟨⟨by omega, fun _ => ⟨hstatus_ok, fun sl hsl => ?_⟩⟩, by omega⟩
              by_cases hsl_eq : sl = slot.val
              · subst hsl_eq; rw [hc_eq]; exact ⟨hc_can, fun _ => hc_zero⟩
              · exact hprev sl (by omega)
          · rw [if_neg hge, bind_tc_ok, hslot1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            have hsl_lt_at : slot.val < active_tri.val := by
              have : ¬ active_tri.val ≤ slot.val := fun h => hge ((UScalar.le_equiv _ _).mpr h)
              omega
            refine ⟨⟨by omega, fun _ => ⟨hstatus_ok, fun sl hsl => ?_⟩⟩, by omega⟩
            by_cases hsl_eq : sl = slot.val
            · subst hsl_eq; rw [hc_eq]
              exact ⟨hc_can, fun hbad => by omega⟩
            · exact hprev sl (by omega)
    · rw [homStatus_eq_ok_spec, bind_tc_ok, isHomOk_eq_false hst]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
      rw [hslot1_call, bind_tc_ok, WP.spec_ok]; dsimp only
      exact ⟨⟨by omega, fun h => absurd h hst⟩, by omega⟩
  · rw [if_neg hlt, WP.spec_ok]; dsimp only
    have hslot_eq : slot.val = 36 := by
      have : ¬ slot.val < 36 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
      omega
    intro hok
    simpa [hslot_eq] using hinv hok

theorem hom_mat_validate_target_spec
    (dim degree : Usize) (hdim : dim.val ≤ 8)
    (target : Array hom_poly.kernel.I256 612#usize) :
    hom_poly.kernel.hom_mat_validate_target dim degree target ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        ∀ s < 17, ∀ slot < 36,
          let c := matTargetAt target (matIdx s slot)
          i256Canonical c ∧
          ((degree.val < s ∨ dim.val * (dim.val + 1) / 2 ≤ slot) → i256Val c = 0) ⦄ := by
  unfold hom_poly.kernel.hom_mat_validate_target
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists (usize_add_one_spec dim (by scalar_tac))
  rw [hi, bind_tc_ok]
  have hmul_le : dim.val * i.val ≤ 72 := by nlinarith
  obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists (Usize.mul_spec (x := dim) (y := i) (by scalar_tac))
  rw [hi1, bind_tc_ok]
  obtain ⟨active_tri, hat, hatv⟩ := spec_imp_exists (Usize.div_spec (x := i1) (y := 2#usize) (by decide))
  rw [hat, bind_tc_ok]
  have hat_eq : active_tri.val = dim.val * (dim.val + 1) / 2 := by
    have h2 : (2#usize).val = 2 := rfl
    rw [hatv, hi1v, hiv, h2]
  unfold hom_poly.kernel.hom_mat_validate_target_loop0
  refine loop.spec_decr_nat
    (measure := fun ((_, slice) : hom_poly.kernel.HomStatus × Usize) => 17 - slice.val)
    (inv := fun ((st, slice) : hom_poly.kernel.HomStatus × Usize) =>
      slice.val ≤ 17 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        ∀ s < slice.val, ∀ slot < 36,
          let c := matTargetAt target (matIdx s slot)
          i256Canonical c ∧
          ((degree.val < s ∨ active_tri.val ≤ slot) → i256Val c = 0)))
    (post := fun st =>
      st = hom_poly.kernel.HomStatus.Ok →
        ∀ s < 17, ∀ slot < 36,
          let c := matTargetAt target (matIdx s slot)
          i256Canonical c ∧
          ((degree.val < s ∨ dim.val * (dim.val + 1) / 2 ≤ slot) → i256Val c = 0))
    _ (hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ⟨by scalar_tac, fun _ _ hs => by scalar_tac⟩
  rintro ⟨st, slice⟩ ⟨hslice_le, hinv⟩
  unfold hom_poly.kernel.hom_mat_validate_target_loop0.body
  dsimp only
  rw [hom_mat_slots_eq, bind_tc_ok]
  by_cases hlt : slice < 17#usize
  · rw [if_pos hlt]
    have hslice_lt : slice.val < 17 := (UScalar.lt_equiv _ _).mp hlt
    obtain ⟨st1, hst1_call, hst1_post⟩ := spec_imp_exists
      (hom_mat_validate_target_loop0_loop0_spec degree target active_tri st slice hslice_lt)
    rw [hst1_call, bind_tc_ok]
    obtain ⟨slice1, hslice1_call, hslice1_val⟩ := spec_imp_exists
      (usize_add_one_spec slice (by scalar_tac))
    rw [hslice1_call, bind_tc_ok, WP.spec_ok]; dsimp only
    refine ⟨⟨by omega, fun hok s hs slot hslot => ?_⟩, by omega⟩
    obtain ⟨hst_ok, hcur⟩ := hst1_post hok
    by_cases hseq : s = slice.val
    · subst hseq; exact hcur slot hslot
    · exact hinv hst_ok s (by omega) slot hslot
  · rw [if_neg hlt, WP.spec_ok]; dsimp only
    have hslice_eq : slice.val = 17 := by
      have : ¬ slice.val < 17 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
      omega
    intro hok s hs slot hslot
    simpa [hat_eq] using hinv hok s (by omega) slot hslot

private theorem hom_mat_validate_row_loop0_loop0_spec
    (dim deg : Usize) (coeffs : Array hom_poly.kernel.I256 72#usize)
    (status k : _) (hk : k.val < 9) :
    hom_poly.kernel.hom_mat_validate_row_loop0_loop0 dim deg coeffs status k 0#usize
      ⦃ st =>
        st = hom_poly.kernel.HomStatus.Ok →
          status = hom_poly.kernel.HomStatus.Ok ∧
          ∀ col < 8,
            let c := matRowCoeffAt coeffs (rowIdx k.val col)
            i256Canonical c ∧ ((deg.val < k.val ∨ dim.val ≤ col) → i256Val c = 0) ⦄ := by
  unfold hom_poly.kernel.hom_mat_validate_row_loop0_loop0
  have hlen : coeffs.val.length = 72 := by have := coeffs.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, col) : hom_poly.kernel.HomStatus × Usize) => 8 - col.val)
    (inv := fun ((st, col) : hom_poly.kernel.HomStatus × Usize) =>
      col.val ≤ 8 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        status = hom_poly.kernel.HomStatus.Ok ∧
        ∀ c_idx < col.val,
          let c := matRowCoeffAt coeffs (rowIdx k.val c_idx)
          i256Canonical c ∧ ((deg.val < k.val ∨ dim.val ≤ c_idx) → i256Val c = 0)))
    (post := fun st =>
      st = hom_poly.kernel.HomStatus.Ok →
        status = hom_poly.kernel.HomStatus.Ok ∧
        ∀ col < 8,
          let c := matRowCoeffAt coeffs (rowIdx k.val col)
          i256Canonical c ∧ ((deg.val < k.val ∨ dim.val ≤ col) → i256Val c = 0))
    _ (status, 0#usize) ?_ ⟨by scalar_tac, fun hok => ⟨hok, fun _ h => by scalar_tac⟩⟩
  rintro ⟨st, col⟩ ⟨hcol_le, hinv⟩
  unfold hom_poly.kernel.hom_mat_validate_row_loop0_loop0.body
  dsimp only
  rw [hom_mat_max_dim_eq]
  by_cases hlt : col < 8#usize
  · rw [if_pos hlt]
    have hcol_lt : col.val < 8 := (UScalar.lt_equiv _ _).mp hlt
    obtain ⟨col1, hcol1_call, hcol1_val⟩ := spec_imp_exists
      (usize_add_one_spec col (by scalar_tac))
    by_cases hst : st = hom_poly.kernel.HomStatus.Ok
    · subst hst
      obtain ⟨hstatus_ok, hprev⟩ := hinv rfl
      rw [homStatus_eq_ok_spec, bind_tc_ok]
      simp only [isHomOk, ↓reduceIte]
      obtain ⟨idx, hidx_call, hidx_val⟩ := spec_imp_exists
        (hom_mat_row_index_spec k col (by omega) (by omega))
      rw [hidx_call, bind_tc_ok]
      have hidx_lt : idx.val < 72 := by rw [hidx_val]; exact rowIdx_lt_72 (by omega) hcol_lt
      rw [array_index_usize_eq coeffs idx (by omega), bind_tc_ok]
      set c := coeffs.val[idx.val]'(by omega)
      have hc_eq : matRowCoeffAt coeffs (rowIdx k.val col.val) = c := by
        rw [← hidx_val]; exact matRowCoeffAt_eq_getElem coeffs (by omega)
      obtain ⟨b1, hb1_call, hb1_iff⟩ := spec_imp_exists (i256_is_canonical_spec c)
      rw [hb1_call, bind_tc_ok]
      cases b1 with
      | false =>
        rw [if_neg (by decide), bind_tc_ok, hcol1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
      | true =>
        rw [if_pos rfl]
        have hc_can : i256Canonical c := hb1_iff.mp rfl
        by_cases hgt : k > deg
        · rw [if_pos hgt]
          obtain ⟨b2, hb2_call, hb2_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec c)
          rw [hb2_call, bind_tc_ok]
          cases b2 with
          | false =>
            rw [if_neg (by decide), bind_tc_ok, hcol1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
          | true =>
            rw [if_pos rfl]
            have hc_zero : i256Val c = 0 := i256Val_eq_zero_of_mag_zero (hb2_iff.mp rfl)
            by_cases hge : col >= dim
            · rw [if_pos hge, if_pos rfl, bind_tc_ok, hcol1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              refine ⟨⟨by omega, fun _ => ⟨hstatus_ok, fun c_idx hc_idx => ?_⟩⟩, by omega⟩
              by_cases hceq : c_idx = col.val
              · subst hceq; rw [hc_eq]; exact ⟨hc_can, fun _ => hc_zero⟩
              · exact hprev c_idx (by omega)
            · rw [if_neg hge, bind_tc_ok, hcol1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              refine ⟨⟨by omega, fun _ => ⟨hstatus_ok, fun c_idx hc_idx => ?_⟩⟩, by omega⟩
              by_cases hceq : c_idx = col.val
              · subst hceq; rw [hc_eq]; exact ⟨hc_can, fun _ => hc_zero⟩
              · exact hprev c_idx (by omega)
        · rw [if_neg hgt]
          have hk_le : k.val ≤ deg.val := by
            have : ¬ deg.val < k.val := fun h => hgt ((UScalar.lt_equiv _ _).mpr h)
            omega
          by_cases hge : col >= dim
          · rw [if_pos hge]
            obtain ⟨b2, hb2_call, hb2_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec c)
            rw [hb2_call, bind_tc_ok]
            cases b2 with
            | false =>
              rw [if_neg (by decide), bind_tc_ok, hcol1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              exact ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
            | true =>
              rw [if_pos rfl, bind_tc_ok, hcol1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              have hc_zero : i256Val c = 0 := i256Val_eq_zero_of_mag_zero (hb2_iff.mp rfl)
              refine ⟨⟨by omega, fun _ => ⟨hstatus_ok, fun c_idx hc_idx => ?_⟩⟩, by omega⟩
              by_cases hceq : c_idx = col.val
              · subst hceq; rw [hc_eq]; exact ⟨hc_can, fun _ => hc_zero⟩
              · exact hprev c_idx (by omega)
          · rw [if_neg hge, bind_tc_ok, hcol1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            have hcol_lt_dim : col.val < dim.val := by
              have : ¬ dim.val ≤ col.val := fun h => hge ((UScalar.le_equiv _ _).mpr h)
              omega
            refine ⟨⟨by omega, fun _ => ⟨hstatus_ok, fun c_idx hc_idx => ?_⟩⟩, by omega⟩
            by_cases hceq : c_idx = col.val
            · subst hceq; rw [hc_eq]
              exact ⟨hc_can, fun hbad => by omega⟩
            · exact hprev c_idx (by omega)
    · rw [homStatus_eq_ok_spec, bind_tc_ok, isHomOk_eq_false hst]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
      rw [hcol1_call, bind_tc_ok, WP.spec_ok]; dsimp only
      exact ⟨⟨by omega, fun h => absurd h hst⟩, by omega⟩
  · rw [if_neg hlt, WP.spec_ok]; dsimp only
    have hcol_eq : col.val = 8 := by
      have : ¬ col.val < 8 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
      omega
    intro hok
    simpa [hcol_eq] using hinv hok

private theorem hom_mat_validate_row_loop0_spec
    (dim deg : Usize) (coeffs : Array hom_poly.kernel.I256 72#usize) :
    hom_poly.kernel.hom_mat_validate_row_loop0 dim deg coeffs hom_poly.kernel.HomStatus.Ok 0#usize
      ⦃ st =>
        st = hom_poly.kernel.HomStatus.Ok →
          ∀ k < 9, ∀ col < 8,
            let c := matRowCoeffAt coeffs (rowIdx k col)
            i256Canonical c ∧ ((deg.val < k ∨ dim.val ≤ col) → i256Val c = 0) ⦄ := by
  unfold hom_poly.kernel.hom_mat_validate_row_loop0
  refine loop.spec_decr_nat
    (measure := fun ((_, k) : hom_poly.kernel.HomStatus × Usize) => 9 - k.val)
    (inv := fun ((st, k) : hom_poly.kernel.HomStatus × Usize) =>
      k.val ≤ 9 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        ∀ j < k.val, ∀ col < 8,
          let c := matRowCoeffAt coeffs (rowIdx j col)
          i256Canonical c ∧ ((deg.val < j ∨ dim.val ≤ col) → i256Val c = 0)))
    (post := fun st =>
      st = hom_poly.kernel.HomStatus.Ok →
        ∀ k < 9, ∀ col < 8,
          let c := matRowCoeffAt coeffs (rowIdx k col)
          i256Canonical c ∧ ((deg.val < k ∨ dim.val ≤ col) → i256Val c = 0))
    _ (hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ⟨by scalar_tac, fun _ _ hj => by scalar_tac⟩
  rintro ⟨st, k⟩ ⟨hk_le, hinv⟩
  unfold hom_poly.kernel.hom_mat_validate_row_loop0.body
  dsimp only
  rw [hom_mat_row_slots_eq, bind_tc_ok]
  by_cases hlt : k < 9#usize
  · rw [if_pos hlt]
    have hk_lt : k.val < 9 := (UScalar.lt_equiv _ _).mp hlt
    obtain ⟨st1, hst1_call, hst1_post⟩ := spec_imp_exists
      (hom_mat_validate_row_loop0_loop0_spec dim deg coeffs st k hk_lt)
    rw [hst1_call, bind_tc_ok]
    obtain ⟨k1, hk1_call, hk1_val⟩ := spec_imp_exists (usize_add_one_spec k (by scalar_tac))
    rw [hk1_call, bind_tc_ok, WP.spec_ok]; dsimp only
    refine ⟨⟨by omega, fun hok j hj col hcol => ?_⟩, by omega⟩
    obtain ⟨hst_ok, hcur⟩ := hst1_post hok
    by_cases hjeq : j = k.val
    · subst hjeq; exact hcur col hcol
    · exact hinv hst_ok j (by omega) col hcol
  · rw [if_neg hlt, WP.spec_ok]; dsimp only
    have hk_eq : k.val = 9 := by
      have : ¬ k.val < 9 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
      omega
    intro hok j hj col hcol
    exact hinv hok j (by omega) col hcol

theorem hom_mat_validate_row_spec
    (dim degree : Usize) (row : hom_poly.kernel.HomMatrixFactorRow) :
    hom_poly.kernel.hom_mat_validate_row dim degree row ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        ValidFactorRow degree.val row ∧
        i256Canonical row.weight ∧
        (∀ k < 9, ∀ col < 8,
          let c := matRowCoeffAt row.coeffs (rowIdx k col)
          i256Canonical c ∧ ((row.degree.val < k ∨ dim.val ≤ col) → i256Val c = 0)) ⦄ := by
  unfold hom_poly.kernel.hom_mat_validate_row
  by_cases hu : row.u_pow > 1#usize
  · rw [if_pos hu, WP.spec_ok]; intro h; cases h
  · rw [if_neg hu]
    have hu_le : row.u_pow.val ≤ 1 := by
      have : ¬ 1 < row.u_pow.val := fun h => hu ((UScalar.lt_equiv _ _).mpr h)
      omega
    by_cases hom : row.one_minus_u_pow > 1#usize
    · rw [if_pos hom, WP.spec_ok]; intro h; cases h
    · rw [if_neg hom]
      have hom_le : row.one_minus_u_pow.val ≤ 1 := by
        have : ¬ 1 < row.one_minus_u_pow.val := fun h => hom ((UScalar.lt_equiv _ _).mpr h)
        omega
      rw [hom_mat_row_deg_eq, bind_tc_ok]
      by_cases hd : row.degree > 8#usize
      · rw [if_pos hd, WP.spec_ok]; intro h; cases h
      · rw [if_neg hd]
        have hd_le : row.degree.val ≤ 8 := by
          have : ¬ 8 < row.degree.val := fun h => hd ((UScalar.lt_equiv _ _).mpr h)
          omega
        obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists
          (Usize.mul_spec (x := 2#usize) (y := row.degree) (by scalar_tac))
        rw [hi1, bind_tc_ok]
        have h2 : (2#usize).val = 2 := rfl
        rw [h2] at hi1v
        obtain ⟨i2, hi2, hi2v⟩ := spec_imp_exists
          (Usize.add_spec (x := i1) (y := row.u_pow) (by scalar_tac))
        rw [hi2, bind_tc_ok]
        obtain ⟨i3, hi3, hi3v⟩ := spec_imp_exists
          (Usize.add_spec (x := i2) (y := row.one_minus_u_pow) (by scalar_tac))
        rw [hi3, bind_tc_ok]
        by_cases hdeg : i3 > degree
        · rw [if_pos hdeg, WP.spec_ok]; intro h; cases h
        · rw [if_neg hdeg]
          have hdeg_le : 2 * row.degree.val + row.u_pow.val + row.one_minus_u_pow.val ≤ degree.val := by
            have : ¬ degree.val < i3.val := fun h => hdeg ((UScalar.lt_equiv _ _).mpr h)
            omega
          obtain ⟨b, hb_call, hb_iff⟩ := spec_imp_exists (i256_is_canonical_spec row.weight)
          rw [hb_call, bind_tc_ok]
          cases b with
          | false => rw [if_neg (by decide), WP.spec_ok]; intro h; cases h
          | true =>
            rw [if_pos rfl]
            have hw_can : i256Canonical row.weight := hb_iff.mp rfl
            by_cases hneg : row.weight.negative = true
            · rw [if_pos hneg, WP.spec_ok]; intro h; cases h
            · rw [if_neg hneg]
              have hnegf : row.weight.negative = false := Bool.eq_false_iff.mpr hneg
              obtain ⟨bz, hbz_call, hbz_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec row.weight)
              rw [hbz_call, bind_tc_ok]
              cases bz with
              | true => rw [if_pos rfl, WP.spec_ok]; intro h; cases h
              | false =>
                rw [if_neg (by decide)]
                have hmag_pos : 0 < mag4Val row.weight.limbs := by
                  have hne : mag4Val row.weight.limbs ≠ 0 := fun hz => by
                    have h := hbz_iff.mpr hz
                    cases h
                  omega
                have hw_pos : 0 < i256Val row.weight := by
                  unfold i256Val
                  rw [hnegf]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  omega
                refine spec_mono (hom_mat_validate_row_loop0_spec dim row.degree row.coeffs)
                  fun _ hcoeffs hok => ⟨⟨hu_le, hom_le, hd_le, hdeg_le, hw_pos⟩, hw_can, hcoeffs hok⟩

/-! ## 6. Exact Refinement of Residual Initialization (`hom_mat_init_residual`) -/

private theorem hom_mat_init_residual_loop0_loop0_spec
    (scale : hom_poly.kernel.I256)
    (target : Array hom_poly.kernel.I256 612#usize)
    (residual : Array hom_poly.kernel.I320 612#usize)
    (active_tri : Usize) (hat : active_tri.val ≤ 36)
    (status : hom_poly.kernel.HomStatus) (slice : Usize) (hs : slice.val ≤ 16) :
    hom_poly.kernel.hom_mat_init_residual_loop0_loop0 scale target residual active_tri status slice
      0#usize ⦃ p =>
        p.2 = hom_poly.kernel.HomStatus.Ok →
          status = hom_poly.kernel.HomStatus.Ok ∧
          (∀ slot < active_tri.val,
            i320Val (matResAt p.1 (matIdx slice.val slot)) =
              i256Val scale * i256Val (matTargetAt target (matIdx slice.val slot))) ∧
          (∀ s slot, s < slice.val → slot < active_tri.val →
            matResAt p.1 (matIdx s slot) = matResAt residual (matIdx s slot)) ⦄ := by
  unfold hom_poly.kernel.hom_mat_init_residual_loop0_loop0
  have hlent : target.val.length = 612 := by have := target.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, slot) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      active_tri.val - slot.val)
    (inv := fun ((cur, st, slot) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      slot.val ≤ active_tri.val ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        status = hom_poly.kernel.HomStatus.Ok ∧
        (∀ sl < slot.val,
          i320Val (matResAt cur (matIdx slice.val sl)) =
            i256Val scale * i256Val (matTargetAt target (matIdx slice.val sl))) ∧
        (∀ s sl, s < slice.val → sl < active_tri.val →
          matResAt cur (matIdx s sl) = matResAt residual (matIdx s sl))))
    (post := fun (p : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus) =>
      p.2 = hom_poly.kernel.HomStatus.Ok →
        status = hom_poly.kernel.HomStatus.Ok ∧
        (∀ slot < active_tri.val,
          i320Val (matResAt p.1 (matIdx slice.val slot)) =
            i256Val scale * i256Val (matTargetAt target (matIdx slice.val slot))) ∧
        (∀ s slot, s < slice.val → slot < active_tri.val →
          matResAt p.1 (matIdx s slot) = matResAt residual (matIdx s slot)))
    _ (residual, status, 0#usize) ?_ ?_
  · rintro ⟨cur, st, slot⟩ ⟨hslot_le, hinv⟩
    unfold hom_poly.kernel.hom_mat_init_residual_loop0_loop0.body
    dsimp only
    have hlenc : cur.val.length = 612 := by have := cur.property; scalar_tac
    by_cases hlt : slot < active_tri
    · rw [if_pos hlt]
      have hslot_lt : slot.val < active_tri.val := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨slot1, hslot1_call, hslot1_val⟩ := spec_imp_exists
        (usize_add_one_spec slot (by scalar_tac))
      by_cases hst : st = hom_poly.kernel.HomStatus.Ok
      · subst hst
        obtain ⟨hstatus_ok, hcur_row, hprev_rows⟩ := hinv rfl
        rw [homStatus_eq_ok_spec, bind_tc_ok]
        simp only [isHomOk, ↓reduceIte]
        rw [hom_mat_tri_eq, bind_tc_ok]
        obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists
          (Usize.mul_spec (x := slice) (y := 36#usize) (by scalar_tac))
        rw [hi1_call, bind_tc_ok]
        have h36 : (36#usize).val = 36 := rfl
        rw [h36] at hi1_val
        obtain ⟨idx, hidx_call, hidx_val⟩ := spec_imp_exists
          (Usize.add_spec (x := i1) (y := slot) (by scalar_tac))
        rw [hidx_call, bind_tc_ok]
        have hidx_eq : idx.val = matIdx slice.val slot.val := by
          unfold matIdx; omega
        have hidx_lt : idx.val < 612 := by
          rw [hidx_eq]; exact matIdx_lt_612 hs (by omega)
        rw [array_index_usize_eq target idx (by omega), bind_tc_ok]
        set tc := target.val[idx.val]'(by omega)
        have htc_eq : matTargetAt target (matIdx slice.val slot.val) = tc := by
          rw [← hidx_eq]; exact matTargetAt_eq_getElem target (by omega)
        obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (i320_from_product_spec scale tc)
        rw [ho_call, bind_tc_ok]
        cases o with
        | none =>
          dsimp only; rw [bind_tc_ok]
          change (do let slot1 ← slot + 1#usize; ok (cont (cur, hom_poly.kernel.HomStatus.WidthLimit, slot1))) ⦃ _ ⦄
          rw [hslot1_call, bind_tc_ok, WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
        | some v =>
          dsimp only
          obtain ⟨cur1, hupd_call, hupd_set⟩ := array_update_eq cur idx v (by omega)
          rw [hupd_call, bind_tc_ok, bind_tc_ok]
          change (do let slot1 ← slot + 1#usize; ok (cont (cur1, hom_poly.kernel.HomStatus.Ok, slot1))) ⦃ _ ⦄
          rw [hslot1_call, bind_tc_ok, WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, fun _ => ⟨hstatus_ok, ?_, ?_⟩⟩, by omega⟩
          · intro sl hsl
            by_cases hsl_eq : sl = slot.val
            · subst hsl_eq
              rw [← hidx_eq, matResAt_set_same cur cur1 (by omega) hupd_set, hidx_eq, htc_eq]
              exact ho_post.2
            · have hne : matIdx slice.val sl ≠ idx.val := by
                rw [hidx_eq]
                intro heq
                exact hsl_eq (matIdx_inj (by omega) (by omega) heq).2
              rw [matResAt_set_ne cur cur1 hne hupd_set]
              exact hcur_row sl (by omega)
          · intro s sl hs_lt hsl_lt
            have hne : matIdx s sl ≠ idx.val := by
              rw [hidx_eq]
              intro heq
              have := (matIdx_inj (by omega) (by omega) heq).1
              omega
            rw [matResAt_set_ne cur cur1 hne hupd_set]
            exact hprev_rows s sl hs_lt hsl_lt
      · rw [homStatus_eq_ok_spec, bind_tc_ok, isHomOk_eq_false hst]
        simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
        change (do let slot1 ← slot + 1#usize; ok (cont (cur, st, slot1))) ⦃ _ ⦄
        rw [hslot1_call, bind_tc_ok, WP.spec_ok]; dsimp only
        refine ⟨⟨by omega, fun h => absurd h hst⟩, by omega⟩
    · rw [if_neg hlt, WP.spec_ok]; dsimp only
      have hslot_eq : slot.val = active_tri.val := by
        have : ¬ slot.val < active_tri.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok
      simpa [hslot_eq] using hinv hok
  · exact ⟨by scalar_tac, fun hok => ⟨hok, fun _ h => by scalar_tac, fun _ _ _ _ => rfl⟩⟩

theorem hom_mat_init_residual_spec
    (dim degree : Usize) (hdim : dim.val ≤ 8) (hdeg : degree.val ≤ 16)
    (scale : hom_poly.kernel.I256)
    (target : Array hom_poly.kernel.I256 612#usize)
    (residual : Array hom_poly.kernel.I320 612#usize) :
    hom_poly.kernel.hom_mat_init_residual dim degree scale target residual ⦃ p =>
      p.1 = hom_poly.kernel.HomStatus.Ok →
        (∀ s ≤ degree.val, ∀ slot < dim.val * (dim.val + 1) / 2,
          i320Val (matResAt p.2 (matIdx s slot)) =
            i256Val scale * i256Val (matTargetAt target (matIdx s slot))) ∧
        (∀ (x : ℕ → ℝ) (u : ℝ),
          resQuadForm dim.val degree.val p.2 x u =
            (i256Val scale : ℝ) * matQuadForm dim.val degree.val target x u) ⦄ := by
  unfold hom_poly.kernel.hom_mat_init_residual
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists (usize_add_one_spec dim (by scalar_tac))
  rw [hi, bind_tc_ok]
  have hmul_le : dim.val * i.val ≤ 72 := by nlinarith
  obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists (Usize.mul_spec (x := dim) (y := i) (by scalar_tac))
  rw [hi1, bind_tc_ok]
  obtain ⟨active_tri, hat, hatv⟩ := spec_imp_exists
    (Usize.div_spec (x := i1) (y := 2#usize) (by decide))
  rw [hat, bind_tc_ok]
  have h2 : (2#usize).val = 2 := rfl
  have hat_eq : active_tri.val = dim.val * (dim.val + 1) / 2 := by rw [hatv, hi1v, hiv, h2]
  have hat_le : active_tri.val ≤ 36 := by rw [hat_eq]; exact tri_le_36 hdim
  unfold hom_poly.kernel.hom_mat_init_residual_loop0
  refine loop.spec_decr_nat
    (measure := fun ((_, _, slice) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      degree.val + 1 - slice.val)
    (inv := fun ((cur, st, slice) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      slice.val ≤ degree.val + 1 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        ∀ s < slice.val, ∀ slot < active_tri.val,
          i320Val (matResAt cur (matIdx s slot)) =
            i256Val scale * i256Val (matTargetAt target (matIdx s slot))))
    (post := fun (p : hom_poly.kernel.HomStatus × Array hom_poly.kernel.I320 612#usize) =>
      p.1 = hom_poly.kernel.HomStatus.Ok →
        (∀ s ≤ degree.val, ∀ slot < dim.val * (dim.val + 1) / 2,
          i320Val (matResAt p.2 (matIdx s slot)) =
            i256Val scale * i256Val (matTargetAt target (matIdx s slot))) ∧
        (∀ (x : ℕ → ℝ) (u : ℝ),
          resQuadForm dim.val degree.val p.2 x u =
            (i256Val scale : ℝ) * matQuadForm dim.val degree.val target x u))
    _ (residual, hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ?_
  · rintro ⟨cur, st, slice⟩ ⟨hslice_le, hinv⟩
    unfold hom_poly.kernel.hom_mat_init_residual_loop0.body
    dsimp only
    by_cases hle : slice <= degree
    · rw [if_pos hle]
      have hslice_deg : slice.val ≤ degree.val := (UScalar.le_equiv _ _).mp hle
      obtain ⟨⟨cur1, st1⟩, hinner_call, hinner_post⟩ := spec_imp_exists
        (hom_mat_init_residual_loop0_loop0_spec scale target cur active_tri hat_le st slice (by omega))
      dsimp only at hinner_post
      rw [hinner_call, bind_tc_ok]
      obtain ⟨slice1, hslice1_call, hslice1_val⟩ := spec_imp_exists
        (usize_add_one_spec slice (by scalar_tac))
      change (do let slice1 ← slice + 1#usize; ok (cont (cur1, st1, slice1))) ⦃ _ ⦄
      rw [hslice1_call, bind_tc_ok, WP.spec_ok]; dsimp only
      refine ⟨⟨by omega, fun hst1 => ?_⟩, by omega⟩
      obtain ⟨hst_ok, hcur_slice, hprev_slices⟩ := hinner_post hst1
      intro s hs_lt slot hsl_lt
      by_cases hseq : s = slice.val
      · subst hseq; exact hcur_slice slot hsl_lt
      · rw [hprev_slices s slot (by omega) hsl_lt]
        exact hinv hst_ok s (by omega) slot hsl_lt
    · rw [if_neg hle, WP.spec_ok]; dsimp only
      have hslice_eq : slice.val = degree.val + 1 := by
        have : ¬ slice.val ≤ degree.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok
      have hentries : ∀ s ≤ degree.val, ∀ slot < dim.val * (dim.val + 1) / 2,
          i320Val (matResAt cur (matIdx s slot)) =
            i256Val scale * i256Val (matTargetAt target (matIdx s slot)) := by
        intro s hs slot hsl
        rw [← hat_eq] at hsl
        exact hinv hok s (by omega) slot hsl
      refine ⟨hentries, fun x u => ?_⟩
      rw [resQuadForm_eq_sum_resSlotPolyEval]
      unfold matQuadForm matPolyEntryEval targetEntryVal resSlotPolyEval
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hsl : symSlot a b < dim.val * (dim.val + 1) / 2 :=
        symSlot_lt_tri (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
      have hpoly :
          ∑ s ∈ Finset.range (degree.val + 1),
              (i320Val (matResAt cur (matIdx s (symSlot a b))) : ℝ) * u ^ s * (1 - u) ^ (degree.val - s) =
          (i256Val scale : ℝ) *
            ∑ s ∈ Finset.range (degree.val + 1),
              (i256Val (matTargetAt target (matIdx s (symSlot a b))) : ℝ) *
                u ^ s * (1 - u) ^ (degree.val - s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_le : s ≤ degree.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [hentries s hs_le (symSlot a b) hsl]
        push_cast; ring
      rw [hpoly]; ring
  · exact ⟨by scalar_tac, fun _ _ h => by scalar_tac⟩

/-! ## 7. Exact Refinement of Factor Subtraction (`hom_mat_subtract_row`) -/

private theorem hom_mat_sub_elevated_entry_spec
    (deg : ℕ) (hdeg : deg ≤ 16)
    (residual : Array hom_poly.kernel.I320 612#usize)
    (base_slice elev : Usize) (hbe : base_slice.val + elev.val ≤ deg)
    (elev_row : Array U64 17#usize)
    (hpasc : ∀ e ≤ elev.val, u64At17 elev_row e = Nat.choose elev.val e)
    (slot : Usize) (hslot : slot.val < 36)
    (wp : hom_poly.kernel.I320) :
    hom_poly.kernel.hom_mat_sub_elevated_entry residual base_slice elev elev_row slot wp ⦃ p =>
      p.1 = hom_poly.kernel.HomStatus.Ok →
        ∀ (sl : ℕ), sl < 36 → ∀ (u : ℝ),
          resSlotPolyEval deg p.2 sl u =
            resSlotPolyEval deg residual sl u -
              if sl = slot.val then
                (i320Val wp : ℝ) * u ^ base_slice.val * (1 - u) ^ (deg - elev.val - base_slice.val)
              else 0 ⦄ := by
  unfold hom_poly.kernel.hom_mat_sub_elevated_entry hom_poly.kernel.hom_mat_sub_elevated_entry_loop
  have hlenp : elev_row.val.length = 17 := by have := elev_row.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, e) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      elev.val + 1 - e.val)
    (inv := fun ((cur, st, e) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      e.val ≤ elev.val + 1 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        ∀ s ≤ deg, ∀ sl < 36,
          i320Val (matResAt cur (matIdx s sl)) =
            i320Val (matResAt residual (matIdx s sl)) -
              if sl = slot.val ∧ base_slice.val ≤ s ∧ s < base_slice.val + e.val then
                i320Val wp * (Nat.choose elev.val (s - base_slice.val) : ℤ)
              else 0))
    (post := fun (p : hom_poly.kernel.HomStatus × Array hom_poly.kernel.I320 612#usize) =>
      p.1 = hom_poly.kernel.HomStatus.Ok →
        ∀ (sl : ℕ), sl < 36 → ∀ (u : ℝ),
          resSlotPolyEval deg p.2 sl u =
            resSlotPolyEval deg residual sl u -
              if sl = slot.val then
                (i320Val wp : ℝ) * u ^ base_slice.val * (1 - u) ^ (deg - elev.val - base_slice.val)
              else 0)
    _ (residual, hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ?_
  · rintro ⟨cur, st, e⟩ ⟨he_le, hinv⟩
    unfold hom_poly.kernel.hom_mat_sub_elevated_entry_loop.body
    dsimp only
    have hlenc : cur.val.length = 612 := by have := cur.property; scalar_tac
    by_cases hle : e <= elev
    · rw [if_pos hle]
      have he_elev : e.val ≤ elev.val := (UScalar.le_equiv _ _).mp hle
      obtain ⟨e1, he1_call, he1_val⟩ := spec_imp_exists (usize_add_one_spec e (by scalar_tac))
      cases st with
      | Ok =>
        dsimp only
        have hcur_inv := hinv rfl
        rw [array_index_usize_eq elev_row e (by omega), bind_tc_ok]
        set coeff := elev_row.val[e.val]'(by omega)
        have hcoeff_eq : coeff.val = Nat.choose elev.val e.val := by
          have h := hpasc e.val he_elev
          rw [u64At17_eq_getElem elev_row (by omega)] at h
          simpa [coeff] using h
        obtain ⟨si, hsi_call, hsi_val⟩ := spec_imp_exists
          (Usize.add_spec (x := base_slice) (y := e) (by scalar_tac))
        rw [hsi_call, bind_tc_ok, hom_mat_tri_eq, bind_tc_ok]
        obtain ⟨i2, hi2_call, hi2_val⟩ := spec_imp_exists
          (Usize.mul_spec (x := si) (y := 36#usize) (by scalar_tac))
        rw [hi2_call, bind_tc_ok]
        have h36 : (36#usize).val = 36 := rfl
        rw [h36] at hi2_val
        obtain ⟨dst, hdst_call, hdst_val⟩ := spec_imp_exists
          (Usize.add_spec (x := i2) (y := slot) (by scalar_tac))
        rw [hdst_call, bind_tc_ok]
        have hdst_eq : dst.val = matIdx (base_slice.val + e.val) slot.val := by
          unfold matIdx; omega
        have hdst_lt : dst.val < 612 := by
          rw [hdst_eq]; exact matIdx_lt_612 (by omega) hslot
        obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (i320_mul_u64_spec wp coeff)
        rw [ho_call, bind_tc_ok]
        cases o with
        | none =>
          dsimp only; rw [bind_tc_ok]
          change (do let e1 ← e + 1#usize; ok (cont (cur, hom_poly.kernel.HomStatus.WidthLimit, e1))) ⦃ _ ⦄
          rw [he1_call, bind_tc_ok, WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
        | some term =>
          dsimp only
          rw [array_index_usize_eq cur dst (by omega), bind_tc_ok]
          set cur_val := cur.val[dst.val]'(by omega)
          have hcur_val_eq : matResAt cur (matIdx (base_slice.val + e.val) slot.val) = cur_val := by
            rw [← hdst_eq]; exact matResAt_eq_getElem cur (by omega)
          obtain ⟨o1, ho1_call, ho1_post⟩ := spec_imp_exists (i320_sub_spec cur_val term)
          rw [ho1_call, bind_tc_ok]
          cases o1 with
          | none =>
            dsimp only; rw [bind_tc_ok]
            change (do let e1 ← e + 1#usize; ok (cont (cur, hom_poly.kernel.HomStatus.WidthLimit, e1))) ⦃ _ ⦄
            rw [he1_call, bind_tc_ok, WP.spec_ok]; dsimp only
            refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
          | some next =>
            dsimp only
            obtain ⟨cur1, hupd_call, hupd_set⟩ := array_update_eq cur dst next (by omega)
            rw [hupd_call, bind_tc_ok, bind_tc_ok]
            change (do let e1 ← e + 1#usize; ok (cont (cur1, hom_poly.kernel.HomStatus.Ok, e1))) ⦃ _ ⦄
            rw [he1_call, bind_tc_ok, WP.spec_ok]; dsimp only
            refine ⟨⟨by omega, fun _ s hs sl hsl => ?_⟩, by omega⟩
            by_cases hhit : sl = slot.val ∧ s = base_slice.val + e.val
            · rcases hhit with ⟨hsl_eq, hs_eq⟩
              subst hsl_eq; subst hs_eq
              rw [← hdst_eq, matResAt_set_same cur cur1 (by omega) hupd_set]
              have hprev := hcur_inv (base_slice.val + e.val) hs slot.val hsl
              have hcond_old : ¬ (slot.val = slot.val ∧ base_slice.val ≤ base_slice.val + e.val ∧
                  base_slice.val + e.val < base_slice.val + e.val) := by omega
              rw [if_neg hcond_old, sub_zero, hcur_val_eq] at hprev
              have hcond_new : slot.val = slot.val ∧ base_slice.val ≤ base_slice.val + e.val ∧
                  base_slice.val + e.val < base_slice.val + e1.val := by omega
              rw [if_pos hcond_new]
              have hsub_eq : base_slice.val + e.val - base_slice.val = e.val := by omega
              rw [hsub_eq, ho1_post, ho_post, hprev, hcoeff_eq, hdst_eq]
            · have hne : matIdx s sl ≠ dst.val := by
                rw [hdst_eq]
                intro heq
                have hp := matIdx_inj hsl hslot heq
                exact hhit ⟨hp.2, hp.1⟩
              rw [matResAt_set_ne cur cur1 hne hupd_set]
              have hprev := hcur_inv s hs sl hsl
              have hiff :
                  (sl = slot.val ∧ base_slice.val ≤ s ∧ s < base_slice.val + e1.val) ↔
                  (sl = slot.val ∧ base_slice.val ≤ s ∧ s < base_slice.val + e.val) := by
                constructor <;> intro hc <;> refine ⟨hc.1, hc.2.1, ?_⟩
                · by_contra hge
                  have hs_eq : s = base_slice.val + e.val := by omega
                  exact hhit ⟨hc.1, hs_eq⟩
                · omega
              simp only [hiff]
              exact hprev
      | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
        dsimp only; rw [bind_tc_ok]
        change (do let e1 ← e + 1#usize; ok (cont (cur, _, e1))) ⦃ _ ⦄
        rw [he1_call, bind_tc_ok, WP.spec_ok]; dsimp only
        refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
    · rw [if_neg hle, WP.spec_ok]; dsimp only
      have he_eq : e.val = elev.val + 1 := by
        have : ¬ e.val ≤ elev.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok sl hsl u
      have hent := hinv hok
      unfold resSlotPolyEval
      by_cases hsl_eq : sl = slot.val
      · subst hsl_eq
        rw [if_pos rfl]
        have hstep :
            ∑ s ∈ Finset.range (deg + 1),
                (i320Val (matResAt cur (matIdx s slot.val)) : ℝ) * u ^ s * (1 - u) ^ (deg - s) =
            (∑ s ∈ Finset.range (deg + 1),
                (i320Val (matResAt residual (matIdx s slot.val)) : ℝ) * u ^ s * (1 - u) ^ (deg - s)) -
            ∑ s ∈ Finset.range (deg + 1),
                (if base_slice.val ≤ s ∧ s ≤ base_slice.val + elev.val then
                  (i320Val wp : ℝ) * (Nat.choose elev.val (s - base_slice.val) : ℝ) *
                    u ^ s * (1 - u) ^ (deg - s)
                else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs_le : s ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rw [hent s hs_le slot.val hsl]
          by_cases hrange : base_slice.val ≤ s ∧ s ≤ base_slice.val + elev.val
          · have hc : slot.val = slot.val ∧ base_slice.val ≤ s ∧ s < base_slice.val + e.val := by
              omega
            rw [if_pos hc, if_pos hrange]
            push_cast; ring
          · have hc : ¬ (slot.val = slot.val ∧ base_slice.val ≤ s ∧ s < base_slice.val + e.val) := by
              omega
            rw [if_neg hc, if_neg hrange, sub_zero, sub_zero]
        rw [hstep]
        congr 1
        have hreindex :
            ∑ s ∈ Finset.range (deg + 1),
                (if base_slice.val ≤ s ∧ s ≤ base_slice.val + elev.val then
                  (i320Val wp : ℝ) * (Nat.choose elev.val (s - base_slice.val) : ℝ) *
                    u ^ s * (1 - u) ^ (deg - s)
                else 0) =
            ∑ ev ∈ Finset.range (elev.val + 1),
                (i320Val wp : ℝ) * (Nat.choose elev.val ev : ℝ) *
                  u ^ (base_slice.val + ev) * (1 - u) ^ (deg - (base_slice.val + ev)) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_nbij (fun s => s - base_slice.val) ?_ ?_ ?_ ?_
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
            omega
          · intro s1 hs1 s2 hs2 heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs1 hs2
            dsimp only at heq
            omega
          · intro ev hev
            simp only [Finset.mem_coe, Finset.mem_range] at hev
            refine ⟨base_slice.val + ev, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
            omega
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_range] at hs
            have hs_add : base_slice.val + (s - base_slice.val) = s := by omega
            rw [hs_add]
        rw [hreindex]
        calc
          ∑ ev ∈ Finset.range (elev.val + 1),
              (i320Val wp : ℝ) * (Nat.choose elev.val ev : ℝ) *
                u ^ (base_slice.val + ev) * (1 - u) ^ (deg - (base_slice.val + ev))
            = (i320Val wp : ℝ) *
                ∑ ev ∈ Finset.range (elev.val + 1),
                  (Nat.choose elev.val ev : ℝ) *
                    u ^ (base_slice.val + ev) * (1 - u) ^ (deg - (base_slice.val + ev)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ev _ => ?_; ring
          _ = (i320Val wp : ℝ) * (u ^ base_slice.val * (1 - u) ^ (deg - elev.val - base_slice.val)) := by
              rw [hom_degree_elevation_sum_eq deg base_slice.val elev.val hbe u]
          _ = (i320Val wp : ℝ) * u ^ base_slice.val * (1 - u) ^ (deg - elev.val - base_slice.val) := by
              ring
      · rw [if_neg hsl_eq, sub_zero]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_le : s ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [hent s hs_le sl hsl, if_neg (fun h => hsl_eq h.1), sub_zero]
  · refine ⟨by scalar_tac, fun _ s _ sl _ => ?_⟩
    have hc : ¬ (sl = slot.val ∧ base_slice.val ≤ s ∧ s < base_slice.val + (0#usize).val) := by
      scalar_tac
    rw [if_neg hc, sub_zero]

private theorem hom_mat_sub_row_pair_loop0_loop0_spec
    (dim deg : ℕ) (hdim : dim ≤ 8) (hdeg : deg ≤ 16)
    (elev : Usize) (elev_row : Array U64 17#usize)
    (hpasc : ∀ e ≤ elev.val, u64At17 elev_row e = Nat.choose elev.val e)
    (weight : hom_poly.kernel.I256) (coeffs : Array hom_poly.kernel.I256 72#usize)
    (ri rt base_slice b : Usize)
    (hri : ri.val ≤ 8) (hrt : rt.val ≤ 8) (hb : b.val < dim)
    (hbe : base_slice.val + elev.val ≤ deg)
    (residual : Array hom_poly.kernel.I320 612#usize)
    (status : hom_poly.kernel.HomStatus) :
    hom_poly.kernel.hom_mat_sub_row_pair_loop0_loop0 elev elev_row weight coeffs ri rt
      residual base_slice status b 0#usize ⦃ p =>
        p.2 = hom_poly.kernel.HomStatus.Ok →
          status = hom_poly.kernel.HomStatus.Ok ∧
          ∀ (a' b' : ℕ), a' ≤ b' → b' < dim → ∀ (u : ℝ),
            resSlotPolyEval deg p.1 (upperSlot a' b') u =
              resSlotPolyEval deg residual (upperSlot a' b') u -
                if b' = b.val then
                  (i256Val weight : ℝ) *
                    (i256Val (matRowCoeffAt coeffs (rowIdx ri.val a')) : ℝ) *
                    (i256Val (matRowCoeffAt coeffs (rowIdx rt.val b')) : ℝ) *
                    u ^ base_slice.val * (1 - u) ^ (deg - elev.val - base_slice.val)
                else 0 ⦄ := by
  unfold hom_poly.kernel.hom_mat_sub_row_pair_loop0_loop0
  have hlen : coeffs.val.length = 72 := by have := coeffs.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, a1) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      b.val + 1 - a1.val)
    (inv := fun ((cur, st, a1) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      a1.val ≤ b.val + 1 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        status = hom_poly.kernel.HomStatus.Ok ∧
        ∀ (a' b' : ℕ), a' ≤ b' → b' < dim → ∀ (u : ℝ),
          resSlotPolyEval deg cur (upperSlot a' b') u =
            resSlotPolyEval deg residual (upperSlot a' b') u -
              if b' = b.val ∧ a' < a1.val then
                (i256Val weight : ℝ) *
                  (i256Val (matRowCoeffAt coeffs (rowIdx ri.val a')) : ℝ) *
                  (i256Val (matRowCoeffAt coeffs (rowIdx rt.val b')) : ℝ) *
                  u ^ base_slice.val * (1 - u) ^ (deg - elev.val - base_slice.val)
              else 0))
    (post := fun (p : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus) =>
      p.2 = hom_poly.kernel.HomStatus.Ok →
        status = hom_poly.kernel.HomStatus.Ok ∧
        ∀ (a' b' : ℕ), a' ≤ b' → b' < dim → ∀ (u : ℝ),
          resSlotPolyEval deg p.1 (upperSlot a' b') u =
            resSlotPolyEval deg residual (upperSlot a' b') u -
              if b' = b.val then
                (i256Val weight : ℝ) *
                  (i256Val (matRowCoeffAt coeffs (rowIdx ri.val a')) : ℝ) *
                  (i256Val (matRowCoeffAt coeffs (rowIdx rt.val b')) : ℝ) *
                  u ^ base_slice.val * (1 - u) ^ (deg - elev.val - base_slice.val)
              else 0)
    _ (residual, status, 0#usize) ?_ ?_
  · rintro ⟨cur, st, a1⟩ ⟨ha1_le, hinv⟩
    unfold hom_poly.kernel.hom_mat_sub_row_pair_loop0_loop0.body
    dsimp only
    by_cases hle : a1 <= b
    · rw [if_pos hle]
      have ha1_b : a1.val ≤ b.val := (UScalar.le_equiv _ _).mp hle
      obtain ⟨a2, ha2_call, ha2_val⟩ := spec_imp_exists (usize_add_one_spec a1 (by scalar_tac))
      cases st with
      | Ok =>
        dsimp only
        obtain ⟨hstatus_ok, hcur_inv⟩ := hinv rfl
        obtain ⟨i2, hi2_call, hi2_val⟩ := spec_imp_exists
          (hom_mat_row_index_spec ri a1 (by omega) (by omega))
        rw [hi2_call, bind_tc_ok]
        have hi2_lt : i2.val < 72 := by rw [hi2_val]; exact rowIdx_lt_72 hri (by omega)
        rw [array_index_usize_eq coeffs i2 (by omega), bind_tc_ok]
        set za := coeffs.val[i2.val]'(by omega)
        have hza_eq : matRowCoeffAt coeffs (rowIdx ri.val a1.val) = za := by
          rw [← hi2_val]; exact matRowCoeffAt_eq_getElem coeffs (by omega)
        obtain ⟨i3, hi3_call, hi3_val⟩ := spec_imp_exists
          (hom_mat_row_index_spec rt b (by omega) (by omega))
        rw [hi3_call, bind_tc_ok]
        have hi3_lt : i3.val < 72 := by rw [hi3_val]; exact rowIdx_lt_72 hrt (by omega)
        rw [array_index_usize_eq coeffs i3 (by omega), bind_tc_ok]
        set zb := coeffs.val[i3.val]'(by omega)
        have hzb_eq : matRowCoeffAt coeffs (rowIdx rt.val b.val) = zb := by
          rw [← hi3_val]; exact matRowCoeffAt_eq_getElem coeffs (by omega)
        obtain ⟨b1, hb1_call, hb1_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec za)
        rw [hb1_call, bind_tc_ok]
        cases b1 with
        | true =>
          rw [if_pos rfl, bind_tc_ok]
          change (do let a2 ← a1 + 1#usize; ok (cont (cur, hom_poly.kernel.HomStatus.Ok, a2))) ⦃ _ ⦄
          rw [ha2_call, bind_tc_ok, WP.spec_ok]; dsimp only
          have hza0 : i256Val za = 0 := by
            unfold i256Val; rw [hb1_iff.mp rfl]; cases za.negative <;> simp
          refine ⟨⟨by omega, fun _ => ⟨hstatus_ok, fun a' b' hab' hb' u => ?_⟩⟩, by omega⟩
          rw [hcur_inv a' b' hab' hb' u]
          by_cases hhit : b' = b.val ∧ a' = a1.val
          · rcases hhit with ⟨hb_eq, ha_eq⟩
            subst hb_eq; subst ha_eq
            rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩, hza_eq, hza0]
            simp
          · have hiff : (b' = b.val ∧ a' < a2.val) ↔ (b' = b.val ∧ a' < a1.val) := by
              constructor <;> intro hc
              · refine ⟨hc.1, ?_⟩
                by_contra hge
                exact hhit ⟨hc.1, by omega⟩
              · exact ⟨hc.1, by omega⟩
            simp only [hiff]
        | false =>
          rw [if_neg (by decide)]
          obtain ⟨b2, hb2_call, hb2_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec zb)
          rw [hb2_call, bind_tc_ok]
          cases b2 with
          | true =>
            rw [if_pos rfl, bind_tc_ok]
            change (do let a2 ← a1 + 1#usize; ok (cont (cur, hom_poly.kernel.HomStatus.Ok, a2))) ⦃ _ ⦄
            rw [ha2_call, bind_tc_ok, WP.spec_ok]; dsimp only
            have hzb0 : i256Val zb = 0 := by
              unfold i256Val; rw [hb2_iff.mp rfl]; cases zb.negative <;> simp
            refine ⟨⟨by omega, fun _ => ⟨hstatus_ok, fun a' b' hab' hb' u => ?_⟩⟩, by omega⟩
            rw [hcur_inv a' b' hab' hb' u]
            by_cases hhit : b' = b.val ∧ a' = a1.val
            · rcases hhit with ⟨hb_eq, ha_eq⟩
              subst hb_eq; subst ha_eq
              rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩, hzb_eq, hzb0]
              simp
            · have hiff : (b' = b.val ∧ a' < a2.val) ↔ (b' = b.val ∧ a' < a1.val) := by
                constructor <;> intro hc
                · refine ⟨hc.1, ?_⟩
                  by_contra hge
                  exact hhit ⟨hc.1, by omega⟩
                · exact ⟨hc.1, by omega⟩
              simp only [hiff]
          | false =>
            rw [if_neg (by decide)]
            obtain ⟨op, hop_call, hop_post⟩ := spec_imp_exists (i320_from_product_spec za zb)
            rw [hop_call, bind_tc_ok]
            cases op with
            | none =>
              dsimp only; rw [bind_tc_ok]
              change (do let a2 ← a1 + 1#usize; ok (cont (cur, hom_poly.kernel.HomStatus.WidthLimit, a2))) ⦃ _ ⦄
              rw [ha2_call, bind_tc_ok, WP.spec_ok]; dsimp only
              refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
            | some prod =>
              dsimp only
              obtain ⟨owp, howp_call, howp_post⟩ := spec_imp_exists (i320_mul_i256_spec prod weight)
              rw [howp_call, bind_tc_ok]
              cases owp with
              | none =>
                dsimp only; rw [bind_tc_ok]
                change (do let a2 ← a1 + 1#usize; ok (cont (cur, hom_poly.kernel.HomStatus.WidthLimit, a2))) ⦃ _ ⦄
                rw [ha2_call, bind_tc_ok, WP.spec_ok]; dsimp only
                refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
              | some wp =>
                dsimp only
                obtain ⟨sl, hsl_call, hsl_val⟩ := spec_imp_exists
                  (hom_mat_upper_slot_spec a1 b (by omega) (by omega))
                rw [hsl_call, bind_tc_ok]
                have hsl_lt : sl.val < 36 := by
                  rw [hsl_val]
                  exact lt_of_lt_of_le (upperSlot_lt_tri ha1_b hb) (tri_le_36 hdim)
                obtain ⟨⟨s_res, cur2⟩, hsub_call, hsub_post⟩ := spec_imp_exists
                  (hom_mat_sub_elevated_entry_spec deg hdeg cur base_slice elev hbe elev_row hpasc sl hsl_lt wp)
                dsimp only at hsub_post
                rw [hsub_call, bind_tc_ok]
                change (do
                  let (residual1, status1) ← ok (cur2, s_res)
                  let a2 ← a1 + 1#usize
                  ok (cont (residual1, status1, a2))) ⦃ _ ⦄
                rw [bind_tc_ok]
                change (do let a2 ← a1 + 1#usize; ok (cont (cur2, s_res, a2))) ⦃ _ ⦄
                rw [ha2_call, bind_tc_ok, WP.spec_ok]; dsimp only
                refine ⟨⟨by omega, fun hs_ok => ⟨hstatus_ok, fun a' b' hab' hb' u => ?_⟩⟩, by omega⟩
                have hsl'_lt : upperSlot a' b' < 36 :=
                  lt_of_lt_of_le (upperSlot_lt_tri hab' hb') (tri_le_36 hdim)
                rw [hsub_post hs_ok (upperSlot a' b') hsl'_lt u, hcur_inv a' b' hab' hb' u]
                by_cases hhit : b' = b.val ∧ a' = a1.val
                · rcases hhit with ⟨hb_eq, ha_eq⟩
                  subst hb_eq; subst ha_eq
                  rw [if_pos hsl_val.symm, if_neg (by omega), if_pos ⟨rfl, by omega⟩]
                  rw [hza_eq, hzb_eq, howp_post.2, hop_post.2]
                  push_cast; ring
                · have hne_sl : upperSlot a' b' ≠ sl.val := by
                    rw [hsl_val]
                    intro heq
                    have hinj := upperSlot_inj hab' ha1_b heq
                    exact hhit ⟨hinj.2, hinj.1⟩
                  rw [if_neg hne_sl, sub_zero]
                  have hiff : (b' = b.val ∧ a' < a2.val) ↔ (b' = b.val ∧ a' < a1.val) := by
                    constructor <;> intro hc
                    · refine ⟨hc.1, ?_⟩
                      by_contra hge
                      exact hhit ⟨hc.1, by omega⟩
                    · exact ⟨hc.1, by omega⟩
                  simp only [hiff]
      | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
        dsimp only; rw [bind_tc_ok]
        change (do let a2 ← a1 + 1#usize; ok (cont (cur, _, a2))) ⦃ _ ⦄
        rw [ha2_call, bind_tc_ok, WP.spec_ok]; dsimp only
        refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
    · rw [if_neg hle, WP.spec_ok]; dsimp only
      have ha1_eq : a1.val = b.val + 1 := by
        have : ¬ a1.val ≤ b.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok
      obtain ⟨hstatus_ok, hcur_inv⟩ := hinv hok
      refine ⟨hstatus_ok, fun a' b' hab' hb' u => ?_⟩
      rw [hcur_inv a' b' hab' hb' u]
      have hiff : (b' = b.val ∧ a' < a1.val) ↔ b' = b.val := by
        constructor
        · exact fun h => h.1
        · intro hb'; exact ⟨hb', by omega⟩
      simp only [hiff]
  · refine ⟨by scalar_tac, fun hok => ⟨hok, fun a' b' _ _ u => ?_⟩⟩
    have hc : ¬ (b' = b.val ∧ a' < (0#usize).val) := by scalar_tac
    rw [if_neg hc, sub_zero]

private theorem hom_mat_sub_row_pair_spec
    (dim : Usize) (deg : ℕ) (hdim : dim.val ≤ 8) (hdeg : deg ≤ 16)
    (elev : Usize) (elev_row : Array U64 17#usize)
    (hpasc : ∀ e ≤ elev.val, u64At17 elev_row e = Nat.choose elev.val e)
    (row : hom_poly.kernel.HomMatrixFactorRow) (hvalid : ValidFactorRow deg row)
    (helev_eq : elev.val = deg - (2 * row.degree.val + row.u_pow.val + row.one_minus_u_pow.val))
    (ri rt : Usize) (hri : ri.val ≤ row.degree.val) (hrt : rt.val ≤ row.degree.val)
    (residual : Array hom_poly.kernel.I320 612#usize) :
    hom_poly.kernel.hom_mat_sub_row_pair dim elev elev_row row ri rt residual ⦃ p =>
      p.1 = hom_poly.kernel.HomStatus.Ok →
        ∀ (a' b' : ℕ), a' ≤ b' → b' < dim.val → ∀ (u : ℝ),
          resSlotPolyEval deg p.2 (upperSlot a' b') u =
            resSlotPolyEval deg residual (upperSlot a' b') u -
              (i256Val row.weight : ℝ) *
                u ^ row.u_pow.val * (1 - u) ^ row.one_minus_u_pow.val *
                ((rowEntryVal row ri.val a' : ℝ) * u ^ ri.val * (1 - u) ^ (row.degree.val - ri.val)) *
                ((rowEntryVal row rt.val b' : ℝ) * u ^ rt.val * (1 - u) ^ (row.degree.val - rt.val)) ⦄ := by
  unfold hom_poly.kernel.hom_mat_sub_row_pair
  have hrow_deg : row.degree.val ≤ 8 := hvalid.2.2.1
  have hu_le : row.u_pow.val ≤ 1 := hvalid.1
  have hom_le : row.one_minus_u_pow.val ≤ 1 := hvalid.2.1
  have hsum_le : 2 * row.degree.val + row.u_pow.val + row.one_minus_u_pow.val ≤ deg := hvalid.2.2.2.1
  obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists
    (Usize.add_spec (x := ri) (y := rt) (by scalar_tac))
  rw [hi1_call, bind_tc_ok]
  obtain ⟨base_slice, hbs_call, hbs_val⟩ := spec_imp_exists
    (Usize.add_spec (x := i1) (y := row.u_pow) (by scalar_tac))
  rw [hbs_call, bind_tc_ok]
  have hbs_eq : base_slice.val = ri.val + rt.val + row.u_pow.val := by omega
  have hbe : base_slice.val + elev.val ≤ deg := by omega
  unfold hom_poly.kernel.hom_mat_sub_row_pair_loop0
  refine loop.spec_decr_nat
    (measure := fun ((_, _, b) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      dim.val - b.val)
    (inv := fun ((cur, st, b) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      b.val ≤ dim.val ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        ∀ (a' b' : ℕ), a' ≤ b' → b' < dim.val → ∀ (u : ℝ),
          resSlotPolyEval deg cur (upperSlot a' b') u =
            resSlotPolyEval deg residual (upperSlot a' b') u -
              if b' < b.val then
                (i256Val row.weight : ℝ) *
                  (rowEntryVal row ri.val a' : ℝ) * (rowEntryVal row rt.val b' : ℝ) *
                  u ^ base_slice.val * (1 - u) ^ (deg - elev.val - base_slice.val)
              else 0))
    (post := fun (p : hom_poly.kernel.HomStatus × Array hom_poly.kernel.I320 612#usize) =>
      p.1 = hom_poly.kernel.HomStatus.Ok →
        ∀ (a' b' : ℕ), a' ≤ b' → b' < dim.val → ∀ (u : ℝ),
          resSlotPolyEval deg p.2 (upperSlot a' b') u =
            resSlotPolyEval deg residual (upperSlot a' b') u -
              (i256Val row.weight : ℝ) *
                u ^ row.u_pow.val * (1 - u) ^ row.one_minus_u_pow.val *
                ((rowEntryVal row ri.val a' : ℝ) * u ^ ri.val * (1 - u) ^ (row.degree.val - ri.val)) *
                ((rowEntryVal row rt.val b' : ℝ) * u ^ rt.val * (1 - u) ^ (row.degree.val - rt.val)))
    _ (residual, hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ?_
  · rintro ⟨cur, st, b⟩ ⟨hb_le, hinv⟩
    unfold hom_poly.kernel.hom_mat_sub_row_pair_loop0.body
    dsimp only
    by_cases hlt : b < dim
    · rw [if_pos hlt]
      have hb_dim : b.val < dim.val := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨⟨cur1, st1⟩, hinner_call, hinner_post⟩ := spec_imp_exists
        (hom_mat_sub_row_pair_loop0_loop0_spec dim.val deg hdim hdeg elev elev_row hpasc
          row.weight row.coeffs ri rt base_slice b (by omega) (by omega) hb_dim hbe cur st)
      dsimp only at hinner_post
      rw [hinner_call, bind_tc_ok]
      obtain ⟨b1, hb1_call, hb1_val⟩ := spec_imp_exists (usize_add_one_spec b (by scalar_tac))
      change (do let b1 ← b + 1#usize; ok (cont (cur1, st1, b1))) ⦃ _ ⦄
      rw [hb1_call, bind_tc_ok, WP.spec_ok]; dsimp only
      refine ⟨⟨by omega, fun hst1 a' b' hab' hb' u => ?_⟩, by omega⟩
      obtain ⟨hst_ok, hrow_upd⟩ := hinner_post hst1
      rw [hrow_upd a' b' hab' hb' u, hinv hst_ok a' b' hab' hb' u]
      unfold rowEntryVal
      by_cases hb_eq : b' = b.val
      · subst hb_eq
        rw [if_pos rfl, if_neg (by omega), if_pos (by omega), sub_zero]
      · rw [if_neg hb_eq, sub_zero]
        have hiff : b' < b1.val ↔ b' < b.val := by omega
        simp only [hiff]
    · rw [if_neg hlt, WP.spec_ok]; dsimp only
      have hb_eq : b.val = dim.val := by
        have : ¬ b.val < dim.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok a' b' hab' hb' u
      rw [hinv hok a' b' hab' hb' u, if_pos (by omega)]
      congr 1
      have hexp_u : base_slice.val = row.u_pow.val + (ri.val + rt.val) := by omega
      have hexp_om : deg - elev.val - base_slice.val =
          row.one_minus_u_pow.val + ((row.degree.val - ri.val) + (row.degree.val - rt.val)) := by
        omega
      rw [hexp_om, hexp_u, pow_add, pow_add, pow_add, pow_add]
      ring
  · refine ⟨by scalar_tac, fun _ a' b' _ _ u => ?_⟩
    have hc : ¬ b' < (0#usize).val := by scalar_tac
    rw [if_neg hc, sub_zero]

private theorem hom_mat_subtract_row_loop0_loop0_spec
    (dim : Usize) (deg : ℕ) (hdim : dim.val ≤ 8) (hdeg : deg ≤ 16)
    (row : hom_poly.kernel.HomMatrixFactorRow) (hvalid : ValidFactorRow deg row)
    (elev : Usize) (elev_row : Array U64 17#usize)
    (hpasc : ∀ e ≤ elev.val, u64At17 elev_row e = Nat.choose elev.val e)
    (helev_eq : elev.val = deg - (2 * row.degree.val + row.u_pow.val + row.one_minus_u_pow.val))
    (ri : Usize) (hri : ri.val ≤ row.degree.val)
    (residual : Array hom_poly.kernel.I320 612#usize)
    (status : hom_poly.kernel.HomStatus) :
    hom_poly.kernel.hom_mat_subtract_row_loop0_loop0 dim row.degree row.u_pow row.one_minus_u_pow
      row.weight row.coeffs residual elev elev_row status ri 0#usize ⦃ p =>
        p.2 = hom_poly.kernel.HomStatus.Ok →
          status = hom_poly.kernel.HomStatus.Ok ∧
          ∀ (a' b' : ℕ), a' ≤ b' → b' < dim.val → ∀ (u : ℝ),
            resSlotPolyEval deg p.1 (upperSlot a' b') u =
              resSlotPolyEval deg residual (upperSlot a' b') u -
                (i256Val row.weight : ℝ) *
                  u ^ row.u_pow.val * (1 - u) ^ row.one_minus_u_pow.val *
                  ((rowEntryVal row ri.val a' : ℝ) * u ^ ri.val * (1 - u) ^ (row.degree.val - ri.val)) *
                  rowPolyEval row b' u ⦄ := by
  unfold hom_poly.kernel.hom_mat_subtract_row_loop0_loop0
  have hrow_deg : row.degree.val ≤ 8 := hvalid.2.2.1
  refine loop.spec_decr_nat
    (measure := fun ((_, _, rt) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      row.degree.val + 1 - rt.val)
    (inv := fun ((cur, st, rt) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      rt.val ≤ row.degree.val + 1 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        status = hom_poly.kernel.HomStatus.Ok ∧
        ∀ (a' b' : ℕ), a' ≤ b' → b' < dim.val → ∀ (u : ℝ),
          resSlotPolyEval deg cur (upperSlot a' b') u =
            resSlotPolyEval deg residual (upperSlot a' b') u -
              (i256Val row.weight : ℝ) *
                u ^ row.u_pow.val * (1 - u) ^ row.one_minus_u_pow.val *
                ((rowEntryVal row ri.val a' : ℝ) * u ^ ri.val * (1 - u) ^ (row.degree.val - ri.val)) *
                (∑ t ∈ Finset.range rt.val,
                  (rowEntryVal row t b' : ℝ) * u ^ t * (1 - u) ^ (row.degree.val - t))))
    (post := fun (p : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus) =>
      p.2 = hom_poly.kernel.HomStatus.Ok →
        status = hom_poly.kernel.HomStatus.Ok ∧
        ∀ (a' b' : ℕ), a' ≤ b' → b' < dim.val → ∀ (u : ℝ),
          resSlotPolyEval deg p.1 (upperSlot a' b') u =
            resSlotPolyEval deg residual (upperSlot a' b') u -
              (i256Val row.weight : ℝ) *
                u ^ row.u_pow.val * (1 - u) ^ row.one_minus_u_pow.val *
                ((rowEntryVal row ri.val a' : ℝ) * u ^ ri.val * (1 - u) ^ (row.degree.val - ri.val)) *
                rowPolyEval row b' u)
    _ (residual, status, 0#usize) ?_ ?_
  · rintro ⟨cur, st, rt⟩ ⟨hrt_le, hinv⟩
    unfold hom_poly.kernel.hom_mat_subtract_row_loop0_loop0.body
    dsimp only
    by_cases hle : rt <= row.degree
    · rw [if_pos hle]
      have hrt_deg : rt.val ≤ row.degree.val := (UScalar.le_equiv _ _).mp hle
      obtain ⟨rt1, hrt1_call, hrt1_val⟩ := spec_imp_exists (usize_add_one_spec rt (by scalar_tac))
      cases st with
      | Ok =>
        dsimp only
        obtain ⟨hstatus_ok, hcur_inv⟩ := hinv rfl
        have hrec_eq :
            ({ degree := row.degree, u_pow := row.u_pow, one_minus_u_pow := row.one_minus_u_pow,
               weight := row.weight, coeffs := row.coeffs } : hom_poly.kernel.HomMatrixFactorRow) = row := by
          cases row; rfl
        obtain ⟨⟨s_res, cur2⟩, hpair_call, hpair_post⟩ := spec_imp_exists
          (hom_mat_sub_row_pair_spec dim deg hdim hdeg elev elev_row hpasc row hvalid helev_eq
            ri rt hri hrt_deg cur)
        dsimp only at hpair_post
        rw [hrec_eq, hpair_call, bind_tc_ok]
        change (do
          let (residual1, status1) ← ok (cur2, s_res)
          let t1 ← rt + 1#usize
          ok (cont (residual1, status1, t1))) ⦃ _ ⦄
        rw [bind_tc_ok]
        change (do let t1 ← rt + 1#usize; ok (cont (cur2, s_res, t1))) ⦃ _ ⦄
        rw [hrt1_call, bind_tc_ok, WP.spec_ok]; dsimp only
        refine ⟨⟨by omega, fun hs_ok => ⟨hstatus_ok, fun a' b' hab' hb' u => ?_⟩⟩, by omega⟩
        rw [hpair_post hs_ok a' b' hab' hb' u, hcur_inv a' b' hab' hb' u, hrt1_val, Finset.sum_range_succ]
        ring
      | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
        dsimp only; rw [bind_tc_ok]
        change (do let t1 ← rt + 1#usize; ok (cont (cur, _, t1))) ⦃ _ ⦄
        rw [hrt1_call, bind_tc_ok, WP.spec_ok]; dsimp only
        refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
    · rw [if_neg hle, WP.spec_ok]; dsimp only
      have hrt_eq : rt.val = row.degree.val + 1 := by
        have : ¬ rt.val ≤ row.degree.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok
      obtain ⟨hstatus_ok, hcur_inv⟩ := hinv hok
      refine ⟨hstatus_ok, fun a' b' hab' hb' u => ?_⟩
      unfold rowPolyEval
      simpa [hrt_eq] using hcur_inv a' b' hab' hb' u
  · refine ⟨by scalar_tac, fun hok => ⟨hok, fun a' b' _ _ u => ?_⟩⟩
    have h0 : (0#usize).val = 0 := rfl
    simp [h0]

theorem hom_mat_subtract_row_spec
    (dim degree : Usize) (hdim : dim.val ≤ 8) (hdeg : degree.val ≤ 16)
    (row : hom_poly.kernel.HomMatrixFactorRow) (hvalid : ValidFactorRow degree.val row)
    (residual : Array hom_poly.kernel.I320 612#usize) :
    hom_poly.kernel.hom_mat_subtract_row dim degree row residual ⦃ p =>
      p.1 = hom_poly.kernel.HomStatus.Ok →
        ∀ (x : ℕ → ℝ) (u : ℝ),
          resQuadForm dim.val degree.val p.2 x u =
            resQuadForm dim.val degree.val residual x u - rowQuadForm dim.val row x u ⦄ := by
  unfold hom_poly.kernel.hom_mat_subtract_row
  have hrow_deg : row.degree.val ≤ 8 := hvalid.2.2.1
  have hu_le : row.u_pow.val ≤ 1 := hvalid.1
  have hom_le : row.one_minus_u_pow.val ≤ 1 := hvalid.2.1
  have hsum_le : 2 * row.degree.val + row.u_pow.val + row.one_minus_u_pow.val ≤ degree.val :=
    hvalid.2.2.2.1
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := row.degree) (by scalar_tac))
  rw [hi, bind_tc_ok]
  have h2 : (2#usize).val = 2 := rfl
  rw [h2] at hiv
  obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists
    (Usize.add_spec (x := i) (y := row.u_pow) (by scalar_tac))
  rw [hi1, bind_tc_ok]
  obtain ⟨i2, hi2, hi2v⟩ := spec_imp_exists
    (Usize.add_spec (x := i1) (y := row.one_minus_u_pow) (by scalar_tac))
  rw [hi2, bind_tc_ok]
  obtain ⟨elev, helev_call, helev_val⟩ := spec_imp_exists
    (Usize.sub_spec (x := degree) (y := i2) (by omega))
  rw [helev_call, bind_tc_ok]
  have helev_eq : elev.val = degree.val - (2 * row.degree.val + row.u_pow.val + row.one_minus_u_pow.val) := by
    omega
  obtain ⟨elev_row, hpasc_call, hpasc⟩ := spec_imp_exists
    (hom_pascal_row_16_spec elev (by omega))
  rw [hpasc_call, bind_tc_ok]
  unfold hom_poly.kernel.hom_mat_subtract_row_loop0
  refine loop.spec_decr_nat
    (measure := fun ((_, _, ri) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      row.degree.val + 1 - ri.val)
    (inv := fun ((cur, st, ri) : Array hom_poly.kernel.I320 612#usize × hom_poly.kernel.HomStatus × Usize) =>
      ri.val ≤ row.degree.val + 1 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        ∀ (a' b' : ℕ), a' ≤ b' → b' < dim.val → ∀ (u : ℝ),
          resSlotPolyEval degree.val cur (upperSlot a' b') u =
            resSlotPolyEval degree.val residual (upperSlot a' b') u -
              (i256Val row.weight : ℝ) *
                u ^ row.u_pow.val * (1 - u) ^ row.one_minus_u_pow.val *
                (∑ k ∈ Finset.range ri.val,
                  (rowEntryVal row k a' : ℝ) * u ^ k * (1 - u) ^ (row.degree.val - k)) *
                rowPolyEval row b' u))
    (post := fun (p : hom_poly.kernel.HomStatus × Array hom_poly.kernel.I320 612#usize) =>
      p.1 = hom_poly.kernel.HomStatus.Ok →
        ∀ (x : ℕ → ℝ) (u : ℝ),
          resQuadForm dim.val degree.val p.2 x u =
            resQuadForm dim.val degree.val residual x u - rowQuadForm dim.val row x u)
    _ (residual, hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ?_
  · rintro ⟨cur, st, ri⟩ ⟨hri_le, hinv⟩
    unfold hom_poly.kernel.hom_mat_subtract_row_loop0.body
    dsimp only
    by_cases hle : ri <= row.degree
    · rw [if_pos hle]
      have hri_deg : ri.val ≤ row.degree.val := (UScalar.le_equiv _ _).mp hle
      obtain ⟨⟨cur1, st1⟩, hinner_call, hinner_post⟩ := spec_imp_exists
        (hom_mat_subtract_row_loop0_loop0_spec dim degree.val hdim hdeg row hvalid elev elev_row
          hpasc helev_eq ri hri_deg cur st)
      dsimp only at hinner_post
      rw [hinner_call, bind_tc_ok]
      obtain ⟨ri1, hri1_call, hri1_val⟩ := spec_imp_exists (usize_add_one_spec ri (by scalar_tac))
      change (do let i5 ← ri + 1#usize; ok (cont (cur1, st1, i5))) ⦃ _ ⦄
      rw [hri1_call, bind_tc_ok, WP.spec_ok]; dsimp only
      refine ⟨⟨by omega, fun hst1 a' b' hab' hb' u => ?_⟩, by omega⟩
      obtain ⟨hst_ok, hupd⟩ := hinner_post hst1
      rw [hupd a' b' hab' hb' u, hinv hst_ok a' b' hab' hb' u, hri1_val, Finset.sum_range_succ]
      ring
    · rw [if_neg hle, WP.spec_ok]; dsimp only
      have hri_eq : ri.val = row.degree.val + 1 := by
        have : ¬ ri.val ≤ row.degree.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok x u
      have hsym_entry :
          ∀ a < dim.val, ∀ b < dim.val,
            resSlotPolyEval degree.val cur (symSlot a b) u =
              resSlotPolyEval degree.val residual (symSlot a b) u -
                (i256Val row.weight : ℝ) *
                  u ^ row.u_pow.val * (1 - u) ^ row.one_minus_u_pow.val *
                  rowPolyEval row a u * rowPolyEval row b u := by
        intro a ha b hb
        by_cases hab : a ≤ b
        · rw [symSlot_of_le hab]
          have h := hinv hok a b hab hb u
          unfold rowPolyEval at h ⊢
          simpa [hri_eq] using h
        · have hba : b ≤ a := by omega
          rw [symSlot_comm a b, symSlot_of_le hba]
          have h := hinv hok b a hba ha u
          unfold rowPolyEval at h ⊢
          rw [hri_eq] at h
          rw [h]; ring
      rw [resQuadForm_eq_sum_resSlotPolyEval, resQuadForm_eq_sum_resSlotPolyEval]
      unfold rowQuadForm
      have hsq_expand :
          (∑ c ∈ Finset.range dim.val, x c * rowPolyEval row c u) ^ 2 =
            ∑ a ∈ Finset.range dim.val, ∑ b ∈ Finset.range dim.val,
              x a * x b * (rowPolyEval row a u * rowPolyEval row b u) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_; ring
      rw [hsq_expand, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [hsym_entry a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)]
      ring
  · refine ⟨by scalar_tac, fun _ a' b' _ _ u => ?_⟩
    have h0 : (0#usize).val = 0 := rfl
    simp [h0]

/-! ## 8. Exact Refinement of Slice Diagonal Dominance (`hom_mat_check_slice_dd`) -/

private theorem hom_mat_check_slice_dd_loop0_loop0_spec
    (dim slice a : Usize) (hdim : dim.val ≤ 8) (hs : slice.val ≤ 16) (ha : a.val < dim.val)
    (residual : Array hom_poly.kernel.I320 612#usize)
    (status : hom_poly.kernel.HomStatus) :
    hom_poly.kernel.hom_mat_check_slice_dd_loop0_loop0 36#usize dim slice residual status a
      (Array.repeat 5#usize 0#u64) 0#usize ⦃ p =>
        p.1 = hom_poly.kernel.HomStatus.Ok →
          status = hom_poly.kernel.HomStatus.Ok ∧
          (mag5Val p.2 : ℝ) =
            ∑ b ∈ (Finset.range dim.val).erase a.val, |(resEntryVal residual slice.val a.val b : ℝ)| ⦄ := by
  unfold hom_poly.kernel.hom_mat_check_slice_dd_loop0_loop0
  have hlen : residual.val.length = 612 := by have := residual.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, b) : hom_poly.kernel.HomStatus × Array U64 5#usize × Usize) =>
      dim.val - b.val)
    (inv := fun ((st, off_sum, b) : hom_poly.kernel.HomStatus × Array U64 5#usize × Usize) =>
      b.val ≤ dim.val ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        status = hom_poly.kernel.HomStatus.Ok ∧
        (mag5Val off_sum : ℝ) =
          ∑ k ∈ Finset.range b.val,
            if k = a.val then 0 else |(resEntryVal residual slice.val a.val k : ℝ)|))
    (post := fun (p : hom_poly.kernel.HomStatus × Array U64 5#usize) =>
      p.1 = hom_poly.kernel.HomStatus.Ok →
        status = hom_poly.kernel.HomStatus.Ok ∧
        (mag5Val p.2 : ℝ) =
          ∑ b ∈ (Finset.range dim.val).erase a.val, |(resEntryVal residual slice.val a.val b : ℝ)|)
    _ (status, Array.repeat 5#usize 0#u64, 0#usize) ?_ ?_
  · rintro ⟨st, off_sum, b⟩ ⟨hb_le, hinv⟩
    unfold hom_poly.kernel.hom_mat_check_slice_dd_loop0_loop0.body
    dsimp only
    by_cases hlt : b < dim
    · rw [if_pos hlt]
      have hb_dim : b.val < dim.val := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨b2, hb2_call, hb2_val⟩ := spec_imp_exists (usize_add_one_spec b (by scalar_tac))
      by_cases hst : st = hom_poly.kernel.HomStatus.Ok
      · subst hst
        obtain ⟨hstatus_ok, hoff_eq⟩ := hinv rfl
        rw [homStatus_eq_ok_spec, bind_tc_ok]
        simp only [isHomOk, ↓reduceIte]
        by_cases hne : b ≠ a
        · rw [if_pos (bne_iff_ne.mpr hne)]
          have hne_val : b.val ≠ a.val := fun h => hne (UScalar.eq_of_val_eq h)
          obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists
            (Usize.mul_spec (x := slice) (y := 36#usize) (by scalar_tac))
          rw [hi1_call, bind_tc_ok]
          have h36 : (36#usize).val = 36 := rfl
          rw [h36] at hi1_val
          obtain ⟨i2, hi2_call, hi2_val⟩ := spec_imp_exists
            (hom_mat_sym_slot_spec a b (by omega) (by omega))
          rw [hi2_call, bind_tc_ok]
          have hi2_lt : i2.val < 36 := by
            rw [hi2_val]
            exact lt_of_lt_of_le (symSlot_lt_tri ha hb_dim) (tri_le_36 hdim)
          obtain ⟨i3, hi3_call, hi3_val⟩ := spec_imp_exists
            (Usize.add_spec (x := i1) (y := i2) (by scalar_tac))
          rw [hi3_call, bind_tc_ok]
          have hi3_eq : i3.val = matIdx slice.val (symSlot a.val b.val) := by
            unfold matIdx; omega
          have hi3_lt : i3.val < 612 := by
            rw [hi3_eq]; exact matIdx_lt_612 hs (by rw [← hi2_val]; exact hi2_lt)
          rw [array_index_usize_eq residual i3 (by omega), bind_tc_ok]
          set entry := residual.val[i3.val]'(by omega)
          have hentry_eq : matResAt residual (matIdx slice.val (symSlot a.val b.val)) = entry := by
            rw [← hi3_eq]; exact matResAt_eq_getElem residual (by omega)
          obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (add_mag5_spec off_sum entry.limbs)
          rw [ho_call, bind_tc_ok]
          cases o with
          | none =>
            dsimp only; rw [bind_tc_ok]
            change (do let b2 ← b + 1#usize; ok (cont (hom_poly.kernel.HomStatus.WidthLimit, off_sum, b2))) ⦃ _ ⦄
            rw [hb2_call, bind_tc_ok, WP.spec_ok]; dsimp only
            refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
          | some next =>
            dsimp only; rw [bind_tc_ok]
            change (do let b2 ← b + 1#usize; ok (cont (hom_poly.kernel.HomStatus.Ok, next, b2))) ⦃ _ ⦄
            rw [hb2_call, bind_tc_ok, WP.spec_ok]; dsimp only
            refine ⟨⟨by omega, fun _ => ⟨hstatus_ok, ?_⟩⟩, by omega⟩
            rw [ho_post, Nat.cast_add, hoff_eq, hb2_val, Finset.sum_range_succ, if_neg hne_val]
            unfold resEntryVal
            rw [hentry_eq, abs_i320Val_eq_mag5]
        · push Not at hne
          rw [if_neg (by rw [hne]; simp), bind_tc_ok]
          change (do let b2 ← b + 1#usize; ok (cont (hom_poly.kernel.HomStatus.Ok, off_sum, b2))) ⦃ _ ⦄
          rw [hb2_call, bind_tc_ok, WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, fun _ => ⟨hstatus_ok, ?_⟩⟩, by omega⟩
          have hba : b.val = a.val := by rw [hne]
          rw [hoff_eq, hb2_val, Finset.sum_range_succ, if_pos hba, add_zero]
      · rw [homStatus_eq_ok_spec, bind_tc_ok, isHomOk_eq_false hst]
        simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
        change (do let b2 ← b + 1#usize; ok (cont (st, off_sum, b2))) ⦃ _ ⦄
        rw [hb2_call, bind_tc_ok, WP.spec_ok]; dsimp only
        refine ⟨⟨by omega, fun h => absurd h hst⟩, by omega⟩
    · rw [if_neg hlt, WP.spec_ok]; dsimp only
      have hb_eq : b.val = dim.val := by
        have : ¬ b.val < dim.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok
      obtain ⟨hstatus_ok, hoff_eq⟩ := hinv hok
      refine ⟨hstatus_ok, ?_⟩
      rw [hoff_eq, hb_eq]
      have ha_mem : a.val ∈ Finset.range dim.val := Finset.mem_range.mpr ha
      rw [← Finset.add_sum_erase _ _ ha_mem, if_pos rfl, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_neg (Finset.ne_of_mem_erase hk)]
  · refine ⟨by scalar_tac, fun hok => ⟨hok, ?_⟩⟩
    have h0 : (0#usize).val = 0 := rfl
    have hz : mag5Val (Array.repeat 5#usize 0#u64) = 0 := prefixVal_repeat_zero 5
    simp [h0, hz]

theorem hom_mat_check_slice_dd_spec
    (dim slice : Usize) (hdim : dim.val ≤ 8) (hs : slice.val ≤ 16)
    (residual : Array hom_poly.kernel.I320 612#usize) :
    hom_poly.kernel.hom_mat_check_slice_dd dim slice residual ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        (∀ r < dim.val,
          ∑ b ∈ (Finset.range dim.val).erase r, |(resEntryVal residual slice.val r b : ℝ)| ≤
            (resEntryVal residual slice.val r r : ℝ)) ∧
        (∀ x : ℕ → ℝ, 0 ≤ resSliceQuadForm dim.val residual slice.val x) ⦄ := by
  unfold hom_poly.kernel.hom_mat_check_slice_dd hom_poly.kernel.hom_mat_check_slice_dd_loop0
  have hlen : residual.val.length = 612 := by have := residual.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, a) : hom_poly.kernel.HomStatus × Usize) => dim.val - a.val)
    (inv := fun ((st, a) : hom_poly.kernel.HomStatus × Usize) =>
      a.val ≤ dim.val ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        ∀ r < a.val,
          ∑ b ∈ (Finset.range dim.val).erase r, |(resEntryVal residual slice.val r b : ℝ)| ≤
            (resEntryVal residual slice.val r r : ℝ)))
    (post := fun (st : hom_poly.kernel.HomStatus) =>
      st = hom_poly.kernel.HomStatus.Ok →
        (∀ r < dim.val,
          ∑ b ∈ (Finset.range dim.val).erase r, |(resEntryVal residual slice.val r b : ℝ)| ≤
            (resEntryVal residual slice.val r r : ℝ)) ∧
        (∀ x : ℕ → ℝ, 0 ≤ resSliceQuadForm dim.val residual slice.val x))
    _ (hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ?_
  · rintro ⟨st, a⟩ ⟨ha_le, hinv⟩
    unfold hom_poly.kernel.hom_mat_check_slice_dd_loop0.body
    dsimp only
    by_cases hlt : a < dim
    · rw [if_pos hlt]
      have ha_dim : a.val < dim.val := (UScalar.lt_equiv _ _).mp hlt
      obtain ⟨a1, ha1_call, ha1_val⟩ := spec_imp_exists (usize_add_one_spec a (by scalar_tac))
      by_cases hst : st = hom_poly.kernel.HomStatus.Ok
      · subst hst
        have hprev := hinv rfl
        rw [homStatus_eq_ok_spec, bind_tc_ok]
        simp only [isHomOk, ↓reduceIte]
        rw [hom_mat_tri_eq, bind_tc_ok]
        obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists
          (Usize.mul_spec (x := slice) (y := 36#usize) (by scalar_tac))
        rw [hi1_call, bind_tc_ok]
        have h36 : (36#usize).val = 36 := rfl
        rw [h36] at hi1_val
        obtain ⟨i2, hi2_call, hi2_val⟩ := spec_imp_exists
          (hom_mat_upper_slot_spec a a (by omega) (by omega))
        rw [hi2_call, bind_tc_ok]
        have hi2_lt : i2.val < 36 := by
          rw [hi2_val]
          exact lt_of_lt_of_le (upperSlot_lt_tri (le_refl _) ha_dim) (tri_le_36 hdim)
        obtain ⟨i3, hi3_call, hi3_val⟩ := spec_imp_exists
          (Usize.add_spec (x := i1) (y := i2) (by scalar_tac))
        rw [hi3_call, bind_tc_ok]
        have hi3_eq : i3.val = matIdx slice.val (symSlot a.val a.val) := by
          unfold matIdx; rw [symSlot_of_le (le_refl _)]; omega
        have hi3_lt : i3.val < 612 := by
          rw [hi3_eq, symSlot_of_le (le_refl _)]
          exact matIdx_lt_612 hs (by rw [← hi2_val]; exact hi2_lt)
        rw [array_index_usize_eq residual i3 (by omega), bind_tc_ok]
        set diag := residual.val[i3.val]'(by omega)
        have hdiag_eq : matResAt residual (matIdx slice.val (symSlot a.val a.val)) = diag := by
          rw [← hi3_eq]; exact matResAt_eq_getElem residual (by omega)
        by_cases hneg : diag.negative = true
        · rw [if_pos hneg, ha1_call, bind_tc_ok, WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
        · rw [if_neg hneg]
          have hnegf : diag.negative = false := Bool.eq_false_iff.mpr hneg
          obtain ⟨⟨st1, off_sum1⟩, hoff_call, hoff_post⟩ := spec_imp_exists
            (hom_mat_check_slice_dd_loop0_loop0_spec dim slice a hdim hs ha_dim residual
              hom_poly.kernel.HomStatus.Ok)
          dsimp only at hoff_post
          change (do
            let (status1, off_sum1) ← hom_poly.kernel.hom_mat_check_slice_dd_loop0_loop0 36#usize
              dim slice residual hom_poly.kernel.HomStatus.Ok a (Array.repeat 5#usize 0#u64) 0#usize
            let b1 ← hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus.eq status1
              hom_poly.kernel.HomStatus.Ok
            let status2 ←
              if b1 then do
                let i4 ← hom_poly.kernel.cmp_mag5 diag.limbs off_sum1
                if i4 < 0#i8 then ok hom_poly.kernel.HomStatus.SignFailed else ok status1
              else ok status1
            let a1 ← a + 1#usize
            ok (cont (status2, a1))) ⦃ _ ⦄
          rw [hoff_call, bind_tc_ok]
          change (do
            let b1 ← hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus.eq st1
              hom_poly.kernel.HomStatus.Ok
            let status2 ←
              if b1 then do
                let i4 ← hom_poly.kernel.cmp_mag5 diag.limbs off_sum1
                if i4 < 0#i8 then ok hom_poly.kernel.HomStatus.SignFailed else ok st1
              else ok st1
            let a1 ← a + 1#usize
            ok (cont (status2, a1))) ⦃ _ ⦄
          by_cases hst1 : st1 = hom_poly.kernel.HomStatus.Ok
          · subst hst1
            have hoff_sum := (hoff_post rfl).2
            rw [homStatus_eq_ok_spec, bind_tc_ok]
            simp only [isHomOk, ↓reduceIte]
            obtain ⟨ord, hord_call, hord_lt, hord_eq, hord_gt⟩ := spec_imp_exists
              (cmp_mag5_spec diag.limbs off_sum1)
            rw [hord_call, bind_tc_ok]
            by_cases hlt0 : ord < 0#i8
            · rw [if_pos hlt0, bind_tc_ok, ha1_call, bind_tc_ok, WP.spec_ok]; dsimp only
              refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
            · rw [if_neg hlt0, bind_tc_ok, ha1_call, bind_tc_ok, WP.spec_ok]; dsimp only
              have hge_mag : mag5Val off_sum1 ≤ mag5Val diag.limbs := by
                by_contra hlt_mag
                push Not at hlt_mag
                have hord_m1 : ord.val = -1 := hord_lt.mpr hlt_mag
                have hzero : (0#i8).val = 0 := rfl
                exact hlt0 ((IScalar.lt_equiv _ _).mpr (by omega))
              have hdiag_val : (resEntryVal residual slice.val a.val a.val : ℝ) = (mag5Val diag.limbs : ℝ) := by
                unfold resEntryVal
                rw [hdiag_eq]
                unfold i320Val
                rw [hnegf]
                simp
              have hdd_a :
                  ∑ b ∈ (Finset.range dim.val).erase a.val,
                    |(resEntryVal residual slice.val a.val b : ℝ)| ≤
                  (resEntryVal residual slice.val a.val a.val : ℝ) := by
                rw [← hoff_sum, hdiag_val]
                exact_mod_cast hge_mag
              refine ⟨⟨by omega, fun _ r hr => ?_⟩, by omega⟩
              by_cases hra : r = a.val
              · subst hra; exact hdd_a
              · exact hprev r (by omega)
          · rw [homStatus_eq_ok_spec, bind_tc_ok, isHomOk_eq_false hst1]
            simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
            rw [ha1_call, bind_tc_ok, WP.spec_ok]; dsimp only
            refine ⟨⟨by omega, fun h => absurd h hst1⟩, by omega⟩
      · rw [homStatus_eq_ok_spec, bind_tc_ok, isHomOk_eq_false hst]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ha1_call, bind_tc_ok, WP.spec_ok]; dsimp only
        refine ⟨⟨by omega, fun h => absurd h hst⟩, by omega⟩
    · rw [if_neg hlt, WP.spec_ok]; dsimp only
      have ha_eq : a.val = dim.val := by
        have : ¬ a.val < dim.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok
      refine ⟨fun r hr => hinv hok r (by omega), fun x => ?_⟩
      unfold resSliceQuadForm
      refine symm_dd_quadForm_nonneg dim.val
        (fun r c => (resEntryVal residual slice.val r c : ℝ)) x ?_ ?_
      · intro r _ c _
        unfold resEntryVal
        rw [symSlot_comm r c]
      · intro r hr
        exact hinv hok r (by omega)
  · exact ⟨by scalar_tac, fun _ _ h => by scalar_tac⟩

/-! ## 9. End-to-End Refinement of `check_hom_matrix_factor_dd` -/

private theorem check_hom_matrix_factor_dd_loop0_spec
    (dim degree : Usize) (rows : Slice hom_poly.kernel.HomMatrixFactorRow) :
    hom_poly.kernel.check_hom_matrix_factor_dd_loop0 dim degree rows
      hom_poly.kernel.HomStatus.Ok 0#usize true ⦃ st =>
        st = hom_poly.kernel.HomStatus.Ok →
          ∀ (r : ℕ) (hr : r < rows.val.length),
            let row := rows.val[r]'hr
            ValidFactorRow degree.val row ∧
            i256Canonical row.weight ∧
            (∀ k < 9, ∀ col < 8,
              let c := matRowCoeffAt row.coeffs (rowIdx k col)
              i256Canonical c ∧ ((row.degree.val < k ∨ dim.val ≤ col) → i256Val c = 0)) ⦄ := by
  unfold hom_poly.kernel.check_hom_matrix_factor_dd_loop0
  refine loop.spec_decr_nat
    (measure := fun ((_, r_idx, keep) : hom_poly.kernel.HomStatus × Usize × Bool) =>
      if keep then rows.val.length + 1 - r_idx.val else 0)
    (inv := fun ((st, r_idx, keep) : hom_poly.kernel.HomStatus × Usize × Bool) =>
      r_idx.val ≤ rows.val.length ∧
      (keep = false → st ≠ hom_poly.kernel.HomStatus.Ok) ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        ∀ (r : ℕ) (hr : r < rows.val.length), r < r_idx.val →
          let row := rows.val[r]'hr
          ValidFactorRow degree.val row ∧
          i256Canonical row.weight ∧
          (∀ k < 9, ∀ col < 8,
            let c := matRowCoeffAt row.coeffs (rowIdx k col)
            i256Canonical c ∧ ((row.degree.val < k ∨ dim.val ≤ col) → i256Val c = 0))))
    (post := fun (st : hom_poly.kernel.HomStatus) =>
      st = hom_poly.kernel.HomStatus.Ok →
        ∀ (r : ℕ) (hr : r < rows.val.length),
          let row := rows.val[r]'hr
          ValidFactorRow degree.val row ∧
          i256Canonical row.weight ∧
          (∀ k < 9, ∀ col < 8,
            let c := matRowCoeffAt row.coeffs (rowIdx k col)
            i256Canonical c ∧ ((row.degree.val < k ∨ dim.val ≤ col) → i256Val c = 0)))
    _ (hom_poly.kernel.HomStatus.Ok, 0#usize, true) ?_ ?_
  · rintro ⟨st, r_idx, keep⟩ ⟨hr_le, hkeep, hinv⟩
    unfold hom_poly.kernel.check_hom_matrix_factor_dd_loop0.body
    dsimp only
    have hlen_val : (Slice.len rows).val = rows.val.length := by scalar_tac
    by_cases hlt : r_idx < Slice.len rows
    · rw [if_pos hlt]
      have hr_lt : r_idx.val < rows.val.length := by
        have := (UScalar.lt_equiv _ _).mp hlt; omega
      cases keep with
      | false =>
        rw [if_neg (by decide), WP.spec_ok]
        intro hok; exact absurd hok (hkeep rfl)
      | true =>
        rw [if_pos rfl]
        rw [slice_index_usize_eq rows r_idx hr_lt, bind_tc_ok]
        set hmfr := rows.val[r_idx.val]'hr_lt
        obtain ⟨vr, hvr_call, hvr_post⟩ := spec_imp_exists
          (hom_mat_validate_row_spec dim degree hmfr)
        rw [hvr_call, bind_tc_ok]
        cases vr with
        | Ok =>
          dsimp only
          obtain ⟨r1, hr1_call, hr1_val⟩ := spec_imp_exists
            (usize_add_one_spec r_idx (by have := rows.property; scalar_tac))
          rw [hr1_call, bind_tc_ok, WP.spec_ok]; dsimp only
          have hmfr_full := hvr_post rfl
          refine ⟨⟨by omega, (fun h => by cases h), fun hok r hr hr_lt => ?_⟩, ?_⟩
          · by_cases hreq : r = r_idx.val
            · subst hreq; exact hmfr_full
            · exact hinv hok r hr (by omega)
          · simp only [↓reduceIte]; omega
        | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
          dsimp only; rw [WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, (fun _ h => by cases h), (fun h => by cases h)⟩, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [if_neg hlt, WP.spec_ok]; dsimp only
      have hr_eq : r_idx.val = rows.val.length := by
        have : ¬ r_idx.val < (Slice.len rows).val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok r hr
      exact hinv hok r hr (by omega)
  · exact ⟨by scalar_tac, (fun h => by cases h), fun _ _ _ hr => by scalar_tac⟩

private theorem check_hom_matrix_factor_dd_loop1_spec
    (dim degree : Usize) (hdim : dim.val ≤ 8) (hdeg : degree.val ≤ 16)
    (rows : Slice hom_poly.kernel.HomMatrixFactorRow)
    (hrows : ∀ (r : ℕ) (hr : r < rows.val.length), ValidFactorRow degree.val (rows.val[r]'hr))
    (residual0 : Array hom_poly.kernel.I320 612#usize)
    (target_form : (ℕ → ℝ) → ℝ → ℝ)
    (hinit : ∀ (x : ℕ → ℝ) (u : ℝ), resQuadForm dim.val degree.val residual0 x u = target_form x u) :
    hom_poly.kernel.check_hom_matrix_factor_dd_loop1 dim degree rows
      hom_poly.kernel.HomStatus.Ok residual0 0#usize true ⦃ p =>
        p.1 = hom_poly.kernel.HomStatus.Ok →
          ∀ (x : ℕ → ℝ) (u : ℝ),
            resQuadForm dim.val degree.val p.2 x u +
              ∑ r ∈ Finset.range rows.val.length,
                (if hr : r < rows.val.length then rowQuadForm dim.val (rows.val[r]'hr) x u else 0) =
              target_form x u ⦄ := by
  unfold hom_poly.kernel.check_hom_matrix_factor_dd_loop1
  refine loop.spec_decr_nat
    (measure := fun ((_, _, sub_idx, sub_ok) :
        hom_poly.kernel.HomStatus × Array hom_poly.kernel.I320 612#usize × Usize × Bool) =>
      if sub_ok then rows.val.length + 1 - sub_idx.val else 0)
    (inv := fun ((st, cur, sub_idx, sub_ok) :
        hom_poly.kernel.HomStatus × Array hom_poly.kernel.I320 612#usize × Usize × Bool) =>
      sub_idx.val ≤ rows.val.length ∧
      (sub_ok = false → st ≠ hom_poly.kernel.HomStatus.Ok) ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        ∀ (x : ℕ → ℝ) (u : ℝ),
          resQuadForm dim.val degree.val cur x u +
            ∑ r ∈ Finset.range sub_idx.val,
              (if hr : r < rows.val.length then rowQuadForm dim.val (rows.val[r]'hr) x u else 0) =
            target_form x u))
    (post := fun (p : hom_poly.kernel.HomStatus × Array hom_poly.kernel.I320 612#usize) =>
      p.1 = hom_poly.kernel.HomStatus.Ok →
        ∀ (x : ℕ → ℝ) (u : ℝ),
          resQuadForm dim.val degree.val p.2 x u +
            ∑ r ∈ Finset.range rows.val.length,
              (if hr : r < rows.val.length then rowQuadForm dim.val (rows.val[r]'hr) x u else 0) =
            target_form x u)
    _ (hom_poly.kernel.HomStatus.Ok, residual0, 0#usize, true) ?_ ?_
  · rintro ⟨st, cur, sub_idx, sub_ok⟩ ⟨hsub_le, hok_flag, hinv⟩
    unfold hom_poly.kernel.check_hom_matrix_factor_dd_loop1.body
    dsimp only
    have hlen_val : (Slice.len rows).val = rows.val.length := by scalar_tac
    by_cases hlt : sub_idx < Slice.len rows
    · rw [if_pos hlt]
      have hsub_lt : sub_idx.val < rows.val.length := by
        have := (UScalar.lt_equiv _ _).mp hlt; omega
      cases sub_ok with
      | false =>
        rw [if_neg (by decide), WP.spec_ok]; dsimp only
        intro hok; exact absurd hok (hok_flag rfl)
      | true =>
        rw [if_pos rfl]
        rw [slice_index_usize_eq rows sub_idx hsub_lt, bind_tc_ok]
        set hmfr := rows.val[sub_idx.val]'hsub_lt
        have hmfr_valid : ValidFactorRow degree.val hmfr := hrows sub_idx.val hsub_lt
        obtain ⟨⟨s_res, cur1⟩, hsub_call, hsub_post⟩ := spec_imp_exists
          (hom_mat_subtract_row_spec dim degree hdim hdeg hmfr hmfr_valid cur)
        dsimp only at hsub_post
        rw [hsub_call, bind_tc_ok]
        change (match s_res with
          | hom_poly.kernel.HomStatus.Ok => do
              let sub_idx1 ← sub_idx + 1#usize
              ok (cont (st, cur1, sub_idx1, true))
          | hom_poly.kernel.HomStatus.InvalidDegree =>
              ok (cont (hom_poly.kernel.HomStatus.InvalidDegree, cur1, sub_idx, false))
          | hom_poly.kernel.HomStatus.InvalidWord =>
              ok (cont (hom_poly.kernel.HomStatus.InvalidWord, cur1, sub_idx, false))
          | hom_poly.kernel.HomStatus.InvalidScale =>
              ok (cont (hom_poly.kernel.HomStatus.InvalidScale, cur1, sub_idx, false))
          | hom_poly.kernel.HomStatus.WidthLimit =>
              ok (cont (hom_poly.kernel.HomStatus.WidthLimit, cur1, sub_idx, false))
          | hom_poly.kernel.HomStatus.SignFailed =>
              ok (cont (hom_poly.kernel.HomStatus.SignFailed, cur1, sub_idx, false))
          | hom_poly.kernel.HomStatus.EqualityFailed =>
              ok (cont (hom_poly.kernel.HomStatus.EqualityFailed, cur1, sub_idx, false))
          | hom_poly.kernel.HomStatus.BracketFailed =>
              ok (cont (hom_poly.kernel.HomStatus.BracketFailed, cur1, sub_idx, false))) ⦃ _ ⦄
        cases s_res with
        | Ok =>
          dsimp only
          obtain ⟨sub1, hsub1_call, hsub1_val⟩ := spec_imp_exists
            (usize_add_one_spec sub_idx (by have := rows.property; scalar_tac))
          rw [hsub1_call, bind_tc_ok, WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, (fun h => by cases h), fun hst x u => ?_⟩, ?_⟩
          · have h1 := hsub_post rfl x u
            have h2 := hinv hst x u
            rw [hsub1_val, Finset.sum_range_succ, dif_pos hsub_lt]
            change resQuadForm dim.val degree.val cur1 x u +
              ((∑ r ∈ Finset.range sub_idx.val,
                  if hr : r < rows.val.length then rowQuadForm dim.val (rows.val[r]'hr) x u else 0) +
                rowQuadForm dim.val hmfr x u) = target_form x u
            linarith
          · simp only [↓reduceIte]; omega
        | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
          dsimp only; rw [WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, (fun _ h => by cases h), (fun h => by cases h)⟩, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [if_neg hlt, WP.spec_ok]; dsimp only
      have hsub_eq : sub_idx.val = rows.val.length := by
        have : ¬ sub_idx.val < (Slice.len rows).val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok x u
      simpa [hsub_eq] using hinv hok x u
  · refine ⟨by scalar_tac, (fun h => by cases h), fun _ x u => ?_⟩
    have h0 : (0#usize).val = 0 := rfl
    rw [h0, Finset.sum_range_zero, add_zero]
    exact hinit x u

private theorem check_hom_matrix_factor_dd_loop2_spec
    (dim degree : Usize) (hdim : dim.val ≤ 8) (hdeg : degree.val ≤ 16)
    (residual : Array hom_poly.kernel.I320 612#usize) :
    hom_poly.kernel.check_hom_matrix_factor_dd_loop2 dim degree hom_poly.kernel.HomStatus.Ok
      residual 0#usize true ⦃ st =>
        st = hom_poly.kernel.HomStatus.Ok →
          (∀ s ≤ degree.val, ∀ r < dim.val,
            ∑ b ∈ (Finset.range dim.val).erase r, |(resEntryVal residual s r b : ℝ)| ≤
              (resEntryVal residual s r r : ℝ)) ∧
          (∀ (x : ℕ → ℝ) (u : ℝ), 0 ≤ u → u ≤ 1 →
            0 ≤ resQuadForm dim.val degree.val residual x u) ⦄ := by
  unfold hom_poly.kernel.check_hom_matrix_factor_dd_loop2
  refine loop.spec_decr_nat
    (measure := fun ((_, slice, dd_ok) : hom_poly.kernel.HomStatus × Usize × Bool) =>
      if dd_ok then degree.val + 2 - slice.val else 0)
    (inv := fun ((st, slice, dd_ok) : hom_poly.kernel.HomStatus × Usize × Bool) =>
      slice.val ≤ degree.val + 1 ∧
      (dd_ok = false → st ≠ hom_poly.kernel.HomStatus.Ok) ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        (∀ s < slice.val, ∀ r < dim.val,
          ∑ b ∈ (Finset.range dim.val).erase r, |(resEntryVal residual s r b : ℝ)| ≤
            (resEntryVal residual s r r : ℝ)) ∧
        (∀ s < slice.val, ∀ x : ℕ → ℝ, 0 ≤ resSliceQuadForm dim.val residual s x)))
    (post := fun (st : hom_poly.kernel.HomStatus) =>
      st = hom_poly.kernel.HomStatus.Ok →
        (∀ s ≤ degree.val, ∀ r < dim.val,
          ∑ b ∈ (Finset.range dim.val).erase r, |(resEntryVal residual s r b : ℝ)| ≤
            (resEntryVal residual s r r : ℝ)) ∧
        (∀ (x : ℕ → ℝ) (u : ℝ), 0 ≤ u → u ≤ 1 →
          0 ≤ resQuadForm dim.val degree.val residual x u))
    _ (hom_poly.kernel.HomStatus.Ok, 0#usize, true) ?_ ?_
  · rintro ⟨st, slice, dd_ok⟩ ⟨hslice_le, hflag, hinv⟩
    unfold hom_poly.kernel.check_hom_matrix_factor_dd_loop2.body
    dsimp only
    by_cases hle : slice <= degree
    · rw [if_pos hle]
      have hslice_deg : slice.val ≤ degree.val := (UScalar.le_equiv _ _).mp hle
      cases dd_ok with
      | false =>
        rw [if_neg (by decide), WP.spec_ok]
        intro hok; exact absurd hok (hflag rfl)
      | true =>
        rw [if_pos rfl]
        obtain ⟨dd, hdd_call, hdd_post⟩ := spec_imp_exists
          (hom_mat_check_slice_dd_spec dim slice hdim (by omega) residual)
        rw [hdd_call, bind_tc_ok]
        cases dd with
        | Ok =>
          dsimp only
          obtain ⟨slice1, hslice1_call, hslice1_val⟩ := spec_imp_exists
            (usize_add_one_spec slice (by scalar_tac))
          rw [hslice1_call, bind_tc_ok, WP.spec_ok]; dsimp only
          obtain ⟨hdd_rows, hdd_psd⟩ := hdd_post rfl
          refine ⟨⟨by omega, (fun h => by cases h), fun hst => ⟨?_, ?_⟩⟩, ?_⟩
          · intro s hs r hr
            by_cases hseq : s = slice.val
            · subst hseq; exact hdd_rows r hr
            · exact (hinv hst).1 s (by omega) r hr
          · intro s hs x
            by_cases hseq : s = slice.val
            · subst hseq; exact hdd_psd x
            · exact (hinv hst).2 s (by omega) x
          · simp only [↓reduceIte]; omega
        | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
          dsimp only; rw [WP.spec_ok]; dsimp only
          refine ⟨⟨by omega, (fun _ h => by cases h), (fun h => by cases h)⟩, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [if_neg hle, WP.spec_ok]; dsimp only
      have hslice_eq : slice.val = degree.val + 1 := by
        have : ¬ slice.val ≤ degree.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok
      refine ⟨fun s hs r hr => (hinv hok).1 s (by omega) r hr, fun x u hu0 hu1 => ?_⟩
      unfold resQuadForm
      refine Finset.sum_nonneg fun s hs => ?_
      have hs_lt : s < slice.val := by
        have := Finset.mem_range.mp hs; omega
      have h1u : 0 ≤ 1 - u := by linarith
      have hsl_nn : 0 ≤ resSliceQuadForm dim.val residual s x := (hinv hok).2 s hs_lt x
      positivity
  · exact ⟨by scalar_tac, (fun h => by cases h),
      fun _ => ⟨fun _ hs => by scalar_tac, fun _ hs => by scalar_tac⟩⟩

/-- End-to-end soundness of the Charon/Aeneas-extracted homogeneous matrix
    factor-plus-diagonally-dominant PSD certificate kernel:
    whenever `check_hom_matrix_factor_dd` returns `HomStatus.Ok`, all dimension,
    degree, row-count, scale, target-array, and factor-row invariants
    (including coefficient canonicality and inactive/trailing zero padding)
    hold, the scaled target symmetric matrix polynomial decomposes exactly over
    `ℝ` into a slice-wise weakly diagonally dominant residual plus the validated
    weighted rank-1 factor terms, and `x^T M(u) x ≥ 0` for all `x : ℕ → ℝ` and
    `u ∈ [0, 1]`. -/
theorem check_hom_matrix_factor_dd_sound_end_to_end
    (dim degree : Usize) (scale : hom_poly.kernel.I256)
    (target_hom_upper : Array hom_poly.kernel.I256 612#usize)
    (rows : Slice hom_poly.kernel.HomMatrixFactorRow) :
    hom_poly.kernel.check_hom_matrix_factor_dd dim degree scale target_hom_upper rows ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        0 < dim.val ∧ dim.val ≤ 8 ∧ degree.val ≤ 16 ∧ rows.val.length ≤ 72 ∧
        i256Canonical scale ∧ 0 < i256Val scale ∧
        (∀ s < 17, ∀ slot < 36,
          let c := matTargetAt target_hom_upper (matIdx s slot)
          i256Canonical c ∧
          ((degree.val < s ∨ dim.val * (dim.val + 1) / 2 ≤ slot) → i256Val c = 0)) ∧
        (∀ (r : ℕ) (hr : r < rows.val.length),
          let row := rows.val[r]'hr
          ValidFactorRow degree.val row ∧
          i256Canonical row.weight ∧
          (∀ k < 9, ∀ col < 8,
            let c := matRowCoeffAt row.coeffs (rowIdx k col)
            i256Canonical c ∧ ((row.degree.val < k ∨ dim.val ≤ col) → i256Val c = 0))) ∧
        (∃ residual : Array hom_poly.kernel.I320 612#usize,
          (∀ (x : ℕ → ℝ) (u : ℝ),
            (i256Val scale : ℝ) * matQuadForm dim.val degree.val target_hom_upper x u =
              resQuadForm dim.val degree.val residual x u +
              ∑ r ∈ Finset.range rows.val.length,
                (if hr : r < rows.val.length then rowQuadForm dim.val (rows.val[r]'hr) x u else 0)) ∧
          (∀ s ≤ degree.val, ∀ r < dim.val,
            ∑ b ∈ (Finset.range dim.val).erase r, |(resEntryVal residual s r b : ℝ)| ≤
              (resEntryVal residual s r r : ℝ))) ∧
        (∀ (x : ℕ → ℝ) (u : ℝ), 0 ≤ u → u ≤ 1 →
          0 ≤ matQuadForm dim.val degree.val target_hom_upper x u) ⦄ := by
  unfold hom_poly.kernel.check_hom_matrix_factor_dd
  by_cases hdim0 : dim = 0#usize
  · rw [if_pos hdim0, WP.spec_ok]; intro h; cases h
  · rw [if_neg hdim0]
    have hdim_pos : 0 < dim.val := by
      have : dim.val ≠ 0 := fun h => hdim0 (UScalar.eq_of_val_eq (by simpa using h))
      omega
    rw [hom_mat_max_dim_eq]
    by_cases hdim_gt : dim > 8#usize
    · rw [if_pos hdim_gt, WP.spec_ok]; intro h; cases h
    · rw [if_neg hdim_gt]
      have hdim_le : dim.val ≤ 8 := by
        have : ¬ 8 < dim.val := fun h => hdim_gt ((UScalar.lt_equiv _ _).mpr h)
        omega
      rw [hom_mat_max_deg_eq]
      by_cases hdeg_gt : degree > 16#usize
      · rw [if_pos hdeg_gt, WP.spec_ok]; intro h; cases h
      · rw [if_neg hdeg_gt]
        have hdeg_le : degree.val ≤ 16 := by
          have : ¬ 16 < degree.val := fun h => hdeg_gt ((UScalar.lt_equiv _ _).mpr h)
          omega
        rw [hom_mat_max_rows_eq, bind_tc_ok]
        by_cases hrows_gt : Slice.len rows > 72#usize
        · rw [if_pos hrows_gt, WP.spec_ok]; intro h; cases h
        · rw [if_neg hrows_gt]
          have hrows_le : rows.val.length ≤ 72 := by
            have hlen_val : (Slice.len rows).val = rows.val.length := by scalar_tac
            have : ¬ 72 < (Slice.len rows).val := fun h => hrows_gt ((UScalar.lt_equiv _ _).mpr h)
            omega
          obtain ⟨b, hb_call, hb_iff⟩ := spec_imp_exists (i256_is_canonical_spec scale)
          rw [hb_call, bind_tc_ok]
          cases b with
          | false => rw [if_neg (by decide), WP.spec_ok]; intro h; cases h
          | true =>
            rw [if_pos rfl]
            have hscale_can : i256Canonical scale := hb_iff.mp rfl
            by_cases hneg : scale.negative = true
            · rw [if_pos hneg, WP.spec_ok]; intro h; cases h
            · rw [if_neg hneg]
              have hnegf : scale.negative = false := Bool.eq_false_iff.mpr hneg
              obtain ⟨bz, hbz_call, hbz_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec scale)
              rw [hbz_call, bind_tc_ok]
              cases bz with
              | true => rw [if_pos rfl, WP.spec_ok]; intro h; cases h
              | false =>
                rw [if_neg (by decide)]
                have hscale_pos : 0 < i256Val scale := by
                  have hne : mag4Val scale.limbs ≠ 0 := fun hz => by
                    have := hbz_iff.mpr hz; cases this
                  unfold i256Val; rw [hnegf]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  omega
                obtain ⟨vt, hvt_call, hvt_post⟩ := spec_imp_exists
                  (hom_mat_validate_target_spec dim degree hdim_le target_hom_upper)
                rw [hvt_call, bind_tc_ok]
                cases vt with
                | Ok =>
                  dsimp only
                  have htarget_valid := hvt_post rfl
                  obtain ⟨st0, hst0_call, hst0_post⟩ := spec_imp_exists
                    (check_hom_matrix_factor_dd_loop0_spec dim degree rows)
                  rw [hst0_call, bind_tc_ok]
                  cases st0 with
                  | Ok =>
                    dsimp only
                    have hrows_full := hst0_post rfl
                    have hrows_valid :
                        ∀ (r : ℕ) (hr : r < rows.val.length), ValidFactorRow degree.val (rows.val[r]'hr) :=
                      fun r hr => (hrows_full r hr).1
                    set res0 : Array hom_poly.kernel.I320 612#usize :=
                      Array.repeat 612#usize hom_poly.kernel.I320_ZERO
                    obtain ⟨⟨init_st, res1⟩, hinit_call, hinit_post⟩ := spec_imp_exists
                      (hom_mat_init_residual_spec dim degree hdim_le hdeg_le scale target_hom_upper res0)
                    dsimp only at hinit_post
                    rw [hinit_call, bind_tc_ok]
                    change (match init_st with
                      | hom_poly.kernel.HomStatus.Ok => do
                          let (status1, residual2) ←
                            hom_poly.kernel.check_hom_matrix_factor_dd_loop1 dim degree rows
                              hom_poly.kernel.HomStatus.Ok res1 0#usize true
                          match status1 with
                          | hom_poly.kernel.HomStatus.Ok =>
                            hom_poly.kernel.check_hom_matrix_factor_dd_loop2 dim degree
                              hom_poly.kernel.HomStatus.Ok residual2 0#usize true
                          | hom_poly.kernel.HomStatus.InvalidDegree =>
                            ok hom_poly.kernel.HomStatus.InvalidDegree
                          | hom_poly.kernel.HomStatus.InvalidWord =>
                            ok hom_poly.kernel.HomStatus.InvalidWord
                          | hom_poly.kernel.HomStatus.InvalidScale =>
                            ok hom_poly.kernel.HomStatus.InvalidScale
                          | hom_poly.kernel.HomStatus.WidthLimit =>
                            ok hom_poly.kernel.HomStatus.WidthLimit
                          | hom_poly.kernel.HomStatus.SignFailed =>
                            ok hom_poly.kernel.HomStatus.SignFailed
                          | hom_poly.kernel.HomStatus.EqualityFailed =>
                            ok hom_poly.kernel.HomStatus.EqualityFailed
                          | hom_poly.kernel.HomStatus.BracketFailed =>
                            ok hom_poly.kernel.HomStatus.BracketFailed
                      | hom_poly.kernel.HomStatus.InvalidDegree =>
                        ok hom_poly.kernel.HomStatus.InvalidDegree
                      | hom_poly.kernel.HomStatus.InvalidWord =>
                        ok hom_poly.kernel.HomStatus.InvalidWord
                      | hom_poly.kernel.HomStatus.InvalidScale =>
                        ok hom_poly.kernel.HomStatus.InvalidScale
                      | hom_poly.kernel.HomStatus.WidthLimit =>
                        ok hom_poly.kernel.HomStatus.WidthLimit
                      | hom_poly.kernel.HomStatus.SignFailed =>
                        ok hom_poly.kernel.HomStatus.SignFailed
                      | hom_poly.kernel.HomStatus.EqualityFailed =>
                        ok hom_poly.kernel.HomStatus.EqualityFailed
                      | hom_poly.kernel.HomStatus.BracketFailed =>
                        ok hom_poly.kernel.HomStatus.BracketFailed) ⦃ _ ⦄
                    cases init_st with
                    | Ok =>
                      dsimp only
                      have hinit_quad := (hinit_post rfl).2
                      obtain ⟨⟨st1, res2⟩, hsub_call, hsub_post⟩ := spec_imp_exists
                        (check_hom_matrix_factor_dd_loop1_spec dim degree hdim_le hdeg_le rows
                          hrows_valid res1
                          (fun x u => (i256Val scale : ℝ) * matQuadForm dim.val degree.val target_hom_upper x u)
                          hinit_quad)
                      dsimp only at hsub_post
                      rw [hsub_call, bind_tc_ok]
                      change (match st1 with
                        | hom_poly.kernel.HomStatus.Ok =>
                          hom_poly.kernel.check_hom_matrix_factor_dd_loop2 dim degree
                            hom_poly.kernel.HomStatus.Ok res2 0#usize true
                        | hom_poly.kernel.HomStatus.InvalidDegree =>
                          ok hom_poly.kernel.HomStatus.InvalidDegree
                        | hom_poly.kernel.HomStatus.InvalidWord =>
                          ok hom_poly.kernel.HomStatus.InvalidWord
                        | hom_poly.kernel.HomStatus.InvalidScale =>
                          ok hom_poly.kernel.HomStatus.InvalidScale
                        | hom_poly.kernel.HomStatus.WidthLimit =>
                          ok hom_poly.kernel.HomStatus.WidthLimit
                        | hom_poly.kernel.HomStatus.SignFailed =>
                          ok hom_poly.kernel.HomStatus.SignFailed
                        | hom_poly.kernel.HomStatus.EqualityFailed =>
                          ok hom_poly.kernel.HomStatus.EqualityFailed
                        | hom_poly.kernel.HomStatus.BracketFailed =>
                          ok hom_poly.kernel.HomStatus.BracketFailed) ⦃ _ ⦄
                      cases st1 with
                      | Ok =>
                        dsimp only
                        have hsub_eq := hsub_post rfl
                        refine spec_mono
                          (check_hom_matrix_factor_dd_loop2_spec dim degree hdim_le hdeg_le res2)
                          fun st2 hdd hok => ?_
                        obtain ⟨hdd_rows, hres_psd⟩ := hdd hok
                        refine ⟨hdim_pos, hdim_le, hdeg_le, hrows_le, hscale_can, hscale_pos,
                          htarget_valid, hrows_full,
                          ⟨res2, fun x u => (hsub_eq x u).symm, hdd_rows⟩, fun x u hu0 hu1 => ?_⟩
                        have hres_nn : 0 ≤ resQuadForm dim.val degree.val res2 x u :=
                          hres_psd x u hu0 hu1
                        have hrows_nn :
                            0 ≤ ∑ r ∈ Finset.range rows.val.length,
                              (if hr : r < rows.val.length then rowQuadForm dim.val (rows.val[r]'hr) x u else 0) := by
                          refine Finset.sum_nonneg fun r hr => ?_
                          have hrl : r < rows.val.length := Finset.mem_range.mp hr
                          rw [dif_pos hrl]
                          exact rowQuadForm_nonneg dim.val degree.val (rows.val[r]'hrl)
                            (hrows_valid r hrl) x u hu0 hu1
                        have hscaled_nn :
                            0 ≤ (i256Val scale : ℝ) * matQuadForm dim.val degree.val target_hom_upper x u := by
                          rw [← hsub_eq x u]
                          linarith
                        have hscale_real : (0 : ℝ) < (i256Val scale : ℝ) := by
                          exact_mod_cast hscale_pos
                        nlinarith
                      | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
                        dsimp only; rw [WP.spec_ok]; intro h; cases h
                    | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
                      dsimp only; rw [WP.spec_ok]; intro h; cases h
                  | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
                    dsimp only; rw [WP.spec_ok]; intro h; cases h
                | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed | EqualityFailed | BracketFailed =>
                  dsimp only; rw [WP.spec_ok]; intro h; cases h

end Navier.HomPolyCapture.MatrixFactorDDRefinement
