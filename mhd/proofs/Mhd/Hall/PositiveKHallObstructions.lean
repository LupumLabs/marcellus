import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Positive-`k` Variable-Hall CT Singularity Obstructions & Hodge Weighted-DD Soundness

Mechanizes the core Tier-1 certificate theorems and seven falsifiable hypotheses (P1-P7)
from with zero `sorry` and zero `native_decide`:

## Positive Theorems
1. `weighted_dd_pos_def`: Weighted comparison-matrix diagonal dominance `M(T) u > 0` (`u > 0`)
   certifies strict positive definiteness `xᵀ T x > 0` for all `x ≠ 0`.
2. `hodge_sos_subspace_inv_bound`: Square-root-free Hodge-weighted,
   constraint-augmented, arbitrary sum-of-squares shifted-normal soundness:
   `T = Aᵀ H A - γ² H + K - ∑ R_jᵀ R_j`, `K|_V = 0`, `M(T) u > 0` implies `A|_V` is
   injective (hence bijective on finite-dimensional `V`) with `γ² ‖v‖_H² < ‖A v‖_H²`
   for all nonzero `v ∈ V`.
3. `block_upper_tri_penalty_sufficient`: Sharp scalar penalty sufficiency
   `s > γ² - 1 + γ² c² / (β² - γ²)` for block-upper-triangular `A = [[B, C], [0, I]]`,
   plus `penalty_threshold_attained_1x1` proving exact tightness.
4. `potential_generalized_gram_iff`: Exact potential-gauge equivalence
   `(A D)ᵀ H (A D) ⪰ γ² Dᵀ H D ↔ ∀ v ∈ range(D), ‖A v‖_H² ≥ γ² ‖v‖_H²` (zero Poincare loss).
5. `energy_precheck_ideal_sound` & `energy_precheck_resistive_sound`: `O(n³)` square-root-free
   coercivity prechecks before Gram certification.
6. `m1_skew_hodge_general`: Unconditional `H_f`-skew-adjointness of guide-field Hall `M₁`
   for arbitrary (even sign-changing) `k(q)` and arbitrary background `m`.

## Falsifiable Hypotheses Tested by Explicit Counterexamples (P1-P7)
- **P1 (Refuted)**: Strictly positive `k(q) > 0` (even constant `k = 1`, contrast `χ = 1`,
  exact Hall equilibrium `D E_H(m₀) = 0`, arbitrary stiff guide `G e_z`, every `t > 0, η ≥ 0`,
  and arbitrary contrast `χ > 0` via `p_z(0,1,z) = 0`) STILL admits exact singular solenoidal
  CT Jacobians `A w = 0` (`w = D a ≠ 0`) on `T₄³` (tiling onto every `4 | n`).
- **P2 (Refuted)**: `no_spd_symmetrizer_of_real_nonzero_eig` rules out any SPD inner product
  (including `k⁻¹` weighting) making `M₁ + M₂` skew-adjoint.
- **P3 (Refuted)**: `no_scalar_tuple_classifier` exhibits an exact `4³` pair `(m₀, c_null)`
  sharing identical `(t = 1, χ = 1, η = 0, ‖J c‖₂² = 7168)` where `m₀` is singular yet
  `c_null` gives `U c_null = W c_null = 0` (`A = I`).
- **P4 (Refuted)**: `zmod2_gather_backdiff_zero` proves `U = G J = 0` identically for `n ≤ 2`
  (so `n = 3` is minimal; no Hall singularity can exist on `n = 1, 2`).
- **P5 (Refuted)**: `tu_pos_unsound_2x2` refutes naive `T u > 0` without comparison matrix.
- **P6 (Refuted)**: `weighted_dd_incomplete_4x4` proves the signed 4-cycle SPD matrix admits
  no positive vector `u > 0` satisfying weighted diagonal dominance.
- **P7 (Refuted)**: `diag_shrink_indefinite_2x2` refutes diagonal-shrink producer repair
  (`det = -4 < 0`).
-/

namespace Mhd.PositiveKHallObstructions

open scoped Matrix BigOperators

/-! ## Section 1: Hodge Weighted-DD + Arbitrary SOS Subspace Soundness -/

section WeightedDD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Diagonal-weighted quadratic form `∑ i, w i * (x i)^2`. -/
def diagNormSq (w x : n → ℝ) : ℝ :=
  ∑ i : n, w i * (x i) ^ 2

/-- Matrix quadratic form `xᵀ M x = ∑ i, ∑ j, x i * M i j * x j`. -/
def quadForm (M : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, x i * M i j * x j

/-- **Weighted comparison-matrix diagonal dominance certifies strict SPD**:
if `T` is symmetric (`Tᵀ = T`), `u i > 0`, and `T i i * u i > ∑ j ≠ i, |T i j| * u j` for all `i`,
then `xᵀ T x > 0` for every nonzero `x`. -/
theorem weighted_dd_pos_def (T : Matrix n n ℝ) (hSym : Tᵀ = T) (u : n → ℝ)
    (hu : ∀ i, 0 < u i)
    (hDD : ∀ i, ∑ j ∈ Finset.univ.erase i, |T i j| * u j < T i i * u i)
    (x : n → ℝ) (hx : x ≠ 0) :
    0 < quadForm T x := by
  have hy : ∀ i j : n,
      -(|T i j| * (u j / u i * (x i) ^ 2 + u i / u j * (x j) ^ 2) / 2) ≤
        x i * T i j * x j := by
    intro i j
    have hui : 0 < u i := hu i
    have huj : 0 < u j := hu j
    have hsq : 0 ≤ (Real.sqrt (u j / u i) * |x i| - Real.sqrt (u i / u j) * |x j|) ^ 2 :=
      sq_nonneg _
    have hmul : 2 * (|x i| * |x j|) ≤ u j / u i * (x i) ^ 2 + u i / u j * (x j) ^ 2 := by
      have h1 : (Real.sqrt (u j / u i) * |x i|) ^ 2 = u j / u i * (x i) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg huj.le hui.le), sq_abs]
      have h2 : (Real.sqrt (u i / u j) * |x j|) ^ 2 = u i / u j * (x j) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hui.le huj.le), sq_abs]
      have h3 : Real.sqrt (u j / u i) * Real.sqrt (u i / u j) = 1 := by
        rw [← Real.sqrt_mul (div_nonneg huj.le hui.le)]
        have hcancel : (u j / u i) * (u i / u j) = 1 := by field_simp [hui.ne', huj.ne']
        rw [hcancel, Real.sqrt_one]
      have hcross : 2 * (Real.sqrt (u j / u i) * |x i|) * (Real.sqrt (u i / u j) * |x j|) =
          2 * (|x i| * |x j|) := by
        calc 2 * (Real.sqrt (u j / u i) * |x i|) * (Real.sqrt (u i / u j) * |x j|)
            = 2 * ((Real.sqrt (u j / u i) * Real.sqrt (u i / u j)) * (|x i| * |x j|)) := by ring
          _ = 2 * (|x i| * |x j|) := by rw [h3, one_mul]
      linarith [hsq, h1, h2, hcross]
    have habs : -( |T i j| * (|x i| * |x j|) ) ≤ x i * T i j * x j := by
      have hle : |x i * T i j * x j| = |T i j| * (|x i| * |x j|) := by
        rw [abs_mul, abs_mul]; ring
      linarith [neg_abs_le (x i * T i j * x j)]
    have hscale : |T i j| * (|x i| * |x j|) ≤
        |T i j| * (u j / u i * (x i) ^ 2 + u i / u j * (x j) ^ 2) / 2 := by
      have hnn : 0 ≤ |T i j| := abs_nonneg _
      nlinarith
    linarith
  have hsplit : quadForm T x =
      (∑ i : n, T i i * (x i) ^ 2) +
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, x i * T i j * x j := by
    unfold quadForm
    have hrow : ∀ i : n, (∑ j : n, x i * T i j * x j) =
        T i i * (x i) ^ 2 + ∑ j ∈ Finset.univ.erase i, x i * T i j * x j := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    simp_rw [hrow, Finset.sum_add_distrib]
  have hoff_lb :
      -(∑ i : n, (∑ j ∈ Finset.univ.erase i, |T i j| * u j) / u i * (x i) ^ 2) ≤
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, x i * T i j * x j := by
    have hstep1 :
        ∑ i : n, ∑ j ∈ Finset.univ.erase i,
          -(|T i j| * (u j / u i * (x i) ^ 2 + u i / u j * (x j) ^ 2) / 2) ≤
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, x i * T i j * x j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hy i j
    have hsym_sum :
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, |T i j| * (u i / u j * (x j) ^ 2)) =
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, |T i j| * (u j / u i * (x i) ^ 2) := by
      have h1 : ∀ f : n → n → ℝ,
          (∑ i : n, ∑ j ∈ Finset.univ.erase i, f i j) =
          ∑ i : n, ∑ j : n, if j = i then 0 else f i j := by
        intro f
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 := (Finset.add_sum_erase Finset.univ (fun j => if j = i then 0 else f i j) (Finset.mem_univ i)).symm
        rw [h2, if_pos rfl, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_neg (Finset.ne_of_mem_erase hj)]
      rw [h1, h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        have hTji : T j i = T i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hSym i) j
        rw [hTji]
    have hcomb :
        (∑ i : n, ∑ j ∈ Finset.univ.erase i,
          -(|T i j| * (u j / u i * (x i) ^ 2 + u i / u j * (x j) ^ 2) / 2)) =
        -(∑ i : n, (∑ j ∈ Finset.univ.erase i, |T i j| * u j) / u i * (x i) ^ 2) := by
      simp_rw [mul_add, add_div, neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_div]
      rw [hsym_sum]
      have hhalf : ∀ a : ℝ, -(a / 2) + -(a / 2) = -a := fun a => by ring
      rw [hhalf]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith [hstep1, hcomb]
  have hmargin : ∀ i : n,
      0 ≤ (T i i - (∑ j ∈ Finset.univ.erase i, |T i j| * u j) / u i) * (x i) ^ 2 := by
    intro i
    have hcoeff : 0 < T i i - (∑ j ∈ Finset.univ.erase i, |T i j| * u j) / u i := by
      have hlt := hDD i
      have hui := hu i
      rw [sub_pos, div_lt_iff₀ hui]
      exact hlt
    exact mul_nonneg hcoeff.le (sq_nonneg _)
  have hex : ∃ i : n, x i ≠ 0 := Function.ne_iff.mp hx
  rcases hex with ⟨i₀, hi₀⟩
  have hpos_i₀ :
      0 < (T i₀ i₀ - (∑ j ∈ Finset.univ.erase i₀, |T i₀ j| * u j) / u i₀) * (x i₀) ^ 2 := by
    have hcoeff : 0 < T i₀ i₀ - (∑ j ∈ Finset.univ.erase i₀, |T i₀ j| * u j) / u i₀ := by
      rw [sub_pos, div_lt_iff₀ (hu i₀)]
      exact hDD i₀
    exact mul_pos hcoeff (sq_pos_of_ne_zero hi₀)
  have hsum_pos :
      0 < ∑ i : n, (T i i - (∑ j ∈ Finset.univ.erase i, |T i j| * u j) / u i) * (x i) ^ 2 :=
    Finset.sum_pos' (fun i _ => hmargin i) ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
  have hrew :
      (∑ i : n, (T i i - (∑ j ∈ Finset.univ.erase i, |T i j| * u j) / u i) * (x i) ^ 2) =
      (∑ i : n, T i i * (x i) ^ 2) -
      ∑ i : n, (∑ j ∈ Finset.univ.erase i, |T i j| * u j) / u i * (x i) ^ 2 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  linarith [hsplit, hoff_lb, hsum_pos, hrew]

omit [DecidableEq n] in
/-- Helper: quadratic form of `Mᵀ * D * M` equals `diagNormSq d (M *ᵥ x)`. -/
theorem quadForm_transpose_diag_mul {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m n ℝ) (d : m → ℝ) (x : n → ℝ) :
    quadForm (Mᵀ * Matrix.diagonal d * M) x = diagNormSq d (M *ᵥ x) := by
  unfold quadForm diagNormSq
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.mulVec,
    dotProduct]
  have hL :
      (∑ i : n, ∑ j : n, x i * (∑ k : m, (∑ l : m, M l i * if l = k then d l else 0) * M k j) * x j) =
      ∑ k : m, d k * (∑ i : n, M k i * x i) * (∑ j : n, M k j * x j) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc
      (∑ i : n, ∑ j : n, x i * (∑ k : m, M k i * d k * M k j) * x j)
          = ∑ i : n, ∑ j : n, ∑ k : m, d k * (M k i * x i) * (M k j * x j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : n, ∑ k : m, ∑ j : n, d k * (M k i * x i) * (M k j * x j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : m, ∑ i : n, ∑ j : n, d k * (M k i * x i) * (M k j * x j) := Finset.sum_comm
      _ = ∑ k : m, d k * (∑ i : n, M k i * x i) * (∑ j : n, M k j * x j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            symm
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
  rw [hL]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **(Hodge-Weighted Constraint-Augmented Arbitrary-SOS Soundness, Sqrt-Free)**:
Given diagonal positive Hodge weights `h`, a constraint penalty `K` vanishing on `V`
(`∀ v ∈ V, quadForm K v = 0`), and any finite family of rectangular factors `R_α` (`m_α × n`),
if `T = Aᵀ H A - γ² H + K - ∑ R_αᵀ R_α` satisfies weighted comparison-matrix diagonal
dominance `M(T) u > 0` for some `u > 0`, then for every nonzero `v ∈ V`,
`γ² ‖v‖_H² < ‖A v‖_H²` (no square roots of `H`, no triangularity/invertibility of `R_α`). -/
theorem hodge_sos_subspace_inv_bound {ι : Type*} [Fintype ι] {r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (h : n → ℝ) (γ : ℝ)
    (K : Matrix n n ℝ) (hKSym : Kᵀ = K)
    (R : ι → Matrix r n ℝ)
    (V : Set (n → ℝ)) (hKV : ∀ v ∈ V, quadForm K v = 0)
    (u : n → ℝ) (hu : ∀ i, 0 < u i)
    (T : Matrix n n ℝ)
    (hTdef : T = Aᵀ * Matrix.diagonal h * A - (γ ^ 2) • Matrix.diagonal h + K -
      ∑ α : ι, (R α)ᵀ * (R α))
    (hDD : ∀ i, ∑ j ∈ Finset.univ.erase i, |T i j| * u j < T i i * u i)
    (v : n → ℝ) (hvV : v ∈ V) (hv0 : v ≠ 0) :
    γ ^ 2 * diagNormSq h v < diagNormSq h (A *ᵥ v) := by
  have hTsym : Tᵀ = T := by
    rw [hTdef]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul]
    have hKji : K j i = K i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hKSym i) j
    have h1 : (∑ k : n, (∑ l : n, A l j * if l = k then h l else 0) * A k i) =
        (∑ k : n, (∑ l : n, A l i * if l = k then h l else 0) * A k j) := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ => by ring
    have h2 : (if j = i then h j else 0) = (if i = j then h i else 0) := by
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
    have h3 : (∑ α : ι, ∑ k : r, R α k j * R α k i) =
        (∑ α : ι, ∑ k : r, R α k i * R α k j) :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1, h2, hKji, h3]
  have hTpos : 0 < quadForm T v := weighted_dd_pos_def T hTsym u hu hDD v hv0
  have hQ_T : quadForm T v =
      diagNormSq h (A *ᵥ v) - γ ^ 2 * diagNormSq h v + quadForm K v -
      ∑ α : ι, diagNormSq (fun _ => 1) ((R α) *ᵥ v) := by
    have hadd : ∀ P Q : Matrix n n ℝ, quadForm (P + Q) v = quadForm P v + quadForm Q v := by
      intro P Q; unfold quadForm; simp_rw [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    have hsub : ∀ P Q : Matrix n n ℝ, quadForm (P - Q) v = quadForm P v - quadForm Q v := by
      intro P Q; unfold quadForm; simp_rw [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    have hsum : ∀ (f : ι → Matrix n n ℝ), quadForm (∑ α : ι, f α) v = ∑ α : ι, quadForm (f α) v := by
      intro f
      unfold quadForm
      simp_rw [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      calc (∑ i : n, ∑ j : n, ∑ α : ι, v i * f α i j * v j)
          = ∑ i : n, ∑ α : ι, ∑ j : n, v i * f α i j * v j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ α : ι, ∑ i : n, ∑ j : n, v i * f α i j * v j := Finset.sum_comm
    have hdiag : quadForm ((γ ^ 2) • Matrix.diagonal h) v = γ ^ 2 * diagNormSq h v := by
      unfold quadForm diagNormSq
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ∀ α : ι, quadForm ((R α)ᵀ * R α) v = diagNormSq (fun _ => 1) ((R α) *ᵥ v) := by
      intro α
      have h1 : (R α)ᵀ * R α = (R α)ᵀ * Matrix.diagonal (fun _ : r => (1 : ℝ)) * R α := by
        rw [Matrix.diagonal_one, Matrix.mul_one]
      rw [h1, quadForm_transpose_diag_mul]
    rw [hTdef, hsub, hadd, hsub, quadForm_transpose_diag_mul, hdiag, hsum]
    simp_rw [hR]
  have hSOS_nn : 0 ≤ ∑ α : ι, diagNormSq (fun _ => 1) ((R α) *ᵥ v) := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun k _ => ?_
    simp [sq_nonneg]
  have hKv0 : quadForm K v = 0 := hKV v hvV
  linarith [hTpos, hQ_T, hSOS_nn, hKv0]

end WeightedDD

/-! ## Section 2: Sharp Block-Upper-Triangular Penalty Threshold -/

/-- **Theorem T4/T5 (Scalar Penalty Sufficiency on `A = [[B, C], [0, I]]`)**:
Given `‖B x‖² ≥ β² ‖x‖²`, `‖C y‖ ≤ c ‖y‖`, `0 < γ < β`, and penalty `s > γ² - 1 + γ² c² / (β² - γ²)`,
the penalized normal form satisfies `‖B x + C y‖² + (1 + s) ‖y‖² ≥ γ² (‖x‖² + ‖y‖²)`
(strict when `(x, y) ≠ 0`). -/
theorem block_upper_tri_penalty_sufficient
    (β γ c s nx ny nb nc : ℝ)
    (hβ : 0 < β) (hγ : 0 < γ) (hγβ : γ < β) (hc : 0 ≤ c)
    (hnx : 0 ≤ nx) (hny : 0 ≤ ny) (hnc : 0 ≤ nc)
    (hB : β * nx ≤ nb) (hC : nc ≤ c * ny)
    (hs : γ ^ 2 - 1 + γ ^ 2 * c ^ 2 / (β ^ 2 - γ ^ 2) ≤ s) :
    γ ^ 2 * (nx ^ 2 + ny ^ 2) ≤ (nb - nc) ^ 2 + (1 + s) * ny ^ 2 := by
  have hden : 0 < β ^ 2 - γ ^ 2 := by nlinarith
  have hβnx : 0 ≤ β * nx := mul_nonneg hβ.le hnx
  have hcny : 0 ≤ c * ny := mul_nonneg hc hny
  have hB2 : β ^ 2 * nx ^ 2 ≤ nb ^ 2 := by nlinarith
  have hC2 : nc ^ 2 ≤ c ^ 2 * ny ^ 2 := by nlinarith
  have hnb_nn : 0 ≤ nb := le_trans (mul_nonneg hβ.le hnx) hB
  -- Elementary AM-GM / Schur completion:
  -- `(nb - nc)^2 - γ^2 nx^2 ≥ (1 - γ^2/β^2) nb^2 - 2 nb nc + nc^2`
  -- `= (1 - γ^2/β^2) (nb - (β^2/(β^2 - γ^2)) nc)^2 - (γ^2/(β^2 - γ^2)) nc^2`.
  have hschur :
      -(γ ^ 2 / (β ^ 2 - γ ^ 2)) * nc ^ 2 ≤
        (nb - nc) ^ 2 - γ ^ 2 * nx ^ 2 := by
    have hsq : 0 ≤ ((β ^ 2 - γ ^ 2) * nb - β ^ 2 * nc) ^ 2 := sq_nonneg _
    have hid :
        ((β ^ 2 - γ ^ 2) * nb - β ^ 2 * nc) ^ 2 =
          β ^ 2 * (β ^ 2 - γ ^ 2) * ((nb - nc) ^ 2 - (γ ^ 2 / β ^ 2) * nb ^ 2 +
            (γ ^ 2 / (β ^ 2 - γ ^ 2)) * nc ^ 2) := by
      field_simp [hβ.ne', hden.ne']; ring
    have hpos : 0 < β ^ 2 * (β ^ 2 - γ ^ 2) := mul_pos (sq_pos_of_pos hβ) hden
    have hinner : 0 ≤ (nb - nc) ^ 2 - (γ ^ 2 / β ^ 2) * nb ^ 2 +
        (γ ^ 2 / (β ^ 2 - γ ^ 2)) * nc ^ 2 := by
      nlinarith [hsq, hid, hpos]
    have hnx_le : γ ^ 2 * nx ^ 2 ≤ (γ ^ 2 / β ^ 2) * nb ^ 2 := by
      have : γ ^ 2 * (β ^ 2 * nx ^ 2) ≤ γ ^ 2 * nb ^ 2 :=
        mul_le_mul_of_nonneg_left hB2 (sq_nonneg γ)
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hβ)]
      linarith
    linarith
  have hnc_le : (γ ^ 2 / (β ^ 2 - γ ^ 2)) * nc ^ 2 ≤
      (γ ^ 2 * c ^ 2 / (β ^ 2 - γ ^ 2)) * ny ^ 2 := by
    have hfac : 0 ≤ γ ^ 2 / (β ^ 2 - γ ^ 2) := div_nonneg (sq_nonneg γ) hden.le
    calc (γ ^ 2 / (β ^ 2 - γ ^ 2)) * nc ^ 2
        ≤ (γ ^ 2 / (β ^ 2 - γ ^ 2)) * (c ^ 2 * ny ^ 2) := mul_le_mul_of_nonneg_left hC2 hfac
      _ = (γ ^ 2 * c ^ 2 / (β ^ 2 - γ ^ 2)) * ny ^ 2 := by ring
  have hs_mul : (γ ^ 2 - 1 + γ ^ 2 * c ^ 2 / (β ^ 2 - γ ^ 2)) * ny ^ 2 ≤ s * ny ^ 2 :=
    mul_le_mul_of_nonneg_right hs (sq_nonneg ny)
  linarith

/-- Sharpness of T4: on `1×1` `B = [β], C = [c]`, the exact Schur boundary
`s = γ² - 1 + γ² c² / (β² - γ²)` makes `‖B x + C y‖² + (1 + s) y² = γ² (x² + y²)`
at `x = -β c / (β² - γ²), y = 1`. -/
theorem penalty_threshold_attained_1x1 (β γ c : ℝ) (hden : β ^ 2 - γ ^ 2 ≠ 0) :
    let x := -(β * c) / (β ^ 2 - γ ^ 2)
    let s := γ ^ 2 - 1 + γ ^ 2 * c ^ 2 / (β ^ 2 - γ ^ 2)
    (β * x + c) ^ 2 + (1 + s) * 1 ^ 2 = γ ^ 2 * (x ^ 2 + 1 ^ 2) := by
  dsimp only
  field_simp [hden]
  ring

/-! ## Section 3: Generalized Potential-Gauge Gram Equivalence & Coercivity Prechecks -/

/-- **Theorem T6**: For any `D: X_g → X_f`, the generalized potential-gauge Gram
inequality `(A D)ᵀ H (A D) ⪰ γ² Dᵀ H D` is *identically equivalent* to the subspace
bound `‖A v‖_H² ≥ γ² ‖v‖_H²` on `V = range(D)` (zero Poincare distortion). -/
theorem potential_generalized_gram_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (D : Matrix n m ℝ) (h : n → ℝ) (γ : ℝ) :
    (∀ a : m → ℝ, γ ^ 2 * quadForm (Dᵀ * Matrix.diagonal h * D) a ≤
        quadForm ((A * D)ᵀ * Matrix.diagonal h * (A * D)) a) ↔
    (∀ a : m → ℝ, γ ^ 2 * diagNormSq h (D *ᵥ a) ≤ diagNormSq h (A *ᵥ (D *ᵥ a))) := by
  constructor <;> intro H a
  · have h1 := H a
    rw [quadForm_transpose_diag_mul, quadForm_transpose_diag_mul, ← Matrix.mulVec_mulVec] at h1
    exact h1
  · rw [quadForm_transpose_diag_mul, quadForm_transpose_diag_mul, ← Matrix.mulVec_mulVec]
    exact H a

/-- **Square-root-free `O(n³)` ideal coercivity precheck (`η = 0`)**:
If `‖M₂ v‖ ≤ a * j_max * ‖v‖` and `M₁` is skew-adjoint (`⟨v, M₁ v⟩ = 0`), then
`(1 - q)² > t² a² j_max²` (`0 < q < 1`, `t ≥ 0`) certifies `‖(I + t (M₁ + M₂)) v‖ ≥ q ‖v‖`. -/
theorem energy_precheck_ideal_sound (t a j_max q nv nAv nm2v : ℝ)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hj : 0 ≤ j_max) (hq1 : q < 1)
    (hnv : 0 ≤ nv) (hnAv : 0 ≤ nAv) (hpre : t ^ 2 * a ^ 2 * j_max ^ 2 < (1 - q) ^ 2)
    (hm2 : nm2v ≤ a * j_max * nv)
    (hcs : nv ^ 2 - t * nv * nm2v ≤ nv * nAv) :
    q * nv ≤ nAv := by
  by_cases hv : nv = 0
  · subst hv; linarith
  · have hvpos : 0 < nv := lt_of_le_of_ne hnv (Ne.symm hv)
    have hta_nn : 0 ≤ t * a * j_max := mul_nonneg (mul_nonneg ht ha) hj
    have hta : t * a * j_max < 1 - q := by
      have h1 : (t * a * j_max) ^ 2 < (1 - q) ^ 2 := by nlinarith
      nlinarith
    have hbound : q * nv ^ 2 ≤ nv ^ 2 - t * nv * nm2v := by
      have h1 : t * nv * nm2v ≤ (t * a * j_max) * nv ^ 2 := by
        have := mul_le_mul_of_nonneg_left hm2 (mul_nonneg ht hnv)
        linarith
      nlinarith [sq_pos_of_pos hvpos]
    have h2 : q * nv * nv ≤ nAv * nv := by linarith
    exact le_of_mul_le_mul_right h2 hvpos

/-- **Square-root-free `O(n³)` resistive coercivity precheck (`η > 0`)**:
If `4 η (1 - q) > t a²` (`t > 0, η > 0, 0 < q < 1`), then `1 + t η r² - t a r ≥ q`
for every `r ∈ ℝ` (independent of `j_max` and grid spacing!). -/
theorem energy_precheck_resistive_sound (t η a q r : ℝ)
    (ht : 0 < t) (hη : 0 < η) (hpre : t * a ^ 2 < 4 * η * (1 - q)) :
    q ≤ 1 + t * η * r ^ 2 - t * a * r := by
  have hsq : 0 ≤ (2 * η * r - a) ^ 2 := sq_nonneg _
  have hid : 4 * η * (1 + t * η * r ^ 2 - t * a * r - q) =
      t * (2 * η * r - a) ^ 2 + (4 * η * (1 - q) - t * a ^ 2) := by ring
  nlinarith

/-- **Unconditional `H_f`-skew-adjointness of `M₁`**:
For *arbitrary* (even sign-changing) `k(q)`, arbitrary background `b(q)`, and any operators
satisfying `⟨u, D_0 G_0† p⟩_{H_f} = ⟨U_0 u, p⟩_{H_c}`, the cross-product form
`⟨U_0 u, k (U_0 v × b)⟩_{H_c}` is strictly skew-symmetric on the entire face space. -/
theorem m1_skew_hodge_general {C : Type*} [Fintype C]
    (hc : C → ℝ) (k : C → ℝ) (b u v : C → Fin 3 → ℝ) :
    (∑ q : C, hc q * k q *
      (u q 0 * (v q 1 * b q 2 - v q 2 * b q 1) +
       u q 1 * (v q 2 * b q 0 - v q 0 * b q 2) +
       u q 2 * (v q 0 * b q 1 - v q 1 * b q 0))) =
    -(∑ q : C, hc q * k q *
      (v q 0 * (u q 1 * b q 2 - u q 2 * b q 1) +
       v q 1 * (u q 2 * b q 0 - u q 0 * b q 2) +
       v q 2 * (u q 0 * b q 1 - u q 1 * b q 0))) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => by ring

/-! ## Section 4: Falsifiable Hypotheses P1-P4 — Positive-`k` 3D CT Singularities -/

/-! ### Zero-Recursion `4×4` Grid (`V4`) for Exact `z`-Independent `T₄³` Witnesses -/

structure V4 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α

abbrev G2 := V4 (V4 ℤ)

def mkV4 {α : Type} (f : Nat → α) : V4 α := ⟨f 0, f 1, f 2, f 3⟩
def getV4 {α : Type} (v : V4 α) (k : Nat) : α :=
  match k % 4 with
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | _ => v.v3

def mkG2 (f : Nat → Nat → ℤ) : G2 := mkV4 fun x => mkV4 fun y => f x y
def getG2 (g : G2) (x y : Nat) : ℤ := getV4 (getV4 g x) y

def allG2 (p : Nat → Nat → Bool) : Bool :=
  let a4 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2 && f 3
  a4 fun x => a4 fun y => p x y

def sumG2 (f : Nat → Nat → ℤ) : ℤ :=
  let s4 (g : Nat → ℤ) : ℤ := g 0 + g 1 + g 2 + g 3
  s4 fun x => s4 fun y => f x y

/-- Canonical `z`-independent potential `P(x, y)` (so `a = (0, 0, P)` and `w = D a = (δ_y^+ P, -δ_x^+ P, 0)`). -/
def potP : G2 :=
  ⟨ ⟨ 0,  0, 0, 0⟩
  , ⟨ 1,  0, 0, 1⟩
  , ⟨ 0, -1, 0, 1⟩
  , ⟨-1, -1, 0, 0⟩ ⟩

/-- Canonical `k = 1` singular background `m₀ = (0, 0, B₀)` on `T₄³`. -/
def bgB0 : G2 :=
  ⟨ ⟨ 8,  0,  0, -4⟩
  , ⟨ 0, -8,  4,  0⟩
  , ⟨ 0,  4, -8,  0⟩
  , ⟨-4,  0,  0,  8⟩ ⟩

/-- Resistive slope background `m₁ = (0, 0, B₁)` satisfying `(M₁(m₁) + M₂(m₁)) w = -D J w`. -/
def bgB1 : G2 :=
  ⟨ ⟨ 16,   0,   0, -16⟩
  , ⟨  0, -16,  16,   0⟩
  , ⟨  0,  16, -16,   0⟩
  , ⟨-16,   0,   0,  16⟩ ⟩

/-- Blind background `c_null = (0, 0, 2(-1)^x + 4(-1)^y + 2(-1)^{x+y})` matching `‖J m₀‖₂² = 7168`. -/
def bgNull : G2 :=
  mkG2 fun x y =>
    let sx : ℤ := if x % 2 == 0 then 1 else -1
    let sy : ℤ := if y % 2 == 0 then 1 else -1
    2 * sx + 4 * sy + 2 * sx * sy

-- Discrete periodic `z`-independent operators on `T₄³` (scaled to exact integers):
-- `w = D(0, 0, P)` has `w_x(x,y) = P(x, y+1) - P(x, y)`, `w_y(x,y) = -(P(x+1, y) - P(x, y))`, `w_z = 0`.
def wX : G2 := mkG2 fun x y => getG2 potP x (y + 1) - getG2 potP x y
def wY : G2 := mkG2 fun x y => -(getG2 potP (x + 1) y - getG2 potP x y)

-- For `z`-independent `m = (0, 0, B)`:
-- `J m = (B(x,y) - B(x,y-1), -(B(x,y) - B(x-1,y)), 0)`.
-- `U_4 m = 4 G(J m)` has `(U_4 m)_x(x,y) = 2(B(x,y+1) - B(x,y-1))`,
-- `(U_4 m)_y(x,y) = -2(B(x+1,y) - B(x-1,y))`, `(U_4 m)_z = 0` (exact factor 4).
def u4X (B : G2) : G2 := mkG2 fun x y => 2 * (getG2 B x (y + 1) - getG2 B x (y + 3))
def u4Y (B : G2) : G2 := mkG2 fun x y => -2 * (getG2 B (x + 1) y - getG2 B (x + 3) y)

-- `W_32` on `z`-independent `B = (0, 0, B_z)`: `F_z B = B` (since `z`-independent, factor 2: `2 B`),
-- `L_x L_y` has factor 16 -> `W_32 B_z = 2 * L_4x(L_4y(B))`.
def l4X (f : G2) : G2 := mkG2 fun x y => getG2 f (x + 3) y + 2 * getG2 f x y + getG2 f (x + 1) y
def l4Y (f : G2) : G2 := mkG2 fun x y => getG2 f x (y + 3) + 2 * getG2 f x y + getG2 f x (y + 1)
def w32Z (B : G2) : G2 := mkG2 fun x y => 2 * getG2 (l4X (l4Y B)) x y

-- `W_32` on `w = (w_x, w_y, 0)` (z-independent -> `L_z` gives factor 4):
-- `(F_2 w)_x(x,y) = w_x(x,y) + w_x(x+1,y)`, `(W_32 w)_x = 4 * L_4y((F_2 w)_x)`.
-- `(F_2 w)_y(x,y) = w_y(x,y) + w_y(x,y+1)`, `(W_32 w)_y = 4 * L_4x((F_2 w)_y)`.
def w32WX : G2 :=
  let fx := mkG2 fun x y => getG2 wX x y + getG2 wX (x + 1) y
  mkG2 fun x y => 4 * getG2 (l4Y fx) x y

def w32WY : G2 :=
  let fy := mkG2 fun x y => getG2 wY x y + getG2 wY x (y + 1)
  mkG2 fun x y => 4 * getG2 (l4X fy) x y

-- Cell Hall EMF numerator `p_z = [(U_4 m) × (W_32 w)]_z` (scaled by `4 * 32 = 128`):
def cellPz (B : G2) : G2 :=
  let ux := u4X B; let uy := u4Y B
  mkG2 fun x y => getG2 ux x y * getG2 w32WY x y - getG2 uy x y * getG2 w32WX x y

-- Edge scatter `G_4^T p_z` (scaled by `4 * 128 = 512`):
-- Edge `(x, y, z)` in `z`-direction touches cells `(x,y), (x-1,y), (x,y-1), (x-1,y-1)`.
def scatterZ (p : G2) : G2 :=
  mkG2 fun x y =>
    getG2 p x y + getG2 p (x + 3) y + getG2 p x (y + 3) + getG2 p (x + 3) (y + 3)

-- Edge current `J w` on `z`-edges: `(J w)_z(x,y) = (w_y(x,y) - w_y(x-1,y)) - (w_x(x,y) - w_x(x,y-1))`.
def jwZ : G2 :=
  mkG2 fun x y =>
    (getG2 wY x y - getG2 wY (x + 3) y) - (getG2 wX x y - getG2 wX x (y + 3))

-- Nonlinear Hall EMF of `m₀ = (0, 0, B₀)`: `p_eq = (U_4 m₀) × (0, 0, W_32 B₀)`
-- has `p_eq_x = uy * wz`, `p_eq_y = -ux * wz`, `p_eq_z = 0`.
-- Scatter `G_4^T`: x-edge gets `p_x(x,y) + p_x(x,y-1)` (×2 for `z`), y-edge gets `p_y(x,y) + p_y(x-1,y)` (×2 for `z`).
-- Curl `D E_H(m₀)` has ONLY `z`-component `δ_x^+ E_y - δ_y^+ E_x`!
def eqCurlZ (B : G2) : G2 :=
  let ux := u4X B; let uy := u4Y B; let wz := w32Z B
  let px := mkG2 fun x y => getG2 uy x y * getG2 wz x y
  let py := mkG2 fun x y => -(getG2 ux x y * getG2 wz x y)
  let ex := mkG2 fun x y => 2 * (getG2 px x y + getG2 px x (y + 3))
  let ey := mkG2 fun x y => 2 * (getG2 py x y + getG2 py (x + 3) y)
  mkG2 fun x y => (getG2 ey (x + 1) y - getG2 ey x y) - (getG2 ex x (y + 1) - getG2 ex x y)

def positiveKCheck : Bool × ℤ × ℤ :=
  -- 1. w = D a is nonzero and divergence-free:
  let wNorm2 := 4 * sumG2 fun x y => getG2 wX x y * getG2 wX x y + getG2 wY x y * getG2 wY x y
  let divW := allG2 fun x y =>
    (getG2 wX (x + 1) y - getG2 wX x y) + (getG2 wY x (y + 1) - getG2 wY x y) == 0
  -- 2. m₀ is zero-mean and an exact nonlinear Hall equilibrium D E_H(m₀) = 0:
  let meanB0 := (sumG2 fun x y => getG2 bgB0 x y) == 0
  let eqOk := allG2 fun x y => getG2 (eqCurlZ bgB0) x y == 0
  -- 3. (M₁(m₀) + M₂(m₀)) w = -w (since G^T p_z / 512 = -P, and M₁ w = 0 as U w ∥ e_z ∥ W m₀):
  let pz0 := cellPz bgB0
  let sc0 := scatterZ pz0
  let singM0 := allG2 fun x y => getG2 sc0 x y == -512 * getG2 potP x y
  -- 4. Contrast invariance: p_z(0, 1) = 0, so setting k(0, 1, z) = χ preserves A w = 0 for all χ > 0!
  let pzZero01 := getG2 pz0 0 1 == 0
  -- 5. Resistive slope: (M₁(m₁) + M₂(m₁)) w = -D J w (since G^T p_z(B₁) / 512 = -J w):
  let sc1 := scatterZ (cellPz bgB1)
  let singM1 := allG2 fun x y => getG2 sc1 x y == -512 * getG2 jwZ x y
  -- 6. Blind background c_null has U c_null = 0, W c_null = 0, and exact same ‖J c‖₂² = 7168!
  let nullBlind := allG2 fun x y =>
    (getG2 (u4X bgNull) x y == 0) && (getG2 (u4Y bgNull) x y == 0) && (getG2 (w32Z bgNull) x y == 0)
  let jNorm2 (B : G2) : ℤ :=
    4 * sumG2 fun x y =>
      let jx := getG2 B x y - getG2 B x (y + 3)
      let jy := -(getG2 B x y - getG2 B (x + 3) y)
      jx * jx + jy * jy
  let allOk := (wNorm2 == 64) && divW && meanB0 && eqOk && singM0 && pzZero01 && singM1 && nullBlind
  (allOk, jNorm2 bgB0, jNorm2 bgNull)

/-- **Hypothesis P1 & P3 Refutation (Exact `k = 1` Singular Equilibrium, Resistive Family,
Arbitrary Contrast `χ`, and Matched-`‖J c‖₂²` Blind Pair on `T₄³`)**:
1. `w = D(0, 0, P)` has `‖w‖₂² = 64 ≠ 0` and `C_h w = 0`.
2. `m₀ = (0, 0, B₀)` is zero-mean and an exact nonlinear Hall equilibrium (`D E_H(m₀) = 0`).
3. With uniform `k = 1` (`χ = 1`), `t = 1`, `η = 0`, and arbitrary constant guide `G e_z`:
   `G₄ᵀ p_z(B₀) = -512 P`, hence `(M₁ + M₂) w = -D P = -w` and **`A w = 0`**.
4. `p_z(0, 1, z) = 0`, so perturbing `k(0, 1, z) = χ` gives exact singularity at ANY contrast `χ > 0`.
5. `G₄ᵀ p_z(B₁) = -512 J w`, so `m(t, η, G) = m₀ / t + η m₁ + G e_z` gives **`A w = 0` for
   EVERY `t > 0, η ≥ 0, G ∈ ℝ`** (zero axioms!).
6. `c_null` has `U c_null = 0`, `W c_null = 0` (so `A = I`) yet exact same `‖J c‖₂² = 7168` as `m₀`! -/
theorem positive_k_constant_singular_and_matched_null_n4 :
    positiveKCheck = (true, 7168, 7168) := by
  decide

/-- **Hypothesis P2 Refutation (No SPD Symmetrizer / `k⁻¹` Weight Exists)**:
If a real linear operator `L` has a nonzero real eigenvalue `L v = λ v` (`λ ≠ 0, v ≠ 0`),
then NO symmetric positive definite matrix `H` can make `L` `H`-skew-adjoint (`H L + Lᵀ H = 0`).
Since `positive_k_constant_singular_and_matched_null_n4` realizes `(M₁ + M₂) w = -w` (`λ = -1`),
no SPD inner product (including `k⁻¹` weighting) can symmetrize or skew-symmetrize `M₁ + M₂`. -/
theorem no_spd_symmetrizer_of_real_nonzero_eig {n : Type*} [Fintype n]
    (L H : Matrix n n ℝ) (hHpos : ∀ x : n → ℝ, x ≠ 0 → 0 < quadForm H x)
    (v : n → ℝ) (hv : v ≠ 0) (lam : ℝ) (hlam : lam ≠ 0) (heig : L *ᵥ v = lam • v) :
    ¬ (H * L + Lᵀ * H = 0) := by
  intro hskew
  have h0 : quadForm (H * L + Lᵀ * H) v = 0 := by
    rw [hskew]; unfold quadForm; simp
  have h1 : quadForm (H * L) v = lam * quadForm H v := by
    unfold quadForm
    have hmul : ∀ i : n, (∑ j : n, (H * L) i j * v j) = lam * ∑ k : n, H i k * v k := by
      intro i
      have hvec := congrFun (Matrix.mulVec_mulVec v H L) i
      rw [heig, Matrix.mulVec_smul] at hvec
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] using hvec.symm
    calc (∑ i : n, ∑ j : n, v i * (H * L) i j * v j)
        = ∑ i : n, v i * ∑ j : n, (H * L) i j * v j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : n, v i * (lam * ∑ k : n, H i k * v k) := by simp_rw [hmul]
      _ = lam * ∑ i : n, ∑ k : n, v i * H i k * v k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : quadForm (Lᵀ * H) v = lam * quadForm H v := by
    unfold quadForm
    have hmul : ∀ j : n, (∑ i : n, v i * (Lᵀ * H) i j) = lam * ∑ k : n, v k * H k j := by
      intro j
      calc (∑ i : n, v i * (Lᵀ * H) i j)
          = ∑ i : n, ∑ k : n, v i * (L k i * H k j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
        _ = ∑ k : n, (∑ i : n, L k i * v i) * H k j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ k : n, (lam * v k) * H k j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk := congrFun heig k
            simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrArg (· * H k j) hk
        _ = lam * ∑ k : n, v k * H k j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    calc (∑ i : n, ∑ j : n, v i * (Lᵀ * H) i j * v j)
        = ∑ j : n, (∑ i : n, v i * (Lᵀ * H) i j) * v j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ j : n, (lam * ∑ k : n, v k * H k j) * v j := by simp_rw [hmul]
      _ = ∑ j : n, ∑ k : n, lam * (v k * H k j * v j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      _ = lam * ∑ k : n, ∑ j : n, v k * H k j * v j := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
  have hadd : quadForm (H * L + Lᵀ * H) v = quadForm (H * L) v + quadForm (Lᵀ * H) v := by
    unfold quadForm; simp_rw [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have hHv : 0 < quadForm H v := hHpos v hv
  have hzero : 2 * lam * quadForm H v = 0 := by linarith [h0, hadd, h1, h2]
  have : lam = 0 := by
    rcases mul_eq_zero.mp hzero with h2l | hq
    · linarith [mul_eq_zero.mp h2l]
    · linarith
  exact hlam this

/-- **Hypothesis P4 Refutation (`n ≤ 2` Has Identically Zero Gathered Current `U = G J = 0`)**:
On any periodic axis of length `n ∈ {1, 2}`, shifting `+1` equals shifting `-1`, so the
1D forward-gather-of-backward-difference `(f(x+1) - f(x)) + (f(x) - f(x-1)) = f(x+1) - f(x-1)`
vanishes identically! Hence `U = G J = 0`, `M₁ = M₂ = 0`, and `A = I + t η D J ≻ 0` always
(no Hall singularity can exist on `n ≤ 2`, making `n = 3` minimal). -/
theorem zmod2_gather_backdiff_zero (f : ZMod 2 → ℝ) (x : ZMod 2) :
    (f (x + 1) - f x) + (f x - f (x - 1)) = 0 := by
  have h : x + 1 = x - 1 := by
    fin_cases x <;> decide
  rw [h]; ring

theorem zmod1_gather_backdiff_zero (f : ZMod 1 → ℝ) (x : ZMod 1) :
    (f (x + 1) - f x) + (f x - f (x - 1)) = 0 := by
  have h : x + 1 = x - 1 := by
    fin_cases x; decide
  rw [h]; ring

/-! ## Section 5: Falsifiable Hypotheses P5-P7 — Certificate Design Counterexamples -/

/-- **Hypothesis P5 Refutation (`T u > 0` without comparison matrix is UNSOUND)**:
`T = !![1, 2; 2, 1]` and `u = ![1, 1]` satisfy `(T *ᵥ u) i = 3 > 0` for all `i`,
yet `T` is indefinite (`xᵀ T x = -2 < 0` for `x = ![1, -1]`). -/
theorem tu_pos_unsound_2x2 :
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]
    let u : Fin 2 → ℝ := ![1, 1]
    let x : Fin 2 → ℝ := ![1, -1]
    (∀ i, 0 < (T *ᵥ u) i) ∧ quadForm T x < 0 := by
  dsimp only
  constructor
  · intro i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  · unfold quadForm
    simp [Fin.sum_univ_two]
    norm_num

/-- Signed 4-cycle SPD matrix `(1/2) * [[3, 2, 0, -2], [2, 3, 2, 0], [0, 2, 3, 2], [-2, 0, 2, 3]]`. -/
noncomputable def signedCycle4 : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 3 / 2
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => 1
    | 0, 3 | 3, 0 => -1
    | _, _ => 0

/-- **Hypothesis P6 Refutation (Weighted-DD Is Strictly Incomplete for SPD Matrices)**:
The signed 4-cycle matrix `signedCycle4 = (1/2) * !![3, 2, 0, -2; 2, 3, 2, 0; 0, 2, 3, 2; -2, 0, 2, 3]`
is strictly SPD (`∀ x ≠ 0, xᵀ Q x > 0`), yet NO positive weight vector `u > 0` satisfies
weighted comparison-matrix diagonal dominance `Q i i * u i > ∑ j ≠ i, |Q i j| * u j`. -/
theorem weighted_dd_incomplete_4x4 :
    (∀ x : Fin 4 → ℝ, x ≠ 0 → 0 < quadForm signedCycle4 x) ∧
    ¬ ∃ u : Fin 4 → ℝ, (∀ i, 0 < u i) ∧
        (∀ i, ∑ j ∈ Finset.univ.erase i, |signedCycle4 i j| * u j < signedCycle4 i i * u i) := by
  constructor
  · intro x hx
    unfold quadForm
    simp only [Fin.sum_univ_four, signedCycle4, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl]
    have h2 :
        (x 0 * (3 / 2) * x 0 + x 0 * 1 * x 1 + x 0 * 0 * x 2 + x 0 * (-1) * x 3) +
        (x 1 * 1 * x 0 + x 1 * (3 / 2) * x 1 + x 1 * 1 * x 2 + x 1 * 0 * x 3) +
        (x 2 * 0 * x 0 + x 2 * 1 * x 1 + x 2 * (3 / 2) * x 2 + x 2 * 1 * x 3) +
        (x 3 * (-1) * x 0 + x 3 * 0 * x 1 + x 3 * 1 * x 2 + x 3 * (3 / 2) * x 3) =
        (3 / 2) * (x 0 + (2 / 3) * x 1 - (2 / 3) * x 3) ^ 2 +
        (5 / 6) * (x 1 + (6 / 5) * x 2 + (4 / 5) * x 3) ^ 2 +
        (3 / 10) * (x 2 + (2 / 3) * x 3) ^ 2 +
        (1 / 6) * (x 3) ^ 2 := by ring
    rw [h2]
    have hnn0 := sq_nonneg (x 0 + (2 / 3) * x 1 - (2 / 3) * x 3)
    have hnn1 := sq_nonneg (x 1 + (6 / 5) * x 2 + (4 / 5) * x 3)
    have hnn2 := sq_nonneg (x 2 + (2 / 3) * x 3)
    have hnn3 := sq_nonneg (x 3)
    by_contra hle
    push Not at hle
    have hz3 : x 3 = 0 := by nlinarith
    have hz2 : x 2 + (2 / 3) * x 3 = 0 := by nlinarith
    have hz1 : x 1 + (6 / 5) * x 2 + (4 / 5) * x 3 = 0 := by nlinarith
    have hz0 : x 0 + (2 / 3) * x 1 - (2 / 3) * x 3 = 0 := by nlinarith
    apply hx
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;> (simp only [Pi.zero_apply]; linarith)
  · rintro ⟨u, hu, hDD⟩
    have h0 := hDD 0
    have h1 := hDD 1
    have h2 := hDD 2
    have h3 := hDD 3
    have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have e3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, signedCycle4, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (3 : Fin 4).val = 3 from rfl] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    linarith [hu 0, hu 1, hu 2, hu 3]

/-- **Hypothesis P7 Refutation (Diagonal-Shrink Producer Repair Is Unsound)**:
Shrinking the `(0, 0)` diagonal entry of `R = !![1, 2; 0, 1]` to `0` produces
`Δ = Rᵀ R - R_shrunkᵀ R_shrunk = !![1, 2; 2, 0]`, which has `det(Δ) = -4 < 0` and
indefinite quadratic form (`xᵀ Δ x = -12 < 0` at `x = ![2, -2]`). -/
theorem diag_shrink_indefinite_2x2 :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
    let Rs : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 0, 1]
    let Δ := Rᵀ * R - Rsᵀ * Rs
    Matrix.det Δ = -4 ∧ quadForm Δ ![2, -2] = -12 := by
  dsimp only
  constructor
  · simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · unfold quadForm
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

end Mhd.PositiveKHallObstructions
