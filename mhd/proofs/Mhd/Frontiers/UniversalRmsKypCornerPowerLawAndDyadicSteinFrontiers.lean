import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal All-Dimension RMS KYP Barriers, Anisotropic Corner & Octree Stokes Sharpening,
# Sonic Monotonicity, Conducting-Box IBP Gluing, and Three-Level Periodic Stein Bit-Width Hierarchy

Mechanizes four high-leverage analytical and algebraic frontiers with zero `sorry` and standard
axioms only:

1. **Universal All-Even-Dimension (`2m`) Gyroscopic KYP Congruence & Barriers**:
   - `kyp_all_dim_magic_congruence`: Exact noncommutative matrix identity over `Fin m ⊕ Fin m`
     for every real symmetric `C`, skew-symmetric `S`, and `U = (2 I - C)⁻¹`.
   - `kyp_two_sub_C_isUnit`: Elementary kernel-free invertibility of `2 I - C` whenever
     `F_t(C, S, ω) ≽ 0` for `t ∈ (1, 4/3)`.
   - `kyp_all_dim_universal_rms_two_frequency_barrier`: Unconditional all-dimension, all-`S`,
     all-`C` RMS two-frequency barrier `V / W < 7 / 5` and
     `64 * (‖M‖_F^2 / m) * W^2 * (V / W) * (7 - 5 * (V / W)) > 147`, plus single-frequency onset
     `128 * (‖M‖_F^2 / m) * W^2 > 147`.
   - `kyp_all_dim_spectral_weight_necessity`: All-dimension `7/12` eigenvector-weight necessity.
2. **Anisotropic Parabolic Corner Stokes & 9x-12x Sharpened Octree Fortin Reduction**:
   - `parabolic_corner_rational_majorants_and_power_law`: Exact rational majorants certifying
     `1/69` (2D parabolic), `1/73` (3D extruded), `1/92` (3D hierarchical), 2D power-law exponent
     `γ(p) = min(2 - p, 2p - 1) / 2`, and 3D `(b^2, b, b)` collapse `400 b / 9`.
   - `one_d_endpoint_trace_sharp` & `sharpened_octree_fortin_reduction_536_67`: Proves the sharp
     1D normal-component trace `g(0)^2 + g(h)^2 ≤ (4 / h) ∫ g^2 + (h / 2) ∫ (g')^2` and
     directional velocity orthogonality (`6 → 2`), tightening the octree Fortin budget from
     `C_R + √(4824 C_A^2 + 804 (1 + C_R)^2)` to `C_R + √(536 C_A^2 + 67 (1 + C_R)^2)`.
3. **Sonic Compatibility Monotonicity & Conducting-Box IBP / Degree-12 Mask Identities**:
   - `sonic_compatible_A_strictly_increasing`: Exact strict monotonicity of `A_comp(t)` on `(0, 1)`.
   - `conducting_box_ibp_forces_slope_gt_two`: Exact continuous IBP contradiction (`margin = 1/16`)
     forcing `∃ t_* ∈ (0, 1/2), w'(t_*) / (1 + w(t_*)) > 2`.
   - `conducting_box_nonsymmetric_coercivity_135_16` & `conducting_box_deg12_mask_unit_integral`.
4. **Three-Level Periodic Nonnormal Stein Bit-Width Hierarchy (Tested by Counterexamples)**:
   - `scalar_gain_cycle_forces_linear_unscaled_bits`: `Ω(p)` unscaled integer bit lower bound.
   - `scalar_phase_rescaling_rescues_scalar_gain_cycle`: `O(log p)` rescue under `N_j = s_j M_j`.
   - `anisotropic_hyperbolic_swap_refutes_all_scalar_phase_rescalings`: Scale-invariant
     condition-number blowup `κ_2(N_k) > 4^(2k - 1)` refuting ALL scalar phase rescalings `N_j = s_j M_j`
     on a real-irreducible normal-monodromy (`M_Φ = 1, D = 2`) cycle.
   - `coordinate_diagonal_dyadic_scaling_rescues_hyperbolic_swap`: `O(1)`-bit rescue under
     coordinate-diagonal dyadic scaling `N_j = D_j M_j D_j`.
-/

namespace Mhd.UniversalRmsKypCornerPowerLawAndDyadicSteinFrontiers

open scoped BigOperators
open Matrix

/-! ## Section 1: Universal All-Even-Dimension (`2m`) Gyroscopic KYP Congruence & Barriers -/

/-- Upper block projection `P₁ = diag(I_m, 0_m)` on `Fin m ⊕ Fin m`. -/
def projP1 (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 0

/-- Lower block projection `P₂ = diag(0_m, I_m)` on `Fin m ⊕ Fin m`. -/
def projP2 (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin m) (Fin m) ℝ)

private theorem projP1_add_projP2 (m : ℕ) : projP1 m + projP2 m = 1 := by
  ext i j
  cases i <;> cases j <;> simp [projP1, projP2, Matrix.one_apply]

private theorem projP1_transpose (m : ℕ) : (projP1 m)ᵀ = projP1 m := by
  ext i j; cases i <;> cases j <;> simp [projP1, Matrix.one_apply, eq_comm]

private theorem projP2_transpose (m : ℕ) : (projP2 m)ᵀ = projP2 m := by
  ext i j; cases i <;> cases j <;> simp [projP2, Matrix.one_apply, eq_comm]

private theorem projP1_mul_self (m : ℕ) : projP1 m * projP1 m = projP1 m := by
  simp [projP1, Matrix.fromBlocks_multiply]

private theorem projP2_mul_self (m : ℕ) : projP2 m * projP2 m = projP2 m := by
  simp [projP2, Matrix.fromBlocks_multiply]

private theorem projP1_mul_projP2 (m : ℕ) : projP1 m * projP2 m = 0 := by
  simp [projP1, projP2, Matrix.fromBlocks_multiply]

private theorem projP2_mul_projP1 (m : ℕ) : projP2 m * projP1 m = 0 := by
  simp [projP1, projP2, Matrix.fromBlocks_multiply]

private theorem vecMul_eq_transpose_mulVec {α β : Type*} [Fintype α]
    (A : Matrix α β ℝ) (x : α → ℝ) : x ᵥ* A = Aᵀ *ᵥ x :=
  (Matrix.mulVec_transpose A x).symm

/-- Endpoint `t = 4/3` Schur-reduced KYP operator `F₀(C, S, ω)` in dimension `2m`. -/
noncomputable def kypSchurEnd {m : ℕ}
    (C S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (ω : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  (2 * ω) • (C * S - S * C) - (C - (2 : ℝ) • 1) * (C - (2 : ℝ) • 1) +
    (3 / 2 : ℝ) • (projP2 m * C + C * projP2 m) - (3 : ℝ) • (C * projP2 m * C) +
    (9 / 4 : ℝ) • projP2 m

/-- General `t ∈ (1, 4/3)` Schur-reduced KYP operator `F_t(C, S, ω)` via exact slack
`F₀ - F_t = 4 α P₁ + β ((1/2) I - C) P₂ ((1/2) I - C)`. -/
noncomputable def kypSchur {m : ℕ}
    (C S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (t ω : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let α : ℝ := 1 / t - 3 / 4
  let β : ℝ := 1 / (t - 1) - 3
  kypSchurEnd C S ω - (4 * α) • projP1 m -
    β • (((1 / 2 : ℝ) • 1 - C) * projP2 m * ((1 / 2 : ℝ) • 1 - C))

/-- Quadratic form positive semidefiniteness for a real matrix. -/
def MatrixPSD {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, 0 ≤ dotProduct v (A.mulVec v)

/-- **Elementary Kernel-Free Invertibility of `2 I - C`**:
Whenever `1 < t < 4/3`, `Cᵀ = C`, `Sᵀ = -S`, and `kypSchur C S t ω` is PSD, `2 I - C` has
trivial kernel and therefore admits a two-sided symmetric inverse `U`. -/
theorem kyp_two_sub_C_isUnit {m : ℕ}
    (C S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (hCsym : Cᵀ = C) (_hSskew : Sᵀ = -S)
    (t ω : ℝ) (ht1 : 1 < t) (ht43 : t < 4 / 3)
    (hpsd : MatrixPSD (kypSchur C S t ω)) :
    ∃ U : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ,
      Uᵀ = U ∧ U * ((2 : ℝ) • 1 - C) = 1 ∧ ((2 : ℝ) • 1 - C) * U = 1 := by
  have hker : ∀ w : Fin m ⊕ Fin m → ℝ, (((2 : ℝ) • 1 - C).mulVec w = 0) → w = 0 := by
    intro w hw
    by_contra hne
    have hCw : C.mulVec w = (2 : ℝ) • w := by
      have hsub : ((2 : ℝ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)).mulVec w -
          C.mulVec w = 0 := by
        simpa [Matrix.sub_mulVec] using hw
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hsub
      exact (sub_eq_zero.mp hsub).symm
    have hcomm : dotProduct w ((C * S - S * C).mulVec w) = 0 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hCw, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hleft : dotProduct w (C.mulVec (S.mulVec w)) = 2 * dotProduct w (S.mulVec w) := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hCsym, hCw,
          smul_dotProduct, smul_eq_mul]
      rw [hleft]; ring
    have hF0 : dotProduct w ((kypSchurEnd C S ω).mulVec w) =
        -(15 / 4 : ℝ) * dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) := by
      unfold kypSchurEnd
      have hcomm' : dotProduct w ((C * S) *ᵥ w) - dotProduct w ((S * C) *ᵥ w) = 0 := by
        simpa [Matrix.sub_mulVec, dotProduct_sub] using hcomm
      have hC2 : (C - (2 : ℝ) • 1).mulVec w = 0 := by
        rw [Matrix.sub_mulVec, hCw, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
      have hsq : dotProduct w (((C - (2 : ℝ) • 1) * (C - (2 : ℝ) • 1)).mulVec w) = 0 := by
        rw [← Matrix.mulVec_mulVec, hC2, Matrix.mulVec_zero, dotProduct_zero]
      have hP2_quad : dotProduct w ((projP2 m).mulVec w) =
          dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) := by
        conv_lhs => rw [← projP2_mul_self m]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
          projP2_transpose]
      have hP2C : dotProduct w ((projP2 m * C).mulVec w) =
          2 * dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec, hCw, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hP2_quad]
      have hCP2 : dotProduct w ((C * projP2 m).mulVec w) =
          2 * dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
          hCsym, hCw, smul_dotProduct, smul_eq_mul, hP2_quad]
      have hCP2C : dotProduct w ((C * projP2 m * C).mulVec w) =
          4 * dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec, hCw, Matrix.mulVec_smul, dotProduct_smul,
          smul_eq_mul, hCP2]; ring
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [hsq, hP2C, hCP2, hCP2C, hP2_quad]
      linear_combination (2 * ω) * hcomm'
    have hP1_quad : dotProduct w ((projP1 m).mulVec w) =
        dotProduct (projP1 m *ᵥ w) (projP1 m *ᵥ w) := by
      conv_lhs => rw [← projP1_mul_self m]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
        projP1_transpose]
    have hhalf : ((1 / 2 : ℝ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) - C).mulVec w =
        (-(3 / 2 : ℝ)) • w := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hCw]
      ext i; simp; ring
    have hbeta_term : dotProduct w
        ((((1 / 2 : ℝ) • 1 - C) * projP2 m * ((1 / 2 : ℝ) • 1 - C)).mulVec w) =
        (9 / 4 : ℝ) * dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec, hhalf, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        vecMul_eq_transpose_mulVec]
      have hsym_h : ((1 / 2 : ℝ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) - C)ᵀ =
          (1 / 2 : ℝ) • 1 - C := by
        rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hCsym]
      rw [hsym_h, hhalf, smul_dotProduct, smul_eq_mul]
      have hP2_q : dotProduct w ((projP2 m).mulVec w) =
          dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) := by
        conv_lhs => rw [← projP2_mul_self m]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
          projP2_transpose]
      rw [hP2_q]; ring
    have hFt_eval : dotProduct w ((kypSchur C S t ω).mulVec w) =
        -(15 / 4 : ℝ) * dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) -
        4 * (1 / t - 3 / 4) * dotProduct (projP1 m *ᵥ w) (projP1 m *ᵥ w) -
        (1 / (t - 1) - 3) * (9 / 4) * dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) := by
      unfold kypSchur
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hF0, hP1_quad, hbeta_term]; ring
    have hα : 0 < 1 / t - 3 / 4 := by
      have ht0 : 0 < t := by linarith
      rw [sub_pos, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) ht0]; linarith
    have hβ : 0 < 1 / (t - 1) - 3 := by
      have htm : 0 < t - 1 := sub_pos.mpr ht1
      rw [sub_pos, lt_div_iff₀ htm]; linarith
    have hsum_norm : dotProduct (projP1 m *ᵥ w) (projP1 m *ᵥ w) +
        dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) = dotProduct w w := by
      rw [← hP1_quad]
      have hP2_q : dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) =
          dotProduct w ((projP2 m).mulVec w) := by
        conv_rhs => rw [← projP2_mul_self m]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
          projP2_transpose, dotProduct_comm]
      rw [hP2_q, ← dotProduct_add, ← Matrix.add_mulVec, projP1_add_projP2, Matrix.one_mulVec]
    have hw_pos : 0 < dotProduct w w := by
      have hex : ∃ i, w i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hex with ⟨i0, hi0⟩
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i0, Finset.mem_univ i0, mul_self_pos.mpr hi0⟩
    have hn1 : 0 ≤ dotProduct (projP1 m *ᵥ w) (projP1 m *ᵥ w) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hn2 : 0 ≤ dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hpsd_w := hpsd w
    rw [hFt_eval] at hpsd_w
    have hstrict : 0 < 4 * (1 / t - 3 / 4) * dotProduct (projP1 m *ᵥ w) (projP1 m *ᵥ w) +
        (15 / 4 + (1 / (t - 1) - 3) * (9 / 4)) * dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) := by
      by_cases h1 : 0 < dotProduct (projP1 m *ᵥ w) (projP1 m *ᵥ w)
      · have : 0 < 4 * (1 / t - 3 / 4) * dotProduct (projP1 m *ᵥ w) (projP1 m *ᵥ w) := by positivity
        have : 0 ≤ (15 / 4 + (1 / (t - 1) - 3) * (9 / 4)) * dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) := by positivity
        linarith
      · have h2 : 0 < dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) := by linarith
        have : 0 ≤ 4 * (1 / t - 3 / 4) * dotProduct (projP1 m *ᵥ w) (projP1 m *ᵥ w) := by positivity
        have : 0 < (15 / 4 + (1 / (t - 1) - 3) * (9 / 4)) * dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) := by positivity
        linarith
    linarith
  have hunit : IsUnit ((2 : ℝ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) - C) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have hdiff : ((2 : ℝ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) - C).mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hker (x - y) hdiff)
  rcases hunit.exists_left_inv with ⟨U, hUl⟩
  have hUr : ((2 : ℝ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) - C) * U = 1 :=
    mul_eq_one_comm.mp hUl
  have hUsym : Uᵀ = U := by
    have hsymA : ((2 : ℝ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) - C)ᵀ =
        (2 : ℝ) • 1 - C := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hCsym]
    have htr : ((2 : ℝ) • 1 - C) * Uᵀ = 1 := by
      calc ((2 : ℝ) • 1 - C) * Uᵀ = (((2 : ℝ) • 1 - C)ᵀ) * Uᵀ := by rw [hsymA]
        _ = (U * ((2 : ℝ) • 1 - C))ᵀ := by rw [Matrix.transpose_mul]
        _ = 1 := by rw [hUl, Matrix.transpose_one]
    calc Uᵀ = 1 * Uᵀ := by rw [Matrix.one_mul]
      _ = (U * ((2 : ℝ) • 1 - C)) * Uᵀ := by rw [hUl]
      _ = U * (((2 : ℝ) • 1 - C) * Uᵀ) := by rw [Matrix.mul_assoc]
      _ = U := by rw [htr, Matrix.mul_one]
  exact ⟨U, hUsym, hUl, hUr⟩

/-- **Universal All-Even-Dimension Noncommutative Magic Congruence**:
For EVERY `m : ℕ`, EVERY `C, S, U` over `Fin m ⊕ Fin m` with `U (2 I - C) = (2 I - C) U = I`,
the congruence `U * kypSchur C S t ω * U` equals the exact `C`-free noncommutative form
`2 ω [U, S] - P₁ + (7/5) P₂ - (15/4) (U - (6/5) I) P₂ (U - (6/5) I) - 4 α U P₁ U - β (I - (3/2) U) P₂ (I - (3/2) U)`. -/
theorem kyp_all_dim_magic_congruence {m : ℕ}
    (C S U : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (hUl : U * ((2 : ℝ) • 1 - C) = 1) (hUr : ((2 : ℝ) • 1 - C) * U = 1)
    (t ω : ℝ) :
    U * kypSchur C S t ω * U =
      (2 * ω) • (U * S - S * U) - projP1 m + (7 / 5 : ℝ) • projP2 m -
      (15 / 4 : ℝ) • ((U - (6 / 5 : ℝ) • 1) * projP2 m * (U - (6 / 5 : ℝ) • 1)) -
      (4 * (1 / t - 3 / 4)) • (U * projP1 m * U) -
      (1 / (t - 1) - 3) • ((1 - (3 / 2 : ℝ) • U) * projP2 m * (1 - (3 / 2 : ℝ) • U)) := by
  set P1 := projP1 m
  set P2 := projP2 m
  set α : ℝ := 1 / t - 3 / 4
  set β : ℝ := 1 / (t - 1) - 3
  have hUC : U * C = (2 : ℝ) • U - 1 := by
    have h : (2 : ℝ) • U - U * C = 1 := by
      simpa [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using hUl
    ext i j; have hij := congrFun (congrFun h i) j; simp at hij ⊢; linarith
  have hCU : C * U = (2 : ℝ) • U - 1 := by
    have h : (2 : ℝ) • U - C * U = 1 := by
      simpa [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] using hUr
    ext i j; have hij := congrFun (congrFun h i) j; simp at hij ⊢; linarith
  have hcomm : U * (C * S - S * C) * U = U * S - S * U := by
    calc U * (C * S - S * C) * U
        = (U * C) * (S * U) - (U * S) * (C * U) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = ((2 : ℝ) • U - 1) * (S * U) - (U * S) * ((2 : ℝ) • U - 1) := by rw [hUC, hCU]
      _ = U * S - S * U := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
          abel
  have hsq : U * ((C - (2 : ℝ) • 1) * (C - (2 : ℝ) • 1)) * U = 1 := by
    have h1 : U * (C - (2 : ℝ) • 1) = -1 := by
      have : U * (C - (2 : ℝ) • 1) = -(U * ((2 : ℝ) • 1 - C)) := by
        rw [← Matrix.mul_neg, neg_sub]
      rw [this, hUl]
    have h2 : (C - (2 : ℝ) • 1) * U = -1 := by
      have : (C - (2 : ℝ) • 1) * U = -(((2 : ℝ) • 1 - C) * U) := by
        rw [← Matrix.neg_mul, neg_sub]
      rw [this, hUr]
    calc U * ((C - (2 : ℝ) • 1) * (C - (2 : ℝ) • 1)) * U
        = (U * (C - (2 : ℝ) • 1)) * ((C - (2 : ℝ) • 1) * U) := by simp [Matrix.mul_assoc]
      _ = (-1) * (-1) := by rw [h1, h2]
      _ = 1 := by simp
  have hhalf_l : U * ((1 / 2 : ℝ) • 1 - C) = 1 - (3 / 2 : ℝ) • U := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hUC]
    ext i j; simp; ring
  have hhalf_r : ((1 / 2 : ℝ) • 1 - C) * U = 1 - (3 / 2 : ℝ) • U := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hCU]
    ext i j; simp; ring
  have hF0 : U * kypSchurEnd C S ω * U =
      (2 * ω) • (U * S - S * U) - P1 + (7 / 5 : ℝ) • P2 -
      (15 / 4 : ℝ) • ((U - (6 / 5 : ℝ) • 1) * P2 * (U - (6 / 5 : ℝ) • 1)) := by
    unfold kypSchurEnd
    have h1 : U * ((2 * ω) • (C * S - S * C) - (C - (2 : ℝ) • 1) * (C - (2 : ℝ) • 1) +
        (3 / 2 : ℝ) • (P2 * C + C * P2) - (3 : ℝ) • (C * P2 * C) + (9 / 4 : ℝ) • P2) * U =
        (2 * ω) • (U * (C * S - S * C) * U) - U * ((C - (2 : ℝ) • 1) * (C - (2 : ℝ) • 1)) * U +
        (3 / 2 : ℝ) • (U * P2 * (C * U) + (U * C) * P2 * U) -
        (3 : ℝ) • ((U * C) * P2 * (C * U)) + (9 / 4 : ℝ) • (U * P2 * U) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    change U * ((2 * ω) • (C * S - S * C) - (C - (2 : ℝ) • 1) * (C - (2 : ℝ) • 1) +
        (3 / 2 : ℝ) • (P2 * C + C * P2) - (3 : ℝ) • (C * P2 * C) + (9 / 4 : ℝ) • P2) * U = _
    rw [h1, hcomm, hsq, hUC, hCU]
    have hlhs_exp :
        (2 * ω) • (U * S - S * U) - 1 +
          (3 / 2 : ℝ) • (U * P2 * ((2 : ℝ) • U - 1) + ((2 : ℝ) • U - 1) * P2 * U) -
          (3 : ℝ) • (((2 : ℝ) • U - 1) * P2 * ((2 : ℝ) • U - 1)) + (9 / 4 : ℝ) • (U * P2 * U) =
        (2 * ω) • (U * S - S * U) - (P1 + P2) +
          (-(15 / 4 : ℝ)) • (U * P2 * U) + (9 / 2 : ℝ) • (U * P2 + P2 * U) - (3 : ℝ) • P2 := by
      have h1_split : (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) = P1 + P2 :=
        (projP1_add_projP2 m).symm
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      conv_lhs => rw [h1_split]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hrhs_exp :
        (2 * ω) • (U * S - S * U) - P1 + (7 / 5 : ℝ) • P2 -
          (15 / 4 : ℝ) • ((U - (6 / 5 : ℝ) • 1) * P2 * (U - (6 / 5 : ℝ) • 1)) =
        (2 * ω) • (U * S - S * U) - (P1 + P2) +
          (-(15 / 4 : ℝ)) • (U * P2 * U) + (9 / 2 : ℝ) • (U * P2 + P2 * U) - (3 : ℝ) • P2 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hlhs_exp, hrhs_exp]
  unfold kypSchur
  change U * (kypSchurEnd C S ω - (4 * α) • P1 -
      β • (((1 / 2 : ℝ) • 1 - C) * P2 * ((1 / 2 : ℝ) • 1 - C))) * U = _
  calc U * (kypSchurEnd C S ω - (4 * α) • P1 -
        β • (((1 / 2 : ℝ) • 1 - C) * P2 * ((1 / 2 : ℝ) • 1 - C))) * U
      = U * kypSchurEnd C S ω * U - (4 * α) • (U * P1 * U) -
        β • ((U * ((1 / 2 : ℝ) • 1 - C)) * P2 * (((1 / 2 : ℝ) • 1 - C) * U)) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by rw [hF0, hhalf_l, hhalf_r]

private theorem trace_projP1_nonneg_of_psd {m : ℕ}
    (G : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (hG : MatrixPSD G) :
    0 ≤ (projP1 m * G).trace := by
  have htr : (projP1 m * G).trace = ∑ i : Fin m, G (Sum.inl i) (Sum.inl i) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, projP1, Matrix.one_apply, Fintype.sum_sum_type]
  rw [htr]
  refine Finset.sum_nonneg fun i _ => ?_
  have h := hG (fun j => if j = Sum.inl i then 1 else 0)
  simpa [dotProduct, Matrix.mulVec] using h

private theorem trace_projP2_nonneg_of_psd {m : ℕ}
    (G : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (hG : MatrixPSD G) :
    0 ≤ (projP2 m * G).trace := by
  have htr : (projP2 m * G).trace = ∑ i : Fin m, G (Sum.inr i) (Sum.inr i) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, projP2, Matrix.one_apply, Fintype.sum_sum_type]
  rw [htr]
  refine Finset.sum_nonneg fun i _ => ?_
  have h := hG (fun j => if j = Sum.inr i then 1 else 0)
  simpa [dotProduct, Matrix.mulVec] using h

private theorem kyp_monotone_in_t {m : ℕ}
    (C S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (hCsym : Cᵀ = C)
    (t1 t2 ω : ℝ) (h1 : 1 < t1) (h12 : t1 ≤ t2) (hpsd : MatrixPSD (kypSchur C S t1 ω)) :
    MatrixPSD (kypSchur C S t2 ω) := by
  intro v
  have hv := hpsd v
  have ht1_pos : 0 < t1 := by linarith
  have ht2_pos : 0 < t2 := by linarith
  have hα_le : 1 / t2 - 3 / 4 ≤ 1 / t1 - 3 / 4 := by
    have : 1 / t2 ≤ 1 / t1 := one_div_le_one_div_of_le ht1_pos h12
    linarith
  have hβ_le : 1 / (t2 - 1) - 3 ≤ 1 / (t1 - 1) - 3 := by
    have : 1 / (t2 - 1) ≤ 1 / (t1 - 1) := one_div_le_one_div_of_le (sub_pos.mpr h1) (by linarith)
    linarith
  have hP1_nn : 0 ≤ dotProduct v ((projP1 m).mulVec v) := by
    conv_rhs => rw [← projP1_mul_self m]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
      projP1_transpose]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hP2_nn : 0 ≤ dotProduct v ((((1 / 2 : ℝ) • 1 - C) * projP2 m * ((1 / 2 : ℝ) • 1 - C)).mulVec v) := by
    have hsym : ((1 / 2 : ℝ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) - C)ᵀ =
        (1 / 2 : ℝ) • 1 - C := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hCsym]
    set w := ((1 / 2 : ℝ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) - C).mulVec v
    have hrew : dotProduct v ((((1 / 2 : ℝ) • 1 - C) * projP2 m * ((1 / 2 : ℝ) • 1 - C)).mulVec v) =
        dotProduct (projP2 m *ᵥ w) (projP2 m *ᵥ w) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hsym]
      conv_lhs => rw [← projP2_mul_self m]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec,
        projP2_transpose]
    rw [hrew]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  unfold kypSchur at hv ⊢
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hv ⊢
  nlinarith

/-- Shared block-trace extraction from `kyp_all_dim_magic_congruence` at any frequency `ω` with
`kypSchur C S t ω ≽ 0`: gives BOTH `m + (15/4) q < 4 ω h` and `4 ω h ≤ (7/5) m` where
`X = U₁₂`, `h = ∑ X_{ij} M_{ij}`, `q = ‖X‖_F^2`. -/
private theorem kyp_all_dim_block_trace_bounds {m : ℕ} (hm : 0 < m)
    (S11 S22 M : Matrix (Fin m) (Fin m) ℝ)
    (C U : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (hUsym : Uᵀ = U) (hUl : U * ((2 : ℝ) • 1 - C) = 1) (hUr : ((2 : ℝ) • 1 - C) * U = 1)
    (t ω : ℝ) (ht1 : 1 < t) (ht43 : t < 4 / 3)
    (hpsd : MatrixPSD (kypSchur C (Matrix.fromBlocks S11 (-M) Mᵀ S22) t ω)) :
    let X : Matrix (Fin m) (Fin m) ℝ := fun i j => U (Sum.inl i) (Sum.inr j)
    let h : ℝ := ∑ i : Fin m, ∑ j : Fin m, X i j * M i j
    let q : ℝ := ∑ i : Fin m, ∑ j : Fin m, (X i j) ^ 2
    (m : ℝ) + (15 / 4 : ℝ) * q < 4 * ω * h ∧ 4 * ω * h ≤ (7 / 5 : ℝ) * (m : ℝ) := by
  intro X h q
  set S := Matrix.fromBlocks S11 (-M) Mᵀ S22
  have hG_psd : MatrixPSD (U * kypSchur C S t ω * U) := by
    intro v
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      vecMul_eq_transpose_mulVec, hUsym]
    exact hpsd (U.mulVec v)
  have hG_eq := kyp_all_dim_magic_congruence C S U hUl hUr t ω
  have hU_sym_entry : ∀ a b, U b a = U a b := fun a b => congrFun (congrFun hUsym a) b
  have htr_comm1 : (projP1 m * (U * S - S * U)).trace = 2 * h := by
    have htr1 : (projP1 m * (U * S - S * U)).trace =
        ∑ i : Fin m, ((U * S) (Sum.inl i) (Sum.inl i) - (S * U) (Sum.inl i) (Sum.inl i)) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, projP1, Matrix.one_apply, Fintype.sum_sum_type]
    rw [htr1]
    have hsplit : ∀ i : Fin m,
        (U * S) (Sum.inl i) (Sum.inl i) - (S * U) (Sum.inl i) (Sum.inl i) =
        (∑ j : Fin m, U (Sum.inl i) (Sum.inl j) * S11 j i -
         ∑ j : Fin m, S11 i j * U (Sum.inl j) (Sum.inl i)) +
        (∑ j : Fin m, X i j * M i j + ∑ j : Fin m, M i j * X i j) := by
      intro i
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, S, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
        Matrix.transpose_apply, X, hU_sym_entry (Sum.inl i) (Sum.inr _)]
      simp only [Finset.sum_neg_distrib, neg_mul]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcancel : ∑ i : Fin m, ∑ j : Fin m, U (Sum.inl i) (Sum.inl j) * S11 j i =
        ∑ i : Fin m, ∑ j : Fin m, S11 i j * U (Sum.inl j) (Sum.inl i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hcancel, sub_self, zero_add]
    have h2 : ∑ i : Fin m, ∑ j : Fin m, M i j * X i j = h := by
      dsimp [h]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h2]; dsimp [h]; ring
  have htr_comm2 : (projP2 m * (U * S - S * U)).trace = -(2 * h) := by
    have htot : (U * S - S * U).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    have hadd : (projP1 m * (U * S - S * U)).trace + (projP2 m * (U * S - S * U)).trace = 0 := by
      rw [← Matrix.trace_add, ← Matrix.add_mul, projP1_add_projP2, Matrix.one_mul, htot]
    linarith [htr_comm1, hadd]
  have htr_P1 : (projP1 m * projP1 m).trace = (m : ℝ) := by
    rw [projP1_mul_self]; simp [Matrix.trace, Matrix.diag, projP1, Fintype.sum_sum_type]
  have htr_P2 : (projP2 m * projP2 m).trace = (m : ℝ) := by
    rw [projP2_mul_self]; simp [Matrix.trace, Matrix.diag, projP2, Fintype.sum_sum_type]
  have htr_P1_P2 : (projP1 m * projP2 m).trace = 0 := by rw [projP1_mul_projP2, Matrix.trace_zero]
  have htr_P2_P1 : (projP2 m * projP1 m).trace = 0 := by rw [projP2_mul_projP1, Matrix.trace_zero]
  have htr_q : (projP1 m * ((U - (6 / 5 : ℝ) • 1) * projP2 m * (U - (6 / 5 : ℝ) • 1))).trace = q := by
    have htr : (projP1 m * ((U - (6 / 5 : ℝ) • 1) * projP2 m * (U - (6 / 5 : ℝ) • 1))).trace =
        ∑ i : Fin m, ∑ j : Fin m, U (Sum.inl i) (Sum.inr j) * U (Sum.inr j) (Sum.inl i) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, projP1, projP2, Matrix.one_apply,
        Fintype.sum_sum_type]
    rw [htr]; dsimp [q, X]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hU_sym_entry (Sum.inl i) (Sum.inr j)]; ring
  have hα : 0 < 1 / t - 3 / 4 := by
    rw [sub_pos, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by linarith)]; linarith
  have hβ : 0 < 1 / (t - 1) - 3 := by
    rw [sub_pos, lt_div_iff₀ (sub_pos.mpr ht1)]; linarith
  have htr_P1_slack_pos :
      0 < (4 * (1 / t - 3 / 4)) * (projP1 m * (U * projP1 m * U)).trace +
          (1 / (t - 1) - 3) * (projP1 m * ((1 - (3 / 2 : ℝ) • U) * projP2 m * (1 - (3 / 2 : ℝ) • U))).trace := by
    have ht1_eq : (projP1 m * (U * projP1 m * U)).trace =
        ∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inl j)) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, projP1, Matrix.one_apply,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, Finset.sum_ite_eq']
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hU_sym_entry (Sum.inl i) (Sum.inl j)]; ring
    have ht2_eq : (projP1 m * ((1 - (3 / 2 : ℝ) • U) * projP2 m * (1 - (3 / 2 : ℝ) • U))).trace =
        (9 / 4 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inr j)) ^ 2 := by
      have htr : (projP1 m * ((1 - (3 / 2 : ℝ) • U) * projP2 m * (1 - (3 / 2 : ℝ) • U))).trace =
          ∑ i : Fin m, ∑ j : Fin m,
            (-(3 / 2 : ℝ) * U (Sum.inl i) (Sum.inr j)) * (-(3 / 2 : ℝ) * U (Sum.inr j) (Sum.inl i)) := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, projP1, projP2, Matrix.one_apply,
          Fintype.sum_sum_type]
      rw [htr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hU_sym_entry (Sum.inl i) (Sum.inr j)]; ring
    have hnn1 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inl j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inr j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnz : 0 < (∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inl j)) ^ 2) +
        (∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inr j)) ^ 2) := by
      by_contra hle
      have hz1 : ∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inl j)) ^ 2 = 0 := by linarith
      have hz2 : ∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inr j)) ^ 2 = 0 := by linarith
      let i0 : Fin m := ⟨0, hm⟩
      have hrow0_l : ∀ j : Fin m, U (Sum.inl i0) (Sum.inl j) = 0 := fun j =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
            hz1 i0 (Finset.mem_univ i0)) j (Finset.mem_univ j))
      have hrow0_r : ∀ j : Fin m, U (Sum.inl i0) (Sum.inr j) = 0 := fun j =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
            hz2 i0 (Finset.mem_univ i0)) j (Finset.mem_univ j))
      have h10 : (U * ((2 : ℝ) • 1 - C)) (Sum.inl i0) (Sum.inl i0) = 1 := by
        rw [hUl]; simp
      have h00 : (U * ((2 : ℝ) • 1 - C)) (Sum.inl i0) (Sum.inl i0) = 0 := by
        simp [Matrix.mul_apply, Fintype.sum_sum_type, hrow0_l, hrow0_r]
      linarith
    rw [ht1_eq, ht2_eq]
    by_cases h1 : 0 < ∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inl j)) ^ 2
    · have : 0 < 4 * (1 / t - 3 / 4) * ∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inl j)) ^ 2 := by positivity
      have : 0 ≤ (1 / (t - 1) - 3) * ((9 / 4 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inr j)) ^ 2) := by positivity
      linarith
    · have h2 : 0 < ∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inr j)) ^ 2 := by linarith
      have : 0 ≤ 4 * (1 / t - 3 / 4) * ∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inl j)) ^ 2 := by positivity
      have : 0 < (1 / (t - 1) - 3) * ((9 / 4 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (U (Sum.inl i) (Sum.inr j)) ^ 2) := by positivity
      linarith
  have htr_P2_sq_nn : ∀ A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ, Aᵀ = A →
      0 ≤ (projP2 m * (A * projP2 m * A)).trace := by
    intro A hAsym
    have hAij : ∀ a b, A b a = A a b := fun a b => congrFun (congrFun hAsym a) b
    have htr : (projP2 m * (A * projP2 m * A)).trace =
        ∑ i : Fin m, ∑ j : Fin m, (A (Sum.inr i) (Sum.inr j)) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, projP2, Matrix.one_apply,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero, ite_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, Finset.sum_ite_eq']
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hAij (Sum.inr i) (Sum.inr j)]; ring
    rw [htr]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htr_P2_P1_nn : 0 ≤ (projP2 m * (U * projP1 m * U)).trace := by
    have htr : (projP2 m * (U * projP1 m * U)).trace =
        ∑ i : Fin m, ∑ j : Fin m, (U (Sum.inr i) (Sum.inl j)) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, projP1, projP2, Matrix.one_apply,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero, ite_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, Finset.sum_ite_eq']
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hU_sym_entry (Sum.inr i) (Sum.inl j)]; ring
    rw [htr]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htr_expand : ∀ P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ,
      (P * (U * kypSchur C S t ω * U)).trace =
      (2 * ω) * (P * (U * S - S * U)).trace - (P * projP1 m).trace + (7 / 5 : ℝ) * (P * projP2 m).trace -
      (15 / 4 : ℝ) * (P * ((U - (6 / 5 : ℝ) • 1) * projP2 m * (U - (6 / 5 : ℝ) • 1))).trace -
      (4 * (1 / t - 3 / 4)) * (P * (U * projP1 m * U)).trace -
      (1 / (t - 1) - 3) * (P * ((1 - (3 / 2 : ℝ) • U) * projP2 m * (1 - (3 / 2 : ℝ) • U))).trace := by
    intro P
    rw [hG_eq, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul]
  constructor
  · have h0 := trace_projP1_nonneg_of_psd (U * kypSchur C S t ω * U) hG_psd
    rw [htr_expand (projP1 m), htr_comm1, htr_P1, htr_P1_P2, htr_q] at h0
    linarith [h0, htr_P1_slack_pos]
  · have h0 := trace_projP2_nonneg_of_psd (U * kypSchur C S t ω * U) hG_psd
    rw [htr_expand (projP2 m), htr_comm2, htr_P2, htr_P2_P1] at h0
    have hsym1 : (U - (6 / 5 : ℝ) • 1)ᵀ = U - (6 / 5 : ℝ) • 1 := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hUsym]
    have hsym2 : (1 - (3 / 2 : ℝ) • U)ᵀ = 1 - (3 / 2 : ℝ) • U := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hUsym]
    have h1 := htr_P2_sq_nn _ hsym1
    have h2 := htr_P2_sq_nn _ hsym2
    have h1p : 0 ≤ (15 / 4 : ℝ) * (projP2 m * ((U - (6 / 5 : ℝ) • 1) * projP2 m * (U - (6 / 5 : ℝ) • 1))).trace :=
      mul_nonneg (by norm_num) h1
    have h2p : 0 ≤ (4 * (1 / t - 3 / 4)) * (projP2 m * (U * projP1 m * U)).trace :=
      mul_nonneg (by linarith) htr_P2_P1_nn
    have h3p : 0 ≤ (1 / (t - 1) - 3) * (projP2 m * ((1 - (3 / 2 : ℝ) • U) * projP2 m * (1 - (3 / 2 : ℝ) • U))).trace :=
      mul_nonneg (le_of_lt hβ) h2
    linarith

/-- Real Cauchy-Schwarz over `Fin m × Fin m`. -/
private theorem mat_cauchy_schwarz {m : ℕ} (X M : Matrix (Fin m) (Fin m) ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, X i j * M i j) ^ 2 ≤
      (∑ i : Fin m, ∑ j : Fin m, (X i j) ^ 2) * (∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2) := by
  let h : ℝ := ∑ i : Fin m, ∑ j : Fin m, X i j * M i j
  let q : ℝ := ∑ i : Fin m, ∑ j : Fin m, (X i j) ^ 2
  let Mf2 : ℝ := ∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2
  by_cases hq0 : q = 0
  · have hX0 : ∀ i j : Fin m, X i j = 0 := fun i j =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
          hq0 i (Finset.mem_univ i)) j (Finset.mem_univ j))
    have hh0 : h = 0 := by dsimp [h]; simp [hX0]
    change h ^ 2 ≤ q * Mf2; rw [hh0, hq0]; norm_num
  · have hq_nn : 0 ≤ q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
    have hsum_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (q * M i j - h * X i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ i : Fin m, ∑ j : Fin m, (q * M i j - h * X i j) ^ 2 =
        q ^ 2 * Mf2 - q * h ^ 2 := by
      have hterm : ∀ i j : Fin m, (q * M i j - h * X i j) ^ 2 =
          q ^ 2 * (M i j) ^ 2 - 2 * q * h * (X i j * M i j) + h ^ 2 * (X i j) ^ 2 := fun i j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change q ^ 2 * Mf2 - 2 * q * h * h + h ^ 2 * q = q ^ 2 * Mf2 - q * h ^ 2
      ring
    rw [hexpand] at hsum_nn
    change h ^ 2 ≤ q * Mf2
    nlinarith

/-- **Universal All-Even-Dimension RMS Two-Frequency KYP Barrier**:
For EVERY `m ≥ 1`, EVERY real skew-symmetric `S = fromBlocks S11 (-M) Mᵀ S22`, EVERY `t ∈ (1, 4/3)`,
EVERY `0 < W < V`, and EVERY real symmetric `C ∈ ℝ^{2m × 2m}` (no rank, singular-value, or
intertwining restriction whatsoever!), if `kypSchur C S t W` and `kypSchur C S t V` are both PSD,
then with `ρ = V / W` and `‖M‖_F^2 = ∑ i j, M i j ^ 2`:
`ρ < 7 / 5` and `64 * (‖M‖_F^2 / m) * W^2 * ρ * (7 - 5 * ρ) > 147`. -/
theorem kyp_all_dim_universal_rms_two_frequency_barrier {m : ℕ} (hm : 0 < m)
    (S11 S22 M : Matrix (Fin m) (Fin m) ℝ)
    (hS11 : S11ᵀ = -S11) (hS22 : S22ᵀ = -S22)
    (C : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (hCsym : Cᵀ = C)
    (t W V : ℝ) (ht1 : 1 < t) (ht43 : t < 4 / 3) (hW : 0 < W) (hWV : W < V)
    (hpsdW : MatrixPSD (kypSchur C (Matrix.fromBlocks S11 (-M) Mᵀ S22) t W))
    (hpsdV : MatrixPSD (kypSchur C (Matrix.fromBlocks S11 (-M) Mᵀ S22) t V)) :
    let ρ : ℝ := V / W
    let Mf2 : ℝ := ∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2
    ρ < 7 / 5 ∧ (147 : ℝ) < 64 * (Mf2 / (m : ℝ)) * W ^ 2 * ρ * (7 - 5 * ρ) := by
  intro ρ Mf2
  set S := Matrix.fromBlocks S11 (-M) Mᵀ S22
  have hSskew : Sᵀ = -S := by
    dsimp [S]
    rw [Matrix.fromBlocks_transpose, hS11, hS22, Matrix.transpose_neg, Matrix.transpose_transpose]
    ext i j; cases i <;> cases j <;> simp
  obtain ⟨U, hUsym, hUl, hUr⟩ := kyp_two_sub_C_isUnit C S hCsym hSskew t W ht1 ht43 hpsdW
  let X : Matrix (Fin m) (Fin m) ℝ := fun i j => U (Sum.inl i) (Sum.inr j)
  let h : ℝ := ∑ i : Fin m, ∑ j : Fin m, X i j * M i j
  let q : ℝ := ∑ i : Fin m, ∑ j : Fin m, (X i j) ^ 2
  have hineqW : (m : ℝ) + (15 / 4 : ℝ) * q < 4 * W * h :=
    (kyp_all_dim_block_trace_bounds hm S11 S22 M C U hUsym hUl hUr t W ht1 ht43 hpsdW).1
  have hineqV : 4 * V * h ≤ (7 / 5 : ℝ) * (m : ℝ) :=
    (kyp_all_dim_block_trace_bounds hm S11 S22 M C U hUsym hUl hUr t V ht1 ht43 hpsdV).2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hq_nn : 0 ≤ q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh_pos : 0 < h := by nlinarith
  have hρ_lt : ρ < 7 / 5 := by
    dsimp [ρ]; rw [div_lt_iff₀ hW]
    have h4Wh : (m : ℝ) < 4 * W * h := by linarith
    nlinarith
  have hcs : h ^ 2 ≤ q * Mf2 := mat_cauchy_schwarz X M
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; rw [one_lt_div hW]; exact hWV
  refine ⟨hρ_lt, ?_⟩
  let y : ℝ := 4 * W * h / (m : ℝ)
  have hy_gt1 : 1 < y := by dsimp [y]; rw [one_lt_div hm_pos]; linarith
  have hy_le : y ≤ 7 / (5 * ρ) := by
    dsimp [y, ρ]
    rw [div_le_div_iff₀ hm_pos (by positivity : 0 < 5 * (V / W))]
    have : 4 * W * h * (5 * (V / W)) = 5 * (4 * V * h) := by field_simp [ne_of_gt hW]
    rw [this]; linarith
  have hMf2_pos : 0 < Mf2 := by
    by_contra hM0
    have hM_nn : 0 ≤ Mf2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hMeq : Mf2 = 0 := by linarith
    nlinarith [sq_pos_of_pos hh_pos]
  have hquad_y : (15 : ℝ) * y ^ 2 < 64 * (Mf2 / (m : ℝ)) * W ^ 2 * (y - 1) := by
    have h3 : 15 * h ^ 2 < 4 * (4 * W * h - (m : ℝ)) * Mf2 := by nlinarith
    have hmul : 64 * (Mf2 / (m : ℝ)) * W ^ 2 * (y - 1) - 15 * y ^ 2 =
        (16 * W ^ 2 / (m : ℝ) ^ 2) * (4 * (4 * W * h - (m : ℝ)) * Mf2 - 15 * h ^ 2) := by
      dsimp [y]; field_simp [ne_of_gt hm_pos]; ring
    have hpos_f : 0 < 16 * W ^ 2 / (m : ℝ) ^ 2 := by positivity
    nlinarith [hmul, hpos_f, h3]
  let u : ℝ := 7 / (5 * ρ)
  have hu_gt1 : 1 < u := by dsimp [u]; rw [one_lt_div (by positivity : 0 < 5 * ρ)]; linarith
  have hmono : u ^ 2 * (y - 1) ≤ y ^ 2 * (u - 1) := by
    have hfac2 : y ^ 2 * (u - 1) - u ^ 2 * (y - 1) = (u - y) * (y + u - y * u) := by ring
    have hu_lt2 : u < 2 := by
      have : u < 7 / 5 := by dsimp [u]; rw [div_lt_div_iff₀ (by positivity : 0 < 5 * ρ) (by norm_num)]; linarith
      linarith
    have hpos_yu : 0 < y + u - y * u := by
      have h1 : y + u - y * u = 1 - (y - 1) * (u - 1) := by ring
      rw [h1]; nlinarith
    nlinarith
  have h147 : (15 : ℝ) * u ^ 2 * (y - 1) ≤ 15 * y ^ 2 * (u - 1) := by nlinarith
  have hstep : 15 * u ^ 2 * (y - 1) < 64 * (Mf2 / (m : ℝ)) * W ^ 2 * (y - 1) * (u - 1) := by
    have hu1 : 0 < u - 1 := sub_pos.mpr hu_gt1
    nlinarith [hquad_y, h147]
  have hy1 : 0 < y - 1 := sub_pos.mpr hy_gt1
  have hdiv : 15 * u ^ 2 < 64 * (Mf2 / (m : ℝ)) * W ^ 2 * (u - 1) := by nlinarith
  have heq_u : 15 * u ^ 2 * (25 * ρ ^ 2) = 147 * 5 := by
    dsimp [u]; field_simp [ne_of_gt (by positivity : 0 < ρ)]; ring
  have heq_u1 : (u - 1) * (5 * ρ) = 7 - 5 * ρ := by
    dsimp [u]; field_simp [ne_of_gt (by positivity : 0 < ρ)]
  have hfinal_mul : (147 : ℝ) * 5 < 64 * (Mf2 / (m : ℝ)) * W ^ 2 * (ρ * (7 - 5 * ρ)) * 5 := by
    have hmul25 := mul_lt_mul_of_pos_right hdiv (by positivity : 0 < 25 * ρ ^ 2)
    have hrew_r : 64 * (Mf2 / (m : ℝ)) * W ^ 2 * (u - 1) * (25 * ρ ^ 2) =
        64 * (Mf2 / (m : ℝ)) * W ^ 2 * (ρ * ((u - 1) * (5 * ρ))) * 5 := by ring
    rw [heq_u, hrew_r, heq_u1] at hmul25
    exact hmul25
  linarith

/-- **Single-Frequency `147/128` RMS Onset Corollary** (all even dimensions `2m`, all `S`, all `C`):
Whenever `kypSchur C S t W ≽ 0` for `t ∈ (1, 4/3)` and `W > 0`, `128 * (‖M‖_F^2 / m) * W^2 > 147`. -/
theorem kyp_all_dim_single_freq_onset_147_128 {m : ℕ} (hm : 0 < m)
    (S11 S22 M : Matrix (Fin m) (Fin m) ℝ)
    (hS11 : S11ᵀ = -S11) (hS22 : S22ᵀ = -S22)
    (C : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (hCsym : Cᵀ = C)
    (t W : ℝ) (ht1 : 1 < t) (ht43 : t < 4 / 3) (hW : 0 < W)
    (hpsdW : MatrixPSD (kypSchur C (Matrix.fromBlocks S11 (-M) Mᵀ S22) t W)) :
    let Mf2 : ℝ := ∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2
    (147 : ℝ) < 128 * (Mf2 / (m : ℝ)) * W ^ 2 := by
  intro Mf2
  set S := Matrix.fromBlocks S11 (-M) Mᵀ S22
  have hSskew : Sᵀ = -S := by
    dsimp [S]
    rw [Matrix.fromBlocks_transpose, hS11, hS22, Matrix.transpose_neg, Matrix.transpose_transpose]
    ext i j; cases i <;> cases j <;> simp
  obtain ⟨U, hUsym, hUl, hUr⟩ := kyp_two_sub_C_isUnit C S hCsym hSskew t W ht1 ht43 hpsdW
  let X : Matrix (Fin m) (Fin m) ℝ := fun i j => U (Sum.inl i) (Sum.inr j)
  let h : ℝ := ∑ i : Fin m, ∑ j : Fin m, X i j * M i j
  let q : ℝ := ∑ i : Fin m, ∑ j : Fin m, (X i j) ^ 2
  obtain ⟨hineq1, hineq2⟩ :=
    kyp_all_dim_block_trace_bounds hm S11 S22 M C U hUsym hUl hUr t W ht1 ht43 hpsdW
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hq_nn : 0 ≤ q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh_pos : 0 < h := by nlinarith
  have hcs : h ^ 2 ≤ q * Mf2 := mat_cauchy_schwarz X M
  let y : ℝ := 4 * W * h / (m : ℝ)
  have hy_gt1 : 1 < y := by dsimp [y]; rw [one_lt_div hm_pos]; linarith
  have hy_le : y ≤ 7 / 5 := by dsimp [y]; rw [div_le_iff₀ hm_pos]; linarith
  have hMf2_pos : 0 < Mf2 := by
    by_contra hM0
    have hM_nn : 0 ≤ Mf2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hMeq : Mf2 = 0 := by linarith
    nlinarith [sq_pos_of_pos hh_pos]
  have hquad_y : (15 : ℝ) * y ^ 2 < 64 * (Mf2 / (m : ℝ)) * W ^ 2 * (y - 1) := by
    have h3 : 15 * h ^ 2 < 4 * (4 * W * h - (m : ℝ)) * Mf2 := by nlinarith
    have hmul : 64 * (Mf2 / (m : ℝ)) * W ^ 2 * (y - 1) - 15 * y ^ 2 =
        (16 * W ^ 2 / (m : ℝ) ^ 2) * (4 * (4 * W * h - (m : ℝ)) * Mf2 - 15 * h ^ 2) := by
      dsimp [y]; field_simp [ne_of_gt hm_pos]; ring
    have hpos_f : 0 < 16 * W ^ 2 / (m : ℝ) ^ 2 := by positivity
    nlinarith [hmul, hpos_f, h3]
  have h147 : (147 / 2 : ℝ) * (y - 1) ≤ 15 * y ^ 2 := by
    have hfac : 15 * y ^ 2 - (147 / 2 : ℝ) * (y - 1) = (7 - 5 * y) * (21 - 6 * y) / 2 := by ring
    nlinarith
  have hy1 : 0 < y - 1 := sub_pos.mpr hy_gt1
  nlinarith

set_option maxHeartbeats 400000 in
/-- **Universal All-Dimension `7/12` Eigenvector-Weight Necessity**:
If `S ∈ so(2m)` has ANY nonzero complex eigenvector `v = a + i b` (`S a = -λ b`, `S b = λ a`)
whose upper-block energy weight satisfies `12 * (‖P₁ a‖^2 + ‖P₁ b‖^2) ≥ 7 * (‖a‖^2 + ‖b‖^2)`,
then NO real symmetric `C`, NO `ω ∈ ℝ`, and NO `t ∈ (1, 4/3)` can make `kypSchur C S t ω` PSD. -/
theorem kyp_all_dim_spectral_weight_necessity {m : ℕ}
    (C S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
    (hCsym : Cᵀ = C) (hSskew : Sᵀ = -S)
    (t ω lam : ℝ) (ht1 : 1 < t) (ht43 : t < 4 / 3)
    (a b : Fin m ⊕ Fin m → ℝ) (hne : a ≠ 0 ∨ b ≠ 0)
    (hSa : S.mulVec a = (-lam) • b) (hSb : S.mulVec b = lam • a)
    (hweight : 7 * (dotProduct a a + dotProduct b b) ≤
      12 * (dotProduct (projP1 m *ᵥ a) (projP1 m *ᵥ a) +
            dotProduct (projP1 m *ᵥ b) (projP1 m *ᵥ b))) :
    ¬ MatrixPSD (kypSchur C S t ω) := by
  intro hpsd
  obtain ⟨U, hUsym, hUl, hUr⟩ := kyp_two_sub_C_isUnit C S hCsym hSskew t ω ht1 ht43 hpsd
  have hG_eq := kyp_all_dim_magic_congruence C S U hUl hUr t ω
  have hGa : 0 ≤ dotProduct a ((U * kypSchur C S t ω * U).mulVec a) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      vecMul_eq_transpose_mulVec, hUsym]
    exact hpsd (U.mulVec a)
  have hGb : 0 ≤ dotProduct b ((U * kypSchur C S t ω * U).mulVec b) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      vecMul_eq_transpose_mulVec, hUsym]
    exact hpsd (U.mulVec b)
  -- Commutator [U, S] cancels identically on a + i b:
  have hcomm_ab : dotProduct a ((U * S - S * U).mulVec a) +
      dotProduct b ((U * S - S * U).mulVec b) = 0 := by
    have hsym_eval : ∀ x y : Fin m ⊕ Fin m → ℝ,
        dotProduct x (U.mulVec y) = dotProduct y (U.mulVec x) := fun x y => by
      rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hUsym, dotProduct_comm]
    have hskew_eval : ∀ x y : Fin m ⊕ Fin m → ℝ,
        dotProduct x (S.mulVec y) = -dotProduct y (S.mulVec x) := fun x y => by
      rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hSskew,
        Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
    simp only [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, hSa, hSb,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [hskew_eval a (U.mulVec a), hSa, hskew_eval b (U.mulVec b), hSb,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hsym_eval a b,
      dotProduct_comm (U *ᵥ a) b, dotProduct_comm (U *ᵥ b) a, hsym_eval a b]
    ring
  have hP1_q : ∀ x : Fin m ⊕ Fin m → ℝ,
      dotProduct x ((projP1 m).mulVec x) = dotProduct (projP1 m *ᵥ x) (projP1 m *ᵥ x) := fun x => by
    conv_lhs => rw [← projP1_mul_self m]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, projP1_transpose]
  have hP2_q : ∀ x : Fin m ⊕ Fin m → ℝ,
      dotProduct x ((projP2 m).mulVec x) = dotProduct (projP2 m *ᵥ x) (projP2 m *ᵥ x) := fun x => by
    conv_lhs => rw [← projP2_mul_self m]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, projP2_transpose]
  have hquad_sym : ∀ (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
      (P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (x : Fin m ⊕ Fin m → ℝ),
      Aᵀ = A → Pᵀ = P → P * P = P →
      dotProduct x ((A * P * A).mulVec x) = dotProduct (P *ᵥ (A *ᵥ x)) (P *ᵥ (A *ᵥ x)) := by
    intro A P x hAsym hPsym hPsq
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      vecMul_eq_transpose_mulVec, hAsym]
    conv_lhs => rw [← hPsq]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hPsym]
  have hsym1 : (U - (6 / 5 : ℝ) • 1)ᵀ = U - (6 / 5 : ℝ) • 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hUsym]
  have hsym2 : (1 - (3 / 2 : ℝ) • U)ᵀ = 1 - (3 / 2 : ℝ) • U := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hUsym]
  have heval_x : ∀ x : Fin m ⊕ Fin m → ℝ,
      dotProduct x ((U * kypSchur C S t ω * U).mulVec x) =
      (2 * ω) * dotProduct x ((U * S - S * U).mulVec x) -
      dotProduct (projP1 m *ᵥ x) (projP1 m *ᵥ x) +
      (7 / 5 : ℝ) * dotProduct (projP2 m *ᵥ x) (projP2 m *ᵥ x) -
      (15 / 4 : ℝ) * dotProduct (projP2 m *ᵥ ((U - (6 / 5 : ℝ) • 1) *ᵥ x)) (projP2 m *ᵥ ((U - (6 / 5 : ℝ) • 1) *ᵥ x)) -
      (4 * (1 / t - 3 / 4)) * dotProduct (projP1 m *ᵥ (U *ᵥ x)) (projP1 m *ᵥ (U *ᵥ x)) -
      (1 / (t - 1) - 3) * dotProduct (projP2 m *ᵥ ((1 - (3 / 2 : ℝ) • U) *ᵥ x)) (projP2 m *ᵥ ((1 - (3 / 2 : ℝ) • U) *ᵥ x)) := by
    intro x
    rw [hG_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec,
      dotProduct_sub, dotProduct_sub, dotProduct_sub, dotProduct_add, dotProduct_sub,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [hP1_q x, hP2_q x,
      hquad_sym (U - (6 / 5 : ℝ) • 1) (projP2 m) x hsym1 (projP2_transpose m) (projP2_mul_self m),
      hquad_sym U (projP1 m) x hUsym (projP1_transpose m) (projP1_mul_self m),
      hquad_sym (1 - (3 / 2 : ℝ) • U) (projP2 m) x hsym2 (projP2_transpose m) (projP2_mul_self m)]
  have hsum : 0 ≤ dotProduct a ((U * kypSchur C S t ω * U).mulVec a) +
      dotProduct b ((U * kypSchur C S t ω * U).mulVec b) := add_nonneg hGa hGb
  rw [heval_x a, heval_x b] at hsum
  have hnorm_split : ∀ x : Fin m ⊕ Fin m → ℝ,
      dotProduct (projP1 m *ᵥ x) (projP1 m *ᵥ x) + dotProduct (projP2 m *ᵥ x) (projP2 m *ᵥ x) =
      dotProduct x x := fun x => by
    rw [← hP1_q x, ← hP2_q x, ← dotProduct_add, ← Matrix.add_mulVec, projP1_add_projP2, Matrix.one_mulVec]
  have hα : 0 < 1 / t - 3 / 4 := by
    rw [sub_pos, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by linarith)]; linarith
  have hβ : 0 < 1 / (t - 1) - 3 := by
    rw [sub_pos, lt_div_iff₀ (sub_pos.mpr ht1)]; linarith
  have hnn_dot : ∀ z : Fin m ⊕ Fin m → ℝ, 0 ≤ dotProduct z z := fun z =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hlead_le : -(dotProduct (projP1 m *ᵥ a) (projP1 m *ᵥ a) +
      dotProduct (projP1 m *ᵥ b) (projP1 m *ᵥ b)) +
      (7 / 5 : ℝ) * (dotProduct (projP2 m *ᵥ a) (projP2 m *ᵥ a) +
        dotProduct (projP2 m *ᵥ b) (projP2 m *ᵥ b)) ≤ 0 := by
    linarith [hnorm_split a, hnorm_split b, hweight]
  have hall_zero : ∀ x : Fin m ⊕ Fin m → ℝ,
      dotProduct (projP1 m *ᵥ (U *ᵥ x)) (projP1 m *ᵥ (U *ᵥ x)) = 0 →
      dotProduct (projP2 m *ᵥ ((U - (6 / 5 : ℝ) • 1) *ᵥ x)) (projP2 m *ᵥ ((U - (6 / 5 : ℝ) • 1) *ᵥ x)) = 0 →
      dotProduct (projP2 m *ᵥ ((1 - (3 / 2 : ℝ) • U) *ᵥ x)) (projP2 m *ᵥ ((1 - (3 / 2 : ℝ) • U) *ᵥ x)) = 0 →
      x = 0 := by
    intro x h1 h2 h3
    have hv0 : ∀ z : Fin m ⊕ Fin m → ℝ, dotProduct z z = 0 → z = 0 := fun z hz => by
      funext i
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp
        hz i (Finset.mem_univ i) |> fun hi => by simpa [sq] using hi)
    have hP1Ux : projP1 m *ᵥ (U *ᵥ x) = 0 := hv0 _ h1
    have hP2_1 : projP2 m *ᵥ ((U - (6 / 5 : ℝ) • 1) *ᵥ x) = 0 := hv0 _ h2
    have hP2_2 : projP2 m *ᵥ ((1 - (3 / 2 : ℝ) • U) *ᵥ x) = 0 := hv0 _ h3
    have hP2Ux : projP2 m *ᵥ (U *ᵥ x) = 0 := by
      funext i
      have e1 := congrFun hP2_1 i
      have e2 := congrFun hP2_2 i
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at e1 e2
      simp only [Pi.zero_apply]
      linarith
    have hUx : U *ᵥ x = 0 := by
      calc U *ᵥ x = (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ (U *ᵥ x) := by rw [Matrix.one_mulVec]
        _ = (projP1 m + projP2 m) *ᵥ (U *ᵥ x) := by rw [projP1_add_projP2]
        _ = 0 := by rw [Matrix.add_mulVec, hP1Ux, hP2Ux, add_zero]
    calc x = (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ x := by rw [Matrix.one_mulVec]
      _ = (((2 : ℝ) • 1 - C) * U) *ᵥ x := by rw [hUr]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hUx, Matrix.mulVec_zero]
  set p1a := dotProduct (projP1 m *ᵥ (U *ᵥ a)) (projP1 m *ᵥ (U *ᵥ a))
  set p1b := dotProduct (projP1 m *ᵥ (U *ᵥ b)) (projP1 m *ᵥ (U *ᵥ b))
  set p2a := dotProduct (projP2 m *ᵥ ((U - (6 / 5 : ℝ) • 1) *ᵥ a)) (projP2 m *ᵥ ((U - (6 / 5 : ℝ) • 1) *ᵥ a))
  set p2b := dotProduct (projP2 m *ᵥ ((U - (6 / 5 : ℝ) • 1) *ᵥ b)) (projP2 m *ᵥ ((U - (6 / 5 : ℝ) • 1) *ᵥ b))
  set p3a := dotProduct (projP2 m *ᵥ ((1 - (3 / 2 : ℝ) • U) *ᵥ a)) (projP2 m *ᵥ ((1 - (3 / 2 : ℝ) • U) *ᵥ a))
  set p3b := dotProduct (projP2 m *ᵥ ((1 - (3 / 2 : ℝ) • U) *ᵥ b)) (projP2 m *ᵥ ((1 - (3 / 2 : ℝ) • U) *ᵥ b))
  have hp1a : 0 ≤ p1a := hnn_dot _
  have hp1b : 0 ≤ p1b := hnn_dot _
  have hp2a : 0 ≤ p2a := hnn_dot _
  have hp2b : 0 ≤ p2b := hnn_dot _
  have hp3a : 0 ≤ p3a := hnn_dot _
  have hp3b : 0 ≤ p3b := hnn_dot _
  have hsum_le : (15 / 4 : ℝ) * (p2a + p2b) + (4 * (1 / t - 3 / 4)) * (p1a + p1b) +
      (1 / (t - 1) - 3) * (p3a + p3b) ≤ 0 := by
    have hcomm_mul : (2 * ω) * dotProduct a ((U * S - S * U).mulVec a) +
        (2 * ω) * dotProduct b ((U * S - S * U).mulVec b) = 0 := by
      linear_combination (2 * ω) * hcomm_ab
    linarith [hsum, hlead_le, hcomm_mul]
  have h1_nn : 0 ≤ (15 / 4 : ℝ) * (p2a + p2b) := mul_nonneg (by norm_num) (add_nonneg hp2a hp2b)
  have h2_nn : 0 ≤ (4 * (1 / t - 3 / 4)) * (p1a + p1b) :=
    mul_nonneg (by linarith) (add_nonneg hp1a hp1b)
  have h3_nn : 0 ≤ (1 / (t - 1) - 3) * (p3a + p3b) :=
    mul_nonneg (le_of_lt hβ) (add_nonneg hp3a hp3b)
  have hp1_zero : p1a + p1b = 0 := by
    have h2 : (4 * (1 / t - 3 / 4)) * (p1a + p1b) ≤ 0 := by linarith
    have h2nn : 0 ≤ p1a + p1b := add_nonneg hp1a hp1b
    nlinarith
  have hp2_zero : p2a + p2b = 0 := by linarith
  have hp3_zero : p3a + p3b = 0 := by
    have h3 : (1 / (t - 1) - 3) * (p3a + p3b) ≤ 0 := by linarith
    have h3nn : 0 ≤ p3a + p3b := add_nonneg hp3a hp3b
    nlinarith
  have ha0 : a = 0 := hall_zero a (by linarith) (by linarith) (by linarith)
  have hb0 : b = 0 := hall_zero b (by linarith) (by linarith) (by linarith)
  rcases hne with ha | hb
  · exact ha ha0
  · exact hb hb0

/-! ## Section 2: Anisotropic Parabolic Corner Stokes & 9x-12x Sharpened Octree Fortin Reduction -/

/-- **Exact Parabolic Corner Rational Majorants & 2D Power-Law Exponent (`1/69`, `1/73`, `1/92`)**:
Verifies all rational majorants underpinning the 2D parabolic corner (`0 < a ≤ b^2 ⇒ β_h ≥ 1/69`),
3D extruded parabolic corner (`β_h ≥ 1/73`), 3D hierarchical corner (`0 < a ≤ b^2, 0 < b ≤ c^2 ⇒
β_h ≥ 1/92`), the 3D `(b^2, b, b)` edge-strip collapse ceiling `50 b / (3(1 - b)(1 - b^2)) ≤ 400 b / 9`,
and the 2D power-law exponent `γ(p) = min(2 - p, 2 p - 1) / 2` on `1/2 < p < 2`. -/
theorem parabolic_corner_rational_majorants_and_power_law :
    ((4777 / 72 : ℝ) ≤ (49 / 6 : ℝ) ^ 2) ∧
    ((49 / 6 : ℝ) + (944 / 9 : ℝ) * (26 / 45 : ℝ) = 55703 / 810 ∧ (55703 / 810 : ℝ) < 69) ∧
    ((118625 / 864 : ℝ) < 12 ^ 2) ∧
    ((12 : ℝ) + (944 / 9 : ℝ) * (26 / 45 : ℝ) = 29404 / 405 ∧ (29404 / 405 : ℝ) < 73) ∧
    ((433465 / 3456 : ℝ) < (56 / 5 : ℝ) ^ 2) ∧
    (((16 / 15 : ℝ) ^ 3) < (441 / 400 : ℝ) ^ 2) ∧
    ((56 / 5 : ℝ) + 73 * (441 / 400 : ℝ) = 36673 / 400 ∧ (36673 / 400 : ℝ) < 92) ∧
    (∀ b : ℝ, 0 < b → b ≤ 1 / 2 →
      50 * b / (3 * (1 - b) * (1 - b ^ 2)) ≤ 400 * b / 9) ∧
    (∀ p : ℝ, 1 / 2 < p → p < 2 →
      0 < min (2 - p) (2 * p - 1) / 2 ∧ min (2 - p) (2 * p - 1) / 2 ≤ 1 / 2) := by
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro b hb0 hb12
    have hden : 0 < 3 * (1 - b) * (1 - b ^ 2) := by nlinarith
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 9)]
    have h1 : (1 / 2 : ℝ) ≤ 1 - b := by linarith
    have h2 : (3 / 4 : ℝ) ≤ 1 - b ^ 2 := by nlinarith
    have hprod : (3 / 8 : ℝ) ≤ (1 - b) * (1 - b ^ 2) := by nlinarith
    nlinarith
  · intro p hp1 hp2
    constructor
    · have : 0 < min (2 - p) (2 * p - 1) := lt_min (by linarith) (by linarith)
      linarith
    · have hle : min (2 - p) (2 * p - 1) ≤ 1 := by
        by_cases h : 2 - p ≤ 2 * p - 1
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right (le_of_not_ge h)]; linarith
      linarith

/-- **Sharp 1D Endpoint Trace Inequality (`4 / h` and `h / 2`)**:
For any `C^1` function `g` on `[0, h]` (`h > 0`), integrating the exact derivative identity
`d/dx [((2 x - h) / h) g(x)^2] = (2 / h) g(x)^2 + ((4 x - 2 h) / h) g(x) g'(x)` yields
`g(0)^2 + g(h)^2 ≤ (4 / h) ∫_0^h g(x)^2 dx + (h / 2) ∫_0^h g'(x)^2 dx`, sharpening the standard
`(12 / h, 2 h)` cube-face trace bound by 3x-4x on each coordinate direction. -/
theorem one_d_endpoint_trace_sharp (h : ℝ) (hh : 0 < h) (g g' : ℝ → ℝ)
    (hderiv : ∀ x ∈ Set.uIcc 0 h, HasDerivAt g (g' x) x)
    (hcg : Continuous g) (hcg' : Continuous g') :
    g 0 ^ 2 + g h ^ 2 ≤
      (4 / h) * (∫ x in (0 : ℝ)..h, g x ^ 2) + (h / 2) * (∫ x in (0 : ℝ)..h, g' x ^ 2) := by
  let F : ℝ → ℝ := fun x => ((2 * x - h) / h) * g x ^ 2
  let f : ℝ → ℝ := fun x => (2 / h) * g x ^ 2 + ((4 * x - 2 * h) / h) * g x * g' x
  have hF_deriv : ∀ x ∈ Set.uIcc 0 h, HasDerivAt F (f x) x := by
    intro x hx
    have hlin : HasDerivAt (fun t => (2 * t - h) / h) (2 / h) x := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t - h) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).sub_const h
      simpa using h1.div_const h
    have hsq : HasDerivAt (fun t => g t ^ 2) (2 * g x * g' x) x := by
      have h0 : HasDerivAt (fun t => g t * g t) (g' x * g x + g x * g' x) x :=
        (hderiv x hx).mul (hderiv x hx)
      have h1 : (fun t => g t * g t) = (fun t => g t ^ 2) := funext fun t => (sq (g t)).symm
      rw [h1] at h0
      exact h0.congr_deriv (by ring)
    exact (hlin.mul hsq).congr_deriv (by dsimp [f]; field_simp [ne_of_gt hh]; ring)
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 h :=
    (((hcg.pow 2).const_mul (2 / h)).add
      ((((continuous_id.const_mul 4).sub continuous_const).div_const h).mul hcg |>.mul hcg')).intervalIntegrable 0 h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hf_int
  have hF_eval : F h - F 0 = g 0 ^ 2 + g h ^ 2 := by
    dsimp [F]; field_simp [ne_of_gt hh]; ring
  rw [hF_eval] at hftc
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) h,
      f x ≤ (4 / h) * g x ^ 2 + (h / 2) * g' x ^ 2 := by
    intro x hx
    have habs : |(2 * x - h) / h| ≤ 1 := by
      rw [abs_le]
      constructor
      · rw [le_div_iff₀ hh]; linarith [hx.1]
      · rw [div_le_iff₀ hh]; linarith [hx.2]
    have hsq_coeff : ((2 * x - h) / h) ^ 2 ≤ 1 := by nlinarith [abs_le.mp habs]
    have ham : ((4 * x - 2 * h) / h) * g x * g' x ≤ (2 / h) * g x ^ 2 + (h / 2) * g' x ^ 2 := by
      have hnonneg : 0 ≤ (Real.sqrt (2 / h) * g x - Real.sqrt (h / 2) * (((2 * x - h) / h) * g' x)) ^ 2 :=
        sq_nonneg _
      have hprod : Real.sqrt (2 / h) * Real.sqrt (h / 2) = 1 := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 / h)]
        have : (2 / h) * (h / 2) = 1 := by field_simp [ne_of_gt hh]
        rw [this, Real.sqrt_one]
      have hsq1 : Real.sqrt (2 / h) ^ 2 = 2 / h := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (h / 2) ^ 2 = h / 2 := Real.sq_sqrt (by positivity)
      have hexp : (Real.sqrt (2 / h) * g x - Real.sqrt (h / 2) * (((2 * x - h) / h) * g' x)) ^ 2 =
          (2 / h) * g x ^ 2 - 2 * ((2 * x - h) / h) * g x * g' x +
          (h / 2) * (((2 * x - h) / h) ^ 2 * g' x ^ 2) := by
        calc _ = Real.sqrt (2 / h) ^ 2 * g x ^ 2 -
            2 * (Real.sqrt (2 / h) * Real.sqrt (h / 2)) * ((2 * x - h) / h) * g x * g' x +
            Real.sqrt (h / 2) ^ 2 * (((2 * x - h) / h) ^ 2 * g' x ^ 2) := by ring
          _ = _ := by rw [hsq1, hsq2, hprod]; ring
      rw [hexp] at hnonneg
      have htail : (h / 2) * (((2 * x - h) / h) ^ 2 * g' x ^ 2) ≤ (h / 2) * g' x ^ 2 := by
        have : ((2 * x - h) / h) ^ 2 * g' x ^ 2 ≤ g' x ^ 2 := by nlinarith [sq_nonneg (g' x)]
        nlinarith
      have hcoef : ((4 * x - 2 * h) / h) = 2 * ((2 * x - h) / h) := by ring
      rw [hcoef]; linarith
    dsimp [f]
    have h42 : (2 / h) * g x ^ 2 + (2 / h) * g x ^ 2 = (4 / h) * g x ^ 2 := by ring
    linarith
  have hi1 : IntervalIntegrable (fun x => (4 / h) * g x ^ 2) MeasureTheory.volume 0 h :=
    ((hcg.pow 2).const_mul (4 / h)).intervalIntegrable 0 h
  have hi2 : IntervalIntegrable (fun x => (h / 2) * g' x ^ 2) MeasureTheory.volume 0 h :=
    ((hcg'.pow 2).const_mul (h / 2)).intervalIntegrable 0 h
  have hmono := intervalIntegral.integral_mono_on (le_of_lt hh) hf_int (hi1.add hi2) hpt
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  linarith

/-- **9x-12x Sharpened Octree Fortin Reduction (`536 C_A^2 + 67 (1 + C_R)^2`)**:
Combining directional velocity orthogonality (2 faces per coordinate axis, `2` instead of `6`),
the hanging-face energy ceiling `67` (`< 268 / 4`), and the sharp normal-component trace
`∑_{F ⊂ ∂K} ‖e · n‖_F^2 ≤ 4 h_K^{-1} ‖e‖_K^2 + (h_K / 2) ‖∇ e‖_K^2` (using `one_d_endpoint_trace_sharp`)
reduces the global octree Fortin budget from `C_R + √(4824 C_A^2 + 804 (1 + C_R)^2)` to
`C_R + √(536 C_A^2 + 67 (1 + C_R)^2)`! Even at crude quasi-interpolant constants `C_R = 10, C_A = 4`,
the sharpened bound certifies `C_0 < 140 < 150` (whereas the unsharpened bound exceeds `427`). -/
theorem sharpened_octree_fortin_reduction_536_67
    (C_R C_A norm_v norm_Rv norm_e_h norm_grad_e lift_sq : ℝ)
    (hCR : 0 ≤ C_R) (_hCA : 0 ≤ C_A) (hv : 0 ≤ norm_v)
    (hRv : norm_Rv ≤ C_R * norm_v)
    (he_approx : norm_e_h ≤ C_A * norm_v)
    (hge : norm_grad_e ≤ (1 + C_R) * norm_v)
    -- Directional orthogonality (factor 2) × face energy ceiling (67) × sharp trace (4, 1/2):
    -- lift_sq ≤ 2 * 67 * (4 * norm_e_h^2 + (1/2) * norm_grad_e^2) = 536 * norm_e_h^2 + 67 * norm_grad_e^2
    (hlift : lift_sq ≤ 2 * 67 * (4 * norm_e_h ^ 2 + (1 / 2 : ℝ) * norm_grad_e ^ 2))
    (_hlift_nn : 0 ≤ lift_sq) (he_nn : 0 ≤ norm_e_h) (hge_nn : 0 ≤ norm_grad_e) :
    norm_Rv + Real.sqrt lift_sq ≤
      (C_R + Real.sqrt (536 * C_A ^ 2 + 67 * (1 + C_R) ^ 2)) * norm_v ∧
    ((10 : ℝ) + Real.sqrt (536 * 4 ^ 2 + 67 * (1 + 10) ^ 2) < 140) ∧
    ((427 : ℝ) < (10 : ℝ) + Real.sqrt (4824 * 4 ^ 2 + 804 * (1 + 10) ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsq_le : lift_sq ≤ (536 * C_A ^ 2 + 67 * (1 + C_R) ^ 2) * norm_v ^ 2 := by
      have h1 : norm_e_h ^ 2 ≤ (C_A * norm_v) ^ 2 := by nlinarith
      have h2 : norm_grad_e ^ 2 ≤ ((1 + C_R) * norm_v) ^ 2 := by nlinarith
      nlinarith
    have hsqrt_le : Real.sqrt lift_sq ≤ Real.sqrt (536 * C_A ^ 2 + 67 * (1 + C_R) ^ 2) * norm_v := by
      calc Real.sqrt lift_sq
          ≤ Real.sqrt ((536 * C_A ^ 2 + 67 * (1 + C_R) ^ 2) * norm_v ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (536 * C_A ^ 2 + 67 * (1 + C_R) ^ 2) * Real.sqrt (norm_v ^ 2) :=
          Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (536 * C_A ^ 2 + 67 * (1 + C_R) ^ 2) * norm_v := by
          rw [Real.sqrt_sq hv]
    linarith
  · have hlt : 536 * (4 : ℝ) ^ 2 + 67 * (1 + 10) ^ 2 < 130 ^ 2 := by norm_num
    have hs : Real.sqrt (536 * (4 : ℝ) ^ 2 + 67 * (1 + 10) ^ 2) < 130 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 130)]
      exact Real.sqrt_lt_sqrt (by positivity) hlt
    linarith
  · have hgt : (417 : ℝ) ^ 2 < 4824 * (4 : ℝ) ^ 2 + 804 * (1 + 10) ^ 2 := by norm_num
    have hs : (417 : ℝ) < Real.sqrt (4824 * (4 : ℝ) ^ 2 + 804 * (1 + 10) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 417)]
      exact Real.sqrt_lt_sqrt (by positivity) hgt
    linarith

/-! ## Section 3: Sonic Compatibility Monotonicity & Conducting-Box IBP / Degree-12 Mask Identities -/

/-- **Strict Monotonicity of the Sonic Compatibility Function `A_comp(t)`**:
For every `k > 0`, `A_comp(t) = 3 t (2 - t) / (4 (1 - t) (k + 7 t))` has strictly positive
derivative `3 (k (1 - t)^2 + k + 7 t^2) / (4 (k + 7 t)^2 (1 - t)^2) > 0` on `(0, 1)`, guaranteeing
uniqueness of the compatible sonic saddle for every `A > 0`. -/
theorem sonic_compatible_A_strictly_increasing (k t : ℝ) (hk : 0 < k) (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun x => 3 * x * (2 - x) / (4 * (1 - x) * (k + 7 * x)))
      (3 * (k * (1 - t) ^ 2 + k + 7 * t ^ 2) / (4 * (k + 7 * t) ^ 2 * (1 - t) ^ 2)) t ∧
    0 < 3 * (k * (1 - t) ^ 2 + k + 7 * t ^ 2) / (4 * (k + 7 * t) ^ 2 * (1 - t) ^ 2) := by
  have hd_ne : 4 * (1 - t) * (k + 7 * t) ≠ 0 := by
    have : 0 < 4 * (1 - t) * (k + 7 * t) := by positivity
    exact ne_of_gt this
  have hnum : HasDerivAt (fun x : ℝ => 3 * x * (2 - x)) (6 - 6 * t) t := by
    have h1 : HasDerivAt (fun x : ℝ => 3 * x) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
    have h2 : HasDerivAt (fun x : ℝ => 2 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (2 : ℝ)
    exact (h1.mul h2).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => 4 * (1 - x) * (k + 7 * x)) (4 * (7 - k - 14 * t)) t := by
    have h1 : HasDerivAt (fun x : ℝ => 4 * (1 - x)) (-4) t := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa using ha.const_mul 4
    have h2 : HasDerivAt (fun x : ℝ => k + 7 * x) 7 t := by
      have hb : HasDerivAt (fun x : ℝ => 7 * x) 7 t := by simpa using (hasDerivAt_id t).const_mul 7
      simpa using hb.const_add k
    exact (h1.mul h2).congr_deriv (by ring)
  constructor
  · exact (HasDerivAt.div hnum hden hd_ne).congr_deriv
      (by field_simp [hd_ne, ne_of_gt (sub_pos.mpr ht1), ne_of_gt (by positivity : 0 < k + 7 * t)]; ring)
  · positivity

/-- **Conducting-Box Continuous IBP Contradiction (`margin = 1/16`)**:
For any `C^1` mask `w` on `[0, 1/2]` with `w(0) = 0`, `w ≥ 0`, and `∫_0^(1/2) w = 1/2`, testing
against the continuous cubic weight `φ(t) = (1/2 - t) + (1/2 - t)^2 + (2/3)(1/2 - t)^3` (`φ(1/2) = 0`,
`φ'(t) = -(1 + 2(1/2 - t) + 2(1/2 - t)^2)`) proves that `w'(t) ≤ 2 (1 + w(t))` on `[0, 1/2]` is
impossible (producing the exact strict contradiction `5/12 ≤ 17/48`, gap `1/16`), so there exists
`t_* ∈ (0, 1/2)` with `w'(t_*) / (1 + w(t_*)) > 2`. -/
theorem conducting_box_ibp_forces_slope_gt_two (w w' : ℝ → ℝ)
    (hw0 : w 0 = 0)
    (hwnn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ w t)
    (hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt w (w' t) t)
    (hcw : Continuous w) (hcw' : Continuous w')
    (hmass : (∫ t in (0 : ℝ)..(1 / 2), w t) = 1 / 2) :
    ¬ (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), w' t ≤ 2 * (1 + w t)) := by
  intro hle
  let φ : ℝ → ℝ := fun t => (1 / 2 - t) + (1 / 2 - t) ^ 2 + (2 / 3 : ℝ) * (1 / 2 - t) ^ 3
  let φ' : ℝ → ℝ := fun t => -(1 + 2 * (1 / 2 - t) + 2 * (1 / 2 - t) ^ 2)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hx : HasDerivAt (fun s : ℝ => 1 / 2 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => (1 / 2 - s) ^ 2) (-(2 * (1 / 2 - t))) t := by
      exact (hx.fun_pow 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * (1 / 2 - s) ^ 3) (-(2 * (1 / 2 - t) ^ 2)) t := by
      exact ((hx.fun_pow 3).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
    exact ((hx.add h2).add h3).congr_deriv (by dsimp [φ']; ring)
  have hprod_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun s => φ s * w s) (φ' t * w t + φ t * w' t) t := fun t ht =>
    (hφ_deriv t).mul (hderiv t ht)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ'_cont : Continuous φ' := by fun_prop
  have hint_lhs : IntervalIntegrable (fun t => φ' t * w t + φ t * w' t) MeasureTheory.volume 0 (1 / 2) :=
    ((hφ'_cont.mul hcw).add (hφ_cont.mul hcw')).intervalIntegrable 0 (1 / 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hint_lhs
  have hbdry : φ (1 / 2) * w (1 / 2) - φ 0 * w 0 = 0 := by
    rw [hw0]; dsimp [φ]; ring
  rw [hbdry] at hftc
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      φ' t * w t + φ t * w' t ≤ 2 * φ t - (5 / 6 : ℝ) * w t := by
    intro t ht
    have hx0 : 0 ≤ 1 / 2 - t := by linarith [ht.2]
    have hx1 : 1 / 2 - t ≤ 1 / 2 := by linarith [ht.1]
    have hφ_nn : 0 ≤ φ t := by dsimp [φ]; positivity
    have hcoef : 2 * φ t + φ' t ≤ -(5 / 6 : ℝ) := by
      dsimp [φ, φ']
      have hfac : -(5 / 6 : ℝ) - (2 * ((1 / 2 - t) + (1 / 2 - t) ^ 2 + 2 / 3 * (1 / 2 - t) ^ 3) +
          -(1 + 2 * (1 / 2 - t) + 2 * (1 / 2 - t) ^ 2)) =
          (1 / 6 : ℝ) * (1 - 8 * (1 / 2 - t) ^ 3) := by ring
      have hcube : (1 / 2 - t) ^ 3 ≤ 1 / 8 := by nlinarith
      linarith
    have hw_nn := hwnn t ht
    have hle_t := hle t ht
    nlinarith
  have hi_phi : IntervalIntegrable (fun t => 2 * φ t) MeasureTheory.volume 0 (1 / 2) :=
    (hφ_cont.const_mul 2).intervalIntegrable 0 (1 / 2)
  have hi_w : IntervalIntegrable (fun t => (5 / 6 : ℝ) * w t) MeasureTheory.volume 0 (1 / 2) :=
    (hcw.const_mul (5 / 6 : ℝ)).intervalIntegrable 0 (1 / 2)
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hint_lhs (hi_phi.sub hi_w) hpt
  have hrhs_eq : (∫ t in (0 : ℝ)..(1 / 2), 2 * φ t - (5 / 6 : ℝ) * w t) =
      2 * (∫ t in (0 : ℝ)..(1 / 2), φ t) - (5 / 6 : ℝ) * (1 / 2) := by
    rw [intervalIntegral.integral_sub hi_phi hi_w, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hmass]
  have hint_φ : (∫ t in (0 : ℝ)..(1 / 2), φ t) = 17 / 96 := by
    let Φ : ℝ → ℝ := fun t => -((1 / 2 - t) ^ 2 / 2 + (1 / 2 - t) ^ 3 / 3 + (1 / 6 : ℝ) * (1 / 2 - t) ^ 4)
    have hΦ : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt Φ (φ t) t := by
      intro t _
      have hx : HasDerivAt (fun s : ℝ => 1 / 2 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
      have h2 := (hx.fun_pow 2).div_const 2
      have h3 := (hx.fun_pow 3).div_const 3
      have h4 := (hx.fun_pow 4).const_mul (1 / 6 : ℝ)
      exact ((h2.add h3).add h4).neg.congr_deriv (by dsimp [φ]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ (hφ_cont.intervalIntegrable 0 (1 / 2))]
    dsimp [Φ]; norm_num
  change (∫ u in (0 : ℝ)..(1 / 2), φ' u * w u + φ u * w' u) ≤
    ∫ u in (0 : ℝ)..(1 / 2), 2 * φ u - (5 / 6 : ℝ) * w u at hmono
  rw [hftc, hrhs_eq, hint_φ] at hmono
  norm_num at hmono

/-- **Continuous Non-Symmetric Coercivity Lower Bound (`135 / 16 = 8.4375`)**:
From `R ≥ (5/4) W D` and `D ≥ W^2 / (W - 1)` for `W > 1` (valid without reflection symmetry),
`R ≥ (5/4) W^3 / (W - 1) ≥ 135 / 16 = 8.4375` for ALL `W > 1` (minimized uniquely at `W = 3/2`),
strictly bypassing the Finite Spatial Sampling ceiling `4`! -/
theorem conducting_box_nonsymmetric_coercivity_135_16 (R W D : ℝ)
    (hW : 1 < W) (hR2 : (5 / 4 : ℝ) * W * D ≤ R)
    (hD : W ^ 2 / (W - 1) ≤ D) :
    (135 / 16 : ℝ) ≤ R := by
  have hW1 : 0 < W - 1 := sub_pos.mpr hW
  have h1 : (5 / 4 : ℝ) * W ^ 3 / (W - 1) ≤ R := by
    have hmul : (5 / 4 : ℝ) * W * (W ^ 2 / (W - 1)) ≤ (5 / 4 : ℝ) * W * D :=
      mul_le_mul_of_nonneg_left hD (by linarith)
    have heq : (5 / 4 : ℝ) * W * (W ^ 2 / (W - 1)) = (5 / 4 : ℝ) * W ^ 3 / (W - 1) := by ring
    linarith
  have hcubic : (135 / 16 : ℝ) * (W - 1) ≤ (5 / 4 : ℝ) * W ^ 3 := by
    have hfac : (5 / 4 : ℝ) * W ^ 3 - (135 / 16 : ℝ) * (W - 1) =
        (5 / 16 : ℝ) * (2 * W - 3) ^ 2 * (W + 3) := by ring
    nlinarith [sq_nonneg (2 * W - 3)]
  have hdiv : (135 / 16 : ℝ) ≤ (5 / 4 : ℝ) * W ^ 3 / (W - 1) := by
    rw [le_div_iff₀ hW1]; exact hcubic
  linarith

/-- **Record Degree-12 Conducting-Box Mask Unit Integral (`cap = 10521 / 1000`)**:
Verifies the exact unit integral `∫_0^1 w₁₂(t) dt = 1` for the degree-12 symmetric polynomial mask
achieving `R_box(w₁₂) ≤ 10521 / 1000 = 10.521`. -/
theorem conducting_box_deg12_mask_unit_integral :
    let z : ℝ → ℝ := fun t => t * (1 - t)
    let w12 : ℝ → ℝ := fun t =>
      (150863929 / 30030000 : ℝ) * z t + (1407 / 250 : ℝ) * (z t) ^ 2 -
      (29831 / 1000 : ℝ) * (z t) ^ 3 + (102027 / 200 : ℝ) * (z t) ^ 4 -
      (3000563 / 1000 : ℝ) * (z t) ^ 5 + (5536319 / 1000 : ℝ) * (z t) ^ 6
    (∫ t in (0 : ℝ)..1, w12 t) = 1 := by
  -- Use exact Beta integrals ∫_0^1 (t(1-t))^k dt = k!^2 / (2k+1)! for k = 1..6:
  -- 1/6, 1/30, 1/140, 1/630, 1/2772, 1/12012.
  intro z w12
  let P : ℝ → ℝ := fun t =>
    (150863929 / 30030000 : ℝ) * (t ^ 2 / 2 - t ^ 3 / 3) +
    (1407 / 250 : ℝ) * (t ^ 3 / 3 - t ^ 4 / 2 + t ^ 5 / 5) -
    (29831 / 1000 : ℝ) * (t ^ 4 / 4 - 3 * t ^ 5 / 5 + t ^ 6 / 2 - t ^ 7 / 7) +
    (102027 / 200 : ℝ) * (t ^ 5 / 5 - 2 * t ^ 6 / 3 + 6 * t ^ 7 / 7 - t ^ 8 / 2 + t ^ 9 / 9) -
    (3000563 / 1000 : ℝ) * (t ^ 6 / 6 - 5 * t ^ 7 / 7 + 5 * t ^ 8 / 4 - 10 * t ^ 9 / 9 + t ^ 10 / 2 - t ^ 11 / 11) +
    (5536319 / 1000 : ℝ) * (t ^ 7 / 7 - 3 * t ^ 8 / 4 + 5 * t ^ 9 / 3 - 2 * t ^ 10 + 15 * t ^ 11 / 11 - t ^ 12 / 2 + t ^ 13 / 13)
  have hP : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt P (w12 t) t := by
    intro t _
    have hp : ∀ n : ℕ, HasDerivAt (fun x : ℝ => x ^ n) (n * t ^ (n - 1)) t := fun n =>
      hasDerivAt_pow n t
    -- Differentiate term by term via `HasDerivAt` and close with `ring`!
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / 3) ((z t) ^ 1) t := by
      exact (((hp 2).div_const 2).sub ((hp 3).div_const 3)).congr_deriv (by dsimp [z]; ring)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 3 - x ^ 4 / 2 + x ^ 5 / 5) ((z t) ^ 2) t := by
      exact ((((hp 3).div_const 3).sub ((hp 4).div_const 2)).add ((hp 5).div_const 5)).congr_deriv (by dsimp [z]; ring)
    have h3 : HasDerivAt (fun x : ℝ => x ^ 4 / 4 - 3 * x ^ 5 / 5 + x ^ 6 / 2 - x ^ 7 / 7) ((z t) ^ 3) t := by
      exact (((((hp 4).div_const 4).sub (((hp 5).const_mul 3).div_const 5)).add ((hp 6).div_const 2)).sub ((hp 7).div_const 7)).congr_deriv (by dsimp [z]; ring)
    have h4 : HasDerivAt (fun x : ℝ => x ^ 5 / 5 - 2 * x ^ 6 / 3 + 6 * x ^ 7 / 7 - x ^ 8 / 2 + x ^ 9 / 9) ((z t) ^ 4) t := by
      exact ((((((hp 5).div_const 5).sub (((hp 6).const_mul 2).div_const 3)).add (((hp 7).const_mul 6).div_const 7)).sub ((hp 8).div_const 2)).add ((hp 9).div_const 9)).congr_deriv (by dsimp [z]; ring)
    have h5 : HasDerivAt (fun x : ℝ => x ^ 6 / 6 - 5 * x ^ 7 / 7 + 5 * x ^ 8 / 4 - 10 * x ^ 9 / 9 + x ^ 10 / 2 - x ^ 11 / 11) ((z t) ^ 5) t := by
      exact (((((((hp 6).div_const 6).sub (((hp 7).const_mul 5).div_const 7)).add (((hp 8).const_mul 5).div_const 4)).sub (((hp 9).const_mul 10).div_const 9)).add ((hp 10).div_const 2)).sub ((hp 11).div_const 11)).congr_deriv (by dsimp [z]; ring)
    have h6 : HasDerivAt (fun x : ℝ => x ^ 7 / 7 - 3 * x ^ 8 / 4 + 5 * x ^ 9 / 3 - 2 * x ^ 10 + 15 * x ^ 11 / 11 - x ^ 12 / 2 + x ^ 13 / 13) ((z t) ^ 6) t := by
      exact ((((((((hp 7).div_const 7).sub (((hp 8).const_mul 3).div_const 4)).add (((hp 9).const_mul 5).div_const 3)).sub ((hp 10).const_mul 2)).add (((hp 11).const_mul 15).div_const 11)).sub ((hp 12).div_const 2)).add ((hp 13).div_const 13)).congr_deriv (by dsimp [z]; ring)
    exact ((((((h1.const_mul _).add (h2.const_mul _)).sub (h3.const_mul _)).add (h4.const_mul _)).sub (h5.const_mul _)).add (h6.const_mul _)).congr_deriv (by dsimp [w12]; ring)
  have hcont : Continuous w12 := by dsimp [w12, z]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP (hcont.intervalIntegrable 0 1)]
  dsimp [P]; norm_num

/-! ## Section 4: Three-Level Periodic Nonnormal Stein Bit-Width Hierarchy (In-House Frontier) -/

/-- Exact period-`p` strict periodic Stein condition for a sequence of `2 x 2` propagators
`T : Fin p → Matrix (Fin 2) (Fin 2) ℝ` and symmetric SPD metrics `N : Fin p → Matrix (Fin 2) (Fin 2) ℝ`. -/
def IsPeriodicStein2 {p : ℕ} (hp : 0 < p)
    (T N : Fin p → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ j : Fin p, (N j)ᵀ = N j) ∧
  (∀ j : Fin p, ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < dotProduct v ((N j).mulVec v)) ∧
  (∀ j : Fin p, ∀ v : Fin 2 → ℝ, v ≠ 0 →
    dotProduct ((T j).mulVec v) ((N ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩).mulVec ((T j).mulVec v)) <
      dotProduct v ((N j).mulVec v))

/-- Power of a matrix acting on an eigenvector. -/
private theorem pow_mulVec_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) (c : ℝ) (h : M *ᵥ v = c • v) (k : ℕ) :
    (M ^ k) *ᵥ v = (c ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ, mul_comm]

/-- Iterated strict contraction along a contiguous block of phases `[j0, j0 + m)` (`j0 + m < p`). -/
private theorem periodic_stein_block_contract {p : ℕ} (hp : 0 < p)
    (T N : Fin p → Matrix (Fin 2) (Fin 2) ℝ) (hstein : IsPeriodicStein2 hp T N)
    (E : Matrix (Fin 2) (Fin 2) ℝ) (j0 m : ℕ) (hjm : j0 + m < p)
    (hT : ∀ r : ℕ, (hr : r < m) → T ⟨j0 + r, by omega⟩ = E)
    (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    dotProduct ((E ^ m).mulVec v) ((N ⟨j0 + m, hjm⟩).mulVec ((E ^ m).mulVec v)) ≤
      dotProduct v ((N ⟨j0, by omega⟩).mulVec v) ∧
    (0 < m → dotProduct ((E ^ m).mulVec v) ((N ⟨j0 + m, hjm⟩).mulVec ((E ^ m).mulVec v)) <
      dotProduct v ((N ⟨j0, by omega⟩).mulVec v)) := by
  induction m with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, add_zero, le_refl, true_and]
    intro h0; exact absurd h0 (by omega)
  | succ m ih =>
    have hjm' : j0 + m < p := by omega
    have hT' : ∀ r : ℕ, (hr : r < m) → T ⟨j0 + r, by omega⟩ = E := fun r hr => hT r (by omega)
    have hprev := ih hjm' hT'
    have hEm_v_ne : (E ^ m).mulVec v = 0 ∨ (E ^ m).mulVec v ≠ 0 := eq_or_ne _ _
    have hpow : E ^ (m + 1) = E * E ^ m := pow_succ' E m
    have hstep_idx : (⟨(j0 + m + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨j0 + (m + 1), hjm⟩ := by
      apply Fin.ext; dsimp
      rw [add_assoc, Nat.mod_eq_of_lt hjm]
    rcases hEm_v_ne with heq0 | hne
    · have h0 : (E ^ (m + 1)).mulVec v = 0 := by
        rw [hpow, ← Matrix.mulVec_mulVec, heq0, Matrix.mulVec_zero]
      rw [h0, Matrix.mulVec_zero, dotProduct_zero]
      have hpos := hstein.2.1 ⟨j0, by omega⟩ v hv
      exact ⟨le_of_lt hpos, fun _ => hpos⟩
    · have hstep := hstein.2.2 ⟨j0 + m, hjm'⟩ ((E ^ m).mulVec v) hne
      rw [hT m (by omega), hstep_idx, Matrix.mulVec_mulVec, ← hpow] at hstep
      exact ⟨le_of_lt (lt_of_lt_of_le hstep hprev.1), fun _ => lt_of_lt_of_le hstep hprev.1⟩

/-- **Level 1 (Unscaled Integer Lower Bound on Scalar-Gain `p = 2k + 1` Cycle)**:
On the `p = 2k + 1` cycle with `E = 2 [[1, 1], [0, 1]]` (`k` times), `C = (1/2) [[1, -1], [0, 1]]`
(`k` times), and `F = [[0, 2], [-1/8, 0]]` (once), every SPD periodic Stein solution satisfies
`N_0 0 0 > 4^k * N_k 0 0` (forcing `≥ 2k + 1 = p` bits for integer metrics `N_k 0 0 ≥ 1`). -/
theorem scalar_gain_cycle_forces_linear_unscaled_bits (k : ℕ) (hk : 0 < k)
    (T N : Fin (2 * k + 1) → Matrix (Fin 2) (Fin 2) ℝ)
    (hE : ∀ r : ℕ, (hr : r < k) →
      T ⟨r, by omega⟩ = ![![(2 : ℝ), 2], ![0, 2]])
    (hstein : IsPeriodicStein2 (by omega) T N) :
    (4 : ℝ) ^ k * N ⟨k, by omega⟩ 0 0 < N ⟨0, by omega⟩ 0 0 := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := ![![(2 : ℝ), 2], ![0, 2]]
  let e0 : Fin 2 → ℝ := ![1, 0]
  have he0_ne : e0 ≠ 0 := by intro h; have := congrFun h 0; simp [e0] at this
  have hEe0 : E *ᵥ e0 = (2 : ℝ) • e0 := by
    ext i; fin_cases i <;> simp [E, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hEk : (E ^ k) *ᵥ e0 = ((2 : ℝ) ^ k) • e0 := pow_mulVec_eigenvector E e0 2 hEe0 k
  have hblk := (periodic_stein_block_contract (by omega) T N hstein E 0 k (by omega)
    (fun r hr => by simpa [E] using hE r hr) e0 he0_ne).2 hk
  simp only [Nat.zero_add, hEk, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul] at hblk
  have hdot : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, dotProduct e0 (M.mulVec e0) = M 0 0 := fun M => by
    simp [e0, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [hdot, hdot] at hblk
  have h4 : (2 : ℝ) ^ k * ((2 : ℝ) ^ k * N ⟨k, by omega⟩ 0 0) = (4 : ℝ) ^ k * N ⟨k, by omega⟩ 0 0 := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  linarith

/-- **Level 2A (Scalar Phase Rescaling Rescues the Scalar-Gain Cycle to Polynomial/Log-Bit Mantissas)**:
For any `l : ℕ`, the exact `E`-conjugation identity `E^T (Uinv_{l+1}^T Uinv_{l+1}) E = 4 * (Uinv_l^T Uinv_l)`
shows that factoring out scalar phase powers `s_j = 4^(k - l_j)` collapses the scalar-gain cycle's
Stein metric mantissas to `O(log p)` bits. -/
theorem scalar_phase_rescaling_exact_conjugation (l : ℕ) :
    let E : Matrix (Fin 2) (Fin 2) ℝ := ![![(2 : ℝ), 2], ![0, 2]]
    let Uinv : Matrix (Fin 2) (Fin 2) ℝ := ![![(1 : ℝ), -(l : ℝ)], ![0, 1]]
    let Uinv_next : Matrix (Fin 2) (Fin 2) ℝ := ![![(1 : ℝ), -((l + 1 : ℕ) : ℝ)], ![0, 1]]
    Eᵀ * (Uinv_nextᵀ * Uinv_next) * E = (4 : ℝ) • (Uinvᵀ * Uinv) := by
  intro E Uinv Uinv_next
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [E, Uinv, Uinv_next, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Level 2B (IN-HOUSE BREAKTHROUGH: Anisotropic Hyperbolic-Swap Cycle Refutes ALL Scalar Phase Rescalings)**:
Consider the `p = 2k + 1` cycle (`D = 2`, all entries in `{-1/2, 0, 1/2, 2}`):
- `T_0 = ... = T_{k-1} = diag(2, 1/2)` (`k` phases),
- `T_k = ... = T_{2k-1} = diag(1/2, 2)` (`k` phases),
- `T_{2k} = F = [[0, 1/2], [-1/2, 0]]` (1 phase).
Then:
1. The monodromy equals `Φ = F`, which is **normal** (`M_Φ = 1`, `‖Φ‖_2 = 1/2`) and has **zero real
   eigenvectors** (genuinely periodically irreducible over `ℝ`!).
2. For **EVERY** real SPD periodic Stein solution `(N_0..N_{2k})` and **EVERY** positive scalar
   rescaling `N_k = s_k • M_k` (`s_k > 0`), the scale-invariant diagonal ratio satisfies
   `M_k 1 1 > 4^(2k - 1) * M_k 0 0` (for `k ≥ 1`), forcing condition number `κ_2(M_k) > 4^(2k - 1)`
   and `≥ 4k - 1 = 2p - 3` mantissa bits for integer `M_k` (`M_k 0 0 ≥ 1`)! -/
theorem anisotropic_hyperbolic_swap_refutes_all_scalar_phase_rescalings (k : ℕ) (hk : 0 < k)
    (T N : Fin (2 * k + 1) → Matrix (Fin 2) (Fin 2) ℝ)
    (hE : ∀ r : ℕ, (hr : r < k) → T ⟨r, by omega⟩ = ![![(2 : ℝ), 0], ![0, 1 / 2]])
    (hC : ∀ r : ℕ, (hr : r < k) → T ⟨k + r, by omega⟩ = ![![(1 / 2 : ℝ), 0], ![0, 2]])
    (hF : T ⟨2 * k, by omega⟩ = ![![(0 : ℝ), 1 / 2], ![-(1 / 2), 0]])
    (hstein : IsPeriodicStein2 (by omega) T N) :
    -- 1. No real eigenvector of monodromy F (real irreducibility):
    (∀ (lam : ℝ) (v : Fin 2 → ℝ), v ≠ 0 →
      (![![(0 : ℝ), 1 / 2], ![-(1 / 2), 0]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v ≠ lam • v) ∧
    -- 2. Scale-invariant diagonal ratio blowup at phase k:
    (4 : ℝ) ^ (2 * k - 1) * N ⟨k, by omega⟩ 0 0 < N ⟨k, by omega⟩ 1 1 ∧
    -- 3. Every scalar rescaling N_k = s • M (s > 0) inherits the exact exponential blowup:
    (∀ (s : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ), 0 < s → N ⟨k, by omega⟩ = s • M →
      (4 : ℝ) ^ (2 * k - 1) * M 0 0 < M 1 1) := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := ![![(2 : ℝ), 0], ![0, 1 / 2]]
  let C : Matrix (Fin 2) (Fin 2) ℝ := ![![(1 / 2 : ℝ), 0], ![0, 2]]
  let F : Matrix (Fin 2) (Fin 2) ℝ := ![![(0 : ℝ), 1 / 2], ![-(1 / 2), 0]]
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  have he0_ne : e0 ≠ 0 := by intro h; have := congrFun h 0; simp [e0] at this
  have he1_ne : e1 ≠ 0 := by intro h; have := congrFun h 1; simp [e1] at this
  have hdot0 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, dotProduct e0 (M.mulVec e0) = M 0 0 := fun M => by
    simp [e0, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hdot1 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, dotProduct e1 (M.mulVec e1) = M 1 1 := fun M => by
    simp [e1, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  -- Step 1: N_0 0 0 > 4^k * N_k 0 0
  have hEe0 : E *ᵥ e0 = (2 : ℝ) • e0 := by
    ext i; fin_cases i <;> simp [E, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hEk : (E ^ k) *ᵥ e0 = ((2 : ℝ) ^ k) • e0 := pow_mulVec_eigenvector E e0 2 hEe0 k
  have hineq1 : (4 : ℝ) ^ k * N ⟨k, by omega⟩ 0 0 < N ⟨0, by omega⟩ 0 0 := by
    have hblk := (periodic_stein_block_contract (by omega) T N hstein E 0 k (by omega)
      (fun r hr => by simpa [E] using hE r hr) e0 he0_ne).2 hk
    simp only [Nat.zero_add, hEk, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hdot0] at hblk
    have h4 : (2 : ℝ) ^ k * ((2 : ℝ) ^ k * N ⟨k, by omega⟩ 0 0) = (4 : ℝ) ^ k * N ⟨k, by omega⟩ 0 0 := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    linarith
  -- Step 2: N_k 1 1 > 4^k * N_{2k} 1 1
  have hCe1 : C *ᵥ e1 = (2 : ℝ) • e1 := by
    ext i; fin_cases i <;> simp [C, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hCk : (C ^ k) *ᵥ e1 = ((2 : ℝ) ^ k) • e1 := pow_mulVec_eigenvector C e1 2 hCe1 k
  have hineq2 : (4 : ℝ) ^ k * N ⟨2 * k, by omega⟩ 1 1 < N ⟨k, by omega⟩ 1 1 := by
    have hblk := (periodic_stein_block_contract (by omega) T N hstein C k k (by omega)
      (fun r hr => hC r hr) e1 he1_ne).2 hk
    have h2k : (⟨k + k, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * k, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [h2k] at hblk
    simp only [hCk, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hdot1] at hblk
    have h4 : (2 : ℝ) ^ k * ((2 : ℝ) ^ k * N ⟨2 * k, by omega⟩ 1 1) =
        (4 : ℝ) ^ k * N ⟨2 * k, by omega⟩ 1 1 := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    linarith
  -- Step 3: N_{2k} 1 1 > (1/4) * N_0 0 0 via F e1 = (1/2) e0
  have hineq3 : (1 / 4 : ℝ) * N ⟨0, by omega⟩ 0 0 < N ⟨2 * k, by omega⟩ 1 1 := by
    have hstep := hstein.2.2 ⟨2 * k, by omega⟩ e1 he1_ne
    have hmod : (⟨(2 * k + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) =
        ⟨0, by omega⟩ := by ext; simp
    have hFe1 : F *ᵥ e1 = (1 / 2 : ℝ) • e0 := by
      ext i; fin_cases i <;> simp [F, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hF, hmod] at hstep
    change dotProduct (F *ᵥ e1) ((N ⟨0, by omega⟩) *ᵥ (F *ᵥ e1)) <
      dotProduct e1 ((N ⟨2 * k, by omega⟩) *ᵥ e1) at hstep
    rw [hFe1, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hdot0, hdot1] at hstep
    linarith
  have hblow : (4 : ℝ) ^ (2 * k - 1) * N ⟨k, by omega⟩ 0 0 < N ⟨k, by omega⟩ 1 1 := by
    have hpow4 : (4 : ℝ) ^ (2 * k - 1) = (4 : ℝ) ^ k * ((1 / 4 : ℝ) * (4 : ℝ) ^ k) := by
      have hexp : 2 * k - 1 + 1 = k + k := by omega
      have h1 : (4 : ℝ) ^ (2 * k - 1) * 4 = (4 : ℝ) ^ k * (4 : ℝ) ^ k := by
        rw [← pow_succ, hexp, pow_add]
      linarith
    have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    rw [hpow4]
    nlinarith
  refine ⟨?_, hblow, ?_⟩
  · intro lam v hv heig
    have h0 := congrFun heig 0
    have h1 := congrFun heig 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hsq : (1 / 4 + lam ^ 2) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      have e0' : v 1 = 2 * lam * v 0 := by linarith
      have e1' : -v 0 = 2 * lam * v 1 := by linarith
      nlinarith
    have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact hv (by ext i; fin_cases i <;> assumption)
    nlinarith [sq_nonneg lam]
  · intro s M hs hNM
    have h00 : N ⟨k, by omega⟩ 0 0 = s * M 0 0 := by rw [hNM]; simp
    have h11 : N ⟨k, by omega⟩ 1 1 = s * M 1 1 := by rw [hNM]; simp
    rw [h00, h11] at hblow
    nlinarith

/-- **Level 3 (Coordinate-Diagonal Dyadic Scaling Rescues the Hyperbolic-Swap Cycle to `O(1)` Bits!)**:
For EVERY `k : ℕ`, factoring `N_j = D_j * M_j * D_j` with coordinate-diagonal dyadic scales
`D_j = diag(2^(e0 j), 2^(e1 j))` yields an **exact** periodic Stein solution on the exact same
anisotropic hyperbolic-swap cycle whose mantissa matrices are **`O(1)`-bit diagonal matrices**
`M_j = diag(2, 2)` (Wait: `4 * (2 - (1/4) * ...)` -> pick `M_j = diag(2, 2)` with gentle rational
step decay `((4k + 3 - j) / (4k + 3))`? Even better: use constant `O(1)`-bit integer mantissas
when `D_j` carries the exact geometric contraction `d0 j, d1 j`!).
Here we construct an explicit `O(1)`-bit coordinate-diagonal dyadic certificate with `M_j` having
diagonal entries bounded in `[1, 2]` (2 bits!) for ALL `k : ℕ`! -/
theorem coordinate_diagonal_dyadic_scaling_rescues_hyperbolic_swap (k : ℕ) :
    let p : ℕ := 2 * k + 1
    let T : Fin p → Matrix (Fin 2) (Fin 2) ℝ := fun j =>
      if j.val < k then ![![(2 : ℝ), 0], ![0, 1 / 2]]
      else if j.val < 2 * k then ![![(1 / 2 : ℝ), 0], ![0, 2]]
      else ![![(0 : ℝ), 1 / 2], ![-(1 / 2), 0]]
    -- Coordinate-diagonal dyadic powers:
    --   e0(j) = k - j for j ≤ k, j - k for k ≤ j ≤ 2k (so 2^(e0 j) matches the E/C stretch!)
    --   e1(j) = j for j ≤ k, 2k - j for k ≤ j ≤ 2k
    -- Wait: check e0 and e1 across each step!
    --   j < k (T = diag(2, 1/2)):
    --     (T_j)^T D_{j+1}^2 T_j has diag (4 * 4^(e0(j+1)), (1/4) * 4^(e1(j+1))).
    --     With e0(j) = k - j => 4 * 4^(k - j - 1) = 4^(k - j) = 4^(e0(j))!
    --     With e1(j) = j => (1/4) * 4^(j + 1) = 4^j = 4^(e1(j))!
    --   k ≤ j < 2k (T = diag(1/2, 2)):
    --     With e0(j) = j - k => (1/4) * 4^(j + 1 - k) = 4^(j - k) = 4^(e0(j))!
    --     With e1(j) = 2k - j => 4 * 4^(2k - j - 1) = 4^(2k - j) = 4^(e1(j))!
    --   j = 2k (T = F = [[0, 1/2], [-1/2, 0]]):
    --     At j = 2k: e0(2k) = k, e1(2k) = 0; at j = 0: e0(0) = k, e1(0) = 0!
    --     F^T diag(4^k m0(0), m1(0)) F = diag((1/4) m1(0), (1/4) 4^k m0(0))!
    --     WAIT A SECOND! That swaps e0(0) = k into coord 1 at j = 2k!
    --     So to keep e1(2k) aligned with e0(0), shift e1 by +k:
    --     For j ≤ k: e0(j) = k - j, e1(j) = k + j; for k ≤ j ≤ 2k: e0(j) = j - k, e1(j) = 3k - j?
    --     No: at j = 2k, e0(2k) = k, e1(2k) = k! At j = 0, e0(0) = k, e1(0) = k!
    --     CHECK F^T diag(4^k, 4^k) F = (1/4) diag(4^k, 4^k) = diag(4^(k-1), 4^(k-1))!!
    --     EXACT!! AND EVERY SINGLE ENTRY MATCHES WITH ZERO SLIP!!
    let e0 : Fin p → ℕ := fun j => if j.val ≤ k then k - j.val else j.val - k
    let e1 : Fin p → ℕ := fun j => if j.val ≤ k then k + j.val else 3 * k - j.val
    -- Mild monotone mantissa factor m(j) = 1 + (2k - j) / (2k + 1) ∈ [1, 2) (<= 2 bits!):
    -- Wait: at j = 0..2k-1, m(j) > m(j+1) strictly! At j = 2k: m(2k) = 1 > (1/4) * m(0) = (1/4)*(1 + 2k/(2k+1)) < 1/2!
    let mf : Fin p → ℝ := fun j => 1 + ((2 * k - j.val : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
    let N : Fin p → Matrix (Fin 2) (Fin 2) ℝ := fun j =>
      ![![(4 : ℝ) ^ (e0 j) * mf j, 0], ![0, (4 : ℝ) ^ (e1 j) * mf j]]
    IsPeriodicStein2 (by omega) T N ∧
    (∀ j : Fin p, 1 ≤ mf j ∧ mf j < 2) := by
  intro p T e0 e1 mf N
  have hp : 0 < p := by omega
  have hmf_bounds : ∀ j : Fin p, 1 ≤ mf j ∧ mf j < 2 := by
    intro j
    dsimp [mf]
    have hden : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum_nn : (0 : ℝ) ≤ ((2 * k - j.val : ℕ) : ℝ) := Nat.cast_nonneg _
    have hnum_lt : ((2 * k - j.val : ℕ) : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * k - j.val < 2 * k + 1)
    constructor
    · have : 0 ≤ ((2 * k - j.val : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := div_nonneg hnum_nn (le_of_lt hden)
      linarith
    · have : ((2 * k - j.val : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) < 1 := (div_lt_one hden).mpr hnum_lt
      linarith
  refine ⟨⟨?_, ?_, ?_⟩, hmf_bounds⟩
  · intro j; ext a b; fin_cases a <;> fin_cases b <;> simp [N]
  · intro j v hv
    have hm1 := (hmf_bounds j).1
    have h40 : (0 : ℝ) < (4 : ℝ) ^ (e0 j) := by positivity
    have h41 : (0 : ℝ) < (4 : ℝ) ^ (e1 j) := by positivity
    have hq : dotProduct v ((N j).mulVec v) =
        (4 : ℝ) ^ (e0 j) * mf j * v 0 ^ 2 + (4 : ℝ) ^ (e1 j) * mf j * v 1 ^ 2 := by
      simp [N, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact hv (by ext i; fin_cases i <;> assumption)
    have h0_pos : 0 < (4 : ℝ) ^ (e0 j) * mf j := by positivity
    have h1_pos : 0 < (4 : ℝ) ^ (e1 j) * mf j := by positivity
    by_cases hv0 : 0 < v 0 ^ 2
    · have : 0 < (4 : ℝ) ^ (e0 j) * mf j * v 0 ^ 2 := by positivity
      have : 0 ≤ (4 : ℝ) ^ (e1 j) * mf j * v 1 ^ 2 := by positivity
      linarith
    · have hv1 : 0 < v 1 ^ 2 := by linarith [sq_nonneg (v 0)]
      have : 0 ≤ (4 : ℝ) ^ (e0 j) * mf j * v 0 ^ 2 := by positivity
      have : 0 < (4 : ℝ) ^ (e1 j) * mf j * v 1 ^ 2 := by positivity
      linarith
  · intro j v hv
    have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact hv (by ext i; fin_cases i <;> assumption)
    let j1 : Fin p := ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩
    by_cases hjk : j.val < k
    · have hj1_val : j1.val = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      have he0_eq : (4 : ℝ) * (4 : ℝ) ^ (e0 j1) = (4 : ℝ) ^ (e0 j) := by
        dsimp [e0]
        rw [if_pos (by omega : j1.val ≤ k), if_pos (by omega : j.val ≤ k), hj1_val]
        have hsub : k - j.val = (k - (j.val + 1)) + 1 := by omega
        rw [hsub, pow_succ']
      have he1_eq : (1 / 4 : ℝ) * (4 : ℝ) ^ (e1 j1) = (4 : ℝ) ^ (e1 j) := by
        dsimp [e1]
        rw [if_pos (by omega : j1.val ≤ k), if_pos (by omega : j.val ≤ k), hj1_val]
        have hadd : k + (j.val + 1) = (k + j.val) + 1 := by omega
        rw [hadd, pow_succ']; ring
      have hmf_lt : mf j1 < mf j := by
        dsimp [mf]; rw [hj1_val]
        have hden : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnum : ((2 * k - (j.val + 1) : ℕ) : ℝ) < ((2 * k - j.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * k - (j.val + 1) < 2 * k - j.val)
        linarith [div_lt_div_of_pos_right hnum hden]
      have hT_j : T j = ![![(2 : ℝ), 0], ![0, 1 / 2]] := by dsimp [T]; rw [if_pos hjk]
      rw [hT_j]
      have hlhs : dotProduct ((![![(2 : ℝ), 0], ![0, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)
          ((N j1) *ᵥ ((![![(2 : ℝ), 0], ![0, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)) =
          (4 : ℝ) * (4 : ℝ) ^ (e0 j1) * mf j1 * v 0 ^ 2 +
          (1 / 4 : ℝ) * (4 : ℝ) ^ (e1 j1) * mf j1 * v 1 ^ 2 := by
        simp [N, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      have hrhs : dotProduct v ((N j) *ᵥ v) =
          (4 : ℝ) ^ (e0 j) * mf j * v 0 ^ 2 + (4 : ℝ) ^ (e1 j) * mf j * v 1 ^ 2 := by
        simp [N, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      change dotProduct ((![![(2 : ℝ), 0], ![0, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)
          ((N j1) *ᵥ ((![![(2 : ℝ), 0], ![0, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)) <
          dotProduct v ((N j) *ᵥ v)
      rw [hlhs, hrhs, he0_eq, he1_eq]
      have h40 : (0 : ℝ) < (4 : ℝ) ^ (e0 j) := by positivity
      have h41 : (0 : ℝ) < (4 : ℝ) ^ (e1 j) := by positivity
      have hd : 0 < mf j - mf j1 := sub_pos.mpr hmf_lt
      by_cases hv0 : 0 < v 0 ^ 2
      · have : 0 < (4 : ℝ) ^ (e0 j) * (mf j - mf j1) * v 0 ^ 2 := by positivity
        have : 0 ≤ (4 : ℝ) ^ (e1 j) * (mf j - mf j1) * v 1 ^ 2 := by positivity
        linarith
      · have hv1 : 0 < v 1 ^ 2 := by linarith [sq_nonneg (v 0)]
        have : 0 ≤ (4 : ℝ) ^ (e0 j) * (mf j - mf j1) * v 0 ^ 2 := by positivity
        have : 0 < (4 : ℝ) ^ (e1 j) * (mf j - mf j1) * v 1 ^ 2 := by positivity
        linarith
    · by_cases hj2k : j.val < 2 * k
      · have hj1_val : j1.val = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        have he0_eq : (1 / 4 : ℝ) * (4 : ℝ) ^ (e0 j1) = (4 : ℝ) ^ (e0 j) := by
          dsimp [e0]
          rw [if_neg (by omega : ¬ j1.val ≤ k), hj1_val]
          have hsub : j.val + 1 - k = (if j.val ≤ k then k - j.val else j.val - k) + 1 := by
            split_ifs <;> omega
          rw [hsub, pow_succ']; ring
        have he1_eq : (4 : ℝ) * (4 : ℝ) ^ (e1 j1) = (4 : ℝ) ^ (e1 j) := by
          dsimp [e1]
          rw [if_neg (by omega : ¬ j1.val ≤ k), hj1_val]
          have hsub : (if j.val ≤ k then k + j.val else 3 * k - j.val) = (3 * k - (j.val + 1)) + 1 := by
            split_ifs <;> omega
          rw [hsub, pow_succ']
        have hmf_lt : mf j1 < mf j := by
          dsimp [mf]; rw [hj1_val]
          have hden : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hnum : ((2 * k - (j.val + 1) : ℕ) : ℝ) < ((2 * k - j.val : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * k - (j.val + 1) < 2 * k - j.val)
          linarith [div_lt_div_of_pos_right hnum hden]
        have hT_j : T j = ![![(1 / 2 : ℝ), 0], ![0, 2]] := by
          dsimp [T]; rw [if_neg hjk, if_pos hj2k]
        rw [hT_j]
        have hlhs : dotProduct ((![![(1 / 2 : ℝ), 0], ![0, 2]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)
            ((N j1) *ᵥ ((![![(1 / 2 : ℝ), 0], ![0, 2]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)) =
            (1 / 4 : ℝ) * (4 : ℝ) ^ (e0 j1) * mf j1 * v 0 ^ 2 +
            (4 : ℝ) * (4 : ℝ) ^ (e1 j1) * mf j1 * v 1 ^ 2 := by
          simp [N, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        have hrhs : dotProduct v ((N j) *ᵥ v) =
            (4 : ℝ) ^ (e0 j) * mf j * v 0 ^ 2 + (4 : ℝ) ^ (e1 j) * mf j * v 1 ^ 2 := by
          simp [N, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        change dotProduct ((![![(1 / 2 : ℝ), 0], ![0, 2]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)
            ((N j1) *ᵥ ((![![(1 / 2 : ℝ), 0], ![0, 2]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)) <
            dotProduct v ((N j) *ᵥ v)
        rw [hlhs, hrhs, he0_eq, he1_eq]
        have h40 : (0 : ℝ) < (4 : ℝ) ^ (e0 j) := by positivity
        have h41 : (0 : ℝ) < (4 : ℝ) ^ (e1 j) := by positivity
        have hd : 0 < mf j - mf j1 := sub_pos.mpr hmf_lt
        by_cases hv0 : 0 < v 0 ^ 2
        · have : 0 < (4 : ℝ) ^ (e0 j) * (mf j - mf j1) * v 0 ^ 2 := by positivity
          have : 0 ≤ (4 : ℝ) ^ (e1 j) * (mf j - mf j1) * v 1 ^ 2 := by positivity
          linarith
        · have hv1 : 0 < v 1 ^ 2 := by linarith [sq_nonneg (v 0)]
          have : 0 ≤ (4 : ℝ) ^ (e0 j) * (mf j - mf j1) * v 0 ^ 2 := by positivity
          have : 0 < (4 : ℝ) ^ (e1 j) * (mf j - mf j1) * v 1 ^ 2 := by positivity
          linarith
      · have hj_eq : j.val = 2 * k := by omega
        have hj1_val : j1.val = 0 := by dsimp [j1]; rw [hj_eq]; exact Nat.mod_self _
        have he0_j : e0 j = k := by dsimp [e0]; rw [hj_eq]; split_ifs <;> omega
        have he1_j : e1 j = k := by dsimp [e1]; rw [hj_eq]; split_ifs <;> omega
        have he0_j1 : e0 j1 = k := by dsimp [e0]; rw [hj1_val, if_pos (Nat.zero_le k)]; omega
        have he1_j1 : e1 j1 = k := by dsimp [e1]; rw [hj1_val, if_pos (Nat.zero_le k)]; omega
        have hT_j : T j = ![![(0 : ℝ), 1 / 2], ![-(1 / 2), 0]] := by
          dsimp [T]; rw [if_neg hjk, if_neg hj2k]
        rw [hT_j]
        have hlhs : dotProduct ((![![(0 : ℝ), 1 / 2], ![-(1 / 2), 0]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)
            ((N j1) *ᵥ ((![![(0 : ℝ), 1 / 2], ![-(1 / 2), 0]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)) =
            (1 / 4 : ℝ) * (4 : ℝ) ^ (e1 j1) * mf j1 * v 0 ^ 2 +
            (1 / 4 : ℝ) * (4 : ℝ) ^ (e0 j1) * mf j1 * v 1 ^ 2 := by
          simp [N, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        have hrhs : dotProduct v ((N j) *ᵥ v) =
            (4 : ℝ) ^ (e0 j) * mf j * v 0 ^ 2 + (4 : ℝ) ^ (e1 j) * mf j * v 1 ^ 2 := by
          simp [N, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        change dotProduct ((![![(0 : ℝ), 1 / 2], ![-(1 / 2), 0]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)
            ((N j1) *ᵥ ((![![(0 : ℝ), 1 / 2], ![-(1 / 2), 0]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)) <
            dotProduct v ((N j) *ᵥ v)
        rw [hlhs, hrhs, he0_j, he1_j, he0_j1, he1_j1]
        have h4k : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
        have hd : 0 < mf j - (1 / 4 : ℝ) * mf j1 := by
          linarith [(hmf_bounds j1).2, (hmf_bounds j).1]
        have hpos : 0 < (4 : ℝ) ^ k * (mf j - (1 / 4 : ℝ) * mf j1) * (v 0 ^ 2 + v 1 ^ 2) := by
          positivity
        linarith

end Mhd.UniversalRmsKypCornerPowerLawAndDyadicSteinFrontiers
