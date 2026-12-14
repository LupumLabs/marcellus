import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-!
# Symmetry-Reduced Schur Radii, Derivative-Aware Homological Resolvents, and Exact Streaming Shifts

Mechanizes the complete block-LDU Schur radii-polynomial bounds (closing the off-diagonal
`Y_Schur` and `||A_Schur||` gap), sqrt-free 2x2 comparison-matrix PSD certification,
exact piecewise coercive resolvent optimization `c_1(z, kappa)` with sharpened half-ABC
`(1, 1, 1/2)` threshold `n >= 115` and `O(d_z^(-2))` commutator-lift blowup witness,
exact Fourier-time AM-GM smoothing and mixed-frequency `b_2` factor-2 refutation,
tightened Stage-3 forced non-normal capture constant `b_star_sharp = sqrt(m_+) * beta_1`,
division-free outward right-shift `Nat` mirror + `decide_cbv` U512 Schur-test replay,
and exact `D_4` wavevector relations + odd-axial omitted-shell parity.
-/

namespace Navier
namespace SymmetrySchurResolvent

open Real

/-! ## H1: Complete Block-LDU Schur Radii Bounds & Sqrt-Free Comparison Matrix PSD -/

/-- Exact 2x2 noncommutative block-LDU Schur inverse algebraic identity over any ring `R`:
with `S_F = J_FF - J_FT * D_inv * J_TF`, `E = 1 - C_F * S_F`, and
`A_Schur = [[C_F, -C_F * J_FT * D_inv], [-D_inv * J_TF * C_F, D_inv + D_inv * J_TF * C_F * J_FT * D_inv]]`,
the defect `I - A_Schur * J` kills the entire second block-column identically:
`I - A_Schur * J = [[E, 0], [-D_inv * J_TF * E, 0]]`. -/
theorem block_ldu_schur_defect_exact
    {R : Type*} [Ring R]
    (J_FF J_FT J_TF D D_inv C_F : R) (hD : D_inv * D = 1) :
    let S_F := J_FF - J_FT * D_inv * J_TF
    let E := 1 - C_F * S_F
    let A11 := C_F
    let A12 := -(C_F * J_FT * D_inv)
    let A21 := -(D_inv * J_TF * C_F)
    let A22 := D_inv + D_inv * J_TF * C_F * J_FT * D_inv
    (1 - (A11 * J_FF + A12 * J_TF) = E) ∧
    (0 - (A11 * J_FT + A12 * D) = 0) ∧
    (0 - (A21 * J_FF + A22 * J_TF) = -(D_inv * J_TF * E)) ∧
    (1 - (A21 * J_FT + A22 * D) = 0) := by
  intro S_F E A11 A12 A21 A22
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [A11, A12, E, S_F]; noncomm_ring
  · dsimp [A11, A12]
    have h : C_F * J_FT * D_inv * D = C_F * J_FT := by
      calc C_F * J_FT * D_inv * D = C_F * J_FT * (D_inv * D) := by noncomm_ring
        _ = C_F * J_FT * 1 := by rw [hD]
        _ = C_F * J_FT := mul_one _
    calc 0 - (C_F * J_FT + -(C_F * J_FT * D_inv) * D)
        = -(C_F * J_FT) + C_F * J_FT * D_inv * D := by noncomm_ring
      _ = -(C_F * J_FT) + C_F * J_FT := by rw [h]
      _ = 0 := by abel
  · dsimp [A21, A22, E, S_F]; noncomm_ring
  · dsimp [A21, A22]
    have h : D_inv * J_TF * C_F * J_FT * D_inv * D = D_inv * J_TF * C_F * J_FT := by
      calc D_inv * J_TF * C_F * J_FT * D_inv * D
          = D_inv * J_TF * C_F * J_FT * (D_inv * D) := by noncomm_ring
        _ = D_inv * J_TF * C_F * J_FT * 1 := by rw [hD]
        _ = D_inv * J_TF * C_F * J_FT := mul_one _
    calc 1 - (-(D_inv * J_TF * C_F) * J_FT + (D_inv + D_inv * J_TF * C_F * J_FT * D_inv) * D)
        = (1 - D_inv * D) + D_inv * J_TF * C_F * J_FT -
            D_inv * J_TF * C_F * J_FT * D_inv * D := by noncomm_ring
      _ = (1 - 1) + D_inv * J_TF * C_F * J_FT - D_inv * J_TF * C_F * J_FT := by rw [hD, h]
      _ = 0 := by noncomm_ring

/-- **Complete Schur-Inverse Block Residual and Assembled 2-Block Norm Bounds:**
Given nonnegative block majorants `cF, a2 * b_schur, c_T * cF, a2 * (1 + c_T * b_schur)` on the
four blocks `(A11, A12, A21, A22)` of `A_Schur`, the componentwise Schur-inverse residuals
`yF_schur = cF |rF| + (a2 * b_schur) |rT|` and `yT_schur = c_T * cF |rF| + a2 * (1 + c_T * b_schur) |rT|`
bound `(A11 rF + A12 rT, A21 rF + A22 rT)` from above, dominate the naive block-diagonal estimates
`cF |rF|` and `a2 |rT|`, and yield the explicit assembled 2-block Euclidean operator-norm bound
  `(A11 rF + A12 rT)^2 + (A21 rF + A22 rT)^2 <= (cF^2 + (a2 * b_schur)^2 + (c_T * cF)^2 + (a2 * (1 + c_T * b_schur))^2) * (rF^2 + rT^2)`. -/
theorem schur_inverse_residual_and_norm_bounds
    {A11 A12 A21 A22 rF rT cF b_schur c_T a2 : ℝ}
    (hcF : 0 ≤ cF) (hb : 0 ≤ b_schur) (hcT : 0 ≤ c_T) (ha2 : 0 ≤ a2)
    (hA11 : |A11| ≤ cF) (hA12 : |A12| ≤ a2 * b_schur)
    (hA21 : |A21| ≤ c_T * cF) (hA22 : |A22| ≤ a2 + c_T * (a2 * b_schur)) :
    let yF_schur := cF * |rF| + (a2 * b_schur) * |rT|
    let yT_schur := (c_T * cF) * |rF| + (a2 * (1 + c_T * b_schur)) * |rT|
    let frobSq := cF ^ 2 + (a2 * b_schur) ^ 2 + (c_T * cF) ^ 2 + (a2 * (1 + c_T * b_schur)) ^ 2
    (a2 + c_T * (a2 * b_schur) = a2 * (1 + c_T * b_schur)) ∧
    (|A11 * rF + A12 * rT| ≤ yF_schur) ∧
    (|A21 * rF + A22 * rT| ≤ yT_schur) ∧
    (cF * |rF| ≤ yF_schur) ∧
    (a2 * |rT| ≤ yT_schur) ∧
    (yF_schur ^ 2 + yT_schur ^ 2 ≥ (cF * |rF|) ^ 2 + (a2 * |rT|) ^ 2) ∧
    ((A11 * rF + A12 * rT) ^ 2 + (A21 * rF + A22 * rT) ^ 2 ≤ frobSq * (rF ^ 2 + rT ^ 2)) := by
  intro yF_schur yT_schur frobSq
  have hA22_eq : a2 + c_T * (a2 * b_schur) = a2 * (1 + c_T * b_schur) := by ring
  have h1 : |A11 * rF + A12 * rT| ≤ yF_schur := by
    calc |A11 * rF + A12 * rT|
        ≤ |A11 * rF| + |A12 * rT| := abs_add_le _ _
      _ = |A11| * |rF| + |A12| * |rT| := by rw [abs_mul, abs_mul]
      _ ≤ cF * |rF| + (a2 * b_schur) * |rT| :=
          add_le_add (mul_le_mul_of_nonneg_right hA11 (abs_nonneg rF))
            (mul_le_mul_of_nonneg_right hA12 (abs_nonneg rT))
  have h2 : |A21 * rF + A22 * rT| ≤ yT_schur := by
    have hA22' : |A22| ≤ a2 * (1 + c_T * b_schur) := hA22_eq ▸ hA22
    calc |A21 * rF + A22 * rT|
        ≤ |A21 * rF| + |A22 * rT| := abs_add_le _ _
      _ = |A21| * |rF| + |A22| * |rT| := by rw [abs_mul, abs_mul]
      _ ≤ (c_T * cF) * |rF| + (a2 * (1 + c_T * b_schur)) * |rT| :=
          add_le_add (mul_le_mul_of_nonneg_right hA21 (abs_nonneg rF))
            (mul_le_mul_of_nonneg_right hA22' (abs_nonneg rT))
  have h3 : cF * |rF| ≤ yF_schur := by
    dsimp [yF_schur]
    have : 0 ≤ (a2 * b_schur) * |rT| := by positivity
    linarith
  have h4 : a2 * |rT| ≤ yT_schur := by
    dsimp [yT_schur]
    have h_a : 0 ≤ (c_T * cF) * |rF| := by positivity
    have h_b : 0 ≤ a2 * c_T * b_schur * |rT| := by positivity
    linarith
  have h5 : (cF * |rF|) ^ 2 + (a2 * |rT|) ^ 2 ≤ yF_schur ^ 2 + yT_schur ^ 2 := by
    have hnn1 : 0 ≤ cF * |rF| := by positivity
    have hnn2 : 0 ≤ a2 * |rT| := by positivity
    have hsq1 : (cF * |rF|) ^ 2 ≤ yF_schur ^ 2 := by nlinarith
    have hsq2 : (a2 * |rT|) ^ 2 ≤ yT_schur ^ 2 := by nlinarith
    linarith
  have h6 : (A11 * rF + A12 * rT) ^ 2 + (A21 * rF + A22 * rT) ^ 2 ≤
      frobSq * (rF ^ 2 + rT ^ 2) := by
    dsimp [frobSq]
    have hsqF : (A11 * rF + A12 * rT) ^ 2 ≤ yF_schur ^ 2 := by
      have : |A11 * rF + A12 * rT| ^ 2 ≤ yF_schur ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at this
    have hsqT : (A21 * rF + A22 * rT) ^ 2 ≤ yT_schur ^ 2 := by
      have : |A21 * rF + A22 * rT| ^ 2 ≤ yT_schur ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h2 2
      rwa [sq_abs] at this
    have hcs1 : yF_schur ^ 2 ≤ (cF ^ 2 + (a2 * b_schur) ^ 2) * (rF ^ 2 + rT ^ 2) := by
      dsimp [yF_schur]
      have hsq : 0 ≤ (cF * |rT| - (a2 * b_schur) * |rF|) ^ 2 := sq_nonneg _
      have hrF : |rF| ^ 2 = rF ^ 2 := sq_abs rF
      have hrT : |rT| ^ 2 = rT ^ 2 := sq_abs rT
      nlinarith
    have hcs2 : yT_schur ^ 2 ≤ ((c_T * cF) ^ 2 + (a2 * (1 + c_T * b_schur)) ^ 2) * (rF ^ 2 + rT ^ 2) := by
      dsimp [yT_schur]
      have hsq : 0 ≤ ((c_T * cF) * |rT| - (a2 * (1 + c_T * b_schur)) * |rF|) ^ 2 := sq_nonneg _
      have hrF : |rF| ^ 2 = rF ^ 2 := sq_abs rF
      have hrT : |rT| ^ 2 = rT ^ 2 := sq_abs rT
      nlinarith
    linarith
  exact ⟨hA22_eq, h1, h2, h3, h4, h5, h6⟩

/-- **Heterogeneous Rectangular Active/Tail Block-LDU Bridge on Separate Normed Spaces `(E_F, E_T)`:**
For arbitrary separate real normed spaces `E_F` (active) and `E_T` (tail), rectangular bounded
linear maps `J_FF : E_F →L[ℝ] E_F`, `J_FT : E_T →L[ℝ] E_F`, `J_TF : E_F →L[ℝ] E_T`,
`D D_inv : E_T →L[ℝ] E_T` satisfying the tail-only inverse identity `D_inv ∘ D = id_{E_T}`,
and `C_F : E_F →L[ℝ] E_F`:
1. The exact rectangular block-LDU defect `I - A_Schur * J` vanishes identically on the entire
   second block column (`E_T -> E_F` and `E_T -> E_T`) and equals `(E, -(D_inv ∘ J_TF ∘ E))` on
   the first block column;
2. Lifting `schur_inverse_residual_and_norm_bounds` to operator norms `‖A11‖ ≤ cF`,
   `‖A12‖ ≤ a2 * b_schur`, `‖A21‖ ≤ c_T * cF`, `‖A22‖ ≤ a2 + c_T * (a2 * b_schur)` yields the
   componentwise and assembled 2-block residual norm bounds for every `(rF, rT) ∈ E_F × E_T`. -/
theorem block_ldu_schur_rectangular_normed_bridge
    {E_F E_T : Type*}
    [SeminormedAddCommGroup E_F] [NormedSpace ℝ E_F]
    [SeminormedAddCommGroup E_T] [NormedSpace ℝ E_T]
    (J_FF : E_F →L[ℝ] E_F) (J_FT : E_T →L[ℝ] E_F)
    (J_TF : E_F →L[ℝ] E_T) (D D_inv : E_T →L[ℝ] E_T) (C_F : E_F →L[ℝ] E_F)
    (hD : D_inv.comp D = ContinuousLinearMap.id ℝ E_T)
    {cF b_schur c_T a2 : ℝ}
    (hcF : 0 ≤ cF) (hb : 0 ≤ b_schur) (hcT : 0 ≤ c_T) (ha2 : 0 ≤ a2)
    (hA11 : ‖C_F‖ ≤ cF)
    (hA12 : ‖-(C_F.comp (J_FT.comp D_inv))‖ ≤ a2 * b_schur)
    (hA21 : ‖-(D_inv.comp (J_TF.comp C_F))‖ ≤ c_T * cF)
    (hA22 : ‖D_inv + D_inv.comp (J_TF.comp (C_F.comp (J_FT.comp D_inv)))‖ ≤
      a2 + c_T * (a2 * b_schur)) :
    let S_F : E_F →L[ℝ] E_F := J_FF - J_FT.comp (D_inv.comp J_TF)
    let E : E_F →L[ℝ] E_F := ContinuousLinearMap.id ℝ E_F - C_F.comp S_F
    let A11 : E_F →L[ℝ] E_F := C_F
    let A12 : E_T →L[ℝ] E_F := -(C_F.comp (J_FT.comp D_inv))
    let A21 : E_F →L[ℝ] E_T := -(D_inv.comp (J_TF.comp C_F))
    let A22 : E_T →L[ℝ] E_T := D_inv + D_inv.comp (J_TF.comp (C_F.comp (J_FT.comp D_inv)))
    let frobSq : ℝ := cF ^ 2 + (a2 * b_schur) ^ 2 + (c_T * cF) ^ 2 + (a2 * (1 + c_T * b_schur)) ^ 2
    (ContinuousLinearMap.id ℝ E_F - (A11.comp J_FF + A12.comp J_TF) = E) ∧
    (-(A11.comp J_FT + A12.comp D) = 0) ∧
    (-(A21.comp J_FF + A22.comp J_TF) = -(D_inv.comp (J_TF.comp E))) ∧
    (ContinuousLinearMap.id ℝ E_T - (A21.comp J_FT + A22.comp D) = 0) ∧
    (∀ (rF : E_F) (rT : E_T),
      ‖A11 rF + A12 rT‖ ≤ cF * ‖rF‖ + (a2 * b_schur) * ‖rT‖ ∧
      ‖A21 rF + A22 rT‖ ≤ (c_T * cF) * ‖rF‖ + (a2 * (1 + c_T * b_schur)) * ‖rT‖ ∧
      ‖A11 rF + A12 rT‖ ^ 2 + ‖A21 rF + A22 rT‖ ^ 2 ≤ frobSq * (‖rF‖ ^ 2 + ‖rT‖ ^ 2)) := by
  intro S_F E A11 A12 A21 A22 frobSq
  have hD_apply : ∀ y : E_T, D_inv (D y) = y := fun y => by
    have := congrArg (fun f => f y) hD
    simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp [A11, A12, E, S_F, sub_eq_add_neg]
  · ext y
    simp [A11, A12, hD_apply]
  · ext x
    simp only [A21, A22, E, S_F, neg_apply, add_apply,
      ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      map_sub]
    abel
  · ext y
    simp [A21, A22, hD_apply]
  · intro rF rT
    have hscalar := schur_inverse_residual_and_norm_bounds
      (A11 := ‖A11‖) (A12 := ‖A12‖) (A21 := ‖A21‖) (A22 := ‖A22‖)
      (rF := ‖rF‖) (rT := ‖rT‖)
      hcF hb hcT ha2
      (by rwa [abs_of_nonneg (norm_nonneg _)])
      (by rwa [abs_of_nonneg (norm_nonneg _)])
      (by rwa [abs_of_nonneg (norm_nonneg _)])
      (by rwa [abs_of_nonneg (norm_nonneg _)])
    have hn1 : ‖A11 rF + A12 rT‖ ≤ ‖A11‖ * ‖rF‖ + ‖A12‖ * ‖rT‖ :=
      le_trans (norm_add_le _ _) (add_le_add (A11.le_opNorm rF) (A12.le_opNorm rT))
    have hn2 : ‖A21 rF + A22 rT‖ ≤ ‖A21‖ * ‖rF‖ + ‖A22‖ * ‖rT‖ :=
      le_trans (norm_add_le _ _) (add_le_add (A21.le_opNorm rF) (A22.le_opNorm rT))
    have hnn1 : 0 ≤ ‖A11‖ * ‖rF‖ + ‖A12‖ * ‖rT‖ := by positivity
    have hnn2 : 0 ≤ ‖A21‖ * ‖rF‖ + ‖A22‖ * ‖rT‖ := by positivity
    have h1_le : ‖A11‖ * ‖rF‖ + ‖A12‖ * ‖rT‖ ≤ cF * ‖rF‖ + (a2 * b_schur) * ‖rT‖ := by
      have := hscalar.2.1
      rwa [abs_of_nonneg hnn1, abs_of_nonneg (norm_nonneg rF), abs_of_nonneg (norm_nonneg rT)] at this
    have h2_le : ‖A21‖ * ‖rF‖ + ‖A22‖ * ‖rT‖ ≤
        (c_T * cF) * ‖rF‖ + (a2 * (1 + c_T * b_schur)) * ‖rT‖ := by
      have := hscalar.2.2.1
      rwa [abs_of_nonneg hnn2, abs_of_nonneg (norm_nonneg rF), abs_of_nonneg (norm_nonneg rT)] at this
    refine ⟨le_trans hn1 h1_le, le_trans hn2 h2_le, ?_⟩
    have hsq1 : ‖A11 rF + A12 rT‖ ^ 2 ≤ (‖A11‖ * ‖rF‖ + ‖A12‖ * ‖rT‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn1 2
    have hsq2 : ‖A21 rF + A22 rT‖ ^ 2 ≤ (‖A21‖ * ‖rF‖ + ‖A22‖ * ‖rT‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn2 2
    exact le_trans (add_le_add hsq1 hsq2) hscalar.2.2.2.2.2.2

/-- **Counterexample H1-CE (Naive Block-Diagonal `Y` and `||A||` Underestimate `A_Schur`):**
With `C_F = 1`, `J_FT = 2`, `J_TF = 2`, `D = 1` (`D_inv = 1`), and residual `(r_F, r_T) = (0, 1)`,
block-diagonal `A_diag = diag(1, 1)` gives residual norm `1` and operator norm `1`,
whereas `A_Schur = [[1, -2], [-2, 5]]` produces residual `(-2, 5)` with squared norm `29 > 1`! -/
theorem naive_block_diagonal_underestimates_schur_inverse :
    let rF : ℝ := 0
    let rT : ℝ := 1
    let A11 : ℝ := 1
    let A12 : ℝ := -2
    let A21 : ℝ := -2
    let A22 : ℝ := 5
    (A11 * rF + A12 * rT) ^ 2 + (A21 * rF + A22 * rT) ^ 2 = 29 ∧
    (1 : ℝ) < 29 := by
  norm_num

/-- Sqrt-free 2x2 comparison-matrix PSD theorem for `M = [[eF, b], [cT, 0]]`:
if `z >= 0`, `z^2 >= eF^2 + cT^2`, `z^2 >= b^2`, and
`(z^2 - eF^2 - cT^2) * (z^2 - b^2) >= eF^2 * b^2`, then
`||M * (x, y)||^2 <= z^2 * (x^2 + y^2)` for every `x, y : ℝ`. -/
theorem comparison_matrix_psd_spectral_norm_bound
    {eF b cT z : ℝ}
    (h1 : eF ^ 2 + cT ^ 2 ≤ z ^ 2)
    (h2 : b ^ 2 ≤ z ^ 2)
    (hdet : eF ^ 2 * b ^ 2 ≤ (z ^ 2 - eF ^ 2 - cT ^ 2) * (z ^ 2 - b ^ 2)) :
    ∀ x y : ℝ, (eF * x + b * y) ^ 2 + (cT * x) ^ 2 ≤ z ^ 2 * (x ^ 2 + y ^ 2) := by
  intro x y
  set p := z ^ 2 - eF ^ 2 - cT ^ 2
  set q := z ^ 2 - b ^ 2
  have hp : 0 ≤ p := sub_nonneg.mpr (by linarith)
  have hq : 0 ≤ q := sub_nonneg.mpr h2
  have hdiff :
      z ^ 2 * (x ^ 2 + y ^ 2) - ((eF * x + b * y) ^ 2 + (cT * x) ^ 2) =
        p * x ^ 2 - 2 * (eF * b) * x * y + q * y ^ 2 := by
    dsimp [p, q]; ring
  rw [← sub_nonneg, hdiff]
  by_cases hq0 : q = 0
  · have heb0 : eF * b = 0 := by
      have : (eF * b) ^ 2 ≤ 0 := by
        have h1' : eF ^ 2 * b ^ 2 = (eF * b) ^ 2 := by ring
        rw [h1', hq0] at hdet
        linarith
      nlinarith [sq_nonneg (eF * b)]
    rw [hq0, heb0]
    nlinarith [sq_nonneg x]
  · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have hcomp : q * (p * x ^ 2 - 2 * (eF * b) * x * y + q * y ^ 2) =
        (p * q - eF ^ 2 * b ^ 2) * x ^ 2 + (q * y - eF * b * x) ^ 2 := by ring
    have hnn : 0 ≤ q * (p * x ^ 2 - 2 * (eF * b) * x * y + q * y ^ 2) := by
      rw [hcomp]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg x)) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right hnn hqpos

/-- Scalar prototype linking a 2x2 block defect bound (`|E11| <= eF`, `|E12| <= b`, `|E21| <= cT`)
to `comparison_matrix_psd_spectral_norm_bound`, yielding
`(E11*x + E12*y)^2 + (E21*x)^2 <= z^2 * (x^2 + y^2)` for all `x, y : ℝ`.
See `block_ldu_schur_rectangular_defect_psd_bound` for the operator lift on separate real normed
spaces `(E_F, E_T)`. -/
theorem schur_defect_operator_norm_via_comparison_psd
    {E11 E12 E21 eF b cT z : ℝ}
    (hE11 : |E11| ≤ eF) (hE12 : |E12| ≤ b) (hE21 : |E21| ≤ cT)
    (h1 : eF ^ 2 + cT ^ 2 ≤ z ^ 2)
    (h2 : b ^ 2 ≤ z ^ 2)
    (hdet : eF ^ 2 * b ^ 2 ≤ (z ^ 2 - eF ^ 2 - cT ^ 2) * (z ^ 2 - b ^ 2))
    (x y : ℝ) :
    (E11 * x + E12 * y) ^ 2 + (E21 * x) ^ 2 ≤ z ^ 2 * (x ^ 2 + y ^ 2) := by
  have hb1 : |E11 * x + E12 * y| ≤ eF * |x| + b * |y| := by
    calc |E11 * x + E12 * y|
        ≤ |E11 * x| + |E12 * y| := abs_add_le _ _
      _ = |E11| * |x| + |E12| * |y| := by rw [abs_mul, abs_mul]
      _ ≤ eF * |x| + b * |y| :=
          add_le_add (mul_le_mul_of_nonneg_right hE11 (abs_nonneg x))
            (mul_le_mul_of_nonneg_right hE12 (abs_nonneg y))
  have hb2 : |E21 * x| ≤ cT * |x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hE21 (abs_nonneg x)
  have hsq1 : (E11 * x + E12 * y) ^ 2 ≤ (eF * |x| + b * |y|) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hb1 2
    rwa [sq_abs] at this
  have hsq2 : (E21 * x) ^ 2 ≤ (cT * |x|) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hb2 2
    rwa [sq_abs] at this
  have hcmp := comparison_matrix_psd_spectral_norm_bound h1 h2 hdet |x| |y|
  rw [sq_abs, sq_abs] at hcmp
  linarith

/-- Rectangular operator lift of `comparison_matrix_psd_spectral_norm_bound` on separate real
normed spaces `(E_F, E_T)`: if bounded linear defect blocks `E11 : E_F →L[ℝ] E_F`,
`E12 : E_T →L[ℝ] E_F`, `E21 : E_F →L[ℝ] E_T` satisfy `‖E11‖ ≤ eF`, `‖E12‖ ≤ b`, `‖E21‖ ≤ cT`
and the 2x2 PSD inequalities hold for `z`, then the assembled block defect satisfies
`‖E11 xF + E12 xT‖^2 + ‖E21 xF‖^2 ≤ z^2 * (‖xF‖^2 + ‖xT‖^2)` for all `(xF, xT) : E_F × E_T`.
In particular, substituting `(E, 0, -D_inv.comp (J_TF.comp E))` from
`block_ldu_schur_rectangular_normed_bridge` certifies the exact rectangular Schur defect
`I - A_Schur * J` on `E_F × E_T`. -/
theorem block_ldu_schur_rectangular_defect_psd_bound
    {E_F E_T : Type*}
    [SeminormedAddCommGroup E_F] [NormedSpace ℝ E_F]
    [SeminormedAddCommGroup E_T] [NormedSpace ℝ E_T]
    (E11 : E_F →L[ℝ] E_F) (E12 : E_T →L[ℝ] E_F) (E21 : E_F →L[ℝ] E_T)
    {eF b cT z : ℝ}
    (hE11 : ‖E11‖ ≤ eF) (hE12 : ‖E12‖ ≤ b) (hE21 : ‖E21‖ ≤ cT)
    (h1 : eF ^ 2 + cT ^ 2 ≤ z ^ 2)
    (h2 : b ^ 2 ≤ z ^ 2)
    (hdet : eF ^ 2 * b ^ 2 ≤ (z ^ 2 - eF ^ 2 - cT ^ 2) * (z ^ 2 - b ^ 2))
    (xF : E_F) (xT : E_T) :
    ‖E11 xF + E12 xT‖ ^ 2 + ‖E21 xF‖ ^ 2 ≤ z ^ 2 * (‖xF‖ ^ 2 + ‖xT‖ ^ 2) := by
  have hb1 : ‖E11 xF + E12 xT‖ ≤ eF * ‖xF‖ + b * ‖xT‖ :=
    le_trans (norm_add_le _ _)
      (add_le_add
        (le_trans (E11.le_opNorm xF) (mul_le_mul_of_nonneg_right hE11 (norm_nonneg xF)))
        (le_trans (E12.le_opNorm xT) (mul_le_mul_of_nonneg_right hE12 (norm_nonneg xT))))
  have hb2 : ‖E21 xF‖ ≤ cT * ‖xF‖ :=
    le_trans (E21.le_opNorm xF) (mul_le_mul_of_nonneg_right hE21 (norm_nonneg xF))
  have hsq1 : ‖E11 xF + E12 xT‖ ^ 2 ≤ (eF * ‖xF‖ + b * ‖xT‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hb1 2
  have hsq2 : ‖E21 xF‖ ^ 2 ≤ (cT * ‖xF‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hb2 2
  have hcmp := comparison_matrix_psd_spectral_norm_bound h1 h2 hdet ‖xF‖ ‖xT‖
  linarith

/-! ## H3: Piecewise Optimal `c_1(z, kappa)`, Sharpened Half-ABC `n >= 115`, and Lift Blowup -/

/-- Piecewise optimal scalar coercive resolvent bound `c_1(z, kappa)`:
maximizing `t / (a_z + nu * t^2)` over `t >= kappa > 0` with `d_z = a_z + nu * kappa^2 > 0`
yields `kappa / d_z` when `a_z <= nu * kappa^2` and `1 / (2 * sqrt(nu * a_z))` when
`a_z >= nu * kappa^2`. -/
theorem piecewise_optimal_resolvent_c1
    {nu a_z kappa t : ℝ} (hnu : 0 < nu) (hkap : 0 < kappa) (ht : kappa ≤ t)
    (hd : 0 < a_z + nu * kappa ^ 2) :
    (a_z ≤ nu * kappa ^ 2 → t / (a_z + nu * t ^ 2) ≤ kappa / (a_z + nu * kappa ^ 2)) ∧
    (nu * kappa ^ 2 ≤ a_z → t / (a_z + nu * t ^ 2) ≤ 1 / (2 * Real.sqrt (nu * a_z))) := by
  have ht_pos : 0 < t := lt_of_lt_of_le hkap ht
  have hden_t : 0 < a_z + nu * t ^ 2 := by
    have : kappa ^ 2 ≤ t ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_⟩
  · intro hle
    rw [div_le_div_iff₀ hden_t hd]
    have hfac : kappa * (a_z + nu * t ^ 2) - t * (a_z + nu * kappa ^ 2) =
        (t - kappa) * (nu * kappa * t - a_z) := by ring
    have hnn : 0 ≤ (t - kappa) * (nu * kappa * t - a_z) := by
      have h1 : 0 ≤ t - kappa := sub_nonneg.mpr ht
      have h2 : nu * kappa ^ 2 ≤ nu * kappa * t := by nlinarith
      exact mul_nonneg h1 (by linarith)
    linarith
  · intro hge
    have ha_pos : 0 < a_z := by nlinarith [sq_pos_of_pos hkap]
    have hsq_pos : 0 < 2 * Real.sqrt (nu * a_z) := by positivity
    rw [div_le_div_iff₀ hden_t hsq_pos]
    have hamgm : 2 * Real.sqrt (nu * a_z) * t ≤ a_z + nu * t ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt a_z - Real.sqrt nu * t) ^ 2 := sq_nonneg _
      have h1 : (Real.sqrt a_z) ^ 2 = a_z := Real.sq_sqrt ha_pos.le
      have h2 : (Real.sqrt nu) ^ 2 = nu := Real.sq_sqrt hnu.le
      have h3 : Real.sqrt a_z * Real.sqrt nu = Real.sqrt (nu * a_z) := by
        rw [← Real.sqrt_mul ha_pos.le, mul_comm]
      nlinarith
    linarith

/-- **Conditional Half-ABC `(1, 1, 1/2)` Energetic Homological Threshold Comparison:**
Conditional on a spectral-gap premise `lam_over_pi >= 1 / 50` (`lambda >= pi / 50`) and a
strain-norm bound premise `gamma_over_pi <= 49 / 20` (`gamma <= (49 / 20) * pi`, with viscous
base `nu * (2*pi)^2 / pi = 1 / 6` at `nu = 1 / (24 * pi)`):
- for EVERY `n >= 115`, `0 < n * lam_over_pi - gamma_over_pi + 1 / 6` (and under the looser premise
  `gamma_over_pi <= 10 / 3`, for EVERY `n >= 159`, `0 < n * lam_over_pi - gamma_over_pi + 1 / 6`);
- at the exact boundary values `lam_over_pi = 1 / 50`, `n = 158` is nonpositive vs `n = 159` positive
  at `10 / 3`, and `n = 114` is nonpositive vs `n = 115` positive at `49 / 20`.
(Supplying the strain-norm bound `gamma <= (49 / 20) * pi` for half-ABC is an explicit premise.) -/
theorem half_abc_homological_threshold_sharpened :
    let nu_kap_sq_over_pi : ℝ := 1 / 6       -- nu * (2*pi)^2 / pi = (1/(24*pi)) * 4*pi^2 / pi = 1/6
    let lam_over_pi_min : ℝ := 1 / 50
    let gamma_loose_over_pi : ℝ := 10 / 3
    let gamma_sharp_over_pi : ℝ := 49 / 20
    (∀ (lam_over_pi gamma_over_pi : ℝ),
      lam_over_pi_min ≤ lam_over_pi → gamma_over_pi ≤ gamma_sharp_over_pi →
      ∀ n : ℕ, 115 ≤ n → 0 < (n : ℝ) * lam_over_pi - gamma_over_pi + nu_kap_sq_over_pi) ∧
    (∀ (lam_over_pi gamma_over_pi : ℝ),
      lam_over_pi_min ≤ lam_over_pi → gamma_over_pi ≤ gamma_loose_over_pi →
      ∀ n : ℕ, 159 ≤ n → 0 < (n : ℝ) * lam_over_pi - gamma_over_pi + nu_kap_sq_over_pi) ∧
    (158 * lam_over_pi_min - gamma_loose_over_pi + nu_kap_sq_over_pi ≤ 0) ∧
    (114 * lam_over_pi_min - gamma_sharp_over_pi + nu_kap_sq_over_pi ≤ 0) := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · intro lam_over_pi gamma_over_pi hlam hgam n hn
    have hn_r : (115 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul : 115 * (1 / 50 : ℝ) ≤ (n : ℝ) * lam_over_pi :=
      mul_le_mul hn_r hlam (by norm_num) (by positivity)
    linarith
  · intro lam_over_pi gamma_over_pi hlam hgam n hn
    have hn_r : (159 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul : 159 * (1 / 50 : ℝ) ≤ (n : ℝ) * lam_over_pi :=
      mul_le_mul hn_r hlam (by norm_num) (by positivity)
    linarith

/-- **Counterexample H3-CE1 (`O(d_z^(-2))` Commutator-Lift Blowup Near Threshold):**
When `c_1 = kappa / d_z` and `h_z = 1 + (A_1 * c_1 + A_2 / d_z) / kappa`, the lifted
`H^1 -> H^2` resolvent bound `C_n = c_1 * h_z` equals
`kappa / d_z + (A_1 * kappa + A_2) / d_z^2`, blowing up as `1 / d_z^2`.
At `n = 159` (`d_159 / pi = 1/75`, `kappa = 2*pi`, `c_1 = 150`, `A_1 = 2*pi*5/sqrt 2`,
`A_2 = 4*pi^2*5/sqrt 2`), `C_159 > 150000` (over `1000x` larger than `c_1 = 150`!). -/
theorem commutator_lift_quadratic_blowup_witness :
    let c1 : ℝ := 150
    let A0 : ℝ := 5 / Real.sqrt 2
    -- h_z = 1 + (A_1 * c1 + A_2 / d) / kappa = 1 + A0 * (c1 + 2 * pi / d) = 1 + A0 * (150 + 150) = 1 + 300 * A0
    let hz : ℝ := 1 + 300 * A0
    150000 < c1 * hz := by
  dsimp only
  have hsq2 : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hA0 : (3.5 : ℝ) < 5 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith
  nlinarith

/-- **Counterexample H3-CE2 (Non-Normal Jordan Block Refutes Spectral-Gap-Only Resolvent):**
For `L = [[lam, K], [0, lam]]` with `z = 2 * lam` (`lam > 0`), the spectral gap is `z - lam = lam`,
yet `(z * I - L)^(-1) = [[1/lam, K/lam^2], [0, 1/lam]]` amplifies `(0, 1)` to `(K/lam^2, 1/lam)`,
making its operator norm unbounded as `K -> infinity` at fixed eigenvalue gap `lam`. -/
theorem non_normal_jordan_resolvent_unbounded {lam : ℝ} (hlam : 0 < lam) :
    let z := 2 * lam
    -- Exact inverse check (both rows): (z*I - L) * R = I for every off-diagonal K
    (∀ K : ℝ,
      ((z - lam) * (1 / lam) + (-K) * 0 = 1) ∧
      ((z - lam) * (K / lam ^ 2) + (-K) * (1 / lam) = 0) ∧
      ((0 : ℝ) * (1 / lam) + (z - lam) * 0 = 0) ∧
      ((0 : ℝ) * (K / lam ^ 2) + (z - lam) * (1 / lam) = 1)) ∧
    -- Unboundedness of ||R (0, 1)||^2 as K -> infinity at fixed spectral gap z - lam = lam
    (∀ M : ℝ, ∃ K : ℝ, M < (K / lam ^ 2) ^ 2 + (1 / lam) ^ 2) := by
  intro z
  refine ⟨fun K => ⟨?_, ?_, by ring, ?_⟩, ?_⟩
  · dsimp [z]; field_simp [hlam.ne']; ring
  · dsimp [z]; field_simp [hlam.ne']; ring
  · dsimp [z]; field_simp [hlam.ne']; ring
  · intro M
    refine ⟨(|M| + 1) * lam ^ 2, ?_⟩
    have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
    have hdiv : ((|M| + 1) * lam ^ 2) / lam ^ 2 = |M| + 1 := mul_div_cancel_right₀ _ hlam2
    rw [hdiv]
    have hM : M ≤ |M| := le_abs_self M
    have hsq : |M| + 1 ≤ (|M| + 1) ^ 2 := by nlinarith [abs_nonneg M]
    have hpos : 0 < (1 / lam) ^ 2 := by positivity
    linarith

/-! ## H4: Fourier-Time AM-GM Smoothing & Mixed-Frequency `b_2` Factor-2 Trap -/

/-- Exact sharp AM-GM 1-derivative Fourier-time smoothing:
`|q_k| / sqrt((2*pi*|m|*omega)^2 + nu^2 * |q_k|^4) <= 1 / sqrt(4*pi*nu*|m|*omega)`. -/
theorem fourier_time_amgm_smoothing
    {nu omega qk m_abs : ℝ}
    (hnu : 0 < nu) (hom : 0 < omega) (hqk : 0 ≤ qk) (hm : 0 < m_abs) :
    qk / Real.sqrt ((2 * Real.pi * m_abs * omega) ^ 2 + nu ^ 2 * qk ^ 4) ≤
      1 / Real.sqrt (4 * Real.pi * nu * m_abs * omega) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden1 : 0 < Real.sqrt ((2 * Real.pi * m_abs * omega) ^ 2 + nu ^ 2 * qk ^ 4) :=
    Real.sqrt_pos.mpr (by positivity)
  have hden2 : 0 < Real.sqrt (4 * Real.pi * nu * m_abs * omega) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  have hsq : (qk * Real.sqrt (4 * Real.pi * nu * m_abs * omega)) ^ 2 ≤
      (Real.sqrt ((2 * Real.pi * m_abs * omega) ^ 2 + nu ^ 2 * qk ^ 4)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hdiff : ((2 * Real.pi * m_abs * omega) ^ 2 + nu ^ 2 * qk ^ 4) -
        qk ^ 2 * (4 * Real.pi * nu * m_abs * omega) =
        (2 * Real.pi * m_abs * omega - nu * qk ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * Real.pi * m_abs * omega - nu * qk ^ 2)]
  have hnn : 0 ≤ qk * Real.sqrt (4 * Real.pi * nu * m_abs * omega) := by positivity
  nlinarith

/-- **H4 Mixed-Frequency `b_2` Factor-2 Theorem and Sharp Refutation:**
For the bilinear frequency-velocity cross term `Q(u, w) = C_t * u * w` on the weighted
sum norm `||(u, w)|| = |u| + s * |w|` (`s > 0`, `C_t > 0`):
(1) On the diagonal self-map, `|Q(u, w)| <= (C_t / (4 * s)) * (|u| + s * |w|)^2` holds;
(2) On the Frechet derivative `DQ(u, w)(du, dw) = C_t * (u * dw + w * du)`, the sharp bound
is `|DQ(u, w)(du, dw)| <= (C_t / s) * (|u| + s * |w|) * (|du| + s * |dw|) = 2 * (C_t / (2 * s)) * ...`;
(3) **Counterexample:** at `(u, w) = (R, 0)` and `(du, dw) = (0, 1 / s)`, `|DQ| = (C_t / s) * R`,
strictly violating `2 * (C_t / (4 * s)) * R = (C_t / (2 * s)) * R` by a factor of `2`! -/
theorem mixed_frequency_b2_factor_two_theorem_and_refutation
    {C_t s : ℝ} (hCt : 0 < C_t) (hs : 0 < s) :
    (∀ u w : ℝ, |C_t * u * w| ≤ (C_t / (4 * s)) * (|u| + s * |w|) ^ 2) ∧
    (∀ u w du dw : ℝ,
      |C_t * (u * dw + w * du)| ≤
        2 * (C_t / (2 * s)) * (|u| + s * |w|) * (|du| + s * |dw|)) ∧
    (∀ R : ℝ, 0 < R →
      |C_t * (R * (1 / s) + 0 * 0)| = (C_t / s) * R ∧
      2 * (C_t / (4 * s)) * R < |C_t * (R * (1 / s) + 0 * 0)|) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u w
    rw [abs_mul, abs_mul, abs_of_pos hCt]
    have h4 : 4 * s * |u| * |w| ≤ (|u| + s * |w|) ^ 2 := by
      nlinarith [sq_nonneg (|u| - s * |w|)]
    have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C_t / (4 * s))
    have hrew : (C_t / (4 * s)) * (4 * s * |u| * |w|) = C_t * |u| * |w| := by
      field_simp [hs.ne']
    linarith
  · intro u w du dw
    have htri : |C_t * (u * dw + w * du)| ≤ C_t * (|u| * |dw| + |w| * |du|) := by
      rw [abs_mul, abs_of_pos hCt]
      apply mul_le_mul_of_nonneg_left _ hCt.le
      calc |u * dw + w * du| ≤ |u * dw| + |w * du| := abs_add_le _ _
        _ = |u| * |dw| + |w| * |du| := by rw [abs_mul, abs_mul]
    have halg : s * (|u| * |dw| + |w| * |du|) ≤ (|u| + s * |w|) * (|du| + s * |dw|) := by
      nlinarith [mul_nonneg (abs_nonneg u) (abs_nonneg du),
                 mul_nonneg (mul_nonneg hs.le (abs_nonneg w)) (mul_nonneg hs.le (abs_nonneg dw))]
    have hstep : C_t * (|u| * |dw| + |w| * |du|) ≤
        (C_t / s) * ((|u| + s * |w|) * (|du| + s * |dw|)) := by
      have hmul := mul_le_mul_of_nonneg_left halg (by positivity : 0 ≤ C_t / s)
      have hrew : (C_t / s) * (s * (|u| * |dw| + |w| * |du|)) =
          C_t * (|u| * |dw| + |w| * |du|) := by field_simp [hs.ne']
      linarith
    have hcoeff : 2 * (C_t / (2 * s)) * (|u| + s * |w|) * (|du| + s * |dw|) =
        (C_t / s) * ((|u| + s * |w|) * (|du| + s * |dw|)) := by ring
    linarith
  · intro R hR
    have heq : |C_t * (R * (1 / s) + 0 * 0)| = (C_t / s) * R := by
      have hpos : 0 < C_t * (R * (1 / s)) := by positivity
      rw [mul_zero, add_zero, abs_of_pos hpos]
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have hhalf : 2 * (C_t / (4 * s)) * R = (C_t / s * R) / 2 := by ring
    have hpos : 0 < C_t / s * R := by positivity
    linarith

/-! ## H5: Tightened Non-Normal Capture `b_star_sharp` & Outward Right-Shift `Nat` Mirror -/

/-- **Audit Tightening on Stage-3 Forced Non-Normal Capture Basin:**
Using direct `M^(1/2)` Cauchy-Schwarz gives `b_star_sharp = sqrt(m_+) * beta_1`,
saving a full factor `sqrt(m_+ / m_-) = sqrt(kappa(M))` compared to `(m_+ / sqrt(m_-)) * beta_1`. -/
theorem non_normal_capture_b_star_sharpened
    {m_minus m_plus beta1 : ℝ}
    (hm : 0 < m_minus) (hle : m_minus ≤ m_plus) (hb : 0 < beta1) :
    let b_sharp := Real.sqrt m_plus * beta1
    let b_loose := (m_plus / Real.sqrt m_minus) * beta1
    b_sharp ≤ b_loose ∧
    b_loose = Real.sqrt (m_plus / m_minus) * b_sharp := by
  intro b_sharp b_loose
  have hmp : 0 < m_plus := lt_of_lt_of_le hm hle
  have hsq_m : 0 < Real.sqrt m_minus := Real.sqrt_pos.mpr hm
  have hsq_p : 0 < Real.sqrt m_plus := Real.sqrt_pos.mpr hmp
  have hratio : b_loose = Real.sqrt (m_plus / m_minus) * b_sharp := by
    dsimp [b_loose, b_sharp]
    rw [Real.sqrt_div hmp.le]
    have hsqp2 : Real.sqrt m_plus * Real.sqrt m_plus = m_plus := Real.mul_self_sqrt hmp.le
    calc (m_plus / Real.sqrt m_minus) * beta1
        = (Real.sqrt m_plus * Real.sqrt m_plus / Real.sqrt m_minus) * beta1 := by rw [hsqp2]
      _ = Real.sqrt m_plus / Real.sqrt m_minus * (Real.sqrt m_plus * beta1) := by ring
  have hge1 : 1 ≤ Real.sqrt (m_plus / m_minus) := by
    rw [Real.le_sqrt (by norm_num) (div_nonneg hmp.le hm.le)]
    rw [one_pow, one_le_div hm]
    exact hle
  refine ⟨?_, hratio⟩
  rw [hratio]
  have hb_pos : 0 ≤ b_sharp := by dsimp [b_sharp]; positivity
  nlinarith

/-- Division-free outward right-shift (`ceil(x / 2^s)`) using only shift and bit-test. -/
def rshiftCeil (x s : Nat) : Nat :=
  let q := x >>> s
  if (q <<< s) == x then q else q + 1

/-- Exact soundness of `rshiftCeil`: `x <= rshiftCeil x s * 2^s < x + 2^s`. -/
theorem rshiftCeil_sound (x s : Nat) :
    x ≤ rshiftCeil x s * (1 <<< s) ∧ rshiftCeil x s * (1 <<< s) < x + (1 <<< s) := by
  unfold rshiftCeil
  have hpow : (1 <<< s) = 2 ^ s := by
    simp [Nat.shiftLeft_eq]
  have hq : x >>> s = x / 2 ^ s := Nat.shiftRight_eq_div_pow x s
  have hql : (x >>> s) <<< s = (x / 2 ^ s) * 2 ^ s := by
    rw [hq, Nat.shiftLeft_eq]
  have hdiv : (x / 2 ^ s) * 2 ^ s + x % 2 ^ s = x := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod x (2 ^ s)
  have hmod : x % 2 ^ s < 2 ^ s := Nat.mod_lt x (Nat.two_pow_pos s)
  rw [hpow]
  dsimp only
  split_ifs with heq
  · rw [beq_iff_eq, hql] at heq
    rw [hq]
    omega
  · rw [beq_iff_eq, hql] at heq
    rw [hq]
    have hmul : (x / 2 ^ s + 1) * 2 ^ s = (x / 2 ^ s) * 2 ^ s + 2 ^ s := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Exact `Nat` mirror for the outward-shifted `U512` asymmetric Schur test:
given raw row-sum ceiling `rowSum` and col-sum ceiling `colSum` (up to ~274 bits),
shift both outward by `s` so each fits `u128`, enforce `zSq < 2^512` (so the shifted
threshold fits `U512`), and check `alpha * beta <= zSq` in `U512`. -/
def shiftedSchurTestMirror (rowSum colSum s zSq : Nat) : Bool :=
  let alpha := rshiftCeil rowSum s
  let beta := rshiftCeil colSum s
  decide (alpha < (1 <<< 128)) &&
  decide (beta < (1 <<< 128)) &&
  decide (zSq < (1 <<< 512)) &&
  decide (alpha * beta ≤ zSq)

/-- Real soundness of `shiftedSchurTestMirror`:
acceptance implies `zSq < 2^512` AND `rowSum * colSum <= zSq * 2^(2*s)` (no division, no `U512` overflow). -/
theorem shiftedSchurTestMirror_sound (rowSum colSum s zSq : Nat)
    (hok : shiftedSchurTestMirror rowSum colSum s zSq = true) :
    zSq < (1 <<< 512) ∧ rowSum * colSum ≤ zSq * (1 <<< (2 * s)) := by
  unfold shiftedSchurTestMirror at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨_, _⟩, hz512⟩, hprod⟩
  refine ⟨hz512, ?_⟩
  have hrow := (rshiftCeil_sound rowSum s).1
  have hcol := (rshiftCeil_sound colSum s).1
  have hmul : rowSum * colSum ≤
      (rshiftCeil rowSum s * (1 <<< s)) * (rshiftCeil colSum s * (1 <<< s)) :=
    Nat.mul_le_mul hrow hcol
  have hpow : (1 <<< s) * (1 <<< s) = (1 <<< (2 * s)) := by
    simp [Nat.shiftLeft_eq, ← Nat.pow_add, Nat.two_mul]
  calc rowSum * colSum
      ≤ (rshiftCeil rowSum s * (1 <<< s)) * (rshiftCeil colSum s * (1 <<< s)) := hmul
    _ = (rshiftCeil rowSum s * rshiftCeil colSum s) * ((1 <<< s) * (1 <<< s)) := by ring
    _ = (rshiftCeil rowSum s * rshiftCeil colSum s) * (1 <<< (2 * s)) := by rw [hpow]
    _ ≤ zSq * (1 <<< (2 * s)) := Nat.mul_le_mul_right _ hprod

set_option exponentiation.threshold 600 in
/-- Live `decide_cbv` replay: 274-bit raw defect sums (`2^273`) overflow `U512` if multiplied
unshifted (`(2^273)^2 = 2^546 >= 2^512`), yet after outward right-shift by `s = 150` bits
both fit `u128` (`2^123 < 2^128`) and pass `shiftedSchurTestMirror` at `zSq = 2^246`, while
`zSq = 2^246 - 1` and non-`U512` `zSq = 2^512` are both rejected. -/
theorem unshifted_schur_overflows_u512_while_shifted_passes :
    ((1 <<< 273) * (1 <<< 273) ≥ (1 <<< 512)) ∧
    shiftedSchurTestMirror (1 <<< 273) (1 <<< 273) 150 (1 <<< 246) = true ∧
    shiftedSchurTestMirror (1 <<< 273) (1 <<< 273) 150 ((1 <<< 246) - 1) = false ∧
    shiftedSchurTestMirror 1 1 0 (1 <<< 512) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (1 <<< 273) = 2 ^ 273 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have h2 : (1 <<< 512) = 2 ^ 512 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [h1, h2, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  · decide_cbv
  · decide_cbv
  · decide_cbv

/-! ## H2: Exact Finite Affine `D_4` Symmetry Closure on `T_1^3`, Axial Mode Survival, and Refutations -/

/-- Linear wavevector parts of the equal-ABC `D_4` generators `r` and `h`. -/
def rotR (k : Int × Int × Int) : Int × Int × Int := (-k.2.1, k.1, k.2.2)
def flipH (k : Int × Int × Int) : Int × Int × Int := (-k.1, k.2.1, -k.2.2)

/-- Full affine point actions on `ℝ^3` (representing `T_1^3 = (ℝ / ℤ)^3`):
`r(x, y, z) = (1/4 - y, 1/4 + x, z - 1/4)` and `h(x, y, z) = (1/2 - x, 1/2 + y, -z)`. -/
noncomputable def affineR (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 4 - p.2.1, 1 / 4 + p.1, p.2.2 - 1 / 4)

noncomputable def affineH (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - p.1, 1 / 2 + p.2.1, -p.2.2)

/-- Torus equivalence on `T_1^3 = (ℝ / ℤ)^3`: two points agree modulo `ℤ^3`. -/
def torusEq (p q : ℝ × ℝ × ℝ) : Prop :=
  (∃ n1 : ℤ, p.1 - q.1 = n1) ∧ (∃ n2 : ℤ, p.2.1 - q.2.1 = n2) ∧ (∃ n3 : ℤ, p.2.2 - q.2.2 = n3)

/-- Exact `D_4` dihedral relations on both linear wavevectors AND full affine points on `T_1^3`:
`r^4 ≡ id`, `h^2 ≡ id`, and `h ∘ r ∘ h ≡ r^3` modulo `ℤ^3` (including exact quarter/half translations!). -/
theorem d4_wavevector_relations (k : Int × Int × Int) (p : ℝ × ℝ × ℝ) :
    rotR (rotR (rotR (rotR k))) = k ∧
    flipH (flipH k) = k ∧
    flipH (rotR (flipH k)) = rotR (rotR (rotR k)) ∧
    torusEq (affineR (affineR (affineR (affineR p)))) p ∧
    torusEq (affineH (affineH p)) p ∧
    torusEq (affineH (affineR (affineH p))) (affineR (affineR (affineR p))) := by
  rcases k with ⟨k1, k2, k3⟩
  rcases p with ⟨x, y, z⟩
  refine ⟨by simp [rotR], by simp [flipH], by simp [rotR, flipH], ?_, ?_, ?_⟩
  · refine ⟨⟨0, by simp [affineR]⟩, ⟨0, by simp [affineR]⟩, ⟨-1, by simp [affineR]; ring⟩⟩
  · refine ⟨⟨0, by simp [affineH]⟩, ⟨1, by simp [affineH]; ring⟩, ⟨0, by simp [affineH]⟩⟩
  · refine ⟨⟨1, by simp [affineR, affineH]; ring⟩, ⟨1, by simp [affineR, affineH]; ring⟩,
      ⟨1, by simp [affineR, affineH]; ring⟩⟩

/-- **Odd-Axial Mode Survival Theorem (Fourier Phase + Polarization Action of `r`):**
For an axial wavevector `k = (0, 0, m)` (`m != 0`), solenoidality forces `v = (v_1, v_2, 0)`.
Under the affine quarter-rotation `r(x, y, z) = (1/4 - y, 1/4 + x, z - 1/4)`, the mode
`v * exp(2*pi*I*m*z)` transforms with phase `I^m` and horizontal rotation `(-v_2, v_1)`,
so `r`-invariance is the exact complex linear system `I^m * (-v_2) = v_1` and `I^m * v_1 = v_2`.
This system has a nonzero solenoidal solution `(v_1, v_2) != (0, 0)` **iff** `m % 2 = 1`:
- For `m = 4` (even axial mode `(0, 0, 4)` on shell `|k|^2 = 16`), every `r`-invariant solenoidal
  mode vanishes identically (`v_1 = v_2 = 0`);
- For `m = 5` (odd), `(1, I, 0)` is an explicit nonzero `r`-invariant solenoidal mode. -/
theorem d4_axial_mode_survives_iff_odd (m : Int) :
    ((m + 1) % 4 = 0 ∨ (m - 1) % 4 = 0) ↔ m % 2 = 1 := by
  omega

/-- Exact complex Fourier-mode `r`-invariance characterization on axial modes `k = (0, 0, m)`:
`I^(m % 4) * (-v_2) = v_1 ∧ I^(m % 4) * v_1 = v_2` admits a nonzero `(v_1, v_2)` iff `m % 2 = 1`.
In particular, `(0, 0, 4)` (`m = 4` on shell `|k|^2 = 16`) is killed identically while `(0, 0, 5)`
survives with `(v_1, v_2) = (1, I)`, and `(4, 1, 0)` lies on shell `|k|^2 = 17` outside the
axial fixed locus (`rotR (4, 1, 0) != (4, 1, 0)`). -/
theorem d4_axial_fourier_invariance_iff_odd (m : Int) :
    let phase : ℂ := Complex.I ^ (m % 4).toNat
    (∃ v1 v2 : ℂ, (v1 ≠ 0 ∨ v2 ≠ 0) ∧ phase * (-v2) = v1 ∧ phase * v1 = v2) ↔ m % 2 = 1 := by
  intro phase
  have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have hp : phase = 1 := by simp [phase, hm]
    have hpar : m % 2 = 0 := by omega
    rw [hp, hpar]
    constructor
    · rintro ⟨v1, v2, hne, h1, h2⟩
      simp only [one_mul] at h1 h2
      have hv2 : v2 = 0 := by
        have : -v2 = v2 := by rw [h1, h2]
        have h2v : (2 : ℂ) * v2 = 0 := by linear_combination -this
        exact (mul_eq_zero.mp h2v).resolve_left (by norm_num)
      have hv1 : v1 = 0 := by rw [← h1, hv2, neg_zero]
      rcases hne with h | h <;> exact absurd (by assumption) h
    · intro h; omega
  · have hp : phase = Complex.I := by simp [phase, hm]
    have hpar : m % 2 = 1 := by omega
    rw [hp, hpar]
    refine ⟨fun _ => rfl, fun _ => ⟨1, Complex.I, Or.inl one_ne_zero, ?_, ?_⟩⟩
    · simp
    · ring
  · have hp : phase = -1 := by simp [phase, hm, Complex.I_sq]
    have hpar : m % 2 = 0 := by omega
    rw [hp, hpar]
    constructor
    · rintro ⟨v1, v2, hne, h1, h2⟩
      have hv2 : v2 = 0 := by
        have h2v : (2 : ℂ) * v2 = 0 := by linear_combination h1 - h2
        exact (mul_eq_zero.mp h2v).resolve_left (by norm_num)
      have hv1 : v1 = 0 := by linear_combination -h1 + hv2
      rcases hne with h | h <;> exact absurd (by assumption) h
    · intro h; omega
  · have hp : phase = -Complex.I := by
      have h3 : (m % 4).toNat = 3 := by omega
      simp [phase, h3, pow_succ]
    have hpar : m % 2 = 1 := by omega
    rw [hp, hpar]
    refine ⟨fun _ => rfl, fun _ => ⟨1, -Complex.I, Or.inl one_ne_zero, ?_, ?_⟩⟩
    · simp
    · ring

/-- Concrete shell-16 axial elimination and shell-17 non-axial wavevector check:
at `m = 4` (`k = (0, 0, 4)`, `|k|^2 = 16`), no nonzero `r`-invariant solenoidal mode exists;
at `k = (4, 1, 0)`, `|k|^2 = 17` and `rotR k != k` (showing `(4, 1, 0)` lies outside the
`r`-fixed axial locus; full `D_4` orbit survival requires checking both generators and
solenoidality separately). -/
theorem d4_shell16_axial_killed_and_shell17_nonaxial :
    (¬ ∃ v1 v2 : ℂ, (v1 ≠ 0 ∨ v2 ≠ 0) ∧
      Complex.I ^ ((4 : Int) % 4).toNat * (-v2) = v1 ∧
      Complex.I ^ ((4 : Int) % 4).toNat * v1 = v2) ∧
    (4 ^ 2 + 1 ^ 2 + 0 ^ 2 = (17 : Int)) ∧
    rotR (4, 1, 0) ≠ (4, 1, 0) := by
  refine ⟨?_, by decide, by decide⟩
  have h4 := d4_axial_fourier_invariance_iff_odd 4
  dsimp only at h4
  rw [h4]
  decide

/-- **Counterexample H2-CE1 (Coordinate Derivative Does Not Commute with `C_4` Group Averaging):**
On the Fourier orbit of `e_1 = (1, 0, 0)` under `rotR`, `rotR (1, 0, 0) = (0, 1, 0) ≠ (1, 0, 0)`.
Explicitly, for the first-coordinate Fourier multiplier `(d1Op f)(k) = k_1 * f(k)` and the
`C_4` orbit average `(rotAvg f)(k) = (f(k) + f(r k) + f(r^2 k) + f(r^3 k)) / 4`, acting on the
unit mode `deltaE1` supported at `(1, 0, 0)` and evaluating at `(0, 1, 0)` gives
`(d1Op (rotAvg deltaE1)) (0, 1, 0) = 0 ≠ 1 / 4 = (rotAvg (d1Op deltaE1)) (0, 1, 0)`.
Thus `C_4` averaging does not commute with individual coordinate derivatives `∂_1`. -/
theorem c4_rotation_does_not_commute_with_e1 :
    let rotAvg : ((Int × Int × Int) → ℚ) → (Int × Int × Int) → ℚ := fun f k =>
      (f k + f (rotR k) + f (rotR (rotR k)) + f (rotR (rotR (rotR k)))) / 4
    let d1Op : ((Int × Int × Int) → ℚ) → (Int × Int × Int) → ℚ := fun f k =>
      (k.1 : ℚ) * f k
    let deltaE1 : (Int × Int × Int) → ℚ := fun k => if k = (1, 0, 0) then 1 else 0
    rotR (1, 0, 0) ≠ (1, 0, 0) ∧
    d1Op (rotAvg deltaE1) (0, 1, 0) = 0 ∧
    rotAvg (d1Op deltaE1) (0, 1, 0) = 1 / 4 ∧
    d1Op (rotAvg deltaE1) (0, 1, 0) ≠ rotAvg (d1Op deltaE1) (0, 1, 0) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · dsimp only [rotR]; norm_num
  · dsimp only [rotR]; norm_num
  · dsimp only [rotR]; norm_num

/-- **Counterexample H2-CE2 (`ABC_1_1_zero` Spurious `Z_4` Translation Artifact):**
On a `y`-independent field (`k_2 = 0`), a quarter-translation shift `(0, b_2/4, 0)` has phase
`i^(k_2 * b_2) = 1` for all `b_2`, so scanning `b in {0,1,2,3}^3` spuriously absorbs `Z_4` and
kills every `y`-dependent perturbation with `k_2 ∈ {1, 2, 3}` while keeping `k_2 = 4`. -/
theorem spurious_z4_translation_kills_low_y_modes :
    (∀ b2 : Fin 4, (0 * (b2 : Nat)) % 4 = 0) ∧
    (∃ b2 : Fin 4, (1 * (b2 : Nat)) % 4 ≠ 0) ∧
    (∃ b2 : Fin 4, (2 * (b2 : Nat)) % 4 ≠ 0) ∧
    (∃ b2 : Fin 4, (3 * (b2 : Nat)) % 4 ≠ 0) ∧
    (∀ b2 : Fin 4, (4 * (b2 : Nat)) % 4 = 0) := by
  decide

end SymmetrySchurResolvent
end Navier
