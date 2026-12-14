import Navier.Stokes3Analytic.LongWaveSign.Certificate
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Abel

/-! Pass the report's Euclidean operator norm budget to the entrywise sign gate. -/

namespace Navier.Stokes3Analytic.LongWaveSign

open scoped Matrix.Norms.L2Operator

theorem abs_entry_le_opNorm (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    |A i j| ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 j 1
  let y := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A e
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hy : y i = A i j := by simp [y, e]
  calc
    |A i j| = ‖y i‖ := by rw [hy, Real.norm_eq_abs]
    _ ≤ ‖y‖ := PiLp.norm_apply_le y i
    _ ≤ ‖A‖ := by
      simpa only [y, he, mul_one, Matrix.l2_opNorm_toEuclideanCLM] using
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A).le_opNorm e

namespace RationalInterval

/-- Expand both endpoints by a nonnegative rational error allowance. -/
def pad (I : RationalInterval) (δ : ℚ) (hδ : 0 ≤ δ) : RationalInterval :=
  ⟨I.lower - δ, I.upper + δ, by linarith [I.ordered]⟩

theorem contains_pad {I : RationalInterval} {x y : ℝ} {δ : ℚ}
    (hδ : 0 ≤ δ) (hx : I.Contains x) (he : |y - x| ≤ (δ : ℝ)) :
    (I.pad δ hδ).Contains y := by
  obtain ⟨hl, hu⟩ := abs_le.mp he
  simp only [pad, Contains, Rat.cast_sub, Rat.cast_add]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end RationalInterval

namespace EntryBox

def pad (B : EntryBox) (δ : ℚ) (hδ : 0 ≤ δ) : EntryBox :=
  ⟨B.a00.pad δ hδ, B.a01.pad δ hδ, B.a10.pad δ hδ, B.a11.pad δ hδ⟩

theorem contains_pad_of_opNorm_le {B : EntryBox} {A J : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℚ}
    (hδ : 0 ≤ δ) (hA : B.Contains A) (he : ‖J - A‖ ≤ (δ : ℝ)) :
    (B.pad δ hδ).Contains J := by
  have hj (i j : Fin 2) : |J i j - A i j| ≤ (δ : ℝ) :=
    (abs_entry_le_opNorm (J - A) i j).trans he
  exact ⟨RationalInterval.contains_pad hδ hA.1 (hj 0 0),
    RationalInterval.contains_pad hδ hA.2.1 (hj 0 1),
    RationalInterval.contains_pad hδ hA.2.2.1 (hj 1 0),
    RationalInterval.contains_pad hδ hA.2.2.2 (hj 1 1)⟩

end EntryBox

/-- The exact diffusion obtained from the finite-wavevector slow generator. -/
noncomputable def normalizedDiffusion (τ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (-(τ ^ 2))⁻¹ • M

theorem generator_eq_smul_normalizedDiffusion (M : Matrix (Fin 2) (Fin 2) ℝ) {τ : ℝ}
    (hτ : τ ≠ 0) : M = (-(τ ^ 2)) • normalizedDiffusion τ M := by
  rw [normalizedDiffusion, smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr (pow_ne_zero _ hτ)), one_smul]

/-- Dividing the fourth-order generator remainder by the diffusive scale costs `C_R * τ ^ 2`. -/
theorem opNorm_normalizedDiffusion_sub_le {D Dhat M R : Matrix (Fin 2) (Fin 2) ℝ}
    {τ ε_D C_R : ℝ} (hτ : τ ≠ 0) (hM : M = (-(τ ^ 2)) • D + R)
    (hD : ‖D - Dhat‖ ≤ ε_D) (hR : ‖R‖ ≤ C_R * |τ| ^ 4) :
    ‖normalizedDiffusion τ M - Dhat‖ ≤ ε_D + C_R * τ ^ 2 := by
  have hτ₂ : τ ^ 2 ≠ 0 := pow_ne_zero _ hτ
  let k : ℝ := -(τ ^ 2)
  have hk : k ≠ 0 := neg_ne_zero.mpr hτ₂
  have hnorm : normalizedDiffusion τ M = D + k⁻¹ • R := by
    rw [normalizedDiffusion, hM, smul_add, smul_smul, inv_mul_cancel₀ hk, one_smul]
  have hpow : |τ| ^ 4 = (τ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs]
  have hR' : ‖k⁻¹ • R‖ ≤ C_R * τ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, show |k| = τ ^ 2 by simp [k]]
    calc
      (τ ^ 2)⁻¹ * ‖R‖ ≤ (τ ^ 2)⁻¹ * (C_R * |τ| ^ 4) :=
        mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr (sq_nonneg τ))
      _ = (τ ^ 2)⁻¹ * (τ ^ 2) * (C_R * τ ^ 2) := by rw [hpow]; ring
      _ = C_R * τ ^ 2 := by rw [inv_mul_cancel₀ hτ₂, one_mul]
  calc
    ‖normalizedDiffusion τ M - Dhat‖ = ‖(D - Dhat) + k⁻¹ • R‖ := by rw [hnorm]; congr 1; abel
    _ ≤ ‖D - Dhat‖ + ‖k⁻¹ • R‖ := norm_add_le _ _
    _ ≤ ε_D + C_R * τ ^ 2 := add_le_add hD hR'

/-- Pad the box for the shifted candidate by a rational upper bound on the total error.
Use shift `-c` for the decay rate and `d` for the growth rate. -/
theorem EntryBox.contains_pad_normalized_shift
    {B : EntryBox} {D Dhat M R : Matrix (Fin 2) (Fin 2) ℝ} {τ ε_D C_R shift : ℝ} {δ : ℚ}
    (hδ : 0 ≤ δ) (hτ : τ ≠ 0) (hM : M = (-(τ ^ 2)) • D + R)
    (hD : ‖D - Dhat‖ ≤ ε_D) (hR : ‖R‖ ≤ C_R * |τ| ^ 4)
    (hB : B.Contains (Dhat + shift • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (hbudget : ε_D + C_R * τ ^ 2 ≤ (δ : ℝ)) :
    (B.pad δ hδ).Contains (normalizedDiffusion τ M + shift • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  apply contains_pad_of_opNorm_le hδ hB
  rw [add_sub_add_right_eq_sub]
  exact (opNorm_normalizedDiffusion_sub_le hτ hM hD hR).trans hbudget

end Navier.Stokes3Analytic.LongWaveSign
