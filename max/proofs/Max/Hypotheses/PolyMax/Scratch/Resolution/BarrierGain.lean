import Max.Hypotheses.PolyMax.Conditioned.Barrier
import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Determinant
import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel
import Mathlib.Analysis.Normed.Module.Normalize

/-! # From the relative determinant to a gain estimate

For the maximum stretching use four times the sum S of unsigned inverse
cubes. The three-dimensional determinant then costs at most 96 S² times
the stretching in any one unit direction. Seven extra bits suffice.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BarrierGain

open Electrostatics Conditioned WeakSite NormedSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

theorem unit {A : Space →L[ℝ] Space} {S : ℝ} (hs : 0 < S)
    (high : ∀ v, ‖A v‖ ≤ 4 * (S * ‖v‖))
    (low : 1 ≤ (2 : ℝ) ^ L * |S⁻¹ ^ 3 * A.det|)
    (u : Space) (hu : ‖u‖ = 1) :
    S ≤ (2 : ℝ) ^ (L + 7) * ‖A u‖ := by
  have le := det_bound (show 0 ≤ 4 * S by positivity) (norm_nonneg (A u))
    (fun v => by rw [mul_assoc]; exact high v) hu le_rfl
  rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hs), inv_pow, inv_mul_eq_div, ← mul_div_assoc,
    le_div_iff₀ (pow_pos hs 3), one_mul] at low
  apply le_of_mul_le_mul_right _ (pow_pos hs 2)
  rw [← pow_succ', pow_add _ L 7]
  change S ^ 3 ≤ _
  have aux := mul_le_mul_of_nonneg_left le (show 0 ≤ (2 : ℝ) ^ L by positivity)
  linarith only [low, aux, show 0 ≤ (2 : ℝ) ^ L * ‖A u‖ * S ^ 2 by positivity]

theorem gain (off : ∀ i, x ≠ p i) (active : ∃ i, q i ≠ 0)
    (low : 1 ≤ (2 : ℝ) ^ L * |(Conditioned.slope p q x)⁻¹ ^ 3 *
      (fderiv ℝ (field p q) x).det|) :
    ∀ v, Conditioned.slope p q x * ‖v‖ ≤ (2 : ℝ) ^ (L + 7) * ‖fderiv ℝ (field p q) x v‖ := by
  have hs := slope_pos active off
  have high (v : Space) :
      ‖fderiv ℝ (field p q) x v‖ ≤ 4 * (Conditioned.slope p q x * ‖v‖) := by
    rw [fderiv_field off]
    exact jacobian_bound q off v
  intro v
  by_cases zero : v = 0
  · simp [zero]
  have gain := unit hs high low (NormedSpace.normalize v) (norm_normalize zero)
  rw [NormedSpace.normalize, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr zero)), inv_mul_eq_div, ← mul_div_assoc] at gain
  exact (le_div_iff₀ (norm_pos_iff.mpr zero)).mp gain

theorem resolved (h : Equilibrium p q x) (active : ∃ i, q i ≠ 0)
    (low : 1 ≤ (2 : ℝ) ^ L * |(Conditioned.slope p q x)⁻¹ ^ 3 *
      (fderiv ℝ (field p q) x).det|) : SlopeResolved p q (L + 7) x := by
  exact ⟨h, gain h.1 active low⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BarrierGain
