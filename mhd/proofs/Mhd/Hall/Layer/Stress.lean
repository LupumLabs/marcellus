import Mhd.Hall.HallCurrentStress
import Mhd.Hall.Layer.Stencil

/-!
# Full directional stress bound from line data

Only the normal differences of the two transverse current components can
be nonzero. Each row contributes one off-diagonal term and one smoothing term.
The displacement in the resulting coercivity bound need not be layered.
-/

namespace Mhd.HallLayer

open HallAdjoint.Periodic (cartesian)
open NativeHallGuide HallMidpoint HallCurrentStress HallGuideStress HallGuideFormBound

noncomputable section

variable {n ny nz : ℕ} {m : Grid (Site n ny nz)}

private def row (s : ℝ) : Fin 3 → ℝ := ![s, 0, 0]

private theorem first_row (hw : m.wraps = cartesian n ny nz) (v : Fin n → ℝ)
    {S : ℝ} (hS : 0 ≤ S) (hv : ∀ i, |v (finRotate n i) - v i| ≤ S) :
    FirstDifferenceBound m (fun p ↦ v p.1 / (2 * m.spacing.1)) (row (S / (2 * m.spacing.1 ^ 2))) := by
  refine ⟨fun i ↦ ?_, fun j p ↦ ?_⟩
  · fin_cases i <;> simp [row]
    positivity
  fin_cases j
  · change |m.spacing.1⁻¹ *
        (v (m.wraps.x p).1 / (2 * m.spacing.1) - v p.1 / (2 * m.spacing.1))| ≤
      S / (2 * m.spacing.1 ^ 2)
    have hpos : 0 < 2 * m.spacing.1 ^ 2 := mul_pos (by norm_num) (pow_pos m.spacing_pos.1 _)
    rw [show (m.wraps.x p).1 = finRotate n p.1 by rw [hw]; rfl,
      ← sub_div, inv_mul_eq_div, div_div, mul_assoc, ← sq, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hv p.1) hpos.le
  · simp [axisWrap, hw, cartesian, row]
  · simp [axisWrap, hw, cartesian, row]

private def bounds (dx A B : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![row 0, row (B / (2 * dx ^ 2)), row (A / (2 * dx ^ 2))]

private theorem current_bound (hw : m.wraps = cartesian n ny nz)
    {k y z : Fin n → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hy : ∀ i, |jump k y i| ≤ A) (hz : ∀ i, |jump k z i| ≤ B) :
    CurrentDifferenceBound m (material ny nz k) (field ny nz y z) (bounds m.spacing.1 A B) := by
  intro i
  unfold currentWeight
  rw [gathered_current_field hw]
  fin_cases i
  · refine ⟨fun j ↦ ?_, fun j p ↦ ?_⟩
    · fin_cases j <;> simp [bounds, row]
    · fin_cases j <;> simp [bounds, row, coordinate]
  · have hn (i : Fin n) : |-flux k z (finRotate n i) - -flux k z i| ≤ B := by
      rw [neg_sub_neg, abs_sub_comm]
      exact hz i
    simpa [coordinate, bounds, material, flux, mul_div_assoc, mul_neg, neg_div] using
      first_row hw (fun i ↦ -flux k z i) hB hn
  · simpa [coordinate, bounds, material, flux, mul_div_assoc] using
      first_row hw (flux k y) hA hy

private theorem row_cap {s aspect : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ aspect)
    {i : Fin 3} (hi : i ≠ 0) (hd : m.spacing.1 ≤ aspect * axisSpacing m i) :
    directionCap m (row s) i ≤ (1 + aspect / 2) * s := by
  have hzero : row s i = 0 := by fin_cases i <;> simp_all [row]
  have hsum : ∑ j ∈ Finset.univ.erase i, row s j ^ 2 = s ^ 2 := by
    have ht := Finset.sum_erase_add Finset.univ (fun j ↦ row s j ^ 2) (Finset.mem_univ i)
    rw [hzero, zero_pow (by decide : 2 ≠ 0), add_zero, Fin.sum_univ_three] at ht
    exact ht.trans (by simp [row])
  have hwidth : maxTransverseWidth m (row s) / axisSpacing m i ≤ aspect / 2 * s := by
    apply (div_le_iff₀ (axisSpacing_pos m i)).mpr
    have hside : m.spacing.1 * s / 2 ≤ aspect / 2 * s * axisSpacing m i := by
      linarith only [mul_le_mul_of_nonneg_right hd hs]
    have hpos : 0 ≤ aspect / 2 * s * axisSpacing m i :=
      mul_nonneg (by positivity) (axisSpacing_pos m i).le
    simp [maxTransverseWidth, transverseWidth, row, show axisSpacing m 0 = m.spacing.1 by rfl]
    exact ⟨hpos, hside⟩
  unfold directionCap diagonalCap
  rw [hzero, hsum, Real.sqrt_sq hs]
  linarith only [hwidth]

private theorem stress_cap {A B aspect : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ aspect)
    (hxy : m.spacing.1 ≤ aspect * m.spacing.2.1)
    (hxz : m.spacing.1 ≤ aspect * m.spacing.2.2) :
    currentStressCap m (bounds m.spacing.1 A B) ≤
      (1 + aspect / 2) * (A + B) / (2 * m.spacing.1 ^ 2) := by
  have hzero : directionCap m (row 0) 0 = 0 := by
    simp [directionCap, diagonalCap, maxTransverseWidth, transverseWidth, row, Fin.sum_univ_three]
  rw [currentStressCap, Fin.sum_univ_three]
  change directionCap m (row 0) 0 + directionCap m (row (B / (2 * m.spacing.1 ^ 2))) 1 +
    directionCap m (row (A / (2 * m.spacing.1 ^ 2))) 2 ≤ _
  rw [hzero, zero_add]
  refine (add_le_add (row_cap (by positivity) ha (by decide) hxy)
    (row_cap (by positivity) ha (by decide) hxz)).trans_eq ?_
  ring

/-- Jump bounds on the actual center give a margin against every exact curl. -/
theorem directionalCoercive_field (hw : m.wraps = cartesian n ny nz)
    {k y z : Fin n → ℝ} {A B aspect : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hy : ∀ i, |jump k y i| ≤ A) (hz : ∀ i, |jump k z i| ≤ B)
    (ha : 0 ≤ aspect) (hxy : m.spacing.1 ≤ aspect * m.spacing.2.1)
    (hxz : m.spacing.1 ≤ aspect * m.spacing.2.2) (h : ℝ) :
    DirectionalCoercive m (material ny nz k) h (field ny nz y z)
      (1 - |h| / (8 * m.spacing.1 ^ 2) * (1 + aspect / 2) * (A + B)) := by
  refine directionalCoercive_of_loss (current_bound hw hA hB hy hz) ?_ le_rfl
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (stress_cap hA hB ha hxy hxz) (abs_nonneg h)) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  ring

end

end Mhd.HallLayer
