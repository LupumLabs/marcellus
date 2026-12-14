import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Joint error of two complex lift columns, including singular slack. -/

namespace Mhd.HallReversal

open scoped InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Entrywise upper enclosure in a common scale. Its provenance is external. -/
structure GramEnclosure (D : EuclideanSpace ℂ (Fin 2) →L[ℂ] X)
    (s p q r i : ℝ) : Prop where
  visible : s * ‖D !₂[1, 0]‖ ^ 2 ≤ p
  companion : s * ‖D !₂[0, 1]‖ ^ 2 ≤ q
  cross_re : |s * (⟪D !₂[1, 0], D !₂[0, 1]⟫_ℂ).re| ≤ r
  cross_im : |s * (⟪D !₂[1, 0], D !₂[0, 1]⟫_ℂ).im| ≤ i

private theorem mixed_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (u v : ℝ) :
    2 * c * u * v ≤ a * u ^ 2 + b * v ^ 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (2 * u * v)),
    sq_nonneg (a * u ^ 2 - b * v ^ 2)]

/-- The determinant test needs no division by either diagonal slack. -/
theorem GramEnclosure.bound {D : EuclideanSpace ℂ (Fin 2) →L[ℂ] X}
    {s p q r i l : ℝ} (e : GramEnclosure D s p q r i)
    (hs : 0 < s) (hp : p ≤ l) (hq : q ≤ l)
    (hdet : r ^ 2 + i ^ 2 ≤ (l - p) * (l - q))
    (z : EuclideanSpace ℂ (Fin 2)) : ‖D z‖ ≤ Real.sqrt (l / s) * ‖z‖ := by
  let x := D !₂[1, 0]
  let y := D !₂[0, 1]
  have hl := (show 0 ≤ s * ‖x‖ ^ 2 by positivity).trans (e.visible.trans hp)
  have cross : (s * ‖⟪x, y⟫_ℂ‖) ^ 2 ≤ (l - p) * (l - q) := by
    apply le_trans _ hdet
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    have real := pow_le_pow_left₀ (abs_nonneg _) e.cross_re 2
    have imag := pow_le_pow_left₀ (abs_nonneg _) e.cross_im 2
    rw [sq_abs] at real imag
    dsimp [x, y]
    linarith only [real, imag]
  have m := mixed_le (sub_nonneg.mpr hp) (sub_nonneg.mpr hq) cross ‖z 0‖ ‖z 1‖
  have re := Complex.re_le_norm ⟪z 0 • x, z 1 • y⟫_ℂ
  conv_rhs at re => rw [inner_smul_left, inner_smul_right, norm_mul, Complex.norm_conj, norm_mul]
  have split : D z = z 0 • x + z 1 • y := by
    unfold x y
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext j
    fin_cases j <;> simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [split, norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, mul_pow (Real.sqrt _),
    Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith! only [m, mul_le_mul_of_nonneg_left re hs.le,
    mul_le_mul_of_nonneg_right e.visible (sq_nonneg ‖z 0‖),
    mul_le_mul_of_nonneg_right e.companion (sq_nonneg ‖z 1‖)]

/-- Real probes of the columns 1 and i miss the coherent complex input (1, −i). -/
theorem imaginary_alignment :
    (∀ a b : ℝ, ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2) ∧
    ‖(1 : ℂ) + (-Complex.I) * Complex.I‖ ^ 2 = 2 * (‖(1 : ℂ)‖ ^ 2 + ‖-Complex.I‖ ^ 2) := by
  constructor
  · intro a b
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  · simp [neg_mul, Complex.I_mul_I]
    norm_num [Complex.sq_norm, Complex.normSq_apply]

end Mhd.HallReversal
