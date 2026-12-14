import Navier.Analysis.ShearColumnPhaseSmallOperators

/-!
# Energy after removing the vertical heat decay

The second harmonic and drift preserve parity. On odd modes only
the first harmonic transfers energy from the even modes. A second
energy estimate controls multiplication by twice the cosine.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Small

open Set Complex
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {a b c d s T : ℝ} {f : ℝ → Sector} {y w : Sector}

def total (f : ℝ → Sector) (s : ℝ) := Real.exp s • (f s + background)

def Rows (a b c d s : ℝ) (y w : Sector) :=
  ∀ j : ℤ, w j = -((j : ℝ)^2) • y j - advection a b c d s y j +
    Real.exp s • background j

theorem total_cont (flow : Evolution a b c d T f) :
    ContinuousOn (total f) (Icc 0 T) :=
  Real.continuous_exp.continuousOn.smul (flow.state.add continuousOn_const)

theorem total_row (flow : Evolution a b c d T f) (hs : s ∈ Ioo 0 T) :
    ∃ w, HasDerivAt (total f) w s ∧ Rows a b c d s (total f s) w := by
  obtain ⟨w,hw,row⟩ := flow.row s hs
  refine ⟨_, (Real.hasDerivAt_exp s).smul (hw.add_const background), fun j => ?_⟩
  have bg : (j : ℂ)^2 * background j = 0 := by
    by_cases hj : j = 0 <;> simp [background, hj]
  simp only [total, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    row, ← background_row, advection, Complex.real_smul]
  push_cast
  linear_combination (Complex.exp s : ℂ) * bg

theorem Rows.work (row : Rows a b c d s y w) :
    ⟪y,w⟫_ℝ ≤ ‖y‖ * (6*Real.exp s) := by
  have h := (lp.hasSum_inner (𝕜 := ℝ) y w).add (advection_sum y a b c d s)
  have e := (lp.hasSum_inner (𝕜 := ℝ) y background).mul_left (Real.exp s)
  have le := hasSum_mono h e (by
    intro j
    simp only [row j, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    linarith only [sq_nonneg ((j:ℝ) * ‖y j‖)])
  have b := real_inner_le_norm y background
  rw [bg_norm] at b
  linarith only [le, mul_le_mul_of_nonneg_left b (Real.exp_pos s).le]

private theorem commute (a b c d s : ℝ) (y : Sector) (j : ℤ) :
    advection a b c d s (cosine y) j =
      advection a b c d s y (j-1) + advection a b c d s y (j+1) := by
  simp only [advection, cosine_apply, show j-1+1=j by omega, show j+1-1=j by omega,
    show j-2-1=j-1-2 by omega, show j-2+1=j+1-2 by omega,
    show j+2-1=j-1+2 by omega, show j+2+1=j+1+2 by omega]
  ring

private theorem Rows.shifted (row : Rows a b c d s y w) (j : ℤ) :
    cosine w j + advection a b c d s (cosine y) j =
      -((j:ℝ)^2 + 1) • cosine y j + (2*(j:ℝ)) • difference y j +
        Real.exp s • cosine background j := by
  rw [commute]
  simp only [cosine_apply, difference_apply, row (j-1), row (j+1), Complex.real_smul]
  push_cast
  ring

theorem Rows.cosine_work (row : Rows a b c d s y w) :
    ⟪cosine y,cosine w⟫_ℝ ≤ 4*‖y‖^2 - 2*‖cosine y‖^2 + ‖cosine y‖ * (8.49*Real.exp s) := by
  have h := (lp.hasSum_inner (𝕜 := ℝ) (cosine y) (cosine w)).add
    (advection_sum (cosine y) a b c d s)
  have e := ((lp.hasSum_inner (𝕜 := ℝ) (difference y) (difference y)).sub
    (lp.hasSum_inner (𝕜 := ℝ) (cosine y) (cosine y))).add
      ((lp.hasSum_inner (𝕜 := ℝ) (cosine y) (cosine background)).mul_left (Real.exp s))
  have le := hasSum_mono h e (by
    intro j
    dsimp only
    have sq := sq_nonneg ‖(j:ℝ) • cosine y j - difference y j‖
    rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at sq
    rw [← inner_add_right, row.shifted]
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith only [sq])
  simp only [real_inner_self_eq_norm_sq] at le
  have bound := (real_inner_le_norm (cosine y) (cosine background)).trans
    (mul_le_mul_of_nonneg_left cosine_bg_norm (norm_nonneg _))
  linarith only [le, shifted_mass y, mul_le_mul_of_nonneg_left bound (Real.exp_pos s).le]

private theorem Rows.odd (row : Rows a b c d s y w) (j : ℤ) (hj : j % 2 = 1) :
    oddPart w j + advection 0 b c d s (oddPart y) j =
      -((j:ℝ)^2) • oddPart y j + (I * ↑(a * Real.exp (-s))) * cosine y j := by
  have h0 : j ≠ 0 := by omega
  have bg : background j = 0 := by simp [background, h0]
  simp only [odd_apply, if_pos hj, row j, advection, bg, smul_zero, add_zero,
    if_pos (show (j-2)%2=1 by omega), if_pos (show (j+2)%2=1 by omega), cosine_apply,
    zero_mul, ofReal_zero]
  ring

theorem Rows.odd_work (row : Rows a b c d s y w) :
    ⟪oddPart y,oddPart w⟫_ℝ ≤ -‖oddPart y‖^2 +
      ‖oddPart y‖ * (|a| * Real.exp (-s) * ‖cosine y‖) := by
  let z := I * ↑(a * Real.exp (-s))
  have h := (lp.hasSum_inner (𝕜 := ℝ) (oddPart y) (oddPart w)).add
    (advection_sum (oddPart y) 0 b c d s)
  have e := (lp.hasSum_inner (𝕜 := ℝ) (oddPart y) (z • cosine y)).sub
    (lp.hasSum_inner (𝕜 := ℝ) (oddPart y) (oddPart y))
  have le := hasSum_mono h e (by
    intro j
    dsimp only
    by_cases hj : j % 2 = 1
    · have gap : 1 ≤ (j:ℝ)^2 := by
        have : (1:ℤ) ≤ j^2 := by
          rcases show j ≤ -1 ∨ 1 ≤ j by omega with h|h <;> nlinarith
        exact_mod_cast this
      rw [← inner_add_right, row.odd j hj]
      simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, z]
      linarith only [mul_le_mul_of_nonneg_right gap (sq_nonneg ‖oddPart y j‖)]
    simp only [odd_apply, if_neg hj, inner_zero_left, add_zero, sub_zero, le_refl])
  have bound := real_inner_le_norm (oddPart y) (z • cosine y)
  rw [norm_smul, show ‖z‖ = |a| * Real.exp (-s) by
    simp only [z, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]] at bound
  rw [real_inner_self_eq_norm_sq] at le
  linarith only [bound, le]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Small
