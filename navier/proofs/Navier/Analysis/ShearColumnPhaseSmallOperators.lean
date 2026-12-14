import Navier.Analysis.ShearColumnPhaseExchange

/-!
# Odd modes and the first harmonic

Multiplication by twice the cosine is the sum of the two unit shifts.
Its first two powers on the background have squared norms 72 and 216.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Small

open Complex
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def oddLinear : Sector →ₗ[ℝ] Sector where
  toFun f := ⟨fun j => if j % 2 = 1 then f j else 0, f.property.mono'
    (by intro j; split <;> simp)⟩
  map_add' f g := by apply lp.ext; funext j; simp; split <;> simp
  map_smul' r f := by apply lp.ext; funext j; simp

def oddPart : Sector →L[ℝ] Sector :=
  oddLinear.mkContinuous 1 fun f => by
    rw [one_mul]
    apply lp.norm_mono (by norm_num)
    intro j
    change ‖if j % 2 = 1 then f j else (0 : ℂ)‖ ≤ ‖f j‖
    split <;> simp

theorem odd_apply (f : Sector) (j : ℤ) :
    oddPart f j = if j % 2 = 1 then f j else 0 := rfl

theorem split_norm (f : Sector) : ‖f - oddPart f‖^2 + ‖oddPart f‖^2 = ‖f‖^2 := by
  have h : ⟪f - oddPart f, oddPart f⟫_ℝ = 0 := by
    rw [lp.inner_eq_tsum]
    refine Eq.trans (b := ∑' _ : ℤ, (0:ℝ)) ?_ tsum_zero
    apply tsum_congr
    intro j
    simp only [lp.coeFn_sub, Pi.sub_apply, odd_apply]
    split <;> simp
  have hsq := norm_add_sq_real (f - oddPart f) (oddPart f)
  simpa only [h, sub_add_cancel, mul_zero, add_zero] using hsq.symm

theorem odd_background : oddPart background = 0 := by
  apply lp.ext
  funext j
  by_cases h : j = 0 <;> simp [odd_apply, background, h]

private def shift (k : ℤ) : Sector →ₗ[ℝ] Sector where
  toFun f := ⟨fun j => f (j+k), by
    have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp f.property
    exact (memℓp_gen_iff (by norm_num)).mpr
      (h.comp_injective (i := fun j => j+k) (fun _ _ h => by dsimp at h; omega))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_norm (k : ℤ) (f : Sector) : ‖shift k f‖ = ‖f‖ := by
  have e := ((Equiv.addRight k).hasSum_iff.mpr (lp.hasSum_inner (𝕜 := ℝ) f f)).unique
    (lp.hasSum_inner (𝕜 := ℝ) (shift k f) (shift k f))
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e
  exact le_antisymm (le_of_sq_le_sq e.ge (norm_nonneg _)) (le_of_sq_le_sq e.le (norm_nonneg _))

def cosine : Sector →L[ℝ] Sector :=
  (shift (-1) + shift 1).mkContinuous 2 fun f => by
    rw [LinearMap.add_apply, two_mul]
    simpa only [shift_norm] using norm_add_le (shift (-1) f) (shift 1 f)

theorem cosine_apply (f : Sector) (j : ℤ) : cosine f j = f (j-1) + f (j+1) := rfl

def difference (f : Sector) := shift (-1) f - shift 1 f

theorem difference_apply (f : Sector) (j : ℤ) : difference f j = f (j-1) - f (j+1) := rfl

theorem shifted_mass (f : Sector) : ‖cosine f‖^2 + ‖difference f‖^2 = 4 * ‖f‖^2 := by
  have h := parallelogram_law_with_norm ℝ (shift (-1) f) (shift 1 f)
  rw [shift_norm, shift_norm] at h
  exact h.trans (by ring)

theorem bg_norm : ‖background‖ = 6 := by
  rw [background, lp.norm_single (by norm_num)]
  norm_num [norm_mul]

private theorem adjoint (f g : Sector) : ⟪cosine f, g⟫_ℝ = ⟪f, cosine g⟫_ℝ := by
  have swap (k : ℤ) : ⟪shift k f, g⟫_ℝ = ⟪f, shift (-k) g⟫_ℝ := by
    have h := (Equiv.addRight k).hasSum_iff.mpr (lp.hasSum_inner (𝕜 := ℝ) f (shift (-k) g))
    apply (lp.hasSum_inner (𝕜 := ℝ) (shift k f) g).unique
    refine h.congr_fun fun j => ?_
    change ⟪f (j+k),g j⟫_ℝ = ⟪f (j+k),g (j+k + -k)⟫_ℝ
    rw [add_neg_cancel_right]
  change ⟪shift (-1) f + shift 1 f,g⟫_ℝ = ⟪f,shift (-1) g + shift 1 g⟫_ℝ
  rw [inner_add_left, inner_add_right, swap, swap, neg_neg, add_comm]

theorem cosine_bg_sq : ‖cosine background‖^2 = 72 := by
  rw [← real_inner_self_eq_norm_sq, adjoint, real_inner_comm, background,
    lp.inner_single_right, cosine_apply, cosine_apply, cosine_apply]
  norm_num [Pi.single_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply]

theorem cosine_bg_norm : ‖cosine background‖ ≤ 8.49 :=
  le_of_sq_le_sq (by rw [cosine_bg_sq]; norm_num) (by norm_num)

private theorem twice_bg_sq : ‖cosine (cosine background)‖^2 = 216 := by
  rw [← real_inner_self_eq_norm_sq]
  rw [← adjoint, ← adjoint, background, lp.inner_single_right]
  norm_num [cosine_apply, Pi.single_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply]

def allowance (f : Sector) := 0.248 + 0.186*‖f‖^2 + 1.362*‖f - oddPart f‖

theorem allowance_nonneg (f : Sector) : 0 ≤ allowance f := by unfold allowance; positivity

theorem launch (f : Sector) :
    1.415 * ‖f + background‖ ≤ 8.49 + allowance f ∧
    ‖cosine (f + background)‖ ≤ 8.49 + allowance f := by
  have h : ⟪oddPart f, background⟫_ℝ = 0 := by
    simp [background, lp.inner_single_right, odd_apply]
  have e : ⟪oddPart f, cosine (cosine background)⟫_ℝ = 0 := by
    rw [← adjoint, ← adjoint, background, lp.inner_single_right]
    norm_num [cosine_apply, odd_apply]
  have in1 := real_inner_le_norm (f - oddPart f) background
  have in2 := real_inner_le_norm (f - oddPart f) (cosine (cosine background))
  rw [inner_sub_left, h, bg_norm] at in1
  rw [inner_sub_left, e] at in2
  have bd := in2.trans (mul_le_mul_of_nonneg_left
    (show ‖cosine (cosine background)‖ ≤ 14.7 by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [twice_bg_sq]
      norm_num) (norm_nonneg _))
  have base := allowance_nonneg f
  have tangent := sq_nonneg (8.49 + allowance f - 10.8)
  unfold allowance at tangent
  constructor <;> apply le_of_sq_le_sq _ (by positivity)
  · rw [mul_pow, norm_add_sq_real, bg_norm]
    unfold allowance
    linarith only [tangent, in1, sq_nonneg ‖f‖, norm_nonneg (f-oddPart f)]
  rw [map_add, norm_add_sq_real, cosine_bg_sq, adjoint]
  unfold allowance
  linarith only [tangent, bd, shifted_mass f, sq_nonneg ‖difference f‖,
    sq_nonneg ‖f‖, norm_nonneg (f-oddPart f)]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Small
