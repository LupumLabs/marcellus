import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveFourier

/-! # Extracting a null moment from real axial field coefficients

The order k potential term contributes k times its size to the
axial field coefficient of order k−1. This factor cancels the growth
in the reciprocal of the extreme Fourier coefficient. The remaining
cost is at most two, independent of the order and number of sources.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveExtract

open Complex Angular HeightAdaptiveOrder HeightAdaptiveFourier Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {k : ℕ} {M : ℝ}

def radial (u : ι → Space) (a : ι → ℝ) (k : ℕ) (e : Space) :=
  ∑ i, a i * poly k ⟪u i,e⟫

def moment (u : ι → Space) (a : ι → ℝ) (k : ℕ) (z : NullDirection) :=
  ∑ i, (a i : ℂ) * (-(z.coord (u i)))^k

def disk (u : ι → Space) (a : ι → ℝ) (k : ℕ) (z : NullDirection) (ζ : ℂ) :=
  ∑ i, (a i : ℂ) * HeightAdaptiveFourier.lift ⟪z.u,u i⟫ ⟪z.v,u i⟫ k ζ

theorem analytic (u : ι → Space) (a : ι → ℝ) (k : ℕ) (z : NullDirection) :
    Differentiable ℂ (disk u a k z) := by
  apply Differentiable.fun_sum
  intro i _
  exact (smooth _ _ _).const_mul _

theorem centre (u : ι → Space) (a : ι → ℝ) (k : ℕ) (z : NullDirection) :
    disk u a k z 0 = (top k : ℂ) * moment u a k z := by
  rw [disk,moment,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [lift_zero,NullDirection.coord_apply,mul_left_comm]

def turn (z : NullDirection) (ζ : ℂ) := ζ.re • z.u + ζ.im • z.v

theorem turn_unit {z : NullDirection} (hz : ‖z.u‖ = 1) {ζ : ℂ} (one : ‖ζ‖ = 1) :
    ‖turn z ζ‖ = 1 := by
  obtain ⟨F,hu,hv⟩ := Frame.through_pair z hz
  have a : ζ.re^2 + ζ.im^2 = 1 := by
    have h := Complex.sq_norm ζ
    rw [one,one_pow,normSq_apply] at h
    linarith only [h]
  rw [turn,← hu,← hv]
  exact (F.rotate _ _ a).nu

theorem circle (u : ι → Space) (a : ι → ℝ) (k : ℕ) (z : NullDirection)
    {ζ : ℂ} (one : ‖ζ‖ = 1) : disk u a k z ζ = ζ^k * (radial u a k (turn z ζ) : ℂ) := by
  rw [disk,radial,ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [lift_circle _ _ k one,ofReal_mul,mul_left_comm (a i:ℂ),real_inner_comm (turn z ζ) (u i),
    turn,inner_add_left,real_inner_smul_left,real_inner_smul_left]

theorem extract {u : ι → Space} {a : ι → ℝ} {z : NullDirection} (hz : ‖z.u‖ = 1)
    (hk : 1 ≤ k) (small : ∀ e, ‖e‖ = 1 → k * |radial u a k e| ≤ M) :
    ‖moment u a k z‖ ≤ 2*M := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast hk
  have h : ‖mean (disk u a k z)‖ ≤ M/k := by
    apply norm_mean_le
    intro ζ one
    rw [circle u a k z one,norm_mul,norm_pow,one,one_pow,one_mul,norm_real,Real.norm_eq_abs,
      le_div_iff₀ pos,mul_comm]
    exact small _ (turn_unit hz one)
  rw [mean_eq (fun w _ => analytic u a k z w),centre,norm_mul,norm_real,
    Real.norm_of_nonneg (positive k).le,le_div_iff₀ pos] at h
  have e : 1 ≤ 2*(k:ℝ)*top k :=
    (price k).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show k+1 ≤ 2*k by omega)) (positive _).le)
  linarith only [h,mul_le_mul_of_nonneg_right e (norm_nonneg (moment u a k z))]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveExtract
