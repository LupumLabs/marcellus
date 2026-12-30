import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchRadial
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchTaylor

/-! # One axial moment at the centre certifies the entire fold test

An axial second derivative of the field of relative size 2^−W pays for
the aperture d = W+11. The factor 1024 in the mixed-moment variation
uses at most half the available lower bound. Integrating the residual
half along the chord leaves a fourth as the quadratic coefficient.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCurvature

open Electrostatics Conditioned NormedSpace SplitScale BranchCone BranchMoment BranchAngle

set_option autoImplicit false
noncomputable section

variable {n L W : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y e v w : Space}

theorem homogeneity (p : Fin n → Space) (q : Fin n → ℝ) (x v w : Space) :
    moment p q x v w = moment p q x (normalize v) (normalize w) * (‖w‖ * ‖v‖^2) := by
  have hom (a b : ℝ) (ha : 0 ≤ a) (u z : Space) :
      moment p q x (a • u) (b • z) = moment p q x u z * (b * a^2) := by
    rw [moment,moment,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [angular,angular,real_inner_smul_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    ring
  exact (congrArg₂ (moment p q x) (norm_smul_normalize v).symm
    (norm_smul_normalize w).symm).trans (hom _ _ (norm_nonneg _) _ _)

private theorem half (W : ℕ) : (2:ℝ)^W * (1024 * width (W+11)) = 1/2 := by
  rw [width,pow_add]
  field_simp
  ring

variable [NeZero n]

/-- Guaranteed quadratic coefficient in the mixed remainder estimate. -/
def coefficient (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (W : ℕ) :=
  slope p q x / ((2:ℝ)^(W+2) * gap p x)

theorem uniform (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1)
    (big : slope p q x ≤ (2:ℝ)^W * (gap p x * moment p q x e e))
    (hy : dist x y ≤ reach p x (L+(W+11)))
    (hv : Forward e (W+11) v) (hw : Forward e (W+11) w) :
    2 * coefficient p q x W ≤ moment p q y (normalize v) (normalize w) := by
  have err := BranchRadial.variation (q := q) off hy unit hv hw
  have g := gap_pos off
  have e1 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (neg_le_abs _) g.le).trans err)
    (by positivity : (0:ℝ) ≤ 2^W)
  rw [mul_left_comm ((2:ℝ)^W) (slope p q x),half] at e1
  rw [coefficient,← mul_div_assoc,div_le_iff₀ (by positivity),pow_add]
  linarith only [e1,big]

/-- The single physical axial inequality suffices for all mixed chords. -/
theorem fold (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1)
    (big : slope p q x ≤ (2:ℝ)^W * (gap p x * moment p q x e e)) (L : ℕ) :
    BranchFold.Fold p q x e L (W+11) (coefficient p q x W) := by
  apply BranchTaylor.fold off
  intro y hy u v hu hv
  have le := uniform off unit big hy hu hv
  rw [homogeneity p q y u v]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right le (by positivity : (0:ℝ) ≤ ‖v‖ * ‖u‖^2))

theorem budget (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (L W : ℕ) :
    slope p q x = (2:ℝ)^(L+2*W+31) * (coefficient p q x W * reach p x (L+(W+11))) := by
  have g := gap_pos off
  rw [coefficient,reach,show L+2*W+31 = (W+2)+(L+(W+11))+18 by omega,
    pow_add _ _ 18,pow_add _ (W+2)]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCurvature
