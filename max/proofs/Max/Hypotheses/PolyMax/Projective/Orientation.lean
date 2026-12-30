import Max.Hypotheses.PolyMax.Projective.Smooth
import Max.Hypotheses.PolyMax.Projective.Diagonal

/-! # Orientation of all regular unrestricted moment solutions -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n b : ℕ} {d c : Fin n → ℝ} {r : Fin b → ℝ} {y : Fin b → ℂ}

theorem jacobian (hn : NoPole d y) (root : system d c r y = 0) :
    fderiv ℝ (system d c r) y =
      (diagonal (slope d (weights d c r y) y)).comp (along r y 1) := by
  ext v i : 2
  rw [jacobian_apply hn root,ContinuousLinearMap.comp_apply,diagonal_apply,
    along_apply,one_smul]

theorem jacobian_det (hn : NoPole d y) (root : system d c r y = 0) :
    (fderiv ℝ (system d c r) y).det =
      (∏ i, ‖slope d (weights d c r y) y i‖^2) * (along r y 1).det := by
  rw [jacobian hn root,det_comp,diagonal_det]

/-- Repetitions and conjugate pairs do not change the orientation.
Only a vanishing frozen slope can destroy regularity. -/
theorem det_positive_iff (pos : ∀ i, 0 ≤ r i) (hn : NoPole d y)
    (root : system d c r y = 0) :
    0 < (fderiv ℝ (system d c r) y).det ↔ ∀ i, slope d (weights d c r y) y i ≠ 0 := by
  rw [jacobian_det hn root]
  constructor
  · intro h i zero
    rw [prod_eq_zero (mem_univ i) (by rw [zero]; norm_num),zero_mul] at h
    exact (lt_irrefl _ h)
  intro active
  exact mul_pos (prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (active i)) _)
    (along_positive pos y)

theorem det_nonneg (pos : ∀ i, 0 ≤ r i) (hn : NoPole d y)
    (root : system d c r y = 0) : 0 ≤ (fderiv ℝ (system d c r) y).det := by
  rw [jacobian_det hn root]
  exact mul_nonneg (prod_nonneg fun _ _ => sq_nonneg _) (along_positive pos y).le

end
end Max.Hypotheses.PolyMax.Projective
