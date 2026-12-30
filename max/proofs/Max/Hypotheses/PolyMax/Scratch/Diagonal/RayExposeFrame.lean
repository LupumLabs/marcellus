import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeChord
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayNormal

/-! # A quantitative test near an elliptic critical image

A fixed model Jacobian has a simple kernel e. A model second derivative
K defines a plane by ⟪e,K v e⟫ = 0. Require a positive lower bound on
the projected quadratic form ⟪e,K v v⟫ in a band around this plane.
The model need not be the jet at a critical point of the actual field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeFrame

open Electrostatics RayAdjugate RayNormal Resolution.BranchCuspImplicit
open Resolution.BranchCuspTensor
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

structure Model where
  A : RayAdjugate.End
  K : Bilinear
  e : Space
  b : ℝ
  α : ℝ
  symmetric : ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫
  trace : tr A = 0
  live : 0 < ‖A‖
  unit : ‖e‖ = 1
  kill : A e = 0
  pos : 0 < b
  aperture : 0 < α
  small : 4*α*‖K‖ ≤ b
  form : ∀ v, ‖v‖ = 1 → |⟪e,K v e⟫| ≤ b → 2*b ≤ ⟪e,K v v⟫

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x v a : Space} (M : Model)

theorem gain (unit : ‖a‖ = 1) (positive : 0 ≤ ⟪a,M.e⟫) :
    ‖M.A‖ * ‖a-M.e‖ ≤ 2 * ‖M.A a‖ := by
  have upper := real_inner_le_norm a M.e
  rw [unit,M.unit,one_mul] at upper
  have le : ‖a-M.e‖^2 ≤ 4 * (‖a‖^2 - ⟪a,M.e⟫^2) := by
    rw [norm_sub_sq_real,unit,M.unit]
    nlinarith only [upper,mul_nonneg positive (sub_nonneg.mpr upper)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,RayKernel.law M.symmetric M.trace M.unit M.kill,
    RayKernel.norm_eq M.symmetric M.trace M.unit M.kill]
  exact (mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans_eq (by ring)

def Close (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  2 * ‖J p q x - M.A‖ ≤ M.α * ‖M.A‖ ∧ 2 * ‖H p q x - M.K‖ ≤ M.b

theorem axis (crit : Discriminant.critical p q x) (h : Close M p q x) :
    ∃ a, Axis p q x a ∧ ‖a-M.e‖ ≤ M.α := by
  have control (a) (unit : Axis p q x a) (pos : 0 ≤ ⟪a,M.e⟫) : ‖a-M.e‖ ≤ M.α := by
    apply le_of_mul_le_mul_left _ M.live
    apply (gain M unit.1 pos).trans
    have bound := (M.A - J p q x).le_opNorm a
    rw [_root_.sub_apply,show J p q x a = 0 from unit.2,sub_zero,unit.1,mul_one,
      norm_sub_rev M.A] at bound
    exact (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)).trans
      (h.1.trans_eq (mul_comm ..))
  obtain ⟨e,unit⟩ := exists_axis crit
  rcases le_total 0 ⟪e,M.e⟫ with pos|neg
  · exact ⟨e,unit,control e unit pos⟩
  have flip : Axis p q x (-e) := ⟨(norm_neg _).trans unit.1,by rw [map_neg,unit.2,neg_zero]⟩
  exact ⟨-e,flip,control _ flip (by rw [inner_neg_left]; exact neg_nonneg.mpr neg)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeFrame
