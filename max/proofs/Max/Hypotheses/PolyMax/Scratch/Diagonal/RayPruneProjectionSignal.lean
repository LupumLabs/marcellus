import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCensus
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionBudget
import Max.Hypotheses.PolyMax.Resolution.BranchChartPlane

/-! # A necessary axial signal for an actual loss

At full gain G and transverse gain L, an uncertified sender of
size at most gap times slope divided by 2^(G+L+20) must have
axial projection larger than a quarter of the reach times the
axial derivative. This compares the signed physical change with
the same original Jacobian used for continuation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionSignal

open Electrostatics Conditioned Resolution.SplitScale Resolution.BranchCone
open Resolution.BranchEigen JointWeakDeleteSignal JointWeakDeleteMerge
open JointWeakDeleteCensus RayPruneProjectionAtom
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L G : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e u : Space} {i j : Fin n}

def Small (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j i : Fin n) (G L : ℕ) :=
  2^(G+L+20) * signal p q i j x ≤ gap p x * slope p q x

omit [NeZero n] in
theorem projection (off : ∀ i, x ≠ p i) (ax : Axis p q x e)
    (eq : fderiv ℝ (field p q) x u = RaySignedPair.change (q i) x (p j) (p i)) :
    |delta p q x e j i| = |⟪e,u⟫| * ‖fderiv ℝ (field p q) x e‖ := by
  rw [← RayPruneProjectionAtom.change,value,← eq,real_inner_comm,
    ← symmetric_fderiv_field off q,real_inner_comm,RayPruneProjectionBudget.eigen ax,
    real_inner_comm]

theorem transverse (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (ax : Axis p q x e) (tr : Transverse p q x e L)
    (eq : fderiv ℝ (field p q) x u = RaySignedPair.change (q i) x (p j) (p i))
    (small : Small p q x j i G L) : 4 * ‖perp e u‖ ≤ reach p x G := by
  obtain ⟨B,ok⟩ := Resolution.BranchChartPlane.exists_inverse active off ax tr
  have le := ok.bound (fderiv ℝ (field p q) x u)
  rw [ok.left,eq] at le
  change slope p q x * ‖perp e u‖ ≤ 2^L * signal p q i j x at le
  rw [reach,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (slope_pos active off)
  unfold Small at small
  rw [pow_add,pow_add] at small
  linarith only [small,mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2^G)]

theorem necessary (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x)
    (gain : Gain p q x G) (ax : Axis p q x e) (tr : Transverse p q x e L)
    (miss : i ∈ unpaid p q j x) (small : Small p q x j i G L) :
    reach p x G * ‖fderiv ℝ (field p q) x e‖ < 4 * |delta p q x e j i| := by
  obtain ⟨u,eq⟩ := root.2.2 (RaySignedPair.change (q i) x (p j) (p i))
  have low : 2^(G+12) * signal p q i j x ≤ gap p x * slope p q x :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show G+12 ≤ G+L+20 by omega)) (norm_nonneg _)).trans small
  have far := (directional gain miss).resolve_left low.not_gt u eq
  have close := transverse active root.1.1 ax tr eq small
  have tri := norm_sub_le (perp e u) (-(⟪e,u⟫ • e))
  rw [sub_neg_eq_add,perp,sub_add_cancel,norm_neg,norm_smul,Real.norm_eq_abs,ax.1,mul_one] at tri
  have ne : fderiv ℝ (field p q) x e ≠ 0 := by
    rw [← map_zero (fderiv ℝ (field p q) x),Ne,root.2.1.eq_iff]
    exact norm_ne_zero_iff.mp (ax.1.trans_ne one_ne_zero)
  rw [projection root.1.1 ax eq,← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (norm_pos_iff.mpr ne)
  change ‖u‖ ≤ ‖perp e u‖ + |⟪e,u⟫| at tri
  linarith only [tri,close,far]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionSignal
