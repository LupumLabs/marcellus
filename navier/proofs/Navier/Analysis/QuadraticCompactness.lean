import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Pointwise compactness of bounded quadratic forms

Each row of a bounded bilinear form lies in a compact dual ball for the
pointwise topology. Linearity in the other argument is closed. Riesz
representation recovers an operator with the original norm bound.
-/

namespace Navier.Analysis

open scoped InnerProductSpace
open InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def rowBall (K : ℝ) (x : E) : Set (E → ℝ) :=
  ((⇑) : (E →L[ℝ] ℝ) → E → ℝ) '' Metric.closedBall 0 (K * ‖x‖)

private def forms (K : ℝ) : Set (E → E → ℝ) :=
  {B | ∀ x, B x ∈ rowBall K x} ∩
  ({B | ∀ x y, B (x + y) = B x + B y} ∩
   {B | ∀ (r : ℝ) x, B (r • x) = r • B x})

private theorem compact_forms (K : ℝ) : IsCompact (forms (E := E) K) := by
  have rows : ∀ x : E, IsCompact (rowBall K x) := fun x =>
    ContinuousLinearMap.isCompact_image_coe_closedBall (0 : E →L[ℝ] ℝ) (K * ‖x‖)
  refine (isCompact_pi_infinite rows).inter_right (IsClosed.inter ?_ ?_)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply _) (continuous_const.smul (continuous_apply x))

variable [CompleteSpace E]

private theorem represent_form {K : ℝ} (hK : 0 ≤ K) {B : E → E → ℝ} (h : B ∈ forms K) :
    ∃ M : E →L[ℝ] E, ‖M‖ ≤ K ∧ ∀ x y, B x y = ⟪M x, y⟫_ℝ := by
  have rows (x : E) : ∃ u : E, ‖u‖ ≤ K * ‖x‖ ∧ ∀ y, B x y = ⟪u, y⟫_ℝ := by
    obtain ⟨f, hf, eq⟩ := h.1 x
    refine ⟨(toDual ℝ E).symm f, ?_, fun y => ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      simpa only [Metric.mem_closedBall, dist_zero_right] using hf
    · rw [toDual_symm_apply]
      exact congrFun eq.symm y
  choose u bound rep using rows
  let M : E →ₗ[ℝ] E :=
    { toFun := u
      map_add' := by
        intro x y
        apply ext_inner_right ℝ
        intro z
        rw [inner_add_left, ← rep, ← rep, ← rep, h.2.1 x y]
        rfl
      map_smul' := by
        intro r x
        apply ext_inner_right ℝ
        intro z
        rw [real_inner_smul_left, ← rep, ← rep, h.2.2 r x]
        rfl }
  exact ⟨M.mkContinuous K bound, M.mkContinuous_norm_le hK bound, rep⟩

/-- In the topology of pointwise convergence, quadratic forms represented by
operators in a fixed norm ball form a compact set, also in infinite dimension. -/
theorem isCompact_quadratic_images (K : ℝ) (hK : 0 ≤ K) :
    IsCompact {q : E → ℝ | ∃ M : E →L[ℝ] E, ‖M‖ ≤ K ∧ ∀ x, q x = ⟪x, M x⟫_ℝ} := by
  let diag (B : E → E → ℝ) := fun x => B x x
  have cont : Continuous diag :=
    continuous_pi fun x => (continuous_apply x).comp (continuous_apply x)
  have eq : {q : E → ℝ | ∃ M : E →L[ℝ] E, ‖M‖ ≤ K ∧ ∀ x, q x = ⟪x, M x⟫_ℝ} =
      diag '' forms K := by
    ext q
    constructor
    · rintro ⟨M, bound, rep⟩
      refine ⟨fun x y => ⟪M x, y⟫_ℝ, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro x
        refine ⟨toDual ℝ E (M x), ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
        exact M.le_of_opNorm_le bound x
      · intro x y
        funext z
        simp only [map_add, inner_add_left, Pi.add_apply]
      · intro r x
        funext y
        simp only [map_smul, real_inner_smul_left, Pi.smul_apply, smul_eq_mul]
      · funext x
        exact (real_inner_comm x (M x)).trans (rep x).symm
    · rintro ⟨B, h, rfl⟩
      obtain ⟨M, bound, rep⟩ := represent_form hK h
      exact ⟨M, bound, fun x => (rep x x).trans (real_inner_comm x (M x))⟩
  rw [eq]
  exact (compact_forms K).image cont

open ContinuousLinearMap in
/-- A bound on diagonal values controls the symmetric representative. -/
theorem bounded_quadratic_rep (M : E →L[ℝ] E) {K : ℝ} (hK : 0 ≤ K)
    (lower : ∀ x, 0 ≤ ⟪x, M x⟫_ℝ) (upper : ∀ x, ⟪x, M x⟫_ℝ ≤ K * ‖x‖ ^ 2) :
    ∃ N : E →L[ℝ] E, ‖N‖ ≤ K ∧ ∀ x, ⟪x, N x⟫_ℝ = ⟪x, M x⟫_ℝ := by
  let N := selfAdjointPart ℝ M
  have eq (x : E) : ⟪x, N.val x⟫_ℝ = ⟪x, M x⟫_ℝ := by
    simp only [N, selfAdjointPart_apply_coe, invOf_eq_inv, smul_apply, add_apply,
      real_inner_smul_right, inner_add_right, star_eq_adjoint, adjoint_inner_right,
      real_inner_comm (M x) x]
    ring
  refine ⟨N.val, ?_, eq⟩
  rw [norm_eq_iSup_rayleighQuotient _ N.property.isSymmetric]
  refine ciSup_le fun x => ?_
  rw [rayleighQuotient, reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm, eq,
    abs_of_nonneg (div_nonneg (lower x) (sq_nonneg _))]
  exact div_le_of_le_mul₀ (sq_nonneg _) hK (upper x)

end
end Navier.Analysis

/-- info: 'Navier.Analysis.isCompact_quadratic_images' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.isCompact_quadratic_images

/-- info: 'Navier.Analysis.bounded_quadratic_rep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.bounded_quadratic_rep
