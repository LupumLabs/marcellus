import Mathlib.Analysis.InnerProductSpace.Adjoint
import Navier.RegisteredSchur.ProjectionResidual
import Navier.RegisteredSchur.ResponseTransfer

/-! Transfer the registered physical score using load residuals of one scalar projection. -/

namespace Navier.RegisteredSchur.PhysicalResponse

open Matrix RectangularField RegisteredTrace ProjectionResidual
open Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
open Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev Retained := EuclideanSpace ℝ (Fin 15)

/-- The physical compression of the registered scalar projection less the registered shift. -/
def physicalOperator (p : ℕ) (U : Submodule ℝ PatchField) [U.HasOrthogonalProjection] : U →ₗ[ℝ] U :=
  shiftedProjectionBlock U (registeredGradientSpan p) (27 / 100)

/-- The mixed load of the same projection and shift in the declared retained frame. -/
def physicalLoad (p : ℕ) (U : Submodule ℝ PatchField) [U.HasOrthogonalProjection]
    (frame : Retained →L[ℝ] PatchField) : Retained →ₗ[ℝ] U :=
  (shiftedProjectionLoad U (registeredGradientSpan p) (27 / 100)).comp frame.toLinearMap

/-- The retained form is pulled back in the same frame, including the physical mass. -/
def physicalRetained (p : ℕ) (frame : Retained →L[ℝ] PatchField) : Retained →ₗ[ℝ] Retained :=
  (frame.adjoint.comp
    (((registeredGradientSpan p).starProjection - (27 / 100 : ℝ) •
      ContinuousLinearMap.id ℝ PatchField).comp frame)).toLinearMap

theorem physicalRetained_energy (p : ℕ) (frame : Retained →L[ℝ] PatchField) (v : Retained) :
    inner ℝ (physicalRetained p frame v) v =
      shiftedProjectionForm (registeredGradientSpan p) (27 / 100) (frame v) := by
  let G := registeredGradientSpan p
  change inner ℝ (frame.adjoint (G.starProjection (frame v) - (27 / 100 : ℝ) • frame v)) v = _
  rw [ContinuousLinearMap.adjoint_inner_left, inner_sub_left, real_inner_smul_left,
    ← inner_projection_projection G, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rfl

theorem physicalOperator_spectral_bounds (p : ℕ) (U : Submodule ℝ PatchField)
    [U.HasOrthogonalProjection]
    (hFloor : ∀ w : U, (11 / 40 : ℝ) * ‖w‖ ^ 2 ≤ ‖(registeredGradientSpan p).starProjection
      (w : PatchField)‖ ^ 2) (w : U) :
    (1 / 200 : ℝ) * ‖w‖ ^ 2 ≤ inner ℝ (physicalOperator p U w) w ∧
      inner ℝ (physicalOperator p U w) w ≤ (73 / 100 : ℝ) * ‖w‖ ^ 2 := by
  have h := shiftedProjectionBlock_spectral_bounds U (registeredGradientSpan p)
    (θ := 27 / 100) (β := 11 / 40) hFloor w
  rw [show (11 / 40 - 27 / 100 : ℝ) = 1 / 200 by norm_num,
    show (1 - 27 / 100 : ℝ) = 73 / 100 by norm_num] at h
  exact h

/-- The score used in the transfer is the physical energy of the corrected retained field. -/
theorem physicalScore_eq (p : ℕ) (U : Submodule ℝ PatchField) [U.HasOrthogonalProjection]
    (frame : Retained →L[ℝ] PatchField) (Y : Retained →ₗ[ℝ] U) (v : Retained) :
    responseScore (H := U) (F := Retained) (physicalOperator p U) (physicalLoad p U frame)
      (physicalRetained p frame) Y v =
      shiftedProjectionForm (registeredGradientSpan p) (27 / 100) (frame v - (Y v : PatchField)) := by
  let G := registeredGradientSpan p
  let θ : ℝ := 27 / 100
  have hNegForm : shiftedProjectionForm G θ (-(Y v : PatchField)) =
      shiftedProjectionForm G θ (Y v : PatchField) := by simp [shiftedProjectionForm]
  have hNegCross : shiftedProjectionCross G θ (-(Y v : PatchField)) (frame v) =
      -shiftedProjectionCross G θ (Y v : PatchField) (frame v) := by
    simp [shiftedProjectionCross]
    ring
  rw [responseScore, physicalRetained_energy]
  change shiftedProjectionForm G θ (frame v) -
      2 * inner ℝ (shiftedProjectionLoad U G θ (frame v)) (Y v) +
      inner ℝ (shiftedProjectionBlock U G θ (Y v)) (Y v) = _
  rw [shiftedProjectionLoad_pair, shiftedProjectionBlock_energy,
    show frame v - (Y v : PatchField) = -(Y v : PatchField) + frame v by abel,
    shiftedProjectionForm_add, hNegForm, hNegCross]
  ring

/-- The difference from a trial load is the compression of its scalar projection residual. -/
theorem shiftedProjectionLoad_sub_trial (U G : Submodule ℝ PatchField)
    [U.HasOrthogonalProjection] [G.HasOrthogonalProjection] (θ : ℝ) (w trial : PatchField) :
    shiftedProjectionLoad U G θ w - computedMixedProjection U θ w trial =
      U.orthogonalProjectionOnto (G.starProjection w - trial) := by
  change U.orthogonalProjectionOnto (G.starProjection w - θ • w) -
    U.orthogonalProjectionOnto (trial - θ • w) = _
  rw [← map_sub]
  congr 1
  abel

/-- A single scalar projection error controls the mixed load after compression. -/
theorem shiftedProjectionLoad_le_of_trial (U G : Submodule ℝ PatchField)
    [U.HasOrthogonalProjection] [G.HasOrthogonalProjection] (θ : ℝ) (w trial : PatchField)
    (reference : U) {η ζ : ℝ} (hProjection : ‖G.starProjection w - trial‖ ≤ η)
    (hReference : ‖computedMixedProjection U θ w trial - reference‖ ≤ ζ) :
    ‖shiftedProjectionLoad U G θ w - reference‖ ≤ η + ζ := by
  have h := dist_triangle (shiftedProjectionLoad U G θ w) (computedMixedProjection U θ w trial) reference
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, shiftedProjectionLoad_sub_trial] at h
  exact h.trans (add_le_add ((U.norm_orthogonalProjectionOnto_apply_le _).trans hProjection) hReference)

/-- The same scalar projection error bounds the retained diagonal pairing. -/
theorem shiftedProjectionForm_sub_trial_abs_le (G : Submodule ℝ PatchField) [G.HasOrthogonalProjection]
    (θ : ℝ) (w trial : PatchField) {η : ℝ} (hProjection : ‖G.starProjection w - trial‖ ≤ η) :
    |shiftedProjectionForm G θ w - (inner ℝ trial w - θ * ‖w‖ ^ 2)| ≤ η * ‖w‖ := by
  have hEq : shiftedProjectionForm G θ w - (inner ℝ trial w - θ * ‖w‖ ^ 2) =
      inner ℝ (G.starProjection w - trial) w := by
    rw [inner_sub_left, ← inner_projection_projection G, real_inner_self_eq_norm_sq,
      shiftedProjectionForm]
    ring
  rw [hEq]
  exact (abs_real_inner_le_norm (G.starProjection w - trial) w).trans
    (mul_le_mul_of_nonneg_right hProjection (norm_nonneg w))

private theorem shiftedProjectionLoad_eliminated (U G : Submodule ℝ PatchField)
    [U.HasOrthogonalProjection] [G.HasOrthogonalProjection] (θ : ℝ) (w : U) :
    shiftedProjectionLoad U G θ (w : PatchField) = shiftedProjectionBlock U G θ w := by
  change U.orthogonalProjectionOnto (G.starProjection (w : PatchField) - θ • (w : PatchField)) =
    U.orthogonalProjectionOnto (G.starProjection (w : PatchField)) - θ • w
  simp only [map_sub, map_smul, U.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The action residual is the load residual on an eliminated direction. -/
theorem shiftedProjectionAction_sub_trial (U G : Submodule ℝ PatchField)
    [U.HasOrthogonalProjection] [G.HasOrthogonalProjection] (θ : ℝ) (w : U) (trial : PatchField) :
    shiftedProjectionBlock U G θ w - computedMixedProjection U θ (w : PatchField) trial =
      U.orthogonalProjectionOnto (G.starProjection (w : PatchField) - trial) := by
  rw [← shiftedProjectionLoad_eliminated]
  exact shiftedProjectionLoad_sub_trial U G θ (w : PatchField) trial

/-- A trial residual bound and the reference-to-trial defect give an action bound
in the physical eliminated norm. -/
theorem shiftedProjectionAction_le_of_trial (U G : Submodule ℝ PatchField)
    [U.HasOrthogonalProjection] [G.HasOrthogonalProjection] (θ : ℝ)
    (A₀ : U →ₗ[ℝ] U) (w : U) (trial : PatchField) {η ζ : ℝ}
    (hProjection : ‖G.starProjection (w : PatchField) - trial‖ ≤ η)
    (hReference : ‖computedMixedProjection U θ (w : PatchField) trial - A₀ w‖ ≤ ζ) :
    ‖(shiftedProjectionBlock U G θ - A₀) w‖ ≤ η + ζ := by
  rw [LinearMap.sub_apply, ← shiftedProjectionLoad_eliminated]
  exact shiftedProjectionLoad_le_of_trial U G θ (w : PatchField) trial (A₀ w) hProjection hReference

/-- Response `j + 1` of the reference in the same physical eliminated frame. -/
def referenceInput {U : Submodule ℝ PatchField} (A₀ : U →ₗ[ℝ] U) (B₀ : Retained →ₗ[ℝ] U)
    (j : Fin 26) : Retained →ₗ[ℝ] U := preferredResponse (H := U) (F := Retained) A₀ B₀ (j.val + 1)

/-- Upper bound from the signed common-Gram load residual and the checked bubble solve. -/
def loadResidualEnergy (p : ℕ) (w : PatchField) (trial : Coefficients p)
    (bubbleSolution : BubbleIndex p → ℝ) : ℝ :=
  let rB := bubbleResidual p w trial
  let rE := signedEdgeResidual p w trial
  rB ⬝ᵥ bubbleSolution + 50688 * (rE ⬝ᵥ rE)

/-- One trial and bubble solve per joint response block. Every bound applies to
the whole retained combination before its norm is taken. -/
structure ActionCertificate (p : ℕ) (U : Submodule ℝ PatchField) [U.HasOrthogonalProjection]
    (A₀ : U →ₗ[ℝ] U) (B₀ : Retained →ₗ[ℝ] U) (u : ℝ) where
  trial : Fin 26 → Retained →ₗ[ℝ] Coefficients p
  bubbleSolution : Fin 26 → Retained →ₗ[ℝ] (BubbleIndex p → ℝ)
  projectionBudget : Fin 26 → ℝ
  referenceBudget : Fin 26 → ℝ
  projectionBudget_nonneg : ∀ j, 0 ≤ projectionBudget j
  bubble_solves : ∀ j v, bubbleGram p *ᵥ bubbleSolution j v =
    bubbleResidual p (referenceInput A₀ B₀ j v : PatchField) (trial j v)
  energy_le : ∀ j v, loadResidualEnergy p (referenceInput A₀ B₀ j v : PatchField) (trial j v)
    (bubbleSolution j v) ≤ projectionBudget j ^ 2 * ‖v‖ ^ 2
  reference_le : ∀ j v,
    ‖computedMixedProjection U (27 / 100) (referenceInput A₀ B₀ j v : PatchField)
      (synthesis p (trial j v)) - A₀ (referenceInput A₀ B₀ j v)‖ ≤ referenceBudget j * ‖v‖
  budget_le : ∀ j, projectionBudget j + referenceBudget j ≤ u

/-- The registered common Gram certifies each of the twenty-six action defects. -/
theorem ActionCertificate.action_le {p : ℕ} {U : Submodule ℝ PatchField}
    [U.HasOrthogonalProjection] {A₀ : U →ₗ[ℝ] U} {B₀ : Retained →ₗ[ℝ] U} {u : ℝ}
    (cert : ActionCertificate p U A₀ B₀ u) (hp : 4 ≤ p) (j : Fin 26) (v : Retained) :
    ‖(physicalOperator p U - A₀) (referenceInput A₀ B₀ j v)‖ ≤ u * ‖v‖ := by
  let w := referenceInput A₀ B₀ j v
  let trial := synthesis p (cert.trial j v)
  have hSquared : ‖(registeredGradientSpan p).starProjection (w : PatchField) - trial‖ ^ 2 ≤
      cert.projectionBudget j ^ 2 * ‖v‖ ^ 2 :=
    (projectionResidual_sq_le hp (w : PatchField) (cert.trial j v) (cert.bubbleSolution j v)
      (cert.bubble_solves j v)).trans (cert.energy_le j v)
  have hProjection : ‖(registeredGradientSpan p).starProjection (w : PatchField) - trial‖ ≤
      cert.projectionBudget j * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (cert.projectionBudget_nonneg j) (norm_nonneg _))).mp
    rwa [mul_pow]
  calc
    _ ≤ cert.projectionBudget j * ‖v‖ + cert.referenceBudget j * ‖v‖ :=
      shiftedProjectionAction_le_of_trial U (registeredGradientSpan p) (27 / 100) A₀ w trial
        hProjection (cert.reference_le j v)
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (cert.budget_le j) (norm_nonneg v)

/-- Certified scalar load residuals and reference contact give the one-sided
registered physical score comparison in every retained direction. -/
theorem physicalScore_sub_ge_312 {p : ℕ} (hp : 4 ≤ p) (U : Submodule ℝ PatchField)
    [FiniteDimensional ℝ U] [U.HasOrthogonalProjection] (frame : Retained →L[ℝ] PatchField)
    (A₀ : U →ₗ[ℝ] U) (B₀ : Retained →ₗ[ℝ] U) (D₀ : Retained →ₗ[ℝ] Retained)
    (hSymm₀ : A₀.IsSymmetric)
    (hLower₀ : ∀ w, (1 / 200 : ℝ) * ‖w‖ ^ 2 ≤ inner ℝ (A₀ w) w)
    (hUpper₀ : ∀ w, inner ℝ (A₀ w) w ≤ (73 / 100 : ℝ) * ‖w‖ ^ 2)
    (hFloor : ∀ w : U, (11 / 40 : ℝ) * ‖w‖ ^ 2 ≤ ‖(registeredGradientSpan p).starProjection
      (w : PatchField)‖ ^ 2) {u : ℝ} (hu : 0 ≤ u)
    (hLoad₀ : ∀ v, ‖B₀ v‖ ≤ (1 / 2) * ‖v‖)
    (hD : ∀ v, |inner ℝ ((physicalRetained p frame - D₀) v) v| ≤ u * ‖v‖ ^ 2)
    (hB : ∀ v, ‖(physicalLoad p U frame - B₀) v‖ ≤ u * ‖v‖)
    (cert : ActionCertificate p U A₀ B₀ u) (v : Retained) :
    -(312 * u + 1600 * u ^ 2) * ‖v‖ ^ 2 ≤
      shiftedProjectionForm (registeredGradientSpan p) (27 / 100)
        (frame v - (preferredResponse (physicalOperator p U) (physicalLoad p U frame) 26 v : PatchField)) -
        responseScore (H := U) (F := Retained) A₀ B₀ D₀ (preferredResponse A₀ B₀ 26) v := by
  have hTarget w := physicalOperator_spectral_bounds p U hFloor w
  have hEarlier (j : ℕ) (hj : j ∈ Finset.range 25) :
      ‖(physicalOperator p U - A₀) (preferredResponse A₀ B₀ (j + 1) v)‖ ≤ u * ‖v‖ :=
    cert.action_le hp ⟨j, (Finset.mem_range.mp hj).trans (by decide : 25 < 26)⟩ v
  have hLast : ‖(physicalOperator p U - A₀) (preferredResponse A₀ B₀ 26 v)‖ ≤ u * ‖v‖ :=
    cert.action_le hp (25 : Fin 26) v
  have h := preferredResponseScore_sub_ge_312 A₀ (physicalOperator p U) B₀ (physicalLoad p U frame)
    D₀ (physicalRetained p frame) hSymm₀
    (shiftedProjectionBlock_isSymmetric U (registeredGradientSpan p) (27 / 100))
    hLower₀ hUpper₀ (fun w => (hTarget w).1) (fun w => (hTarget w).2)
    v hu (hLoad₀ v) (hD v) (hB v) hEarlier hLast
  rwa [physicalScore_eq] at h

end

end Navier.RegisteredSchur.PhysicalResponse

/-- info: 'Navier.RegisteredSchur.PhysicalResponse.ActionCertificate.action_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.PhysicalResponse.ActionCertificate.action_le

/-- info: 'Navier.RegisteredSchur.PhysicalResponse.physicalScore_sub_ge_312' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.PhysicalResponse.physicalScore_sub_ge_312
