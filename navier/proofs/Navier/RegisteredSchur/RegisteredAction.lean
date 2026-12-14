import Navier.RegisteredSchur.JointResidualBudget
import Navier.RegisteredSchur.PhysicalResponse
import Navier.RegisteredSchur.RegisteredVelocity

/-! Finite joint checks for the physical score on the registered terminal shell. -/

namespace Navier.RegisteredSchur.RegisteredAction

open Matrix PhysicalResponse ProjectionResidual
open JointResidualBudget (columns energyGram checked_bubble_solve checked_energy)
open RectangularField (PatchField)
open RegisteredTrace (BubbleIndex)
open RegisteredVelocity (eliminated rawRetained)
open Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The input ties the two residual matrices to one physical load block. -/
structure CheckedProjection (p : ℕ) (input : Retained →ₗ[ℝ] PatchField) where
  trial : Retained →ₗ[ℝ] Coefficients p
  bubbleSolution : Retained →ₗ[ℝ] (BubbleIndex p → ℝ)
  radius : ℝ
  radius_nonneg : 0 ≤ radius
  bubbleEquation : bubbleGram p * columns bubbleSolution =
    columns ((bubbleResidualMap p).comp (input.prod trial))
  energy : (radius ^ 2 • (1 : Matrix (Fin 15) (Fin 15) ℝ) -
    energyGram (columns ((bubbleResidualMap p).comp (input.prod trial))) (columns bubbleSolution)
      (columns ((signedEdgeResidualMap p).comp (input.prod trial)))).PosSemidef

theorem CheckedProjection.bubble_at {p : ℕ} {input : Retained →ₗ[ℝ] PatchField}
    (c : CheckedProjection p input) (v : Retained) :
    bubbleGram p *ᵥ c.bubbleSolution v = bubbleResidual p (input v) (c.trial v) :=
  checked_bubble_solve (bubbleGram p) ((bubbleResidualMap p).comp (input.prod c.trial))
    c.bubbleSolution c.bubbleEquation v

theorem CheckedProjection.energy_at {p : ℕ} {input : Retained →ₗ[ℝ] PatchField}
    (c : CheckedProjection p input) (v : Retained) :
    loadResidualEnergy p (input v) (c.trial v) (c.bubbleSolution v) ≤ c.radius ^ 2 * ‖v‖ ^ 2 :=
  checked_energy ((bubbleResidualMap p).comp (input.prod c.trial)) c.bubbleSolution
    ((signedEdgeResidualMap p).comp (input.prod c.trial)) c.energy v

theorem CheckedProjection.error_le {p : ℕ} {input : Retained →ₗ[ℝ] PatchField} (hp : 4 ≤ p)
    (c : CheckedProjection p input) (v : Retained) :
    ‖(registeredGradientSpan p).starProjection (input v) - synthesis p (c.trial v)‖ ≤
      c.radius * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg c.radius_nonneg (norm_nonneg _))).mp
  rw [mul_pow]
  exact (projectionResidual_sq_le hp _ _ _ (c.bubble_at v)).trans (c.energy_at v)

/-- Orthogonal projection onto the complement of the registered eliminated
space produces the mass-minimal representative of each named fiber. -/
def massLift (p : ℕ) : (Fin 15 → ℝ) →ₗ[ℝ] PatchField :=
  (eliminated p)ᗮ.starProjection.toLinearMap.comp (rawRetained p)

theorem massLift_norm_le {p : ℕ} (z : Fin 15 → ℝ) (v : PatchField)
    (fiber : v - rawRetained p z ∈ eliminated p) : ‖massLift p z‖ ≤ ‖v‖ := by
  let U := eliminated p
  have vanish : Uᗮ.starProjection (v - rawRetained p z) = 0 :=
    U.starProjection_orthogonal_apply_eq_zero fiber
  rw [map_sub, sub_eq_zero] at vanish
  change ‖Uᗮ.starProjection (rawRetained p z)‖ ≤ ‖v‖
  rw [← vanish]
  exact Uᗮ.norm_starProjection_apply_le v

/-- The normalization acts in the fifteen named coordinates before lifting. -/
def retainedFrame (p : ℕ) (normalize : Retained →ₗ[ℝ] (Fin 15 → ℝ)) : Retained →L[ℝ] PatchField :=
  ((massLift p).comp normalize).toContinuousLinearMap

private def actionChecks {p : ℕ} (A₀ : eliminated p →ₗ[ℝ] eliminated p)
    (B₀ : Retained →ₗ[ℝ] eliminated p) {u : ℝ} (transport : Fin 26 → ℝ)
    (blocks : ∀ j : Fin 26,
      CheckedProjection p ((eliminated p).subtype.comp (referenceInput A₀ B₀ j)))
    (transport_le : ∀ j v,
      ‖computedMixedProjection (eliminated p) (27 / 100) (referenceInput A₀ B₀ j v : PatchField)
        (synthesis p ((blocks j).trial v)) - A₀ (referenceInput A₀ B₀ j v)‖ ≤ transport j * ‖v‖)
    (total : ∀ j, (blocks j).radius + transport j ≤ u) :
    ActionCertificate p (eliminated p) A₀ B₀ u where
  trial j := (blocks j).trial
  bubbleSolution j := (blocks j).bubbleSolution
  projectionBudget j := (blocks j).radius
  referenceBudget := transport
  projectionBudget_nonneg j := (blocks j).radius_nonneg
  bubble_solves j := (blocks j).bubble_at
  energy_le j := (blocks j).energy_at
  reference_le := transport_le
  budget_le := total

/-- The retained quadratic form evaluated with the trial projection. -/
def trialRetained (p : ℕ) (v : PatchField) (trial : Coefficients p) : ℝ :=
  inner ℝ (synthesis p trial) v - (27 / 100 : ℝ) * ‖v‖ ^ 2

/-- One retained-load solve pays both load and retained defects. The remaining
twenty-six solves pay the registered actions, including the final scoring action. -/
theorem registered_score_sub_ge_of_checks {p : ℕ} (hp : 4 ≤ p)
    (normalize : Retained →ₗ[ℝ] (Fin 15 → ℝ))
    (mass : ∀ v, ‖retainedFrame p normalize v‖ = ‖v‖)
    (A₀ : eliminated p →ₗ[ℝ] eliminated p)
    (B₀ : Retained →ₗ[ℝ] eliminated p) (D₀ : Retained →ₗ[ℝ] Retained)
    (hSymm₀ : A₀.IsSymmetric)
    (hLower₀ : ∀ w, (1 / 200 : ℝ) * ‖w‖ ^ 2 ≤ inner ℝ (A₀ w) w)
    (hUpper₀ : ∀ w, inner ℝ (A₀ w) w ≤ (73 / 100 : ℝ) * ‖w‖ ^ 2)
    (hFloor : ∀ w : eliminated p,
      (11 / 40 : ℝ) * ‖w‖ ^ 2 ≤ ‖(registeredGradientSpan p).starProjection (w : PatchField)‖ ^ 2)
    (hLoad₀ : ∀ v, ‖B₀ v‖ ≤ (1 / 2) * ‖v‖)
    (retained : CheckedProjection p (retainedFrame p normalize).toLinearMap)
    (blocks : ∀ j : Fin 26, CheckedProjection p ((eliminated p).subtype.comp (referenceInput A₀ B₀ j)))
    (transport : Fin 26 → ℝ) (mixedTransport retainedTransport : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (actions_le : ∀ j v,
      ‖computedMixedProjection (eliminated p) (27 / 100) (referenceInput A₀ B₀ j v : PatchField)
        (synthesis p ((blocks j).trial v)) - A₀ (referenceInput A₀ B₀ j v)‖ ≤ transport j * ‖v‖)
    (mixed_le : ∀ v,
      ‖computedMixedProjection (eliminated p) (27 / 100) (retainedFrame p normalize v)
        (synthesis p (retained.trial v)) - B₀ v‖ ≤ mixedTransport * ‖v‖)
    (retained_le : ∀ v,
      |trialRetained p (retainedFrame p normalize v) (retained.trial v) - inner ℝ (D₀ v) v| ≤
        retainedTransport * ‖v‖ ^ 2)
    (actionBudget : ∀ j, (blocks j).radius + transport j ≤ u)
    (mixedBudget : retained.radius + mixedTransport ≤ u)
    (retainedBudget : retained.radius + retainedTransport ≤ u)
    (v : Retained) :
    let U := eliminated p;
    let frame := retainedFrame p normalize;
    -(312 * u + 1600 * u ^ 2) * ‖v‖ ^ 2 ≤
      shiftedProjectionForm (registeredGradientSpan p) (27 / 100)
        (frame v - (preferredResponse (physicalOperator p U) (physicalLoad p U frame) 26 v : PatchField)) -
        responseScore (H := U) (F := Retained) A₀ B₀ D₀ (preferredResponse A₀ B₀ 26) v := by
  dsimp only
  let U := eliminated p
  let frame := retainedFrame p normalize
  have hMixed (v : Retained) : ‖(physicalLoad p U frame - B₀) v‖ ≤ u * ‖v‖ := by
    have hpairs := shiftedProjectionLoad_le_of_trial U (registeredGradientSpan p) (27 / 100)
      (frame v) (synthesis p (retained.trial v)) (B₀ v) (retained.error_le hp v) (mixed_le v)
    calc
      _ ≤ retained.radius * ‖v‖ + mixedTransport * ‖v‖ := hpairs
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right mixedBudget (norm_nonneg v)
  have hRetained (v : Retained) : |inner ℝ ((physicalRetained p frame - D₀) v) v| ≤ u * ‖v‖ ^ 2 := by
    let trial := trialRetained p (frame v) (retained.trial v)
    let exactForm := shiftedProjectionForm (registeredGradientSpan p) (27 / 100) (frame v)
    have hpairs := shiftedProjectionForm_sub_trial_abs_le (registeredGradientSpan p) (27 / 100)
      (frame v) (synthesis p (retained.trial v)) (retained.error_le hp v)
    change |exactForm - trial| ≤ retained.radius * ‖v‖ * ‖frame v‖ at hpairs
    rw [mass v, mul_assoc, ← pow_two] at hpairs
    rw [LinearMap.sub_apply, inner_sub_left, physicalRetained_energy]
    change |exactForm - inner ℝ (D₀ v) v| ≤ _
    calc
      _ ≤ |exactForm - trial| + |trial - inner ℝ (D₀ v) v| := abs_sub_le _ _ _
      _ ≤ retained.radius * ‖v‖ ^ 2 + retainedTransport * ‖v‖ ^ 2 :=
        add_le_add hpairs (retained_le v)
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right retainedBudget (sq_nonneg _)
  exact physicalScore_sub_ge_312 hp U frame A₀ B₀ D₀ hSymm₀ hLower₀ hUpper₀ hFloor hu hLoad₀
    hRetained hMixed (actionChecks A₀ B₀ transport blocks actions_le actionBudget) v

end

end Navier.RegisteredSchur.RegisteredAction

/-- info: 'Navier.RegisteredSchur.RegisteredAction.registered_score_sub_ge_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.RegisteredAction.registered_score_sub_ge_of_checks
