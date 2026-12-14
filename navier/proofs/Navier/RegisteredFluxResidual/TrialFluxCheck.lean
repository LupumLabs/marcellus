import Navier.RegisteredFluxResidual.FluxResidual

/-! A flux reconstruction supplies the scalar term in the joint trial
certificate on the same corrected fields and named quotient mass. -/

namespace Navier.RegisteredFluxResidual

open Matrix
open Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
open Navier.RegisteredSchur
open Navier.TrialSchurCertificate.TrialCertificate
open RectangularField (PatchField)
open RegisteredVelocity (eliminated)
open RegisteredAction (massLift)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- The two checked identities share the corrected field and scalar trial. -/
structure TrialFluxCheck (t : Trial p ι) where
  flux : (Fin 15 → ℝ) →ₗ[ℝ] PatchField
  massSolution : Matrix ι (Fin 15) ℝ
  loadEquation : FluxResidual.loadMatrix p flux =
    FluxResidual.residualMatrix p t.corrected t.scalarTrial
  massEquation : t.mass * massSolution = t.mixedResidual

namespace TrialFluxCheck

variable {t : Trial p ι} (c : TrialFluxCheck t)

def fluxGram : Matrix (Fin 15) (Fin 15) ℝ := pairingMatrix c.flux c.flux

def mixedGram : Matrix (Fin 15) (Fin 15) ℝ := t.mixedResidualᵀ * c.massSolution

def slack (η : ℝ) : Matrix (Fin 15) (Fin 15) ℝ :=
  t.feasibleScore + (1 / 100 : ℝ) • Trial.retainedMass p -
    (200 * (1 + η)) • c.mixedGram - (54 + 55 / η) • c.fluxGram

theorem mixedGram_form (x : Fin 15 → ℝ) : x ⬝ᵥ (c.mixedGram *ᵥ x) =
    ‖computedMixedProjection (eliminated p) (27 / 100) (t.corrected x) (t.gradient x)‖ ^ 2 :=
  t.mixedGram_form_of_mass_solve c.massSolution c.massEquation x

theorem scalarError_le (x : Fin 15 → ℝ) :
    ‖(ProjectionResidual.registeredGradientSpan p).starProjection (t.corrected x) - t.gradient x‖ ^ 2 ≤
      x ⬝ᵥ (c.fluxGram *ᵥ x) :=
  FluxResidual.projectionError_sq_le c.loadEquation x

/-- The physical Gram of the reconstruction pays the scalar term in the
same joint Young bound for every eliminated correction. -/
theorem shiftedForm_lower
    (floor : ∀ u : eliminated p, (11 / 40 : ℝ) * ‖(u : PatchField)‖ ^ 2 ≤
      ‖(ProjectionResidual.registeredGradientSpan p).starProjection (u : PatchField)‖ ^ 2)
    {η : ℝ} (hη : 0 < η) (accepted : (c.slack η).PosSemidef)
    (x : Fin 15 → ℝ) (u : eliminated p) :
    -(1 / 100 : ℝ) * ‖massLift p x‖ ^ 2 ≤
      shiftedProjectionForm (ProjectionResidual.registeredGradientSpan p) (27 / 100)
        ((u : PatchField) + t.corrected x) := by
  let G := ProjectionResidual.registeredGradientSpan p
  let g : G := ⟨t.gradient x, ProjectionResidual.synthesis_mem p (t.scalarTrial *ᵥ x)⟩
  have hphysical := shiftedForm_ge_trial_lower (eliminated p) G floor (t.corrected x) g u hη
  have hscalar := mul_le_mul_of_nonneg_left (c.scalarError_le x)
    (by positivity : 0 ≤ 54 + 55 / η)
  have hslack := accepted.dotProduct_mulVec_nonneg x
  simp only [star_trivial, slack, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, t.feasibleScore_form,
    Trial.retainedMass, pairingMatrix_form, real_inner_self_eq_norm_sq, c.mixedGram_form] at hslack
  dsimp only [g, G] at hphysical
  linarith only [hphysical, hscalar, hslack]

/-- The correction is a translation in the full eliminated space, so the
checked slack bounds the exact Schur infimum in named quotient mass. -/
theorem schur_lower
    (floor : ∀ u : eliminated p, (11 / 40 : ℝ) * ‖(u : PatchField)‖ ^ 2 ≤
      ‖(ProjectionResidual.registeredGradientSpan p).starProjection (u : PatchField)‖ ^ 2)
    {η : ℝ} (hη : 0 < η) (accepted : (c.slack η).PosSemidef) (x : Fin 15 → ℝ) :
    -(1 / 100 : ℝ) * ‖massLift p x‖ ^ 2 ≤ ⨅ u : eliminated p,
      shiftedProjectionForm (ProjectionResidual.registeredGradientSpan p) (27 / 100)
        ((u : PatchField) + massLift p x) := by
  apply le_ciInf
  intro u
  have lower := c.shiftedForm_lower floor hη accepted x (u + t.response x)
  have same : ((u + t.response x : eliminated p) : PatchField) + t.corrected x =
      (u : PatchField) + massLift p x := by
    simp only [Trial.corrected, correctedComplement, LinearMap.sub_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, Submodule.coe_add]
    abel
  rwa [same] at lower

end TrialFluxCheck

end
end Navier.RegisteredFluxResidual

/-- info: 'Navier.RegisteredFluxResidual.TrialFluxCheck.schur_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredFluxResidual.TrialFluxCheck.schur_lower
