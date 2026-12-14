import Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields
import Navier.FreeSurfaceResponseResidualSource.CompletedComponentMomentum
import Navier.FreeSurfaceResponseResidualSource.OwnerHistory

/-! Component meanings of a completed actual initialized producer. The public
boundary derives Setup and all six visits from History and successful finish;
no caller supplies a ledger, a residual column or a component interpretation. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.CompletedComponent

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open free_surface.response.residual TraversalContext ChargeWitness
open Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open Navier.FreeSurfaceResponse PhysicalChargeLedgerPhase CompletedComponentFields

/-- The operator norm is over the full original modal V, with the strain norm.
Height-rate data remain the original source data in the full residual before
pullback; their kinematic contribution vanishes on every zero-height test. -/
def momentumIntegral {receipt : Receipt} (setup : SetupWitness receipt) : ℝ :=
  ∫ time in (0 : ℝ)..(originalDuration receipt), ∑ mode : Fin 3,
    ‖ResidualMoments.path (fun power => CompletedComponentMomentum.physicalMomentum
      (originalParameters setup) (responseBand.frequency mode)
      (PhysicalAssemblyFields.w receipt mode power) (PhysicalAssemblyFields.potential receipt mode power)
      (PhysicalAssemblyFields.rate receipt mode power) (PhysicalAssemblyFields.potentialRate receipt mode power)
      (PhysicalAssemblyFields.heightRate receipt mode power) (PhysicalAssemblyFields.height receipt mode power)
      (PhysicalLoad.coefficient receipt mode power)) (time/originalDuration receipt)‖^2

theorem momentumIntegral_le_densities {receipt : Receipt} (setup : SetupWitness receipt) :
    momentumIntegral setup ≤ poloidalIntegral setup + transverseIntegral setup := by
  unfold momentumIntegral poloidalIntegral transverseIntegral
  rw [densityIntegral_eq_sum _ (duration_positive setup),
    densityIntegral_eq_sum _ (duration_positive setup), ← Finset.sum_add_distrib]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_le_sum
    intro mode _
    have bound := CompletedComponentMomentum.momentum_path_integral_bound
      (originalParameters setup) (responseBand.frequency mode) (originalDuration receipt) (duration_positive setup)
      (PhysicalAssemblyFields.w receipt mode) (PhysicalAssemblyFields.potential receipt mode)
      (PhysicalAssemblyFields.rate receipt mode) (PhysicalAssemblyFields.potentialRate receipt mode)
      (PhysicalAssemblyFields.heightRate receipt mode) (PhysicalAssemblyFields.height receipt mode)
      (PhysicalLoad.coefficient receipt mode)
    unfold CompletedComponentFields.poloidal CompletedComponentFields.transverse
    rw [mul_assoc, mul_assoc, ← mul_add]
    exact bound
  · intro mode _
    exact Continuous.intervalIntegrable
      (((ResidualMoments.path_continuous _).comp (continuous_id.div_const (originalDuration receipt))).norm.pow 2) _ _

/-- Both phase coordinates and all three catalogue modes are explicit. The
restoring coefficient occurs exactly once. -/
theorem kinematicIntegral_phases {receipt : Receipt} (setup : SetupWitness receipt) :
    kinematicIntegral setup =
      ∫ time in (0 : ℝ)..(originalDuration receipt), ∑ mode : Fin 3, ∑ phase : Fin 2,
        (originalParameters setup).restoring (responseBand.frequency mode) *
          ((ResidualMoments.path (CompletedComponentFields.kinematic receipt mode)
            (time/originalDuration receipt)) phase)^2 := by
  unfold kinematicIntegral densityIntegral
  apply congrArg (fun f : ℝ → ℝ => ∫ time in (0 : ℝ)..(originalDuration receipt), f time)
  funext time
  apply Finset.sum_congr rfl
  intro mode _
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  simp only [Real.norm_eq_abs, sq_abs]

structure Meaning {receipt : Receipt} (setup : SetupWitness receipt) (charge : SquaredResidualCharge) : Prop where
  receipt : charge.receipt = receipt
  denominator : charge.denominator = setup.denominator
  positive : 0 < denote charge.denominator
  poloidal : (Readouts.componentQ charge 0 : ℝ) = poloidalIntegral setup
  transverse : (Readouts.componentQ charge 1 : ℝ) = transverseIntegral setup
  kinematic : (Readouts.componentQ charge 2 : ℝ) = kinematicIntegral setup
  momentum_bound : momentumIntegral setup ≤ (Readouts.componentQ charge 0 : ℝ) + (Readouts.componentQ charge 1 : ℝ)

/-- The only execution premises are an initialized actual public history and
an actual successful finish of that same owner. -/
theorem finish_components (receipt : Receipt) (owner : ResidualAssessment) (charge : SquaredResidualCharge)
    (history : OwnerHistory.History receipt owner)
    (called : ResidualAssessment.finish owner = ok (.Complete charge)) :
    ∃ setup : SetupWitness receipt, Meaning setup charge := by
  obtain ⟨setup, visits, finished⟩ := OwnerHistory.finish_successful receipt owner charge history called
  have hp : (Readouts.componentQ charge 0 : ℝ) = poloidalIntegral setup := by
    rw [finished.component_ratios]
    exact poloidal_quotient visits
  have ht : (Readouts.componentQ charge 1 : ℝ) = transverseIntegral setup := by
    rw [finished.component_ratios]
    exact transverse_quotient visits
  have hk : (Readouts.componentQ charge 2 : ℝ) = kinematicIntegral setup := by
    rw [finished.component_ratios]
    exact kinematic_quotient visits
  refine ⟨setup, finished.receipt, finished.denominator, finished.positive, hp, ht, hk, ?_⟩
  rw [hp, ht]
  exact momentumIntegral_le_densities setup

theorem Meaning.readouts {receipt : Receipt} {setup : SetupWitness receipt} {charge : SquaredResidualCharge}
    (meaning : Meaning setup charge) :
    (SquaredResidualCharge.poloidal charge >>= fun ratio => ok (Readouts.ratioQ ratio : ℝ)) = ok (poloidalIntegral setup) ∧
    (SquaredResidualCharge.transverse charge >>= fun ratio => ok (Readouts.ratioQ ratio : ℝ)) = ok (transverseIntegral setup) ∧
    (SquaredResidualCharge.kinematic charge >>= fun ratio => ok (Readouts.ratioQ ratio : ℝ)) = ok (kinematicIntegral setup) := by
  constructor
  · rw [Readouts.poloidal_call]
    change ok (Readouts.componentQ charge 0 : ℝ) = _
    rw [meaning.poloidal]
  constructor
  · rw [Readouts.transverse_call]
    change ok (Readouts.componentQ charge 1 : ℝ) = _
    rw [meaning.transverse]
  · rw [Readouts.kinematic_call]
    change ok (Readouts.componentQ charge 2 : ℝ) = _
    rw [meaning.kinematic]

theorem finish_readouts (receipt : Receipt) (owner : ResidualAssessment) (charge : SquaredResidualCharge)
    (history : OwnerHistory.History receipt owner)
    (called : ResidualAssessment.finish owner = ok (.Complete charge)) :
    ∃ setup : SetupWitness receipt, Meaning setup charge ∧
      (SquaredResidualCharge.poloidal charge >>= fun ratio => ok (Readouts.ratioQ ratio : ℝ)) = ok (poloidalIntegral setup) ∧
      (SquaredResidualCharge.transverse charge >>= fun ratio => ok (Readouts.ratioQ ratio : ℝ)) = ok (transverseIntegral setup) ∧
      (SquaredResidualCharge.kinematic charge >>= fun ratio => ok (Readouts.ratioQ ratio : ℝ)) = ok (kinematicIntegral setup) := by
  obtain ⟨setup, meaning⟩ := finish_components receipt owner charge history called
  exact ⟨setup, meaning, meaning.readouts⟩

end
end Navier.FreeSurfaceResponseResidualSource.CompletedComponent
