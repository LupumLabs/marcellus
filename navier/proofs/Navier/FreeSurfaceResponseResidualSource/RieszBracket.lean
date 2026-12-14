import Navier.FreeSurfaceResponseResidualSource.RieszIdentity
import Navier.FreeSurfaceResponseResidualSource.RieszPrimitive
import Navier.FreeSurfaceResponseResidualSource.CompletedEvolution

/-! Completed full-space brackets and their conditional evolution contact. -/

namespace Navier.FreeSurfaceResponseResidualSource.RieszBracket

open Navier.Semantics FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open Navier.FreeSurfaceResponse
open ChargeWitness PhysicalChargeLedgerPhase
open PhysicalPathComparison
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def lower (B : ℝ) : ℝ := max 0 B

def upper (Q0 B QS : ℝ) : ℝ := min Q0 (B + QS)

theorem scalar_bracket {I B J Q0 QS : ℝ} (nonnegative : 0 ≤ I)
    (identity : I = B + J) (remainder_nonnegative : 0 ≤ J)
    (old_bound : I ≤ Q0) (complete_bound : J ≤ QS) :
    0 ≤ lower B ∧ lower B ≤ I ∧ I ≤ upper Q0 B QS ∧ upper Q0 B QS ≤ Q0 := by
  refine ⟨le_max_left _ _, max_le nonnegative ?_, le_min old_bound ?_, min_le_left _ _⟩
  · linarith
  · linarith

theorem integral_bracket {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : ℝ) (positive : 0 < H) (R : ℝ → StrongDual ℝ E) (z : ℝ → E)
    (hR : Continuous R) (hz : Continuous z) (Q0 QS : ℝ)
    (old_bound : RieszIdentity.momentumIntegral H R ≤ Q0)
    (complete_bound : RieszIdentity.remainderIntegral H R z ≤ QS) :
    0 ≤ lower (RieszIdentity.pairingIntegral H R z) ∧
      lower (RieszIdentity.pairingIntegral H R z) ≤ RieszIdentity.momentumIntegral H R ∧
      RieszIdentity.momentumIntegral H R ≤
        upper Q0 (RieszIdentity.pairingIntegral H R z) QS ∧
      upper Q0 (RieszIdentity.pairingIntegral H R z) QS ≤ Q0 :=
  scalar_bracket (RieszIdentity.momentumIntegral_nonnegative H positive.le R)
    (RieszIdentity.integral_identity H R z hR hz)
    (RieszIdentity.remainderIntegral_nonnegative H positive.le R z) old_bound complete_bound

def modeResidual {receipt : NavierFreeSurfaceResponseResidualSource.free_surface.response.Receipt}
    (setup : SetupWitness receipt) (mode : Fin 3) (theta : ℝ) :
    StrongDual ℝ (V (originalParameters setup).semanticPoint (responseBand.frequency mode)) :=
  RieszIdentity.originalChart (originalDuration receipt) (nativeMomentumDefect setup mode) theta

theorem modeResidual_continuous
    {receipt : NavierFreeSurfaceResponseResidualSource.free_surface.response.Receipt}
    (setup : SetupWitness receipt) (mode : Fin 3) : Continuous (modeResidual setup mode) :=
  RieszIdentity.originalChart_continuous _ _ (nativeMomentumDefect_continuous setup mode)

theorem modeResidual_at
    {receipt : NavierFreeSurfaceResponseResidualSource.free_surface.response.Receipt}
    (setup : SetupWitness receipt) (mode : Fin 3) (time : ℝ) :
    modeResidual setup mode (time / originalDuration receipt) = nativeMomentumDefect setup mode time :=
  RieszIdentity.originalChart_at _ (duration_positive setup).ne' _ time

theorem modeResidual_formula
    {receipt : NavierFreeSurfaceResponseResidualSource.free_surface.response.Receipt}
    (setup : SetupWitness receipt) (mode : Fin 3) (theta : ℝ) :
    modeResidual setup mode theta = ResidualMoments.path
      (fun power => CompletedComponentMomentum.physicalMomentum (originalParameters setup)
        (responseBand.frequency mode) (PhysicalAssemblyFields.w receipt mode power)
        (PhysicalAssemblyFields.potential receipt mode power) (PhysicalAssemblyFields.rate receipt mode power)
        (PhysicalAssemblyFields.potentialRate receipt mode power) (PhysicalAssemblyFields.heightRate receipt mode power)
        (PhysicalAssemblyFields.height receipt mode power) (PhysicalLoad.coefficient receipt mode power)) theta := by
  have same : (originalDuration receipt * theta) / originalDuration receipt = theta := by
    field_simp [(duration_positive setup).ne']
  unfold modeResidual RieszIdentity.originalChart nativeMomentumDefect
  rw [same]

theorem mode_integral_contact
    {receipt : NavierFreeSurfaceResponseResidualSource.free_surface.response.Receipt}
    (setup : SetupWitness receipt) (mode : Fin 3) :
    RieszIdentity.momentumIntegral (originalDuration receipt) (modeResidual setup mode) =
      CompletedEvolution.modeMomentumIntegral setup mode := by
  exact RieszIdentity.momentumIntegral_originalChart _ (duration_positive setup).ne' _

def cataloguePairing
    {receipt : NavierFreeSurfaceResponseResidualSource.free_surface.response.Receipt}
    (setup : SetupWitness receipt)
    (z : (mode : Fin 3) → ℝ → V (originalParameters setup).semanticPoint (responseBand.frequency mode)) : ℝ :=
  ∑ mode, RieszIdentity.pairingIntegral (originalDuration receipt) (modeResidual setup mode) (z mode)

def catalogueRemainder
    {receipt : NavierFreeSurfaceResponseResidualSource.free_surface.response.Receipt}
    (setup : SetupWitness receipt)
    (z : (mode : Fin 3) → ℝ → V (originalParameters setup).semanticPoint (responseBand.frequency mode)) : ℝ :=
  ∑ mode, RieszIdentity.remainderIntegral (originalDuration receipt) (modeResidual setup mode) (z mode)

theorem catalogue_identity
    {receipt : NavierFreeSurfaceResponseResidualSource.free_surface.response.Receipt}
    (setup : SetupWitness receipt)
    (z : (mode : Fin 3) → ℝ → V (originalParameters setup).semanticPoint (responseBand.frequency mode))
    (hz : ∀ mode, Continuous (z mode)) :
    CompletedComponent.momentumIntegral setup = cataloguePairing setup z + catalogueRemainder setup z := by
  rw [CompletedEvolution.momentumIntegral_eq_sum]
  simp_rw [← mode_integral_contact setup]
  unfold cataloguePairing catalogueRemainder
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro mode _
  exact RieszIdentity.integral_identity _ _ _ (modeResidual_continuous setup mode) (hz mode)

/-- The supplied witness is normalized in theta; the integral is the original physical one. -/
theorem catalogue_bracket
    {receipt : NavierFreeSurfaceResponseResidualSource.free_surface.response.Receipt}
    (setup : SetupWitness receipt)
    (z : (mode : Fin 3) → ℝ → V (originalParameters setup).semanticPoint (responseBand.frequency mode))
    (hz : ∀ mode, Continuous (z mode)) (Q0 QS : ℝ)
    (old_bound : CompletedComponent.momentumIntegral setup ≤ Q0)
    (complete_bound : catalogueRemainder setup z ≤ QS) :
    0 ≤ lower (cataloguePairing setup z) ∧
      lower (cataloguePairing setup z) ≤ CompletedComponent.momentumIntegral setup ∧
      CompletedComponent.momentumIntegral setup ≤ upper Q0 (cataloguePairing setup z) QS ∧
      upper Q0 (cataloguePairing setup z) QS ≤ Q0 := by
  have nonnegative : 0 ≤ CompletedComponent.momentumIntegral setup := by
    rw [CompletedEvolution.momentumIntegral_eq_sum]
    apply Finset.sum_nonneg
    intro mode _
    rw [← mode_integral_contact setup mode]
    exact RieszIdentity.momentumIntegral_nonnegative _ (duration_positive setup).le _
  have remainder_nonnegative : 0 ≤ catalogueRemainder setup z := by
    exact Finset.sum_nonneg (fun mode _ => RieszIdentity.remainderIntegral_nonnegative _
      (duration_positive setup).le _ _)
  exact scalar_bracket nonnegative (catalogue_identity setup z hz) remainder_nonnegative
    old_bound complete_bound

def catalogueRemainderCharge
    {receipt : NavierFreeSurfaceResponseResidualSource.free_surface.response.Receipt}
    (setup : SetupWitness receipt) (sp st : Fin 3 → Fin 3 → ResidualPath.PhaseL2) : ℝ :=
  ∑ mode, RieszPrimitive.remainderCharge (originalParameters setup) (responseBand.frequency mode)
    (originalDuration receipt) (sp mode) (st mode)

/-- Source completion discharges this all-time, all-test representation from its arrays. -/
theorem catalogue_remainder_bound
    {receipt : NavierFreeSurfaceResponseResidualSource.free_surface.response.Receipt}
    (setup : SetupWitness receipt)
    (z : (mode : Fin 3) → ℝ → V (originalParameters setup).semanticPoint (responseBand.frequency mode))
    (hz : ∀ mode, Continuous (z mode)) (sp st : Fin 3 → Fin 3 → ResidualPath.PhaseL2)
    (represented : ∀ (mode : Fin 3) (theta : ℝ) (f g : Fin 2 → FreeSurfaceVertical.L2),
      RieszIdentity.defect (modeResidual setup mode theta) (z mode theta)
        (ResidualPath.primitiveTest (originalParameters setup) (responseBand.frequency mode) f g) =
      inner ℝ (ResidualMoments.path (sp mode) theta) (WithLp.toLp 2 f) +
        inner ℝ (ResidualMoments.path (st mode) theta) (WithLp.toLp 2 g)) :
    catalogueRemainder setup z ≤ catalogueRemainderCharge setup sp st := by
  apply Finset.sum_le_sum
  intro mode _
  exact RieszPrimitive.remainder_integral_bound _ _ _ (duration_positive setup)
    _ _ (modeResidual_continuous setup mode) (hz mode) _ _ (represented mode)

/-- The premise bounds the original momentum integral, not only the old charge. -/
theorem catalogue_evolution_bound {receipt : NavierFreeSurfaceResponseResidualSource.free_surface.response.Receipt}
    (setup : SetupWitness receipt) (reference : CompletedEvolution.SameDataWeakReference setup)
    (E0 U Qk : ℝ) (initial : CompletedEvolution.initialEnergy reference ≤ E0)
    (momentum : CompletedComponent.momentumIntegral setup ≤ U)
    (kinematic : CompletedComponentFields.kinematicIntegral setup ≤ Qk) :
    CompletedEvolution.cataloguePathEnergy reference ≤
      4 * E0 + 4 * U + 8 * originalDuration receipt * Qk := by
  have bound := CompletedEvolution.catalogue_path_energy_bound setup reference E0 U 0 Qk
    initial (by simpa only [add_zero] using momentum) kinematic
  simpa only [add_zero] using bound

theorem catalogue_evolution_of_bracket
    {receipt : NavierFreeSurfaceResponseResidualSource.free_surface.response.Receipt}
    (setup : SetupWitness receipt)
    (z : (mode : Fin 3) → ℝ → V (originalParameters setup).semanticPoint (responseBand.frequency mode))
    (hz : ∀ mode, Continuous (z mode)) (Q0 QS : ℝ)
    (old_bound : CompletedComponent.momentumIntegral setup ≤ Q0)
    (complete_bound : catalogueRemainder setup z ≤ QS)
    (reference : CompletedEvolution.SameDataWeakReference setup) (E0 Qk : ℝ)
    (initial : CompletedEvolution.initialEnergy reference ≤ E0)
    (kinematic : CompletedComponentFields.kinematicIntegral setup ≤ Qk) :
    CompletedEvolution.cataloguePathEnergy reference ≤
      4 * E0 + 4 * upper Q0 (cataloguePairing setup z) QS + 8 * originalDuration receipt * Qk := by
  have bracket := catalogue_bracket setup z hz Q0 QS old_bound complete_bound
  exact catalogue_evolution_bound setup reference E0 _ Qk initial bracket.2.2.1 kinematic

end
end Navier.FreeSurfaceResponseResidualSource.RieszBracket
