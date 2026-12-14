import Navier.FreeSurfaceResponseResidualSource.CompletedComponent
import Navier.FreeSurfaceResponseResidualSource.PhysicalPathComparison
import Navier.Semantics.FreeSurfaceModalPathEnergy

/-! Actual returned component charges control the original catalogue path. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.CompletedEvolution

open Set Filter MeasureTheory Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open Navier.FreeSurfaceResponse TraversalContext ChargeWitness PhysicalChargeLedgerPhase
open PhysicalPath PhysicalPathComparison FreeSurfaceModalPathEnergy
open scoped Topology ENNReal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

noncomputable section
open free_surface.response.residual

structure SameDataWeakReference {receipt : Receipt} (setup : SetupWitness receipt) where
  form : (mode : Fin 3) → ℝ → W (originalParameters setup).semanticPoint (responseBand.frequency mode)
  state : (mode : Fin 3) → ℝ → X (originalParameters setup).semanticPoint (responseBand.frequency mode)
  memLp : ∀ mode, MemLp (form mode) 2 (timeMeasure 0 (originalDuration receipt))
  weak : ∀ mode, HasWeakTimeDerivative _ (responseBand.frequency mode) 0 (originalDuration receipt)
    (form mode) (FreeSurfaceModeWeakEnergy.evolutionRhs _ _ (nativeLoad setup mode) (form mode))
  continuous : ∀ mode, ContinuousOn (state mode) (Icc 0 (originalDuration receipt))
  represents : ∀ mode, state mode =ᵐ[timeMeasure 0 (originalDuration receipt)]
    fun time => stateInclusion _ _ (form mode time)

def errorForm {receipt : Receipt} {setup : SetupWitness receipt} (reference : SameDataWeakReference setup)
    (mode : Fin 3) : ℝ → W (originalParameters setup).semanticPoint (responseBand.frequency mode) :=
  reference.form mode - candidateForm setup mode

def errorState {receipt : Receipt} {setup : SetupWitness receipt} (reference : SameDataWeakReference setup)
    (mode : Fin 3) : ℝ → X (originalParameters setup).semanticPoint (responseBand.frequency mode) :=
  reference.state mode - candidateState setup mode

def initialEnergy {receipt : Receipt} {setup : SetupWitness receipt} (reference : SameDataWeakReference setup) : ℝ :=
  ∑ mode : Fin 3, ‖errorState reference mode 0‖^2

def cataloguePathEnergy {receipt : Receipt} {setup : SetupWitness receipt} (reference : SameDataWeakReference setup) : ℝ :=
  sSup ((fun time => ∑ mode : Fin 3, ‖errorState reference mode time‖^2) '' Icc 0 (originalDuration receipt)) +
    ∫ time in (0 : ℝ)..originalDuration receipt, ∑ mode : Fin 3,
      ‖formVelocity _ (responseBand.frequency mode) (errorForm reference mode time)‖^2

def modeMomentumIntegral {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) : ℝ :=
  ∫ time in (0 : ℝ)..originalDuration receipt, ‖nativeMomentumDefect setup mode time‖^2

def modeKinematicIntegral {receipt : Receipt} (setup : SetupWitness receipt) (mode : Fin 3) : ℝ :=
  ∫ time in (0 : ℝ)..originalDuration receipt,
    ‖physicalKinematicInsert (originalParameters setup).semanticPoint (responseBand.frequency mode)
      (nativeKinematicDefect (receipt := receipt) mode time)‖^2

theorem momentumIntegral_eq_sum {receipt : Receipt} (setup : SetupWitness receipt) :
    CompletedComponent.momentumIntegral setup = ∑ mode : Fin 3, modeMomentumIntegral setup mode := by
  unfold CompletedComponent.momentumIntegral
  rw [intervalIntegral.integral_finsetSum]
  · rfl
  · intro mode _
    exact Continuous.intervalIntegrable ((nativeMomentumDefect_continuous setup mode).norm.pow 2) _ _

theorem kinematicIntegral_eq_sum {receipt : Receipt} (setup : SetupWitness receipt) :
    CompletedComponentFields.kinematicIntegral setup = ∑ mode : Fin 3, modeKinematicIntegral setup mode := by
  have pointwise (mode : Fin 3) (time : ℝ) :
      ‖physicalKinematicInsert (originalParameters setup).semanticPoint (responseBand.frequency mode)
        (nativeKinematicDefect (receipt := receipt) mode time)‖^2 =
      (originalParameters setup).restoring (responseBand.frequency mode) *
        ‖nativeKinematicDefect (receipt := receipt) mode time‖^2 := by
    rw [physicalKinematicInsert_norm, mul_pow,
      Real.sq_sqrt (restoringWeight_pos _ _).le,
      (originalParameters setup).coefficient_adapter (responseBand.frequency mode) |>.2.2.2.2.2]
  unfold CompletedComponentFields.kinematicIntegral CompletedComponentFields.densityIntegral
  change (∫ time in (0 : ℝ)..originalDuration receipt, ∑ mode : Fin 3,
    (originalParameters setup).restoring (responseBand.frequency mode) *
      ‖nativeKinematicDefect (receipt := receipt) mode time‖^2) = _
  simp_rw [← pointwise]
  rw [intervalIntegral.integral_finsetSum]
  · rfl
  · intro mode _
    exact Continuous.intervalIntegrable
      (((physicalKinematicInsert _ _).continuous.comp (nativeKinematicDefect_continuous mode)).norm.pow 2) _ _

private theorem intervalIntegrable_of_time {F : Type*} [NormedAddCommGroup F]
    {a b : ℝ} {f : ℝ → F} (hf : Integrable f (timeMeasure a b)) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  change IntegrableOn f (Icc a b) at hf
  exact hf.mono_set (uIoc_subset_uIcc.trans (by rw [uIcc_of_le hab]))

theorem cataloguePathEnergy_le_sum {receipt : Receipt} {setup : SetupWitness receipt}
    (reference : SameDataWeakReference setup) :
    cataloguePathEnergy reference ≤ ∑ mode : Fin 3,
      pathEnergy (originalParameters setup).semanticPoint (responseBand.frequency mode) 0 (originalDuration receipt)
        (errorForm reference mode) (errorState reference mode) := by
  have continuous (mode : Fin 3) : ContinuousOn (errorState reference mode) (Icc 0 (originalDuration receipt)) :=
    (reference.continuous mode).sub (candidateState_continuous setup mode).continuousOn
  have bounded (mode : Fin 3) : BddAbove ((fun time => ‖errorState reference mode time‖^2) ''
      Icc 0 (originalDuration receipt)) :=
    (isCompact_Icc.image_of_continuousOn ((continuous mode).norm.pow 2)).bddAbove
  have supremum : sSup ((fun time => ∑ mode : Fin 3, ‖errorState reference mode time‖^2) ''
      Icc 0 (originalDuration receipt)) ≤ ∑ mode : Fin 3,
        sSup ((fun time => ‖errorState reference mode time‖^2) '' Icc 0 (originalDuration receipt)) := by
    have nonempty : (Icc (0 : ℝ) (originalDuration receipt)).Nonempty :=
      ⟨0, le_rfl, (duration_positive setup).le⟩
    apply csSup_le (nonempty.image _)
    rintro _ ⟨time, inside, rfl⟩
    exact Finset.sum_le_sum (fun mode _ => le_csSup (bounded mode) ⟨time, inside, rfl⟩)
  have dissipation (mode : Fin 3) : IntervalIntegrable
      (fun time => ‖formVelocity _ (responseBand.frequency mode) (errorForm reference mode time)‖^2)
      volume 0 (originalDuration receipt) :=
    intervalIntegrable_of_time (FreeSurfaceModeWeakEnergy.dissipation_integrable _ _
      ((reference.memLp mode).sub (candidateForm_memLp setup mode))) (duration_positive setup).le
  unfold cataloguePathEnergy
  calc
    _ ≤ (∑ mode : Fin 3, sSup ((fun time => ‖errorState reference mode time‖^2) ''
        Icc 0 (originalDuration receipt))) +
        ∫ time in (0 : ℝ)..originalDuration receipt, ∑ mode : Fin 3,
          ‖formVelocity _ (responseBand.frequency mode) (errorForm reference mode time)‖^2 :=
      add_le_add supremum le_rfl
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun mode _ => dissipation mode)]
      simp only [pathEnergy, Finset.sum_add_distrib]

theorem catalogue_path_energy_bound {receipt : Receipt} (setup : SetupWitness receipt)
    (reference : SameDataWeakReference setup) (E0 Qp Qt Qk : ℝ)
    (initial : initialEnergy reference ≤ E0)
    (momentum : CompletedComponent.momentumIntegral setup ≤ Qp + Qt)
    (kinematic : CompletedComponentFields.kinematicIntegral setup ≤ Qk) :
    cataloguePathEnergy reference ≤ 4 * E0 + 4 * (Qp + Qt) + 8 * originalDuration receipt * Qk := by
  have modeBound (mode : Fin 3) :
      pathEnergy (originalParameters setup).semanticPoint (responseBand.frequency mode) 0 (originalDuration receipt)
        (errorForm reference mode) (errorState reference mode) ≤
      4 * ‖errorState reference mode 0‖^2 + 4 * modeMomentumIntegral setup mode +
        8 * originalDuration receipt * modeKinematicIntegral setup mode := by
    have trace := error_trace_and_original_initial setup mode (reference.form mode) (reference.state mode)
      (reference.continuous mode) (reference.represents mode) (‖errorState reference mode 0‖^2) le_rfl
    have bound := mixed_path_energy_bound (originalParameters setup).semanticPoint (responseBand.frequency mode)
      (E0 := ‖errorState reference mode 0‖^2) (Qm := modeMomentumIntegral setup mode)
      (Qk := modeKinematicIntegral setup mode) (duration_positive setup)
      (errorForm reference mode) (errorState reference mode) (-nativeMomentumDefect setup mode)
      (nativeKinematicDefect (receipt := receipt) mode)
      ((reference.memLp mode).sub (candidateForm_memLp setup mode)) (nativeMomentumDefect_memLp setup mode).neg
      (nativeKinematicDefect_memLp mode) (reference_subtraction setup mode _ (reference.memLp mode) (reference.weak mode))
      trace.1 trace.2.1 le_rfl (by simp [modeMomentumIntegral]) le_rfl
    simpa only [sub_zero] using bound
  have bound := (cataloguePathEnergy_le_sum reference).trans
    (Finset.sum_le_sum (fun mode _ => modeBound mode))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at bound
  have momentumSum : (∑ mode : Fin 3, modeMomentumIntegral setup mode) ≤ Qp + Qt := by
    rw [← momentumIntegral_eq_sum]
    exact momentum
  have kinematicSum : (∑ mode : Fin 3, modeKinematicIntegral setup mode) ≤ Qk := by
    rw [← kinematicIntegral_eq_sum]
    exact kinematic
  exact bound.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left initial (by norm_num))
      (mul_le_mul_of_nonneg_left momentumSum (by norm_num)))
    (mul_le_mul_of_nonneg_left kinematicSum (mul_nonneg (by norm_num) (duration_positive setup).le)))

/-- Actual history and finish derive the source setup before references are quantified. -/
theorem finish_conditional_evolution_bound (receipt : Receipt) (owner : ResidualAssessment)
    (charge : SquaredResidualCharge) (history : OwnerHistory.History receipt owner)
    (called : ResidualAssessment.finish owner = ok (.Complete charge)) :
    ∃ setup : SetupWitness receipt, CompletedComponent.Meaning setup charge ∧
      ∀ (reference : SameDataWeakReference setup) (E0 : ℝ), initialEnergy reference ≤ E0 →
        cataloguePathEnergy reference ≤ 4 * E0 +
          4 * ((Readouts.componentQ charge 0 : ℝ) + (Readouts.componentQ charge 1 : ℝ)) +
          8 * originalDuration receipt * (Readouts.componentQ charge 2 : ℝ) := by
  obtain ⟨setup, meaning⟩ := CompletedComponent.finish_components receipt owner charge history called
  refine ⟨setup, meaning, ?_⟩
  intro reference E0 initial
  exact catalogue_path_energy_bound setup reference E0 _ _ _ initial meaning.momentum_bound meaning.kinematic.ge

end
end Navier.FreeSurfaceResponseResidualSource.CompletedEvolution
