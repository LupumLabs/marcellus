import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Observer
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Receipt
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.SourceReceipt

/-! Report words for the retained and generated height corrections on a joined receipt pair. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open GraphWindImpulse (startSeconds)
open GraphFlux.ExactSpectrum (realRadical)
open GraphKinetic (signedWords signedWords_encloses)
open NavierHeightFootprintSource (exactMeanSign exactMeanSign_denotes)
open Navier.FreeSurfaceResponse
open Navier.Semantics FreeSurfaceHorizontalRealization
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

/-- Check the native row inputs before phase, energy, and Q96 arithmetic.
The finite index is the complete reference band, including any zero catalogue rows. -/
structure BandOperands.Matches {ι : Type*} (native : BandOperands ι) (band : Band ι)
    (installed following : ι → ObserverPhases) (installEnergy followingEnergy : ι → ℚ) : Prop where
  waves : ∀ i, footprintWavevector (native.wave i) = (band.frequency i).wavevector
  installed : native.installed = installed
  following : native.following = following
  installEnergy : native.installUnitEnergy = installEnergy
  followingEnergy : native.followingUnitEnergy = followingEnergy

namespace Run

variable {first second : Prepared}

structure ReportOperands (run : Run first second) where
  retained : BandOperands (Fin 3)
  generated : BandOperands (GeneratedWave run.firstTrajectory)

/-- Match the executing native wave words, phase limbs, and scalar unit
energies to the source-supported install and the joined Galerkin response. -/
def ReportOperands.Matches {run : Run first second} (native : ReportOperands run) : Prop :=
  native.retained.Matches responseBand
    (retainedPhaseLimbs run.firstTrajectory) run.joined.retainedHeightLimbs
    (JoinedStep.retainedUnitInstallEnergy run.secondTrajectory) run.joined.retainedUnitEndpointEnergy ∧
  native.generated.Matches (generatedBand run.firstTrajectory)
    (fun k => phaseLimbs (spectrum run.firstTrajectory) k.1) run.joined.generatedHeightLimbs
    (JoinedStep.generatedUnitInstallEnergy run.secondTrajectory) run.joined.generatedUnitEndpointEnergy

structure ReportOperands.Encloses {run : Run first second} (native : ReportOperands run) : Prop where
  committed : run.Valid
  retainedInstall : native.retained.installWords.Encloses run.firstTrajectory.parameters
    (fun x => GraphWindImpulse.Wake.surface run.firstTrajectory.parameters run.firstEndpoint.state x -
      run.firstTrajectory.graph 1 x)
    (JoinedStep.retainedInstallEnergy run.firstTrajectory run.secondTrajectory)
  generatedInstall : native.generated.installWords.Encloses run.firstTrajectory.parameters
    (generatedField run.firstTrajectory)
    (JoinedStep.generatedInstallEnergy run.firstTrajectory run.secondTrajectory)
  retainedFollowing : native.retained.followingWords.Encloses run.secondTrajectory.parameters
    run.joined.retainedSurface run.joined.retainedEndpointEnergy
  generatedFollowing : native.generated.followingWords.Encloses run.secondTrajectory.parameters
    run.joined.generatedSurface run.joined.generatedEndpointEnergy

/-- The sixteen directed intervals enclose the four physical metrics for
each band at installation and after the original following wind cell. -/
theorem successful_height_report (run : Run first second) (native : ReportOperands run)
    (checked : native.Matches) : native.Encloses := by
  let c := run.firstTrajectory
  let next := run.secondTrajectory
  let wake : JoinedStep c next := run.joined
  have valid := successful_commit_height run
  obtain ⟨retained, generated⟩ := checked
  have retainedInitial :
      (fun m => observerPhase (native.retained.installed m)) = retainedInitialHeightPhases c := by
    rw [retained.installed]
    funext m
    apply PiLp.ext
    intro ph
    exact (retainedInitialHeightPhases_apply c m ph).symm
  have generatedInitial :
      (fun k => observerPhase (native.generated.installed k)) = fun k => generatedInitialHeightPhases k := by
    rw [generated.installed]
    funext k
    apply PiLp.ext
    intro ph
    exact (generatedInitialHeightPhases_apply k ph).symm
  have retainedInitialAt (m : Fin 3) :
      observerPhase (native.retained.installed m) = retainedInitialHeightPhases c m :=
    congrFun retainedInitial m
  have generatedInitialAt (k : GeneratedWave c) :
      observerPhase (native.generated.installed k) = generatedInitialHeightPhases k :=
    congrFun generatedInitial k
  have retainedFollowing :
      (fun m => observerPhase (native.retained.following m)) = wake.retainedHeightPhases := by
    rw [retained.following]
    funext m
    apply PiLp.ext
    intro ph
    exact (wake.retainedHeightPhases_apply m ph).symm
  have generatedFollowing :
      (fun k => observerPhase (native.generated.following k)) = wake.generatedHeightPhases := by
    rw [generated.following]
    funext k
    apply PiLp.ext
    intro ph
    exact (wake.generatedHeightPhases_apply k ph).symm
  have retainedZero (m : Fin 3) (zero : native.retained.installed m = fun _ => (0, 0)) :
      native.retained.following m = fun _ => (0, 0) := by
    rw [retained.installed] at zero
    rw [retained.following]
    funext ph
    have atPhase : retainedPhaseLimbs c m ph = (0, 0) := congrFun zero ph
    change ((retainedPhaseLimbs c m ph).1 * _, (retainedPhaseLimbs c m ph).2 * _) = (0, 0)
    rw [atPhase]
    simp
  have generatedZero (k : GeneratedWave c) (zero : native.generated.installed k = fun _ => (0, 0)) :
      native.generated.following k = fun _ => (0, 0) := by
    rw [generated.installed] at zero
    rw [generated.following]
    funext ph
    have atPhase : phaseLimbs (spectrum c) k.1 ph = (0, 0) := congrFun zero ph
    change ((phaseLimbs (spectrum c) k.1 ph).1 * _, (phaseLimbs (spectrum c) k.1 ph).2 * _) = (0, 0)
    rw [atPhase]
    simp
  refine ⟨valid, ?_, ?_, ?_, ?_⟩
  · change (native.retained.elevationWords native.retained.installed native.retained.installUnitEnergy).Encloses
      c.parameters _ (JoinedStep.retainedInstallEnergy c next)
    have field :
        (fun x => GraphWindImpulse.Wake.surface c.parameters run.firstEndpoint.state x - c.graph 1 x) =
          fun x => bandHeight responseBand (fun m => observerPhase (native.retained.installed m))
            (c.parameters.fundamental • x) := by
      funext x
      rw [valid.firstHeight x, retainedField_eq_phase, retainedInitial]
      exact congrArg (fun a => physicalHeight c.parameters a x)
        (funext (retainedInitialHeightPhases_eq c)).symm
    have weights : native.retained.installUnitEnergy = JoinedStep.retainedUnitInstallEnergy next :=
      retained.installEnergy
    rw [field, JoinedStep.retainedInstallEnergy_eq_sum, ← weights]
    simpa only [retainedInitialAt] using
      native.retained.elevationWords_encloses c.parameters responseBand native.retained.installed
        native.retained.installUnitEnergy retained.waves (fun _ h => h)
  · change (native.generated.elevationWords native.generated.installed native.generated.installUnitEnergy).Encloses
      c.parameters (generatedField c) (JoinedStep.generatedInstallEnergy c next)
    have field : generatedField c =
        fun x => bandHeight (generatedBand c) (fun k => observerPhase (native.generated.installed k))
          (c.parameters.fundamental • x) := by
      funext x
      rw [generatedInitial_height, generatedInitial]
      rfl
    have weights : native.generated.installUnitEnergy = JoinedStep.generatedUnitInstallEnergy next :=
      generated.installEnergy
    rw [field, JoinedStep.generatedInstallEnergy_eq_sum, ← weights]
    simpa only [generatedInitialAt] using
      native.generated.elevationWords_encloses c.parameters (generatedBand c) native.generated.installed
        native.generated.installUnitEnergy generated.waves (fun _ h => h)
  · change (native.retained.elevationWords native.retained.following native.retained.followingUnitEnergy).Encloses
      next.parameters wake.retainedSurface wake.retainedEndpointEnergy
    have field : wake.retainedSurface =
        fun x => bandHeight responseBand (fun m => observerPhase (native.retained.following m))
          (next.parameters.fundamental • x) := by
      funext x
      rw [wake.retainedSurface_eq_phase, retainedFollowing]
      rfl
    have weights : native.retained.followingUnitEnergy = wake.retainedUnitEndpointEnergy :=
      retained.followingEnergy
    rw [field, wake.retainedEndpointEnergy_eq_sum, ← weights]
    simpa only [retainedInitialAt] using
      native.retained.elevationWords_encloses next.parameters responseBand native.retained.following
        native.retained.followingUnitEnergy retained.waves retainedZero
  · change (native.generated.elevationWords native.generated.following native.generated.followingUnitEnergy).Encloses
      next.parameters wake.generatedSurface wake.generatedEndpointEnergy
    have field : wake.generatedSurface =
        fun x => bandHeight (generatedBand c) (fun k => observerPhase (native.generated.following k))
          (next.parameters.fundamental • x) := by
      rw [generatedFollowing]
      rfl
    have weights : native.generated.followingUnitEnergy = wake.generatedUnitEndpointEnergy :=
      generated.followingEnergy
    rw [field, wake.generatedEndpointEnergy_eq_sum, ← weights]
    simpa only [generatedInitialAt] using
      native.generated.elevationWords_encloses next.parameters (generatedBand c) native.generated.following
        native.generated.followingUnitEnergy generated.waves generatedZero

/-- The native wet-depth sign admits the original dense source path, and its
reported words enclose the exact lower bound in metres. -/
theorem successful_wet_height_report (run : Run first second) (native : ReportOperands run)
    (checked : native.Matches) (wet : exactMeanSign (wetDepthLower run.firstTrajectory) = .gt) :
    let c := run.firstTrajectory
    let bound := realRadical (wetDepthLower c)
    (signedWords (wetDepthLower c)).Encloses bound ∧
      (∀ t ∈ Set.Icc (startSeconds c) (startSeconds c + wordValue c.receipt.duration.bits.val), ∀ x,
        bound ≤ c.parameters.physical.1.depth +
          GraphKinetic.storedGraph c.receipt c.admitted (t - startSeconds c) x ∧
        0 < c.parameters.physical.1.depth +
          GraphKinetic.storedGraph c.receipt c.admitted (t - startSeconds c) x) ∧
      native.Encloses := by
  intro c bound
  have positive : 0 < bound :=
    compare_gt_iff_gt.mp ((exactMeanSign_denotes _).symm.trans wet)
  refine ⟨signedWords_encloses _, ?_, successful_height_report run native checked⟩
  intro t inside x
  have lower := wetDepthLower_le_originalSeconds c inside x
  exact ⟨lower, positive.trans_le lower⟩

end Run
end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
