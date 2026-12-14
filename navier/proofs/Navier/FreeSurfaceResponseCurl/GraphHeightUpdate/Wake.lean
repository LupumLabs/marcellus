import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Projection
import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.WakeRetained

/-! Continuation of the source height update on the retained band and on the
finite canonical support of the generated height spectrum. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Continuation GraphWindImpulse
open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponseSource Capture
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceHorizontalRealization
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def retainedRational (c : Trajectory) : Modal.PhaseLimbs :=
  fun m ph => (retainedPhaseLimbs c m ph).1

def retainedInverseRootTwo (c : Trajectory) : Modal.PhaseLimbs :=
  fun m ph => (retainedPhaseLimbs c m ph).2

def retainedInitialHeightPhases (c : Trajectory) (m : Fin 3) : PhaseVector :=
  WithLp.toLp 2 (Modal.scalePhases Modal.unitInitial (retainedRational c m) (retainedInverseRootTwo c m) heightRow)

theorem retainedInitialHeightPhases_eq (c : Trajectory) (m : Fin 3) :
    retainedInitialHeightPhases c m = phaseVector (spectrum c) (responseBand.frequency m).wavevector := by
  apply PiLp.ext
  intro ph
  simp [retainedInitialHeightPhases, Modal.scalePhases, Modal.unitInitial, Modal.phaseValue,
    retainedRational, retainedInverseRootTwo, retainedPhaseLimbs, phaseVector_apply, div_eq_mul_inv, mul_comm]

theorem retainedInitialHeightPhases_apply (c : Trajectory) (m : Fin 3) (ph : Fin 2) :
    retainedInitialHeightPhases c m ph =
      Modal.phaseValue (retainedPhaseLimbs c m ph).1 (retainedPhaseLimbs c m ph).2 := by
  simp [retainedInitialHeightPhases, Modal.scalePhases, Modal.unitInitial,
    retainedRational, retainedInverseRootTwo]

def installedFirst (c : Trajectory) : Feedback.ImpulseEndpoint :=
  installHeight (Feedback.beforeFirst c) (retainedRational c) (retainedInverseRootTwo c)

theorem installedFirst_velocity (c : Trajectory) :
    (installedFirst c).velocity c.parameters c.order = c.velocity 1 :=
  (installHeight_velocity _ _ _ _ _).trans (Feedback.beforeFirst_velocity c)

theorem installedFirst_height (c : Trajectory) (x : Horizontal) :
    Wake.surface c.parameters (installedFirst c).state x - c.graph 1 x = retainedField c x := by
  rw [← congrFun (Feedback.beforeFirst_surface c) x]
  have surface := installHeight_surface (Feedback.beforeFirst c) (retainedRational c)
    (retainedInverseRootTwo c) c.parameters x
  change Wake.surface c.parameters (installedFirst c).state x - _ = _ at surface
  rw [surface, retainedField_eq_phase]
  unfold Wake.surface
  congr 1
  funext m
  rw [Modal.bandInitial_coefficients, ← retainedInitialHeightPhases_eq]
  rfl

/-- Exactly one representative for each nonzero generated Fourier pair. -/
abbrev GeneratedWave (c : Trajectory) := {k : Wavevector // k ∈ generatedWaves c}

def generatedFrequency {c : Trajectory} (k : GeneratedWave c) : Frequency :=
  ⟨k.1, generatedWave_nonzero k.2⟩

def generatedRational {c : Trajectory} (k : GeneratedWave c) (ph : Fin 2) : ℚ :=
  (phaseLimbs (spectrum c) k.1 ph).1

def generatedInverseRootTwo {c : Trajectory} (k : GeneratedWave c) (ph : Fin 2) : ℚ :=
  (phaseLimbs (spectrum c) k.1 ph).2

def generatedInitial {c : Trajectory} (k : GeneratedWave c) : Coefficients :=
  Modal.scalePhases Modal.unitInitial (generatedRational k) (generatedInverseRootTwo k)

def generatedInitialHeightPhases {c : Trajectory} (k : GeneratedWave c) : PhaseVector :=
  WithLp.toLp 2 (generatedInitial k heightRow)

theorem generatedInitialHeightPhases_eq {c : Trajectory} (k : GeneratedWave c) :
    generatedInitialHeightPhases k = phaseVector (spectrum c) k.1 := by
  apply PiLp.ext
  intro ph
  simp [generatedInitialHeightPhases, generatedInitial, Modal.scalePhases, Modal.unitInitial, Modal.phaseValue,
    generatedRational, generatedInverseRootTwo, phaseVector_apply, div_eq_mul_inv, mul_comm]

theorem generatedInitialHeightPhases_apply {c : Trajectory} (k : GeneratedWave c) (ph : Fin 2) :
    generatedInitialHeightPhases k ph =
      Modal.phaseValue (phaseLimbs (spectrum c) k.1 ph).1 (phaseLimbs (spectrum c) k.1 ph).2 := by
  simp [generatedInitialHeightPhases, generatedInitial, Modal.scalePhases, Modal.unitInitial,
    generatedRational, generatedInverseRootTwo]

theorem generatedInitial_height (c : Trajectory) (x : Horizontal) :
    generatedField c x =
      ∑ k : GeneratedWave c,
        height (generatedFrequency k).wavevector (generatedInitialHeightPhases k) (c.parameters.fundamental • x) := by
  rw [generatedField_eq_phase, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro k _
  rw [generatedInitialHeightPhases_eq]
  rfl

theorem generatedInitial_velocity {c : Trajectory} (k : GeneratedWave c) (i : Fin 8) (ph : Fin 2) :
    generatedInitial k (poloidalRow i) ph = 0 ∧ generatedInitial k (transverseRow i) ph = 0 := by
  simp [generatedInitial, Modal.scalePhases, Modal.unitInitial]

/-- Source-supplied parameters and time steps, with separate modal solve
certificates for every generated pair. -/
structure JoinedStep (first next : Trajectory) where
  retained : RetainedWake first next (retainedRational first) (retainedInverseRootTwo first)
  generatedSteps : ∀ k : GeneratedWave first, Modal.UnitStep (sourceCell next) (generatedFrequency k)

namespace JoinedStep

variable {first next : Trajectory}

def retainedHeightPhases (wake : JoinedStep first next) (m : Fin 3) : PhaseVector :=
  wake.retained.heightPhases m

def retainedSurface (wake : JoinedStep first next) (x : Horizontal) : ℝ :=
  wake.retained.surfaceDifference x

theorem retainedSurface_eq_phase (wake : JoinedStep first next) (x : Horizontal) :
    wake.retainedSurface x = physicalHeight next.parameters wake.retainedHeightPhases x :=
  wake.retained.surfaceDifference_eq_phase x

def generatedStage (wake : JoinedStep first next) (k : GeneratedWave first) (j : Fin 2) : Coefficients :=
  Modal.scalePhases ((wake.generatedSteps k).stage j) (generatedRational k) (generatedInverseRootTwo k)

def generatedHeightPhases (wake : JoinedStep first next) (k : GeneratedWave first) : PhaseVector :=
  WithLp.toLp 2 (wake.generatedStage k (lastStage (sourceCell next).method) heightRow)

def retainedHeightLimbs (wake : JoinedStep first next) (m : Fin 3) (ph : Fin 2) : ℚ × ℚ :=
  let transfer := (wake.retained.unitSteps m).endpoint heightRow
  (retainedRational first m ph * transfer, retainedInverseRootTwo first m ph * transfer)

def generatedHeightLimbs (wake : JoinedStep first next) (k : GeneratedWave first) (ph : Fin 2) : ℚ × ℚ :=
  let transfer := (wake.generatedSteps k).endpoint heightRow
  (generatedRational k ph * transfer, generatedInverseRootTwo k ph * transfer)

theorem retainedHeightPhases_apply (wake : JoinedStep first next) (m : Fin 3) (ph : Fin 2) :
    wake.retainedHeightPhases m ph =
      Modal.phaseValue (wake.retainedHeightLimbs m ph).1 (wake.retainedHeightLimbs m ph).2 := by
  simp only [retainedHeightPhases, RetainedWake.heightPhases, PiLp.toLp_apply, Modal.scalePhases,
    retainedHeightLimbs, Modal.phaseValue, Rat.cast_mul]
  ring

theorem generatedHeightPhases_apply (wake : JoinedStep first next) (k : GeneratedWave first) (ph : Fin 2) :
    wake.generatedHeightPhases k ph =
      Modal.phaseValue (wake.generatedHeightLimbs k ph).1 (wake.generatedHeightLimbs k ph).2 := by
  simp only [generatedHeightPhases, generatedStage, PiLp.toLp_apply, Modal.scalePhases,
    generatedHeightLimbs, Modal.UnitStep.endpoint, Modal.phaseValue, Rat.cast_mul]
  ring

def generatedSurface (wake : JoinedStep first next) (x : Horizontal) : ℝ :=
  ∑ k : GeneratedWave first,
    height (generatedFrequency k).wavevector (wake.generatedHeightPhases k) (next.parameters.fundamental • x)

/-- Each generated mode satisfies the original Galerkin weak rows at its
own frequency, including the zero transverse rows. -/
theorem generated_rows (wake : JoinedStep first next) (k : GeneratedWave first) (j : Fin 2) (r : Fin 17)
    (ph : Fin 2) (time : j.val < stageCount (sourceCell next).method) (active : (sourceCell next).ActiveRow r) :
    Modal.physicalStageRow (sourceCell next) (generatedFrequency k) (generatedInitial k)
      (wake.generatedStage k) j r ph = 0 :=
  (wake.generatedSteps k).physical_rows (generatedRational k) (generatedInverseRootTwo k) j r ph time active

theorem generated_stage_transverse (wake : JoinedStep first next) (k : GeneratedWave first)
    (j : Fin 2) (i : Fin 8) (ph : Fin 2) :
    wake.generatedStage k j (transverseRow i) ph = 0 := by
  simp [generatedStage, Modal.scalePhases]

def generatedInstallEnergy (first next : Trajectory) : ℝ :=
  ∑ k : GeneratedWave first, Modal.energy (sourceCell next) (generatedFrequency k) (generatedInitial k)

def generatedEndpointEnergy (wake : JoinedStep first next) : ℝ :=
  ∑ k : GeneratedWave first,
    Modal.energy (sourceCell next) (generatedFrequency k) (wake.generatedStage k (lastStage (sourceCell next).method))

theorem generated_energy_nonincrease (wake : JoinedStep first next) :
    wake.generatedEndpointEnergy ≤ generatedInstallEnergy first next := by
  unfold generatedEndpointEnergy generatedInstallEnergy
  apply Finset.sum_le_sum
  intro k _
  exact (wake.generatedSteps k).energy_nonincrease (generatedRational k) (generatedInverseRootTwo k)
    next.duration_pos

def retainedInstallEnergy (first next : Trajectory) : ℝ :=
  (Wake.slab (sourceCell next)).energy (Modal.bandInitial (retainedRational first) (retainedInverseRootTwo first))

def retainedEndpointEnergy (wake : JoinedStep first next) : ℝ :=
  (Wake.slab (sourceCell next)).energy (wake.retained.difference (lastStage (sourceCell next).method))

theorem retained_energy_nonincrease (wake : JoinedStep first next) :
    wake.retainedEndpointEnergy ≤ retainedInstallEnergy first next :=
  Wake.energy_nonincrease (sourceCell next) _ wake.retained.difference wake.retained.difference_homogeneous
    next.duration_pos

end JoinedStep
end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
