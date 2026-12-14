import Navier.FreeSurfaceResponseResidualSource.PhysicalChargeLedger

/-! Each native accumulator channel is the exact weighted physical density
charge of its six source-derived visits. The factors remain the conservative
source factors; this is not an equality with a momentum dual norm. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section
open Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open Navier.FreeSurfaceResponse ResidualPath
open TraversalContext ChargeWitness ChargeLedger PhysicalChargeLedgerLookup PhysicalChargeLedgerPhase

def poloidal (receipt : Receipt) (setup : SetupWitness receipt) (mode : Fin 3) : Fin 3 → PhaseL2 :=
  fun power => ResidualPath.poloidalFields (originalParameters setup) (responseBand.frequency mode)
    (PhysicalAssemblyFields.w receipt mode power) (PhysicalAssemblyFields.rate receipt mode power)
    (PhysicalAssemblyFields.height receipt mode power) (PhysicalLoad.coefficient receipt mode power)

def transverse (receipt : Receipt) (setup : SetupWitness receipt) (mode : Fin 3) : Fin 3 → PhaseL2 :=
  fun power => ResidualPath.transverseFields (originalParameters setup) (responseBand.frequency mode)
    (PhysicalAssemblyFields.potential receipt mode power) (PhysicalAssemblyFields.potentialRate receipt mode power)
    (PhysicalLoad.coefficient receipt mode power)

def kinematic (receipt : Receipt) (mode : Fin 3) : Fin 3 → PhaseVector :=
  fun power => ResidualPath.kinematic (PhysicalAssemblyFields.w receipt mode power)
    (PhysicalAssemblyFields.heightRate receipt mode power)

def densityIntegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (duration : ℝ) (weight : Fin 3 → ℝ) (fields : Fin 3 → Fin 3 → E) : ℝ :=
  ∫ time in (0 : ℝ)..duration,
    ∑ mode : Fin 3, weight mode * ‖ResidualMoments.path (fields mode) (time/duration)‖^2

theorem densityIntegral_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (duration : ℝ) (positive : 0 < duration) (weight : Fin 3 → ℝ) (fields : Fin 3 → Fin 3 → E) :
    densityIntegral duration weight fields =
      ∑ mode : Fin 3, duration * weight mode * ResidualMoments.gram (fields mode) := by
  unfold densityIntegral
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro mode _
    rw [intervalIntegral.integral_const_mul, ResidualMoments.physical_norm_square_integral duration positive]
    ring
  · intro mode _
    exact Continuous.intervalIntegrable (by dsimp [ResidualMoments.path]; fun_prop) _ _

def poloidalIntegral {receipt : Receipt} (setup : SetupWitness receipt) : ℝ :=
  densityIntegral (originalDuration receipt)
    (fun mode => ResidualDualBound.poloidalFactor (originalParameters setup) (responseBand.frequency mode))
    (poloidal receipt setup)

def transverseIntegral {receipt : Receipt} (setup : SetupWitness receipt) : ℝ :=
  densityIntegral (originalDuration receipt)
    (fun mode => ResidualDualBound.transverseFactor (originalParameters setup) (responseBand.frequency mode))
    (transverse receipt setup)

def kinematicIntegral {receipt : Receipt} (setup : SetupWitness receipt) : ℝ :=
  densityIntegral (originalDuration receipt)
    (fun mode => (originalParameters setup).restoring (responseBand.frequency mode)) (kinematic receipt)

theorem poloidal_coefficients {receipt : Receipt} {setup : SetupWitness receipt}
    (visits : Visits setup 6) (mode : Fin 3) :
    PhysicalAssembly.poloidalCoefficients setup.inputs mode
      (fun phase => current visits (PhysicalAssemblyFields.visit mode phase)) = poloidal receipt setup mode := by
  have result := PhysicalAssembly.poloidal_phase mode
    (fun phase => base visits (PhysicalAssemblyFields.visit mode phase))
    (fun phase => current visits (PhysicalAssemblyFields.visit mode phase))
    (fun phase => context visits (PhysicalAssemblyFields.visit mode phase))
    (fun phase => columns visits (PhysicalAssemblyFields.visit mode phase) 0)
  unfold poloidal
  rw [PhysicalAssemblyFields.parameters_original] at result
  exact result

theorem transverse_coefficients {receipt : Receipt} {setup : SetupWitness receipt}
    (visits : Visits setup 6) (mode : Fin 3) :
    PhysicalAssembly.transverseCoefficients setup.inputs
      (fun phase => current visits (PhysicalAssemblyFields.visit mode phase)) = transverse receipt setup mode := by
  have result := PhysicalAssembly.transverse_phase mode
    (fun phase => base visits (PhysicalAssemblyFields.visit mode phase))
    (fun phase => current visits (PhysicalAssemblyFields.visit mode phase))
    (fun phase => context visits (PhysicalAssemblyFields.visit mode phase))
    (fun phase => columns visits (PhysicalAssemblyFields.visit mode phase) 1)
  unfold transverse
  rw [PhysicalAssemblyFields.parameters_original] at result
  exact result

theorem kinematic_coefficients {receipt : Receipt} {setup : SetupWitness receipt}
    (visits : Visits setup 6) (mode : Fin 3) :
    PhysicalAssembly.kinematicCoefficients setup.inputs
      (fun phase => current visits (PhysicalAssemblyFields.visit mode phase)) = kinematic receipt mode := by
  exact PhysicalAssembly.kinematic_phase mode
    (fun phase => base visits (PhysicalAssemblyFields.visit mode phase))
    (fun phase => current visits (PhysicalAssemblyFields.visit mode phase))
    (fun phase => context visits (PhysicalAssemblyFields.visit mode phase))
    (fun phase => columns visits (PhysicalAssemblyFields.visit mode phase) 2)

theorem component_quotient_eq_phases {receipt : Receipt} {setup : SetupWitness receipt}
    (visits : Visits setup 6) (channel : Fin 3) :
    (visits.total channel : ℚ)/(denote setup.denominator : ℚ) =
      ∑ mode : Fin 3, phaseContribution visits mode channel := by
  rw [total_eq_sum, sum_visits]
  simp only [Int.cast_sum, Finset.sum_div, phaseContribution]

theorem poloidal_quotient {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) :
    (((visits.total 0 : ℚ)/(denote setup.denominator : ℚ) : ℚ) : ℝ) = poloidalIntegral setup := by
  rw [component_quotient_eq_phases, Rat.cast_sum]
  unfold poloidalIntegral
  rw [densityIntegral_eq_sum _ (duration_positive setup)]
  apply Finset.sum_congr rfl
  intro mode _
  rw [poloidal_phase_charge, poloidal_coefficients]

theorem transverse_quotient {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) :
    (((visits.total 1 : ℚ)/(denote setup.denominator : ℚ) : ℚ) : ℝ) = transverseIntegral setup := by
  rw [component_quotient_eq_phases, Rat.cast_sum]
  unfold transverseIntegral
  rw [densityIntegral_eq_sum _ (duration_positive setup)]
  apply Finset.sum_congr rfl
  intro mode _
  rw [transverse_phase_charge, transverse_coefficients]

theorem kinematic_quotient {receipt : Receipt} {setup : SetupWitness receipt} (visits : Visits setup 6) :
    (((visits.total 2 : ℚ)/(denote setup.denominator : ℚ) : ℚ) : ℝ) = kinematicIntegral setup := by
  rw [component_quotient_eq_phases, Rat.cast_sum]
  unfold kinematicIntegral
  rw [densityIntegral_eq_sum _ (duration_positive setup)]
  apply Finset.sum_congr rfl
  intro mode _
  rw [kinematic_phase_charge, kinematic_coefficients]

end
end Navier.FreeSurfaceResponseResidualSource.CompletedComponentFields
