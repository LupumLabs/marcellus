import Navier.Semantics.FreeSurfaceModeTraction
import Navier.Semantics.FreeSurfaceWeightedPointSlope

/-! A dimensional water tuple instantiates the analytic lane without native admission. -/

namespace Navier.Semantics.FreeSurfacePositiveParametersRegressions

open FreeSurfacePhysical FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def waterPoint : PositivePoint :=
  ⟨⟨5, 1000, 1 / 1000, 981 / 100, 72 / 1000⟩, by constructor <;> norm_num⟩

def unitFrequency : Frequency := ⟨![1, 0], by
  intro zero
  have first := congrFun zero 0
  norm_num at first⟩

theorem unitFrequency_waveNumber : waveNumber unitFrequency = 1 := by
  norm_num [waveNumber, waveSquare, unitFrequency]

theorem water_outside_native_box : ¬InBox waterPoint.1 := by
  intro admitted
  have viscosity := admitted.viscosity.1
  norm_num [waterPoint, lower] at viscosity

theorem water_restoring_weight : restoringWeight waterPoint unitFrequency = 1226259 / 125 := by
  norm_num [restoringWeight, unitFrequency_waveNumber, waterPoint]

theorem water_physical_energy (u : H waterPoint unitFrequency) (eta : PhaseVector) :
    ‖encodeState waterPoint unitFrequency u eta‖ ^ 2 =
      ‖u‖ ^ 2 + (1226259 / 125 : ℝ) * ‖eta‖ ^ 2 := by
  rw [encodeState_norm_sq, water_restoring_weight]

def verticalPhases : PhaseVector := WithLp.toLp 2 ![(2 : ℝ), -4]
def transversePhases : PhaseVector := WithLp.toLp 2 ![(3 : ℝ), -5]

def waterVelocity : V waterPoint unitFrequency :=
  WithLp.toLp 2 (fun i => strainCoordinates waterPoint unitFrequency
    (WithLp.toLp 2 ![verticalPhases i • one, transversePhases i • one]))

private theorem waterVelocity_coordinates (i : Fin 2) :
    (strainCoordinates waterPoint unitFrequency).symm (waterVelocity i) =
      WithLp.toLp 2 ![verticalPhases i • one, transversePhases i • one] :=
  (strainCoordinates waterPoint unitFrequency).symm_apply_apply _

private theorem trace_K_one : trace (K one) = 1 / 2 := by
  have balance := primitive_inner_balance one one
  rw [real_inner_comm one (K one), trace_one] at balance
  change trace (K one) + trace (K one) = 1 * 1 at balance
  linarith

theorem water_physical_traces :
    normalVelocityTrace waterPoint unitFrequency waterVelocity = WithLp.toLp 2 ![(1 : ℝ), -2] ∧
      longitudinalVelocityTrace waterPoint unitFrequency waterVelocity =
        WithLp.toLp 2 ![(-4 / 5 : ℝ), -2 / 5] ∧
      transverseVelocityTrace waterPoint unitFrequency waterVelocity = transversePhases := by
  refine ⟨?_, ?_, ?_⟩
  · apply PiLp.ext
    intro i
    rw [normalVelocityTrace_apply, waterVelocity_coordinates]
    change trace (K (verticalPhases i • one)) = _
    simp only [map_smul, smul_eq_mul, trace_K_one]
    fin_cases i <;> norm_num [verticalPhases]
  · rw [longitudinalVelocityTrace_apply]
    have potential : longitudinalPotentialTrace waterPoint unitFrequency waterVelocity =
        (1 / 5 : ℝ) • verticalPhases := by
      apply PiLp.ext
      intro i
      rw [longitudinalPotentialTrace_apply, waterVelocity_coordinates]
      change trace (verticalPhases i • one) / (waveNumber unitFrequency * waterPoint.1.depth) = _
      rw [map_smul, trace_one, unitFrequency_waveNumber]
      change verticalPhases i * 1 / (1 * 5) = (1 / 5 : ℝ) * verticalPhases i
      ring
    rw [potential]
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [phaseTurn_apply, verticalPhases]
  · apply PiLp.ext
    intro i
    rw [transverseVelocityTrace_apply, waterVelocity_coordinates]
    change trace (transversePhases i • one) = transversePhases i
    simp only [map_smul, smul_eq_mul, trace_one, mul_one]

theorem water_physical_traction_work :
    tractionLoad waterPoint unitFrequency
      (WithLp.toLp 2 ![(7 : ℝ), -11]) (WithLp.toLp 2 ![(13 : ℝ), -17])
      (WithLp.toLp 2 ![(19 : ℝ), -23]) waterVelocity = 987 / 5 := by
  rw [tractionLoad_apply, water_physical_traces.1, water_physical_traces.2.1,
    water_physical_traces.2.2]
  norm_num [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, transversePhases]

theorem water_weighted_tail_factor (R : ℕ) :
    FreeSurfaceWeightedPointSlope.tailFactor waterPoint R =
      500 / (9 * (1 + (R : ℝ) ^ 2)) := by
  unfold FreeSurfaceWeightedPointSlope.tailFactor waterPoint
  have positive : 0 < 1 + (R : ℝ) ^ 2 := by positivity
  field_simp [ne_of_gt positive]
  ring

example : FreeSurfaceModeFamily.Point = PositivePoint := rfl
example : FreeSurfaceHilbert.Point = FreeSurfaceHilbert.AdmittedPoint := rfl
example (p : FreeSurfaceHilbert.AdmittedPoint) :
    (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p).1 = p.1 := rfl

end
end Navier.Semantics.FreeSurfacePositiveParametersRegressions
