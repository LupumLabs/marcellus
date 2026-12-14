import Navier.Semantics.FreeSurfaceModeContinuousKinematics
import Navier.Semantics.FreeSurfaceModeTractionRegressions

/-! Nonunit modes, rough kinetic data, both phases and signed physical kinematics. -/

namespace Navier.Semantics.FreeSurfaceModeContinuousKinematicsRegressions

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeFamilyRegressions FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open FreeSurfaceModeTractionContinuous FreeSurfaceModeContinuousKinematics
open FreeSurfaceModeTractionRegressions
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def bothMovingPhases : PhaseVector := WithLp.toLp 2 ![(1 : ℝ), 1]

/-- The constant transverse tail prevents a form lift; both longitudinal phases move. -/
def roughMovingInitial (p : Point) (k : Frequency) : X p k :=
  encodeState p k (energyData p k (fun _ => one) (fun _ => one)) 0

theorem roughMovingInitial_normal_trace (p : Point) (k : Frequency) :
    normalTrace p k (velocity p k (roughMovingInitial p k)) = bothMovingPhases := by
  apply PiLp.ext
  intro i
  rw [roughMovingInitial, encodeState_velocity, normalTrace_energyData, trace_one]
  fin_cases i <;> rfl

theorem roughMovingInitial_not_form (p : Point) (k : Frequency) :
    ∀ w : W p k, stateInclusion p k w ≠ roughMovingInitial p k := by
  intro w same
  let d := (strainCoordinates p k).symm (formVelocity p k w 0)
  have decoded : FreeSurfaceHilbert.primitiveData d = WithLp.toLp 2 ![one, one] := by
    apply (massCoordinates p k).injective
    exact congrArg (fun x : X p k => velocity p k x 0) same
  have constant : K (d 1) = one := congrArg (fun x : Data => x 1) decoded
  exact one_not_range_K ⟨d 1, constant⟩

theorem bothMovingPhases_nonzero : bothMovingPhases ≠ 0 := by
  intro same
  have first := congrArg (fun z : PhaseVector => z 0) same
  norm_num [bothMovingPhases] at first

/-- The theorem admits an explicit non-form initial velocity with nonzero normal trace,
at nonunit depth and frequency, and obtains its actual one-sided height derivative. -/
theorem nonunit_rough_moving_initial_kinematics :
    let p := nonunitDepthPoint
    let k := doubleX
    p.1.depth = 201 / 200 ∧ waveNumber k ^ 2 = 4 ∧
      (∀ w : W p k, stateInclusion p k w ≠ roughMovingInitial p k) ∧
      bothMovingPhases ≠ 0 ∧
      ∃ (u : ℝ → W p k) (U : ℝ → X p k), MemLp u 2 (timeMeasure (-2) 3) ∧
        HasWeakTimeDerivative p k (-2) 3 u
          (evolutionRhs p k (physicalLoad p k (fun _ => 0) (fun _ => 0) (fun _ => 0)) u) ∧
        ContinuousOn U (Icc (-2) 3) ∧
        (U =ᵐ[timeMeasure (-2) 3] fun r => stateInclusion p k (u r)) ∧
        U (-2) = roughMovingInitial p k ∧
        normalTrace p k (velocity p k (U (-2))) = bothMovingPhases ∧
        HasDerivWithinAt (fun r => physicalHeight p k (U r)) bothMovingPhases (Icc (-2) 3) (-2) ∧
        ∀ s ∈ Icc (-2 : ℝ) 3, ∀ t ∈ Icc (-2 : ℝ) 3,
          physicalHeight p k (U t) - physicalHeight p k (U s) =
            ∫ r in s..t, normalTrace p k (velocity p k (U r)) := by
  intro p k
  have zeroL2 : MemLp (fun _ : ℝ => (0 : PhaseVector)) 2 (timeMeasure (-2) 3) := memLp_const _
  have hf := physicalLoad_memL2 p k zeroL2 zeroL2 zeroL2
  obtain ⟨u, U, hu, weak, continuousU, aeU, initial, _⟩ :=
    physical_traction_solution_exists_unique p k (-2) 3 (by norm_num)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) zeroL2 zeroL2 zeroL2 (roughMovingInitial p k)
  have moving : normalTrace p k (velocity p k (U (-2))) = bothMovingPhases := by
    rw [initial, roughMovingInitial_normal_trace]
  have derivative := physicalHeight_hasDerivWithinAt p k (by norm_num : (-2 : ℝ) < 3)
    U hf hu weak continuousU aeU (-2) (by constructor <;> norm_num)
  rw [moving] at derivative
  exact ⟨rfl, doubleX_waveSquare, roughMovingInitial_not_form p k, bothMovingPhases_nonzero,
    u, U, hu, weak, continuousU, aeU, initial, moving, derivative,
    integrated_physicalHeight p k U hf hu weak continuousU aeU⟩

/-- Coincident and reversed endpoints retain their correct algebraic orientation. -/
theorem signed_time_direction (p : Point) (k : Frequency)
    {f : ℝ → StrongDual ℝ (V p k)} {u : ℝ → W p k} (U : ℝ → X p k)
    (hf : MemLp f 2 (timeMeasure (-2) 3)) (hu : MemLp u 2 (timeMeasure (-2) 3))
    (weak : HasWeakTimeDerivative p k (-2) 3 u (evolutionRhs p k f u))
    (continuousU : ContinuousOn U (Icc (-2) 3))
    (aeU : U =ᵐ[timeMeasure (-2) 3] fun r => stateInclusion p k (u r)) :
    physicalHeight p k (U 3) - physicalHeight p k (U (-2)) =
      (∫ r in (-2 : ℝ)..3, normalTrace p k (velocity p k (U r))) ∧
    physicalHeight p k (U (-2)) - physicalHeight p k (U 3) =
      -(∫ r in (-2 : ℝ)..3, normalTrace p k (velocity p k (U r))) ∧
    physicalHeight p k (U 1) - physicalHeight p k (U 1) =
      ∫ r in (1 : ℝ)..1, normalTrace p k (velocity p k (U r)) := by
  have law := integrated_physicalHeight p k U hf hu weak continuousU aeU
  refine ⟨law (-2) (by constructor <;> norm_num) 3 (by constructor <;> norm_num), ?_, ?_⟩
  · have reverse := law 3 (by constructor <;> norm_num) (-2) (by constructor <;> norm_num)
    rw [intervalIntegral.integral_symm] at reverse
    exact reverse
  · exact law 1 (by constructor <;> norm_num) 1 (by constructor <;> norm_num)

section ExactAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceModeContinuousKinematics.integrated_physicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeContinuousKinematics.integrated_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceModeContinuousKinematics.physicalHeight_hasDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeContinuousKinematics.physicalHeight_hasDerivWithinAt

/-- info: 'Navier.Semantics.FreeSurfaceModeContinuousKinematicsRegressions.nonunit_rough_moving_initial_kinematics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceModeContinuousKinematicsRegressions.nonunit_rough_moving_initial_kinematics

end ExactAxiomGuards
end
end Navier.Semantics.FreeSurfaceModeContinuousKinematicsRegressions
