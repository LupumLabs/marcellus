import Navier.CompleteWorkWitness.ActualFields
import Navier.CompleteWorkWitness.TimeClamp

/-! Exact physical-time integrals on the original absolute cell. No sampled
integral, projected velocity or discarded top-normal work is used. -/
namespace Navier.CompleteWorkWitness.PhysicalIntegrals
open Set MeasureTheory Navier.Semantics
open Aeneas Aeneas.Std NavierCompleteWorkSource Navier.CompleteWork
open FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceTriadPolynomial FreeSurfaceTriadMoments
open FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakTimeWork
open FreeSurfacePairedWork FreeSurfacePairedWorkTime ActualFields
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
noncomputable section

theorem tensor_den_positive (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) :
    0<CellBudget.tensorDen input := FreeSurfaceTriadScaling.tensorDen_pos _ _
  (CellOutput.valid_initial_positive input valid) (CellOutput.nonzero_word_positive _ valid.duration_denominator)

theorem normalized_time_continuous (input : free_surface.complete_work.TriadCellInput) : Continuous (normalizedTime input) := by
  unfold normalizedTime
  fun_prop

theorem action_at (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input)
    (test : SourceInput.SourceTest) (s : ℝ) :
    signedAction (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) (testField input test)
      (CellPhysical.startTime input+CellPhysical.duration input*s)=
      -(1/2:ℝ)*TensorMoments.normalizedInner (CandidatePolynomial.realPolynomial input)
        (NormalizedMoments.testPolynomial test) s := by
  simp only [signedAction,testField,normalized_time_at input valid,FreeSurfaceTriadCellWork.absolute_time_identity]
  exact normalized_action input valid test s

theorem action_history (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input)
    (test : SourceInput.SourceTest) :
    signedAction (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) (testField input test)=
      fun t => -(1/2:ℝ)*TensorMoments.normalizedInner (CandidatePolynomial.realPolynomial input)
        (NormalizedMoments.testPolynomial test) (normalizedTime input t) := by
  funext t
  simp only [signedAction,testField]
  rw [←absolute_affine input valid t]
  exact normalized_action input valid test _

theorem energy_history (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    (fun t => dissipation (testField input test t))=fun t => (1/2:ℝ)*TensorMoments.normalizedInner
      (NormalizedMoments.testPolynomial test) (NormalizedMoments.testPolynomial test) (normalizedTime input t) := by
  funext t
  exact normalized_dissipation test _

theorem upper_history (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) :
    upperIntegrand (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) (pressure input)=
      fun t => squaredWorkMajorant (coefficients (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) t)
        (rate (CellPhysical.initialCoefficients input))-
        (1/6:ℝ)*TensorMoments.fiber (CandidatePolynomial.realPolynomial input) (CandidatePolynomial.realPolynomial input) 2 2
          (normalizedTime input t) := by
  funext t
  have same:=normalized_pressure_squared input valid (normalizedTime input t)
  rw [absolute_affine input valid t] at same
  exact same

theorem action_continuous (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) (test : SourceInput.SourceTest) :
    Continuous (signedAction (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) (testField input test)) := by
  rw [action_history input valid test]
  exact continuous_const.mul ((TensorMoments.normalized_inner_continuous _ _).comp (normalized_time_continuous input))

theorem energy_continuous (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    Continuous (fun t => dissipation (testField input test t)) := by
  rw [energy_history]
  exact continuous_const.mul ((TensorMoments.normalized_inner_continuous _ _).comp (normalized_time_continuous input))

theorem upper_continuous (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) :
    Continuous (upperIntegrand (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) (pressure input)) := by
  rw [upper_history input valid]
  exact (actual_majorant_continuous _ _).sub (continuous_const.mul
    ((TensorMoments.fiber_continuous _ _ _ _).comp (normalized_time_continuous input)))

theorem energy_integrable (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    Integrable (fun t => dissipation (testField input test t))
      (cellMeasure (CellPhysical.startTime input) (CellPhysical.duration input)) :=
  (energy_continuous input test).continuousOn.integrableOn_compact isCompact_Icc

theorem upper_integrable (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) :
    Integrable (upperIntegrand (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) (pressure input))
      (cellMeasure (CellPhysical.startTime input) (CellPhysical.duration input)) :=
  (upper_continuous input valid).continuousOn.integrableOn_compact isCompact_Icc

theorem action_integral (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) (test : SourceInput.SourceTest) :
    (∫ t,signedAction (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) (testField input test) t
      ∂cellMeasure (CellPhysical.startTime input) (CellPhysical.duration input))=
      -(CellPhysical.duration input)*(EndpointModel.action input test:ℝ)/
        (4*(CellBudget.tensorDen input:ℝ)*(Budgets.q48:ℝ)*151200) := by
  change (∫ t in Icc (CellPhysical.startTime input) (CellPhysical.startTime input+CellPhysical.duration input),
    signedAction (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) (testField input test) t)=_
  rw [←FreeSurfaceTriadCellWork.physical_time_integral _ _ _ (duration_positive input valid).le]
  simp_rw [action_at input valid test]
  rw [integral_const_mul,NormalizedMoments.action_integral input test (tensor_den_positive input valid)]
  ring

theorem energy_integral (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) (test : SourceInput.SourceTest) :
    (∫ t,dissipation (testField input test t) ∂cellMeasure (CellPhysical.startTime input) (CellPhysical.duration input))=
      CellPhysical.duration input*(EndpointModel.strain test:ℝ)/(4*(Budgets.q48:ℝ)^2*151200) := by
  change (∫ t in Icc (CellPhysical.startTime input) (CellPhysical.startTime input+CellPhysical.duration input),dissipation (testField input test t))=_
  rw [←FreeSurfaceTriadCellWork.physical_time_integral _ _ _ (duration_positive input valid).le]
  simp only [testField,normalized_time_at input valid,normalized_dissipation]
  rw [integral_const_mul,NormalizedMoments.strain_integral test]
  ring

theorem trace_integral (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) :
    (∫ t,TensorMoments.fiber (CandidatePolynomial.realPolynomial input) (CandidatePolynomial.realPolynomial input) 2 2 (normalizedTime input t)
      ∂cellMeasure (CellPhysical.startTime input) (CellPhysical.duration input))=
      CellPhysical.duration input*(EndpointModel.trace input:ℝ)/(2*(CellBudget.tensorDen input:ℝ)^2*151200) := by
  change (∫ t in Icc (CellPhysical.startTime input) (CellPhysical.startTime input+CellPhysical.duration input),
    TensorMoments.fiber (CandidatePolynomial.realPolynomial input) (CandidatePolynomial.realPolynomial input) 2 2 (normalizedTime input t))=_
  rw [←FreeSurfaceTriadCellWork.physical_time_integral _ _ _ (duration_positive input valid).le]
  simp_rw [normalized_time_at input valid]
  rw [NormalizedMoments.trace_integral input (tensor_den_positive input valid)]
  ring

theorem upper_integral (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) :
    (∫ t,upperIntegrand (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) (pressure input) t
      ∂cellMeasure (CellPhysical.startTime input) (CellPhysical.duration input))=
      cellBudget (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input)) (CellPhysical.duration input)-
        CellPhysical.duration input*(EndpointModel.trace input:ℝ)/(12*(CellBudget.tensorDen input:ℝ)^2*151200) := by
  have tr : Integrable (fun t => TensorMoments.fiber (CandidatePolynomial.realPolynomial input) (CandidatePolynomial.realPolynomial input) 2 2
      (normalizedTime input t)) (cellMeasure (CellPhysical.startTime input) (CellPhysical.duration input)) :=
    ((TensorMoments.fiber_continuous _ _ _ _).comp (normalized_time_continuous input)).continuousOn.integrableOn_compact isCompact_Icc
  rw [upper_history input valid,integral_sub (actual_majorant_integrable _ _ _) (tr.const_mul (1/6:ℝ)),
    integral_const_mul,actual_majorant_integral _ _ _ (duration_positive input valid).le,trace_integral input valid]
  ring

end
end Navier.CompleteWorkWitness.PhysicalIntegrals
