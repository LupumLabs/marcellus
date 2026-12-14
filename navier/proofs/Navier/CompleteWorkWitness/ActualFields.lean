import Navier.CompleteWorkWitness.NormalizedMoments
import Navier.Semantics.FreeSurfacePairedWorkRegressions

/-! The finite source tensors act on actual admitted smooth weak fields.
Their sign is minus the acceleration-plus-viscous physical work. The pressure
is only a work-null witness correction, not a fluid-pressure certificate. -/
namespace Navier.CompleteWorkWitness.ActualFields
open Set MeasureTheory Navier.Semantics
open Aeneas Aeneas.Std NavierCompleteWorkSource Navier.CompleteWork
open FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceTriadPolynomial FreeSurfaceTriadMoments
open FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakSmoothEmbedding
open FreeSurfacePairedWork FreeSurfacePairedWorkRegressions
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
noncomputable section

def normalizedTest (test : SourceInput.SourceTest) (s : ℝ) : WeakField :=
  embedC1 (TestPolynomial.field (SourceInput.view test) s)

def normalizedTime (input : free_surface.complete_work.TriadCellInput) (t : ℝ) : ℝ :=
  (t-CellPhysical.startTime input)/CellPhysical.duration input

def testField (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) (t : ℝ) : WeakField :=
  normalizedTest test (normalizedTime input t)

def pressure (input : free_surface.complete_work.TriadCellInput) (t : ℝ) : SlabL2 :=
  tracePressure (coefficients (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) t)
    (rate (CellPhysical.initialCoefficients input))

theorem normalized_compatible (test : SourceInput.SourceTest) (s : ℝ) : normalizedTest test s∈CompatibleWeakFields :=
  TestPolynomial.field_compatible _ _

theorem compatible (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) (t : ℝ) :
    testField input test t∈CompatibleWeakFields := normalized_compatible _ _

theorem duration_positive (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) :
    0<CellPhysical.duration input := by
  have n:=CellOutput.nonzero_word_positive _ valid.duration_numerator
  have d:=CellOutput.nonzero_word_positive _ valid.duration_denominator
  unfold CellPhysical.duration Meaning.ratioValue
  exact_mod_cast (div_pos (show (0:ℚ)< input.duration.numerator.val by exact_mod_cast n)
    (show (0:ℚ)< input.duration.denominator.val by exact_mod_cast d))

theorem normalized_time_at (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) (s : ℝ) :
    normalizedTime input (CellPhysical.startTime input+CellPhysical.duration input*s)=s := by
  unfold normalizedTime
  field_simp [ne_of_gt (duration_positive input valid)]
  ring

theorem absolute_affine (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) (t : ℝ) :
    affine (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input)) (CellPhysical.duration input)
      (normalizedTime input t)=coefficients (CellPhysical.initialCoefficients input) (CellPhysical.startTime input) t := by
  funext i
  simp only [affine,normalizedTime,coefficients,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [ne_of_gt (duration_positive input valid)]

theorem normalized_action (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input)
    (test : SourceInput.SourceTest) (s : ℝ) :
    action (affine (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input))
      (CellPhysical.duration input) s) (rate (CellPhysical.initialCoefficients input)) (normalizedTest test s)=
      -(1/2:ℝ)*TensorMoments.normalizedInner (CandidatePolynomial.realPolynomial input)
        (NormalizedMoments.testPolynomial test) s := by
  rw [TensorMoments.normalizedInner,CandidatePolynomial.tensor_actual input valid,
    NormalizedMoments.test_tensor,inner_smul_right]
  rw [←signedTensor_represents _ _ _ (normalized_compatible test s).1]
  simp only [tensorAction,signedTensor,inner_neg_left,normalizedTest]
  ring

theorem normalized_dissipation (test : SourceInput.SourceTest) (s : ℝ) :
    dissipation (normalizedTest test s)=(1/2:ℝ)*TensorMoments.normalizedInner
      (NormalizedMoments.testPolynomial test) (NormalizedMoments.testPolynomial test) s := by
  simp only [TensorMoments.normalizedInner,NormalizedMoments.test_tensor,inner_smul_left,
    inner_smul_right,conj_trivial,real_inner_self_eq_norm_sq,dissipation,normalizedTest]
  ring

theorem vertical_norm (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) (s : ℝ) :
    period^(-2:ℤ)*‖completeTensorL2 (affine (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input))
      (CellPhysical.duration input) s) (rate (CellPhysical.initialCoefficients input)) (2,2)‖^2=
      TensorMoments.fiber (CandidatePolynomial.realPolynomial input) (CandidatePolynomial.realPolynomial input) 2 2 s := by
  have component : completeTensorL2 (affine (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input))
      (CellPhysical.duration input) s) (rate (CellPhysical.initialCoefficients input)) (2,2)=
      slabL2 (PhysicalMoments.series (CandidatePolynomial.realPolynomial input) s 2 2)
        (PhysicalMoments.series_continuous _ _ _ _) := by
    rw [←CandidatePolynomial.tensor_actual input valid s]
    rfl
  rw [component,slabL2_norm_sq]
  change slabIntegral (fun p => PhysicalMoments.series (CandidatePolynomial.realPolynomial input) s 2 2 p^2)=_
  simpa only [pow_two,TensorMoments.fiber] using slabIntegral_fiber
    (fun p => PhysicalMoments.series (CandidatePolynomial.realPolynomial input) s 2 2 p*
      PhysicalMoments.series (CandidatePolynomial.realPolynomial input) s 2 2 p)
    ((PhysicalMoments.series_continuous _ _ _ _).mul (PhysicalMoments.series_continuous _ _ _ _))

theorem normalized_pressure_squared (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) (s : ℝ) :
    tensorSquared (pressureTensor (affine (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input))
      (CellPhysical.duration input) s) (rate (CellPhysical.initialCoefficients input))
      (tracePressure (affine (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input))
        (CellPhysical.duration input) s) (rate (CellPhysical.initialCoefficients input))))=
      squaredWorkMajorant (affine (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input))
        (CellPhysical.duration input) s) (rate (CellPhysical.initialCoefficients input))-
      (1/6:ℝ)*TensorMoments.fiber (CandidatePolynomial.realPolynomial input) (CandidatePolynomial.realPolynomial input) 2 2 s := by
  have pythagoras:=trace_removal_pythagoras
    (affine (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input)) (CellPhysical.duration input) s)
    (rate (CellPhysical.initialCoefficients input))
  rw [trace_removal_amount,signedTensor_squared] at pythagoras
  have vertical:=vertical_norm input valid s
  nlinarith only [pythagoras,vertical]

end
end Navier.CompleteWorkWitness.ActualFields
