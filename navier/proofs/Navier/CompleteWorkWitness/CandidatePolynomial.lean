import Navier.CompleteWorkWitness.TensorMoments
import Navier.CompleteWork.CellPhysical

/-! The integer candidate tensor is the actual complete stress tensor along
this immutable cell's affine history. Selected phases merely omit entries
whose other quadrature is identically zero. -/
namespace Navier.CompleteWorkWitness.CandidatePolynomial
open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Navier.CompleteWork Navier.Semantics
open FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceTriadMoments FreeSurfaceTriadPolynomial
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
noncomputable section

def integer (input : free_surface.complete_work.TriadCellInput) (i j : Fin 3) (m : Fin 6) : Moments.Polynomial :=
  TensorMomentIndex.tensorPolynomial (CellBudget.coefficients input) (CellBudget.common input)
    input.duration.numerator.val input.duration.denominator.val i j m

def realPolynomial (input : free_surface.complete_work.TriadCellInput) : PhysicalMoments.Polynomials :=
  fun i j m t d => (integer input i j m t d:ℝ)/(CellBudget.tensorDen input:ℝ)

def selected (a b : Coeff) (duration : ℝ) : PhysicalMoments.Polynomials :=
  fun i j m => if PhysicalMoments.crossEntry i j then sinePolynomial a b duration i j m
    else cosinePolynomial a b duration i j m

theorem initial_real (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) :
    FreeSurfaceTriadRational.castCoeff (FreeSurfaceTriadScaling.initial (CellBudget.coefficients input) (CellBudget.common input))=
      CellPhysical.initialCoefficients input := by
  rw [CellMeaning.initial_matches input valid]
  rfl

theorem derivative_real (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) :
    FreeSurfaceTriadRational.castCoeff (FreeSurfaceTriadScaling.derivative (CellBudget.coefficients input) (CellBudget.common input))=
      rate (CellPhysical.initialCoefficients input) := by
  rw [FreeSurfaceTriadScaling.rateNum_div _ _ (CellOutput.valid_initial_positive input valid),
    FreeSurfaceTriadRational.rate_cast,initial_real input valid]

theorem cosine_real (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input)
    (i j : Fin 3) (m : Fin 6) (t : Fin 3) (d : Fin 5) :
    (FreeSurfaceTriadScaling.cosineNum (CellBudget.coefficients input) (CellBudget.common input)
      input.duration.numerator.val input.duration.denominator.val i j m t d:ℝ)/(CellBudget.tensorDen input:ℝ)=
      cosinePolynomial (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input))
        (CellPhysical.duration input) i j m t d := by
  have rational:=FreeSurfaceTriadScaling.cosineNum_div (CellBudget.coefficients input) (CellBudget.common input)
    input.duration.numerator.val input.duration.denominator.val (CellOutput.valid_initial_positive input valid)
    (CellOutput.nonzero_word_positive _ valid.duration_denominator) i j m t d
  have real := congrArg (fun q : ℚ => (q:ℝ)) rational
  push_cast at real
  rw [FreeSurfaceTriadRational.cosinePolynomial_cast,initial_real input valid,derivative_real input valid] at real
  exact real

theorem sine_real (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input)
    (i j : Fin 3) (m : Fin 6) (t : Fin 3) (d : Fin 5) :
    (FreeSurfaceTriadScaling.sineNum (CellBudget.coefficients input) (CellBudget.common input)
      input.duration.numerator.val input.duration.denominator.val i j m t d:ℝ)/(CellBudget.tensorDen input:ℝ)=
      sinePolynomial (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input))
        (CellPhysical.duration input) i j m t d := by
  have rational:=FreeSurfaceTriadScaling.sineNum_div (CellBudget.coefficients input) (CellBudget.common input)
    input.duration.numerator.val input.duration.denominator.val (CellOutput.valid_initial_positive input valid)
    (CellOutput.nonzero_word_positive _ valid.duration_denominator) i j m t d
  have real := congrArg (fun q : ℚ => (q:ℝ)) rational
  push_cast at real
  rw [FreeSurfaceTriadRational.sinePolynomial_cast,initial_real input valid,derivative_real input valid] at real
  exact real

theorem real_polynomial (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) :
    realPolynomial input=selected (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input))
      (CellPhysical.duration input) := by
  funext i j m t d
  dsimp only [realPolynomial,integer,TensorMomentIndex.tensorPolynomial,selected,PhysicalMoments.crossEntry]
  split
  · exact sine_real input valid i j m t d
  · exact cosine_real input valid i j m t d

theorem selected_series (a b : Coeff) (duration s : ℝ) (i j : Fin 3) (p : Point) :
    PhysicalMoments.series (selected a b duration) s i j p=
      completeTensor (affine a b duration s) b p.1.1 p.1.2 p.2 i j := by
  rw [tensor_synthesis]
  unfold PhysicalMoments.series
  apply Finset.sum_congr rfl
  intro m _
  fin_cases i <;> fin_cases j <;>
    simp [selected,PhysicalMoments.crossEntry,cosinePolynomial_evaluate,sinePolynomial_evaluate,tensorCos,tensorSin]

theorem series_actual (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input)
    (s : ℝ) (i j : Fin 3) (p : Point) :
    PhysicalMoments.series (realPolynomial input) s i j p=
      completeTensor (affine (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input))
        (CellPhysical.duration input) s) (rate (CellPhysical.initialCoefficients input)) p.1.1 p.1.2 p.2 i j := by
  rw [real_polynomial input valid]
  exact selected_series _ _ _ _ _ _ _

theorem tensor_actual (input : free_surface.complete_work.TriadCellInput) (valid : CellOutput.ValidInput input) (s : ℝ) :
    TensorMoments.tensor (realPolynomial input) s=
      completeTensorL2 (affine (CellPhysical.initialCoefficients input) (rate (CellPhysical.initialCoefficients input))
        (CellPhysical.duration input) s) (rate (CellPhysical.initialCoefficients input)) := by
  rw [TensorMoments.tensor]
  congr 1
  funext i j p
  exact series_actual input valid s i j p

end
end Navier.CompleteWorkWitness.CandidatePolynomial
