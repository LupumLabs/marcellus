import Navier.CompleteWork.Kernel
import Navier.Semantics.FreeSurfaceTriadScalingMoments

/-! Concrete computational postcondition for the immutable fixed-triad cell.
The physical scope is the unit-density/unit-viscosity fixed slab, horizontal
period 2*pi, U3=0, and the three exact modes of FreeSurfaceTriadAlgebra.
The budget is integrated complete-work energy per physical horizontal area.
It is never a height/response tolerance or an admission of startup, an exact
trajectory, a moving graph, or a physical pressure/boundary model.

This file defines the postcondition to be established from an actual emitted
checker call. It does not assume that success already establishes it. The
returned-budget identity is independent of any temporal test-space interface.
-/
namespace Navier.CompleteWork.Meaning

open Aeneas Aeneas.Std
open NavierCompleteWorkSource
set_option autoImplicit false
noncomputable section

def arrayThree {α : Type} (a : Array α 3#usize) (i : Fin 3) : α :=
  a.val.get ⟨i.val, by rw [a.property]; exact i.isLt⟩

def ratioValue (r : free_surface.complete_work.RawRatio) : ℚ :=
  (r.numerator.val:ℚ)/(r.denominator.val:ℚ)

def signedRatioValue (r : free_surface.complete_work.RawSignedRatio) : ℚ :=
  (if r.negative then -(r.magnitude.val:ℚ) else (r.magnitude.val:ℚ))/(r.denominator.val:ℚ)

def initial (input : free_surface.complete_work.TriadCellInput) :
    Navier.Semantics.FreeSurfaceTriadRational.Coeff :=
  fun i => signedRatioValue (arrayThree input.initial i)

def returnedSignedValue (r : free_surface.complete_work.SignedRational) : ℚ :=
  (Kernel.signedValue r.numerator:ℚ)/(Kernel.natValue r.denominator:ℚ)

def returnedBudgetValue (out : free_surface.complete_work.WorkCell) : ℚ :=
  (Kernel.natValue out.budget.numerator:ℚ)/(Kernel.natValue out.budget.denominator:ℚ)

/-- Exact arithmetic meaning to be proved by the source checker specification.
All raw input words remain bound by input_same, including unreduced/negative
zero encodings. Canonical output zeros and strict accuracy are separate facts.
There is no physical residual-norm, test-space, energy or PDE premise here. -/
structure Denotation (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell) : Prop where
  input_same : out.input=input
  start_den_positive : 0 < input.start_time.denominator.val
  duration_den_positive : 0 < input.duration.denominator.val
  duration_positive : 0 < input.duration.numerator.val
  tolerance_den_positive : 0 < input.work_tolerance.denominator.val
  initial_den_positive : ∀ i,0 < (arrayThree input.initial i).denominator.val
  end_den_positive : 0 < out.end_time.denominator.val
  end_value : ratioValue out.end_time=ratioValue input.start_time+ratioValue input.duration
  rate_canonical : ∀ i,Kernel.Canonical (arrayThree out.rate i).numerator
  rate_den_positive : ∀ i,0 < Kernel.natValue (arrayThree out.rate i).denominator
  rate_value : ∀ i,returnedSignedValue (arrayThree out.rate i)=
    Navier.Semantics.FreeSurfaceTriadRational.rate (initial input) i
  rate_zero_den : ∀ i,Kernel.signedValue (arrayThree out.rate i).numerator=0 →
    Kernel.natValue (arrayThree out.rate i).denominator=1
  endpoint_canonical : ∀ i,Kernel.Canonical (arrayThree out.endpoint i).numerator
  endpoint_den_positive : ∀ i,0 < Kernel.natValue (arrayThree out.endpoint i).denominator
  endpoint_value : ∀ i,returnedSignedValue (arrayThree out.endpoint i)=
    initial input i+ratioValue input.duration*
      Navier.Semantics.FreeSurfaceTriadRational.rate (initial input) i
  endpoint_zero_den : ∀ i,Kernel.signedValue (arrayThree out.endpoint i).numerator=0 →
    Kernel.natValue (arrayThree out.endpoint i).denominator=1
  budget_den_positive : 0 < Kernel.natValue out.budget.denominator
  budget_zero_den : Kernel.natValue out.budget.numerator=0 →
    Kernel.natValue out.budget.denominator=1
  budget_value : returnedBudgetValue out=
    Navier.Semantics.FreeSurfaceTriadRational.cellBudget (initial input)
      (Navier.Semantics.FreeSurfaceTriadRational.rate (initial input))
      (ratioValue input.duration)
  accuracy : out.accuracy=if returnedBudgetValue out < ratioValue input.work_tolerance
    then .BelowTolerance else .Inconclusive

private theorem real_budget_of_denotation
    (input : free_surface.complete_work.TriadCellInput)
    (out : free_surface.complete_work.WorkCell) (meaning : Denotation input out) :
    (returnedBudgetValue out:ℝ)=
      Navier.Semantics.FreeSurfaceTriadPolynomial.cellBudget
        (Navier.Semantics.FreeSurfaceTriadRational.castCoeff (initial input))
        (Navier.Semantics.FreeSurfaceTriadAlgebra.rate
          (Navier.Semantics.FreeSurfaceTriadRational.castCoeff (initial input)))
        (ratioValue input.duration:ℝ) := by
  rw [meaning.budget_value,
    Navier.Semantics.FreeSurfaceTriadRational.cellBudget_cast,
    Navier.Semantics.FreeSurfaceTriadRational.rate_cast]

end
end Navier.CompleteWork.Meaning
