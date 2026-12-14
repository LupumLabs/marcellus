import Navier.PoloidalCompleteWorkSource.Types
import Navier.FreeSurface.ResidualArithmetic
import Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout

/-! Concrete meaning of the distinct captured poloidal producer. These are
postconditions to prove from actual successful calls, with no correctness premise.
Only the four primitive arithmetic types are shared with the old producer. -/
namespace Navier.PoloidalCompleteWork.Meaning
open Aeneas Aeneas.Std
open NavierPoloidalCompleteWorkSource
open scoped BigOperators
set_option autoImplicit false
noncomputable section

abbrev Natural := Navier.FreeSurface.ResidualArithmetic.Natural
abbrev Signed := Navier.FreeSurface.ResidualArithmetic.Signed
abbrev natValue := Navier.FreeSurface.ResidualArithmetic.natValue
abbrev signedValue := Navier.FreeSurface.ResidualArithmetic.signedValue
abbrev Canonical := Navier.FreeSurface.ResidualArithmetic.Canonical
abbrev Input := free_surface.complete_work.poloidal.PoloidalCellInput
abbrev Output := free_surface.complete_work.poloidal.PoloidalWorkCell
abbrev Refusal := free_surface.complete_work.poloidal.PoloidalRefusal
abbrev Stage := free_surface.complete_work.poloidal.PoloidalStage

def arrayGet {α : Type} {n : Std.Usize} (a : Array α n) (i : Fin n.val) : α :=
  a.val.get ⟨i.val,by rw [a.property]; exact i.isLt⟩
def signedArray {n : Std.Usize} (a : Array Signed n) : Fin n.val → ℤ :=
  fun i => signedValue (arrayGet a i)
def ratioValue (r : free_surface.complete_work.RawRatio) : ℝ :=
  (r.numerator.val:ℝ)/(r.denominator.val:ℝ)
def rawSigned (r : free_surface.complete_work.RawSignedRatio) : ℤ :=
  if r.negative then -(r.magnitude.val:ℤ) else (r.magnitude.val:ℤ)
def signedRatioValue (r : free_surface.complete_work.RawSignedRatio) : ℝ :=
  (rawSigned r:ℝ)/(r.denominator.val:ℝ)
def initialWords (input : Input) (i : Fin 4) : free_surface.complete_work.RawSignedRatio := arrayGet input.initial i
def initial (input : Input) : Navier.Semantics.FreeSurfacePoloidalTriadAlgebra.Coeff :=
  fun i => signedRatioValue (initialWords input i)
def returnedSignedValue (r : free_surface.complete_work.SignedRational) : ℝ :=
  (signedValue r.numerator:ℝ)/(natValue r.denominator:ℝ)
def returnedBudgetValue (out : Output) : ℝ :=
  (natValue out.budget.numerator:ℝ)/(natValue out.budget.denominator:ℝ)

def commonDenominator (input : Input) : ℕ := ∏ i : Fin 4,(initialWords input i).denominator.val
def scaledInitial (input : Input) (i : Fin 4) : ℤ :=
  rawSigned (initialWords input i)*∏ j ∈ Finset.univ.erase i,((initialWords input j).denominator.val:ℤ)
def rateDenominator (input : Input) : ℕ := 600*(commonDenominator input)^2
def affineDenominator (input : Input) : ℕ := rateDenominator input*input.duration.denominator.val
def rateNumerator (input : Input) : Fin 4 → ℤ :=
  let I := scaledInitial input
  let M := (commonDenominator input:ℤ)
  ![-2400*I 0*M-450*I 1*I 2,
    -4200*I 1*M+450*I 0*I 2+45*I 3*I 2,
    -4800*I 2*M-270*I 0*I 1+108*I 3*I 1,
    -17960*I 3*M-1680*I 1*I 2]
def affineNumerator (input : Input) (i : Fin 4) : Fin 2 → ℤ :=
  ![scaledInitial input i*(600*(commonDenominator input:ℤ)*input.duration.denominator.val),
    rateNumerator input i*input.duration.numerator.val]
def endpointNumerator (input : Input) (i : Fin 4) : ℤ :=
  affineNumerator input i 0+affineNumerator input i 1
def tensorDenominator (input : Input) : ℕ := 120*rateDenominator input*(affineDenominator input)^2
def completeMoment (input : Input) : ℝ :=
  Navier.Semantics.FreeSurfacePoloidalTriadTensorMoments.completeMoment
    (rateDenominator input) (affineDenominator input)
    (fun i t => (affineNumerator input i t:ℝ)) (fun i => (rateNumerator input i:ℝ))
def modelBudget (input : Input) : ℝ :=
  (input.duration.numerator.val:ℝ)*completeMoment input/
    (4*21621600*(tensorDenominator input:ℝ)^2*(input.duration.denominator.val:ℝ))

def physicalHistory (input : Input) (t : ℝ) : Navier.Semantics.FreeSurfacePoloidalTriadAlgebra.Coeff :=
  initial input+(t-ratioValue input.start_time) • Navier.Semantics.FreeSurfacePoloidalTriadAlgebra.rate (initial input)
def physicalMajorant (input : Input) (t : ℝ) : ℝ :=
  Navier.Semantics.FreeSurfacePoloidalTriadUpper.squaredWorkMajorant
    (physicalHistory input t) (Navier.Semantics.FreeSurfacePoloidalTriadAlgebra.rate (initial input))

def ReplyMeaning {α : Type} (P : α → Prop) (reply : core.result.Result α Refusal) : Prop :=
  match reply with
  | .Ok out => P out
  | .Err _ => True

structure ValidInput (input : Input) : Prop where
  start_den_positive : 0 < input.start_time.denominator.val
  duration_den_positive : 0 < input.duration.denominator.val
  duration_positive : 0 < input.duration.numerator.val
  tolerance_den_positive : 0 < input.work_tolerance.denominator.val
  initial_den_positive : ∀ i,0<(initialWords input i).denominator.val

/-- All fields concern the exact original input and distinct output types.
Raw negative zero/unreduced input encodings remain bound by input_same;
canonical decoded output zero and strict accuracy are independent facts. -/
structure Denotation (input : Input) (out : Output) : Prop where
  input_same : out.input=input
  valid : ValidInput input
  end_den_positive : 0<out.end_time.denominator.val
  end_value : ratioValue out.end_time=ratioValue input.start_time+ratioValue input.duration
  rate_canonical : ∀ i,Canonical (arrayGet out.rate i).numerator
  rate_den_positive : ∀ i,0<natValue (arrayGet out.rate i).denominator
  rate_value : ∀ i,returnedSignedValue (arrayGet out.rate i)=
    Navier.Semantics.FreeSurfacePoloidalTriadAlgebra.rate (initial input) i
  rate_zero_den : ∀ i,signedValue (arrayGet out.rate i).numerator=0 → natValue (arrayGet out.rate i).denominator=1
  endpoint_canonical : ∀ i,Canonical (arrayGet out.endpoint i).numerator
  endpoint_den_positive : ∀ i,0<natValue (arrayGet out.endpoint i).denominator
  endpoint_value : ∀ i,returnedSignedValue (arrayGet out.endpoint i)=
    initial input i+ratioValue input.duration*Navier.Semantics.FreeSurfacePoloidalTriadAlgebra.rate (initial input) i
  endpoint_zero_den : ∀ i,signedValue (arrayGet out.endpoint i).numerator=0 → natValue (arrayGet out.endpoint i).denominator=1
  budget_den_positive : 0<natValue out.budget.denominator
  budget_zero_den : natValue out.budget.numerator=0 → natValue out.budget.denominator=1
  budget_moment : returnedBudgetValue out=modelBudget input
  budget_physical : returnedBudgetValue out=
    ∫ t in Set.Icc (ratioValue input.start_time) (ratioValue input.start_time+ratioValue input.duration),physicalMajorant input t
  accuracy : out.accuracy=if returnedBudgetValue out<ratioValue input.work_tolerance then .BelowTolerance else .Inconclusive

end
end Navier.PoloidalCompleteWork.Meaning
