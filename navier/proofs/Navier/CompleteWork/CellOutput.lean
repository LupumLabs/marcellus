import Navier.CompleteWork.CellBudget

/-! Exact immutable-input output model. ValidInput describes only raw numeric
validation, not physical compatibility, solution existence, or a test space. -/
namespace Navier.CompleteWork.CellOutput

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Kernel Representation Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
noncomputable section

structure ValidInput (input : free_surface.complete_work.TriadCellInput) : Prop where
  start_denominator : input.start_time.denominator≠0#u64
  duration_denominator : input.duration.denominator≠0#u64
  duration_numerator : input.duration.numerator≠0#u64
  tolerance_denominator : input.work_tolerance.denominator≠0#u64
  initial_denominator : ∀ i,(InitialLeaves.initialWords input i).denominator≠0#u64

def rateNumerator (input : free_surface.complete_work.TriadCellInput) (i : Fin 3) : ℤ :=
  FreeSurfaceTriadScaling.rateNum (CellBudget.coefficients input) (CellBudget.common input) i

def endpointNumerator (input : free_surface.complete_work.TriadCellInput) (i : Fin 3) : ℤ :=
  FreeSurfaceTriadScaling.affineNum (CellBudget.coefficients input) (CellBudget.common input)
      input.duration.numerator.val input.duration.denominator.val 0 i+
    FreeSurfaceTriadScaling.affineNum (CellBudget.coefficients input) (CellBudget.common input)
      input.duration.numerator.val input.duration.denominator.val 1 i

def signedRatio (value : ℤ) (denominator : ℕ) : free_surface.complete_work.SignedRational :=
  ⟨encodeSigned value,if value=0 then encodeNat 1 else encodeNat denominator⟩

def accuracy (input : free_surface.complete_work.TriadCellInput) : free_surface.complete_work.WorkAccuracy :=
  let tolerance := InitialLeaves.normalizedRatio input.work_tolerance
  if CellBudget.numerator input*tolerance.denominator.val<CellBudget.denominator input*tolerance.numerator.val
    then .BelowTolerance else .Inconclusive

def ofInput (input : free_surface.complete_work.TriadCellInput) (endTime : free_surface.complete_work.RawRatio) :
    free_surface.complete_work.WorkCell :=
  {input:=input,end_time:=endTime,
    rate:=Arrays.ofFn 3#usize (fun i => signedRatio (rateNumerator input i) (CellBudget.rateDen input)),
    endpoint:=Arrays.ofFn 3#usize (fun i => signedRatio (endpointNumerator input i) (CellBudget.affineDen input)),
    budget:=⟨encodeNat (CellBudget.numerator input),encodeNat (CellBudget.canonicalDenominator input)⟩,
    accuracy:=accuracy input}

theorem nonzero_word_positive (word : Std.U64) (nonzero : word≠0#u64) : 0<word.val := by
  by_contra not_positive
  apply nonzero
  apply UScalar.eq_of_val_eq
  have zero : word.val=0 := by omega
  exact zero

theorem valid_initial_positive (input : free_surface.complete_work.TriadCellInput) (valid : ValidInput input) :
    0<CellBudget.common input :=
  InitialLeaves.common_denominator_positive input valid.initial_denominator

theorem normalized_denominator_positive (raw : free_surface.complete_work.RawRatio) (nonzero : raw.denominator≠0#u64) :
    0<(InitialLeaves.normalizedRatio raw).denominator.val := by
  unfold InitialLeaves.normalizedRatio
  split
  · decide
  · exact nonzero_word_positive raw.denominator nonzero

theorem duration_normalized (input : free_surface.complete_work.TriadCellInput) (valid : ValidInput input) :
    InitialLeaves.normalizedRatio input.duration=input.duration := by
  simp only [InitialLeaves.normalizedRatio,if_neg valid.duration_numerator]

end
end Navier.CompleteWork.CellOutput
