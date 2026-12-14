import Navier.FreeSurfaceResponseResidualSource.ClockTripleAssembly
import Mathlib.Tactic.FinCases

/-! Totality and exact word-level meaning of the actual recorded-clock call.
The source evaluates the original three defect terms and, for active stages,
the original two ordering terms. No floating-clock policy is assumed. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)

namespace Navier.FreeSurfaceResponseResidualSource.ClockAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual
open ClockWordTransport (mapResult)
open ClockTripleTransport (toTerms)
abbrev Receipt := free_surface.response.Receipt

def address (stage : Fin 2) : Usize := Usize.ofNatCore stage.val (by have := stage.isLt; scalar_tac)

theorem address_val (stage : Fin 2) : (address stage).val = stage.val := rfl

def stageWord (receipt : Receipt) (stage : Fin 2) : U64 :=
  (Initialization.entry receipt.stage_times stage).bits

def previousWord (receipt : Receipt) (stage : Fin 2) : U64 :=
  if stage.val = 0 then receipt.start.bits else stageWord receipt 0

def multiplier (receipt : Receipt) (stage : Fin 2) : U64 :=
  match receipt.method with
  | .BackwardEuler => clock.ONE_BINARY64
  | .RadauIIA => if stage.val = 0 then clock.THREE_BINARY64 else clock.ONE_BINARY64

def defectTerms (receipt : Receipt) (stage : Fin 2) : Slice reference.triple.Term :=
  Array.to_slice (Array.make 3#usize [
    ⟨Array.make 3#usize [stageWord receipt stage, multiplier receipt stage, clock.ONE_BINARY64], false⟩,
    ⟨Array.make 3#usize [receipt.start.bits, multiplier receipt stage, clock.ONE_BINARY64], true⟩,
    ⟨Array.make 3#usize [receipt.duration.bits, clock.ONE_BINARY64, clock.ONE_BINARY64], true⟩])

def orderTerms (receipt : Receipt) (stage : Fin 2) : Slice reference.triple.Term :=
  Array.to_slice (Array.make 2#usize [
    ⟨Array.make 3#usize [stageWord receipt stage, clock.ONE_BINARY64, clock.ONE_BINARY64], false⟩,
    ⟨Array.make 3#usize [previousWord receipt stage, clock.ONE_BINARY64, clock.ONE_BINARY64], true⟩])

def activeStages (receipt : Receipt) : Nat := (Initialization.activeStages receipt.method).val

def runClock (receipt : Receipt) (stage : Fin 2) :
    Result (core.result.Result (Bool × Bool) ResidualTerminal) := do
  let defect ← reference.triple.evaluate (defectTerms receipt stage)
  match defect with
  | .Err _ => ok (.Err (.ArithmeticInvariant .Clocks))
  | .Ok defectRow => do
    let zero ← reference.Register.is_zero defectRow.numerator
    if stage.val ≥ activeStages receipt then ok (.Ok (!zero, false))
    else do
      let order ← reference.triple.evaluate (orderTerms receipt stage)
      match order with
      | .Err _ => ok (.Err (.ArithmeticInvariant .Clocks))
      | .Ok orderRow =>
        if orderRow.negative then ok (.Ok (!zero, false))
        else do
          let zeroOrder ← reference.Register.is_zero orderRow.numerator
          ok (.Ok (!zero, !zeroOrder))

private theorem subtract_one (bound : 1 < 2^UScalarTy.Usize.numBits) :
    (Usize.ofNatCore 1 bound - 1#usize : Result Usize) = ok 0#usize := by
  have same : Usize.ofNatCore 1 bound = 1#usize := UScalar.eq_imp _ _ rfl
  rw [same]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Exact emitted body equality, including Backward Euler's inactive second
stage and Radau's stage-zero multiplier. -/
theorem clock_call (receipt : Receipt) (stage : Fin 2) :
    clock receipt (address stage) = runClock receipt stage := by
  fin_cases stage <;> cases method : receipt.method
  all_goals
    simp_all [clock, runClock, address, defectTerms, orderTerms, multiplier, stageWord,
      previousWord, activeStages, Initialization.activeStages,
      free_surface.response.Method.Insts.CoreCmpPartialEqMethod.eq,
      free_surface.response.Method.stages, Initialization.entry_call,
      read_discriminant, NavierFreeSurfaceResponseSource.free_surface.response.Method.read_discriminant,
      UScalar.eq_equiv, lift,
      core.f64.F64.to_bits, reference.triple.Row.impl.numerator,
      reference.triple.Row.impl.negative]
  all_goals
    intro returned _
    cases returned with
    | Err _ => rfl
    | Ok row =>
      apply congrArg (fun callback => reference.Register.is_zero row.numerator >>= callback)
      funext zero
      first
      | rfl
      | try rw [subtract_one, bind_tc_ok,
          Initialization.entry_call receipt.stage_times 0#usize (by decide), bind_tc_ok]
        apply congrArg (fun callback => reference.triple.evaluate _ >>= callback)
        funext returned
        cases returned <;> rfl

def rowValue (terms : Slice reference.triple.Term) : ℤ :=
  Navier.SourceProofs.Arithmetic.TripleRow.wordValue (toTerms terms)

abbrev ExactRow (terms : Slice reference.triple.Term) (row : reference.triple.Row) : Prop :=
  ClockTripleAssembly.Meaning terms (.Ok row)

theorem zero_word (terms : Slice reference.triple.Term) (row : reference.triple.Row)
    (exact_row : ExactRow terms row) (zero : Bool)
    (tested : zero = true ↔ denote row.numerator = 0) :
    (!zero) = decide (rowValue terms ≠ 0) := by
  have magnitude := exact_row.2.2.1
  have same_zero : denote row.numerator = 0 ↔ rowValue terms = 0 := by
    rw [magnitude]
    exact Int.natAbs_eq_zero
  cases zero with
  | false =>
    have nonzero : rowValue terms ≠ 0 := by
      intro equal
      have impossible := tested.mpr (same_zero.mpr equal)
      contradiction
    simp only [Bool.not_false, decide_eq_true nonzero]
  | true =>
    have equal := same_zero.mp (tested.mp rfl)
    simp only [Bool.not_true, equal, ne_eq, not_true_eq_false, decide_false]

theorem negative_word (terms : Slice reference.triple.Term) (row : reference.triple.Row)
    (exact_row : ExactRow terms row) (negative : row.negative = true) : rowValue terms < 0 := by
  have sign := exact_row.2.2.2.2.1
  rw [negative] at sign
  exact of_decide_eq_true sign.symm

theorem positive_word (terms : Slice reference.triple.Term) (row : reference.triple.Row)
    (exact_row : ExactRow terms row) (negative : row.negative = false) (zero : Bool)
    (tested : zero = true ↔ denote row.numerator = 0) :
    (!zero) = decide (0 < rowValue terms) := by
  have signed := exact_row.2.2.2.1
  have nonnegative : 0 ≤ rowValue terms := by
    have unsigned : (denote row.numerator : ℤ) = rowValue terms := by
      simpa only [negative, Bool.false_eq_true, ↓reduceIte, rowValue] using signed
    rw [← unsigned]
    positivity
  rw [zero_word terms row exact_row zero tested]
  congr 1
  apply propext
  omega

structure Success (receipt : Receipt) (stage : Fin 2) (defect ordered : Bool) : Prop where
  defect : ∃ row,
    reference.triple.evaluate (defectTerms receipt stage) = ok (.Ok row) ∧
    ExactRow (defectTerms receipt stage) row ∧ defect = decide (rowValue (defectTerms receipt stage) ≠ 0)
  order : if stage.val ≥ activeStages receipt then ordered = false else ∃ row,
    reference.triple.evaluate (orderTerms receipt stage) = ok (.Ok row) ∧
    ExactRow (orderTerms receipt stage) row ∧ ordered = decide (0 < rowValue (orderTerms receipt stage))

def Failed (receipt : Receipt) (stage : Fin 2) : Prop :=
  (∃ error,
    reference.triple.evaluate (defectTerms receipt stage) = ok (.Err error) ∧
    ClockTripleAssembly.Meaning (defectTerms receipt stage) (.Err error) ∧ error ≠ .Capacity) ∨
  (∃ row error,
    reference.triple.evaluate (defectTerms receipt stage) = ok (.Ok row) ∧
    ExactRow (defectTerms receipt stage) row ∧ stage.val < activeStages receipt ∧
    reference.triple.evaluate (orderTerms receipt stage) = ok (.Err error) ∧
    ClockTripleAssembly.Meaning (orderTerms receipt stage) (.Err error) ∧ error ≠ .Capacity)

def Meaning (receipt : Receipt) (stage : Fin 2)
    (returned : core.result.Result (Bool × Bool) ResidualTerminal) : Prop :=
  match returned with
  | .Err refusal => refusal = .ArithmeticInvariant .Clocks ∧ Failed receipt stage
  | .Ok pair => Success receipt stage pair.1 pair.2

set_option backward.isDefEq.respectTransparency false in
theorem run_spec (receipt : Receipt) (stage : Fin 2) :
    runClock receipt stage ⦃ returned => Meaning receipt stage returned ⦄ := by
  obtain ⟨defect, defect_call, defect_meaning⟩ := spec_imp_exists
    (ClockTripleAssembly.evaluate_spec (defectTerms receipt stage))
  rw [runClock, defect_call, bind_tc_ok]
  cases defect with
  | Err error =>
    change (ResidualTerminal.ArithmeticInvariant .Clocks = .ArithmeticInvariant .Clocks) ∧ Failed receipt stage
    refine ⟨rfl, Or.inl ⟨error, defect_call, defect_meaning, ?_⟩⟩
    intro capacity
    rw [capacity] at defect_call
    exact ClockTripleAssembly.capacity_excluded _ defect_call
  | Ok defectRow =>
    change (do let zero ← reference.Register.is_zero defectRow.numerator; _) ⦃ _ ⦄
    obtain ⟨zero, zero_call, zero_meaning⟩ := spec_imp_exists
      (RegisterOps.is_zero_spec defectRow.numerator)
    rw [zero_call, bind_tc_ok]
    have defect_exact := zero_word _ _ defect_meaning zero zero_meaning
    by_cases inactive : stage.val ≥ activeStages receipt
    · rw [if_pos inactive, spec_ok]
      exact ⟨⟨defectRow, defect_call, defect_meaning, defect_exact⟩, by simp [inactive]⟩
    · rw [if_neg inactive]
      obtain ⟨order, order_call, order_meaning⟩ := spec_imp_exists
        (ClockTripleAssembly.evaluate_spec (orderTerms receipt stage))
      rw [order_call, bind_tc_ok]
      cases order with
      | Err error =>
        change (ResidualTerminal.ArithmeticInvariant .Clocks = .ArithmeticInvariant .Clocks) ∧ Failed receipt stage
        refine ⟨rfl, Or.inr ⟨defectRow, error, defect_call, defect_meaning,
          by omega, order_call, order_meaning, ?_⟩⟩
        intro capacity
        rw [capacity] at order_call
        exact ClockTripleAssembly.capacity_excluded _ order_call
      | Ok orderRow =>
        change (if orderRow.negative then _ else _) ⦃ _ ⦄
        cases sign : orderRow.negative with
        | true =>
          simp only [↓reduceIte, spec_ok]
          have negative := negative_word _ _ order_meaning sign
          refine ⟨⟨defectRow, defect_call, defect_meaning, defect_exact⟩, ?_⟩
          rw [if_neg inactive]
          exact ⟨orderRow, order_call, order_meaning, by simp [show ¬0 < rowValue (orderTerms receipt stage) by omega]⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨zero_order, zero_order_call, zero_order_meaning⟩ := spec_imp_exists
            (RegisterOps.is_zero_spec orderRow.numerator)
          rw [zero_order_call, bind_tc_ok, spec_ok]
          refine ⟨⟨defectRow, defect_call, defect_meaning, defect_exact⟩, ?_⟩
          rw [if_neg inactive]
          exact ⟨orderRow, order_call, order_meaning,
            positive_word _ _ order_meaning sign zero_order zero_order_meaning⟩

/-- Total actual call for every stored owner, including nonfinite refusals.
Only the actual two-entry stage cursor is required. -/
theorem clock_spec (receipt : Receipt) (stage : Usize) (inside : stage.val < 2) :
    clock receipt stage ⦃ returned => Meaning receipt ⟨stage.val, inside⟩ returned ⦄ := by
  have same : address ⟨stage.val, inside⟩ = stage := UScalar.eq_imp _ _ rfl
  have correct := run_spec receipt ⟨stage.val, inside⟩
  rw [← clock_call, same] at correct
  exact correct

theorem clock_total (receipt : Receipt) (stage : Usize) (inside : stage.val < 2) :
    clock receipt stage ⦃ _ => True ⦄ := by
  obtain ⟨returned, called, _⟩ := spec_imp_exists (clock_spec receipt stage inside)
  rw [called, spec_ok]
  trivial

end
end Navier.FreeSurfaceResponseResidualSource.ClockAssembly
