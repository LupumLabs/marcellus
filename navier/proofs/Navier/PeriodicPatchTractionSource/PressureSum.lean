import Navier.PeriodicPatchTractionSource.Gauge
import Mathlib.Algebra.BigOperators.Fin

/-! Exact pressure accumulator for the gauge call. The row arithmetic invokes
the retained emitted `Integer.word` and `Integer.add` in the order of the
native pressure sweep. Binding reads to the borrowed frame is a caller fact. -/

open Aeneas Aeneas.Std Result Finset NavierPeriodicPatchTractionSource

namespace Navier.PeriodicPatchTractionSource.PressureSum

open SharedArithmetic (intDenote natDenote)
open SuccessfulCall (rustThen)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false

/-- The native initializer has positive sign and the shared emitted zero register. -/
def initial : Integer :=
  { negative := false, magnitude := NavierArithmeticSource.reference.Register.ZERO 104#usize }

theorem initial_exact : intDenote initial = 0 := by
  rw [SharedArithmetic.intDenote_eq]
  change (natDenote (NavierArithmeticSource.reference.Register.ZERO 104#usize) : ℤ) = 0
  unfold NavierArithmeticSource.reference.Register.ZERO
  change (Navier.SourceProofs.Inventory.value (Array.repeat 104#usize 0#u64).val (104#usize).val : ℤ) = 0
  exact_mod_cast (Navier.SourceProofs.Tolerance.value_repeat_zero (N := 104#usize) _ (Nat.le_refl _))

/-- The two fallible operations in one pressure row. -/
def push (accumulator : Integer) (word : U64) : Result (core.result.Result Integer SharedArithmetic.Error) :=
  rustThen (Integer.word word) (Integer.add accumulator)

theorem push_successful (accumulator returned : Integer) (word : U64)
    (actual : push accumulator word = ok (.Ok returned)) :
    Word104.FiniteWord word ∧ intDenote returned = intDenote accumulator + Word104.units word := by
  obtain ⟨decoded, read, added⟩ :=
    SuccessfulCall.successful (Integer.word word) (Integer.add accumulator) returned actual
  obtain ⟨finite, value⟩ := Word104.word_successful word decoded read
  refine ⟨finite, ?_⟩
  rw [Signed104.add_successful accumulator decoded returned added, value]

/-- Fold the pressure operands in source cell order, short-circuiting through
the same Result continuation as each emitted checked arithmetic row. -/
def accumulate (words : List U64) (accumulator : Integer) :
    Result (core.result.Result Integer SharedArithmetic.Error) :=
  match words with
  | [] => ok (.Ok accumulator)
  | word :: rest => rustThen (push accumulator word) (accumulate rest)

theorem accumulate_successful (words : List U64) (start returned : Integer)
    (actual : accumulate words start = ok (.Ok returned)) :
    (∀ word ∈ words, Word104.FiniteWord word) ∧
      intDenote returned = intDenote start + (words.map Word104.units).sum := by
  induction words generalizing start with
  | nil =>
    unfold accumulate at actual
    have same := core.result.Result.Ok.inj (Result.ok.inj actual)
    subst returned
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.map_nil, List.sum_nil, add_zero,
      and_self]
  | cons word rest induction =>
    obtain ⟨next, called, tail⟩ :=
      SuccessfulCall.successful (push start word) (accumulate rest) returned actual
    obtain ⟨finite, total⟩ := push_successful start next word called
    obtain ⟨remaining, summed⟩ := induction next tail
    constructor
    · intro operand member
      rcases List.mem_cons.mp member with rfl | inside
      · exact finite
      · exact remaining operand inside
    · rw [summed, total, List.map_cons, List.sum_cons, add_assoc]

private theorem sum_ofFn {n : ℕ} (words : Fin n → U64) :
    ((List.ofFn words).map Word104.units).sum = ∑ i, Word104.units (words i) := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.map_nil, List.sum_nil, univ_eq_empty, sum_empty]
  | succ n induction =>
    simp only [List.ofFn_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, induction]

/-- Connect the successful arithmetic sweep of the original words to the
successful emitted gauge. The same `cells` types the words and divides the mean. -/
theorem gauge_after_pressure_sum (cells : Usize) (pressure : Fin cells.val → U64)
    (lengths : Array U64 2#usize)
    (spans : Array cartesian.stokes3.stress.patch.TurnSpan3 2#usize) (sum : Integer) (output : Interval)
    (summed : accumulate (List.ofFn pressure) initial = ok (.Ok sum))
    (called : cartesian.stokes3.stress.patch.kernel.gauge sum lengths spans cells = ok (.Ok output)) :
    let area := Word104.decoded (Gauge.length0 lengths) * Word104.decoded (Gauge.length1 lengths) *
      Gauge.spanValue (Gauge.span0 spans) * Gauge.spanValue (Gauge.span1 spans)
    let mean := (∑ i, Word104.decoded (pressure i)) / (cells.val : ℝ)
    (∀ i, Word104.FiniteWord (pressure i)) ∧
      Gauge.dyadic 3366 output.lower ≤ area * mean ∧ area * mean ≤ Gauge.dyadic 3366 output.upper := by
  obtain ⟨finite, exactSum⟩ := accumulate_successful (List.ofFn pressure) initial sum summed
  rw [initial_exact, zero_add, sum_ofFn] at exactSum
  exact ⟨fun i => finite (pressure i) (List.mem_ofFn.mpr ⟨i, rfl⟩),
    Gauge.gauge_successful_of_pressure_sum sum lengths spans cells output pressure exactSum called⟩

end Navier.PeriodicPatchTractionSource.PressureSum

/-- info: 'Navier.PeriodicPatchTractionSource.PressureSum.accumulate_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.PressureSum.accumulate_successful

/-- info: 'Navier.PeriodicPatchTractionSource.PressureSum.gauge_after_pressure_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.PressureSum.gauge_after_pressure_sum
