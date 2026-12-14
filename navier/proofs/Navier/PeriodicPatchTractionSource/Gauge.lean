import Navier.PeriodicPatchTractionSource.Word104
import Navier.PeriodicPatchTractionSource.Signed104
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-! A successful emitted gauge interval encloses the exact symbolically
centered pressure contribution. The incoming signed sum keeps the original
word units, and all operations are bound to the retained gauge model. -/

open Aeneas Aeneas.Std Result WP Finset NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.PeriodicPatchTractionSource.Gauge

open SharedArithmetic (natDenote intDenote intDenote_eq signed)
open SuccessfulCall (rustThen)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev PatchError := SharedArithmetic.Error
noncomputable def realDenote (value : Integer) : ℝ := (intDenote value : ℝ)
def Contains (interval : Interval) (value : ℝ) : Prop :=
  realDenote interval.lower ≤ value ∧ value ≤ realDenote interval.upper

def Directed (numerator quotient : ℤ) (denominator : Nat) (upper : Bool) : Prop :=
  if upper then numerator ≤ quotient * denominator else quotient * denominator ≤ numerator

theorem directed_floor (number quotient denominator remainder : Nat) (negative upper : Bool)
    (equation : number = quotient * denominator + remainder)
    (not_incremented : remainder = 0 ∨ upper = negative) :
    Directed (signed negative number) (signed negative quotient) denominator upper := by
  have equation_int : (number : ℤ) = (quotient : ℤ) * denominator + remainder := by exact_mod_cast equation
  rcases not_incremented with zero | same
  · subst remainder
    cases negative <;> cases upper <;> simp [Directed,signed]
    all_goals omega
  · subst upper
    cases negative <;> simp [Directed,signed]
    all_goals omega

theorem directed_increment (number quotient denominator remainder : Nat) (negative upper : Bool)
    (equation : number = quotient * denominator + remainder)
    (bounded : remainder < denominator) (different : upper ≠ negative) :
    Directed (signed negative number) (signed negative (quotient + 1)) denominator upper := by
  have equation_int : (number : ℤ) = (quotient : ℤ) * denominator + remainder := by exact_mod_cast equation
  cases negative <;> cases upper <;> simp_all [Directed,signed]
  all_goals nlinarith

def addTail (left right : reference.Register 104#usize) (negative : Bool) :
    Result (core.result.Result Integer PatchError) := do
  let (carry,magnitude) ← reference.Register.overflowing_add left right
  if carry then ok (.Err .Capacity) else Signed104.finishResult magnitude negative

theorem addTail_call (left right : reference.Register 104#usize) (negative : Bool) :
    addTail left right negative =
      Integer.add {negative,magnitude := left} {negative,magnitude := right} := by
  with_unfolding_all
  unfold Integer.add addTail
  rw [if_pos rfl,SharedArithmetic.clone_call,clone_spec,bind_tc_ok]
  rfl

theorem addTail_successful (left right : reference.Register 104#usize) (negative : Bool) (output : Integer)
    (actual : addTail left right negative = ok (.Ok output)) :
    intDenote output = signed negative (natDenote left + natDenote right) := by
  rw [addTail_call] at actual
  have equation := Signed104.add_successful {negative,magnitude := left} {negative,magnitude := right} output actual
  change intDenote output = signed negative (natDenote left) + signed negative (natDenote right) at equation
  simpa only [Signed104.signed_same_add] using equation

theorem divide_successful (input output : Integer) (divisor : U128) (upper : Bool)
    (actual : Integer.divide input divisor upper = ok (.Ok output)) :
    0 < divisor.val ∧ Directed (intDenote input) (intDenote output) divisor.val upper := by
  with_unfolding_all
  obtain ⟨initial,initialized,initial_value⟩ := spec_imp_exists (Natural104.natural_spec divisor)
  obtain ⟨nonzero,nonzero_call,_⟩ := spec_imp_exists (nonzero_new_spec initial.magnitude)
  unfold Integer.divide at actual
  rw [initialized,bind_tc_ok,SharedArithmetic.nonzero_call,nonzero_call,bind_tc_ok] at actual
  cases nonzero with
  | none => cases actual
  | some denominator =>
    have admitted := nonzero_new_positive initial.magnitude denominator nonzero_call
    have denominator_value : natDenote denominator = divisor.val := by
      rw [admitted.1]
      exact initial_value.2.1
    have positive : 0 < divisor.val := by simpa only [denominator_value] using admitted.2
    obtain ⟨division,divided,equation,reduced⟩ := div_rem_ordinary input.magnitude denominator admitted.2
    simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
    rw [SharedArithmetic.division_call,divided,bind_tc_ok,
      SharedArithmetic.quotient_call,division_quotient,bind_tc_ok,
      SharedArithmetic.clone_call,clone_spec,bind_tc_ok,
      SharedArithmetic.remainder_call,division_remainder,bind_tc_ok] at actual
    obtain ⟨empty,zero_call,zero_value⟩ := spec_imp_exists (is_zero_spec division.remainder)
    rw [SharedArithmetic.zero_call,zero_call,bind_tc_ok] at actual
    change natDenote input.magnitude = natDenote division.quotient * natDenote denominator +
      natDenote division.remainder at equation
    change natDenote division.remainder < natDenote denominator at reduced
    rw [denominator_value] at equation reduced
    refine ⟨positive,?_⟩
    cases empty with
    | true =>
      have zero : natDenote division.remainder = 0 := zero_value.mp rfl
      change Signed104.finishResult division.quotient input.negative = ok (.Ok output) at actual
      have finished := Signed104.finish_successful division.quotient input.negative output actual
      rw [intDenote_eq,finished.1]
      exact directed_floor _ _ _ _ _ _ equation (.inl zero)
    | false =>
      by_cases different : upper ≠ input.negative
      · have flag : (upper != input.negative) = true := by simp [different]
        rw [if_pos flag] at actual
        obtain ⟨one,one_call,one_value⟩ := spec_imp_exists (Natural104.natural_spec 1#u128)
        rw [one_call,bind_tc_ok] at actual
        change addTail division.quotient one.magnitude input.negative = ok (.Ok output) at actual
        have finished := addTail_successful division.quotient one.magnitude input.negative output actual
        rw [one_value.2.1] at finished
        rw [intDenote_eq,finished]
        exact directed_increment _ _ _ _ _ _ equation reduced different
      · have same : upper = input.negative := by exact not_ne_iff.mp different
        have flag : (upper != input.negative) = false := by simp [same]
        rw [flag,if_neg Bool.false_ne_true] at actual
        change Signed104.finishResult division.quotient input.negative = ok (.Ok output) at actual
        have finished := Signed104.finish_successful division.quotient input.negative output actual
        rw [intDenote_eq,finished.1]
        exact directed_floor _ _ _ _ _ _ equation (.inr same)

theorem divide_real (input output : Integer) (divisor : U128) (upper : Bool)
    (actual : Integer.divide input divisor upper = ok (.Ok output)) :
    0 < divisor.val ∧ (if upper then (realDenote input / divisor.val ≤ realDenote output)
      else realDenote output ≤ realDenote input / divisor.val) := by
  have result := divide_successful input output divisor upper actual
  have positive : (0 : ℝ) < divisor.val := by exact_mod_cast result.1
  refine ⟨result.1,?_⟩
  cases upper with
  | false =>
    have directed : intDenote output * (divisor.val : ℤ) ≤ intDenote input := result.2
    dsimp only [realDenote]
    apply (le_div_iff₀ positive).2
    exact_mod_cast directed
  | true =>
    have directed : intDenote input ≤ intDenote output * (divisor.val : ℤ) := result.2
    dsimp only [realDenote]
    apply (div_le_iff₀ positive).2
    exact_mod_cast directed

theorem array_read {T : Type} {N : Usize} (array : Array T N) (index : Usize)
    (within : index.val < array.val.length) :
    Array.index_usize array index = ok array.val[index.val] := by
  obtain ⟨value,called,same⟩ := spec_imp_exists (Array.index_usize_spec array index within)
  simpa only [same] using called

def length0 (lengths : Array U64 2#usize) : U64 := lengths.val[0]'(by rw [lengths.property]; decide)

def length1 (lengths : Array U64 2#usize) : U64 := lengths.val[1]'(by rw [lengths.property]; decide)

def span0 (spans : Array cartesian.stokes3.stress.patch.TurnSpan3 2#usize) :
    cartesian.stokes3.stress.patch.TurnSpan3 := spans.val[0]'(by rw [spans.property]; decide)

def span1 (spans : Array cartesian.stokes3.stress.patch.TurnSpan3 2#usize) :
    cartesian.stokes3.stress.patch.TurnSpan3 := spans.val[1]'(by rw [spans.property]; decide)

def gaugeDenominator (spans : Array cartesian.stokes3.stress.patch.TurnSpan3 2#usize) (cells : Usize) :
    Option U128 :=
  (U128.checked_mul (UScalar.cast .U128 cells)
    (core.convert.num.FromU128U32.from (span0 spans).denominator)).bind fun product =>
      U128.checked_mul product (core.convert.num.FromU128U32.from (span1 spans).denominator)

theorem cells_widened (cells : Usize) : (UScalar.cast .U128 cells).val = cells.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have bound := cells.hBounds
  cases System.Platform.numBits_eq <;> scalar_tac

theorem gaugeDenominator_value (spans : Array cartesian.stokes3.stress.patch.TurnSpan3 2#usize)
    (cells : Usize) (output : U128) (actual : gaugeDenominator spans cells = some output) :
    output.val = cells.val * (span0 spans).denominator.val * (span1 spans).denominator.val := by
  unfold gaugeDenominator at actual
  have first_spec := U128.checked_mul_bv_spec (UScalar.cast .U128 cells)
    (core.convert.num.FromU128U32.from (span0 spans).denominator)
  cases first : U128.checked_mul (UScalar.cast .U128 cells)
      (core.convert.num.FromU128U32.from (span0 spans).denominator) with
  | none => rw [first] at actual; cases actual
  | some product =>
    rw [first] at first_spec
    simp only [first,Option.bind_some] at actual
    have second_spec := U128.checked_mul_bv_spec product
      (core.convert.num.FromU128U32.from (span1 spans).denominator)
    rw [actual] at second_spec
    simpa only [first_spec.2.1, cells_widened, core.convert.num.FromU128U32.from_val_eq] using
      second_spec.2.1

theorem gauge_denominator_call
    (spans : Array cartesian.stokes3.stress.patch.TurnSpan3 2#usize) (cells : Usize) :
    core.option.Option.and_then
      cartesian.stokes3.stress.patch.kernel.gauge.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128
      (U128.checked_mul (UScalar.cast .U128 cells)
        (core.convert.num.FromU128U32.from (span0 spans).denominator)) spans =
      ok (gaugeDenominator spans cells) := by
  with_unfolding_all
  have read := array_read spans 1#usize (by rw [spans.property]; decide)
  unfold gaugeDenominator
  cases first : U128.checked_mul (UScalar.cast .U128 cells)
      (core.convert.num.FromU128U32.from (span0 spans).denominator) with
  | none => rfl
  | some product =>
    simp only [core.option.Option.and_then,
      cartesian.stokes3.stress.patch.kernel.gauge.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128.call_once,
      read, bind_tc_ok, cartesian.stokes3.stress.patch.geometry.TurnSpan3.denominator, lift]
    all_goals rfl

def gaugeTail (numerator : Integer)
    (spans : Array cartesian.stokes3.stress.patch.TurnSpan3 2#usize) (cells : Usize) :
    Result (core.result.Result Interval PatchError) :=
  match gaugeDenominator spans cells with
  | none => ok (.Err .Capacity)
  | some denominator =>
    rustThen (Integer.divide numerator denominator false) fun lower =>
    rustThen (Integer.divide numerator denominator true) fun upper => ok (.Ok {lower,upper})

theorem gauge_call (sum : Integer) (lengths : Array U64 2#usize)
    (spans : Array cartesian.stokes3.stress.patch.TurnSpan3 2#usize) (cells : Usize) :
    cartesian.stokes3.stress.patch.kernel.gauge sum lengths spans cells =
      rustThen (Integer.factor sum (length0 lengths)) fun first =>
      rustThen (Integer.factor first (length1 lengths)) fun second =>
      rustThen (Integer.multiply second
        (core.convert.num.FromU64U32.from (span0 spans).numerator) false) fun third =>
      rustThen (Integer.multiply third
        (core.convert.num.FromU64U32.from (span1 spans).numerator) false) fun fourth =>
      rustThen (Integer.shift fourth 144#usize) fun numerator => gaugeTail numerator spans cells := by
  with_unfolding_all
  have l0 : Array.index_usize lengths 0#usize = ok (length0 lengths) :=
    array_read lengths 0#usize (by rw [lengths.property]; decide)
  have l1 : Array.index_usize lengths 1#usize = ok (length1 lengths) :=
    array_read lengths 1#usize (by rw [lengths.property]; decide)
  have s0 : Array.index_usize spans 0#usize = ok (span0 spans) :=
    array_read spans 0#usize (by rw [spans.property]; decide)
  have s1 : Array.index_usize spans 1#usize = ok (span1 spans) :=
    array_read spans 1#usize (by rw [spans.property]; decide)
  unfold cartesian.stokes3.stress.patch.kernel.gauge rustThen
  rw [l0,bind_tc_ok]
  apply (Aeneas.Std.bind_eq_iff _ _ _).2
  intro returned _
  cases returned with
  | Err error => rfl
  | Ok first =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,l1]
    apply (Aeneas.Std.bind_eq_iff _ _ _).2
    intro returned _
    cases returned with
    | Err error => rfl
    | Ok second =>
      simp only [bind_tc_ok,s0,cartesian.stokes3.stress.patch.geometry.TurnSpan3.numerator,lift]
      apply (Aeneas.Std.bind_eq_iff _ _ _).2
      intro returned _
      cases returned with
      | Err error => rfl
      | Ok third =>
        simp only [bind_tc_ok, s1]
        apply (Aeneas.Std.bind_eq_iff _ _ _).2
        intro returned _
        cases returned with
        | Err error => rfl
        | Ok fourth =>
          simp only [bind_tc_ok]
          apply (Aeneas.Std.bind_eq_iff _ _ _).2
          intro returned _
          cases returned with
          | Err error => rfl
          | Ok numerator =>
            simp only [bind_tc_ok, cartesian.stokes3.stress.patch.geometry.TurnSpan3.denominator]
            rw [gauge_denominator_call spans cells, bind_tc_ok]
            unfold gaugeTail
            cases gaugeDenominator spans cells with
            | none => rfl
            | some denominator =>
              simp only [core.option.Option.ok_or, bind_tc_ok]
              unfold rustThen
              apply (Aeneas.Std.bind_eq_iff _ _ _).2
              intro lower _
              cases lower with
              | Err error => rfl
              | Ok lower =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
                apply (Aeneas.Std.bind_eq_iff _ _ _).2
                intro upper _
                cases upper <;> rfl

theorem gauge_successful (sum : Integer) (lengths : Array U64 2#usize)
    (spans : Array cartesian.stokes3.stress.patch.TurnSpan3 2#usize) (cells : Usize) (output : Interval)
    (actual : cartesian.stokes3.stress.patch.kernel.gauge sum lengths spans cells = ok (.Ok output)) :
    Word104.FiniteWord (length0 lengths) ∧ Word104.FiniteWord (length1 lengths) ∧
    0 < cells.val * (span0 spans).denominator.val * (span1 spans).denominator.val ∧
    Contains output ((intDenote sum : ℝ) * Word104.units (length0 lengths) * Word104.units (length1 lengths) *
      (span0 spans).numerator.val * (span1 spans).numerator.val * 2^144 /
        (cells.val * (span0 spans).denominator.val * (span1 spans).denominator.val)) := by
  with_unfolding_all
  rw [gauge_call] at actual
  obtain ⟨first,first_call,rest⟩ := SuccessfulCall.successful _ _ _ actual
  obtain ⟨second,second_call,rest⟩ := SuccessfulCall.successful _ _ _ rest
  obtain ⟨third,third_call,rest⟩ := SuccessfulCall.successful _ _ _ rest
  obtain ⟨fourth,fourth_call,rest⟩ := SuccessfulCall.successful _ _ _ rest
  obtain ⟨numerator,shift_call,rest⟩ := SuccessfulCall.successful _ _ _ rest
  have first_value := Word104.factor_successful sum first _ first_call
  have second_value := Word104.factor_successful first second _ second_call
  have third_value := Signed104.multiply_successful second third
    (core.convert.num.FromU64U32.from (span0 spans).numerator) false third_call
  have fourth_value := Signed104.multiply_successful third fourth
    (core.convert.num.FromU64U32.from (span1 spans).numerator) false fourth_call
  have shifted_value := CheckedShift104.signed_successful fourth numerator 144#usize shift_call
  unfold gaugeTail at rest
  cases admitted : gaugeDenominator spans cells with
  | none => rw [admitted] at rest; cases rest
  | some denominator =>
    rw [admitted] at rest
    obtain ⟨lower,lower_call,rest⟩ := SuccessfulCall.successful _ _ _ rest
    obtain ⟨upper,upper_call,rest⟩ := SuccessfulCall.successful _ _ _ rest
    have same := core.result.Result.Ok.inj (Result.ok.inj rest)
    subst output
    have lower_value := divide_real numerator lower denominator false lower_call
    have upper_value := divide_real numerator upper denominator true upper_call
    have denominator_value := gaugeDenominator_value spans cells denominator admitted
    refine ⟨first_value.1,second_value.1,by simpa only [denominator_value] using lower_value.1,?_⟩
    have numerator_value : intDenote numerator = intDenote sum * Word104.units (length0 lengths) *
        Word104.units (length1 lengths) * (span0 spans).numerator.val * (span1 spans).numerator.val * 2^144 := by
      rw [shifted_value,fourth_value.1,third_value.1,second_value.2,first_value.2]
      simp only [Bool.false_eq_true, ↓reduceIte, core.convert.num.FromU64U32.from_val_eq,
        show (144#usize).val = 144 by rfl]
    have real_numerator : realDenote numerator = (intDenote sum : ℝ) * Word104.units (length0 lengths) *
        Word104.units (length1 lengths) * (span0 spans).numerator.val * (span1 spans).numerator.val * 2^144 := by
      dsimp only [realDenote]
      exact_mod_cast numerator_value
    have real_denominator : (denominator.val : ℝ) =
        cells.val * (span0 spans).denominator.val * (span1 spans).denominator.val := by
      exact_mod_cast denominator_value
    have enclosed : Contains {lower,upper} (realDenote numerator / denominator.val) :=
      ⟨lower_value.2,upper_value.2⟩
    simpa only [real_numerator,real_denominator] using enclosed

noncomputable def dyadic (base : ℕ) (word : Integer) : ℝ := realDenote word / 2 ^ base

noncomputable def spanValue (span : cartesian.stokes3.stress.patch.TurnSpan3) : ℝ :=
  (span.numerator.val : ℝ) / span.denominator.val

/-- Geometric area times the exact pressure mean, using the incoming signed
word sum in units `2⁻¹⁰⁷⁴`. -/
noncomputable def exactGauge (sum : Integer) (lengths : Array U64 2#usize)
    (spans : Array cartesian.stokes3.stress.patch.TurnSpan3 2#usize) (cells : Usize) : ℝ :=
  dyadic 1074 sum * Word104.decoded (length0 lengths) * Word104.decoded (length1 lengths) *
    spanValue (span0 spans) * spanValue (span1 spans) / cells.val

private theorem normalize (s a b n₀ n₁ c d₀ d₁ unit pad : ℝ)
    (hc : c ≠ 0) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) (hu : unit ≠ 0) (hp : pad ≠ 0) :
    (s * a * b * n₀ * n₁ * pad / (c * d₀ * d₁)) / (unit * unit * unit * pad) =
      (s / unit * (a / unit) * (b / unit) * (n₀ / d₀) * (n₁ / d₁)) / c := by
  field_simp

/-- Both actual returned endpoints bound the exact physical gauge term, with
the same `2⁻³³⁶⁶` output scale as the patch row reduction. -/
theorem gauge_successful_decoded (sum : Integer) (lengths : Array U64 2#usize)
    (spans : Array cartesian.stokes3.stress.patch.TurnSpan3 2#usize) (cells : Usize) (output : Interval)
    (actual : cartesian.stokes3.stress.patch.kernel.gauge sum lengths spans cells = ok (.Ok output)) :
    Word104.FiniteWord (length0 lengths) ∧ Word104.FiniteWord (length1 lengths) ∧
    0 < cells.val * (span0 spans).denominator.val * (span1 spans).denominator.val ∧
    dyadic 3366 output.lower ≤ exactGauge sum lengths spans cells ∧
    exactGauge sum lengths spans cells ≤ dyadic 3366 output.upper := by
  obtain ⟨finite0, finite1, denominator, enclosed⟩ := gauge_successful sum lengths spans cells output actual
  have positive : 0 < (cells.val : ℝ) * (span0 spans).denominator.val *
      (span1 spans).denominator.val := by exact_mod_cast denominator
  have cells_ne : (cells.val : ℝ) ≠ 0 := by intro zero; simp [zero] at positive
  have span0_ne : ((span0 spans).denominator.val : ℝ) ≠ 0 := by intro zero; simp [zero] at positive
  have span1_ne : ((span1 spans).denominator.val : ℝ) ≠ 0 := by intro zero; simp [zero] at positive
  have scale : (2 : ℝ) ^ 3366 = (2 : ℝ) ^ 1074 * 2 ^ 1074 * 2 ^ 1074 * 2 ^ 144 := by
    rw [← pow_add, ← pow_add, ← pow_add]
  have represented : ((intDenote sum : ℝ) * Word104.units (length0 lengths) * Word104.units (length1 lengths) *
      (span0 spans).numerator.val * (span1 spans).numerator.val * 2 ^ 144 /
        (cells.val * (span0 spans).denominator.val * (span1 spans).denominator.val)) / (2 : ℝ) ^ 3366 =
      exactGauge sum lengths spans cells := by
    rw [scale]
    exact normalize _ _ _ _ _ _ _ _ _ _ cells_ne span0_ne span1_ne (by positivity) (by positivity)
  have positiveBase : 0 ≤ (2 : ℝ) ^ 3366 := by positivity
  refine ⟨finite0, finite1, denominator, ?_⟩
  rw [← represented]
  exact ⟨div_le_div_of_nonneg_right enclosed.1 positiveBase,
    div_le_div_of_nonneg_right enclosed.2 positiveBase⟩

/-- If the caller supplies the exact integer sum of the original words, the
same interval encloses the area times their exact cell mean. -/
theorem gauge_successful_of_pressure_sum (sum : Integer) (lengths : Array U64 2#usize)
    (spans : Array cartesian.stokes3.stress.patch.TurnSpan3 2#usize) (cells : Usize) (output : Interval)
    (pressure : Fin cells.val → U64) (sum_eq : intDenote sum = ∑ i, Word104.units (pressure i))
    (actual : cartesian.stokes3.stress.patch.kernel.gauge sum lengths spans cells = ok (.Ok output)) :
    let area := Word104.decoded (length0 lengths) * Word104.decoded (length1 lengths) *
      spanValue (span0 spans) * spanValue (span1 spans)
    let mean := (∑ i, Word104.decoded (pressure i)) / (cells.val : ℝ)
    dyadic 3366 output.lower ≤ area * mean ∧ area * mean ≤ dyadic 3366 output.upper := by
  have castSum : (intDenote sum : ℝ) = ∑ i, (Word104.units (pressure i) : ℝ) := by
    exact_mod_cast sum_eq
  have decodedSum : dyadic 1074 sum = ∑ i, Word104.decoded (pressure i) := by
    rw [dyadic, realDenote, castSum]
    simp only [Word104.decoded, ← Finset.sum_div]
  have bounds := (gauge_successful_decoded sum lengths spans cells output actual).2.2.2
  simpa only [exactGauge, decodedSum, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using bounds

end Navier.PeriodicPatchTractionSource.Gauge

/-- info: 'Navier.PeriodicPatchTractionSource.Gauge.gauge_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.Gauge.gauge_successful

/-- info: 'Navier.PeriodicPatchTractionSource.Gauge.gauge_successful_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.Gauge.gauge_successful_decoded

/-- info: 'Navier.PeriodicPatchTractionSource.Gauge.gauge_successful_of_pressure_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.Gauge.gauge_successful_of_pressure_sum
