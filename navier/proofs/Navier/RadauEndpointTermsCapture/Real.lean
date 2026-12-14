import Navier.RadauEndpointTermsCapture.Join
import Navier.RadauEndpointDivergenceCapture.LimitLink

open Aeneas Aeneas.Std Result
open NavierArithmeticSource.reference.triple (Term Row evaluate)
open NavierGrid3Source.cartesian.grid3
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.SourceProofs.Arithmetic.TripleRow
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau.endpoint_divergence
open NavierRadauEndpointLimitCapture.cartesian.stokes3.radau.endpoint_divergence
open Navier.RadauEndpointDivergenceCapture (within_absolute_limit_returns)
open scoped NNReal

set_option autoImplicit false
set_option exponentiation.threshold 8192

namespace Navier.RadauEndpointTermsCapture

open Grid3 FaceTable MomentumTransport RadauMomentumTransport RadauEndpointDivergence

noncomputable section

def timestepValue (p : PreparedRadauTransport3) : ℝ :=
  rationalWord p.receipt.timestep.bits

def endpointDivergence (p : PreparedRadauTransport3)
    (a : AdmittedIntegerLayout (sourceLayout p)) (fit : FieldsFit p)
    (cell : Cells (sourceLayout p)) (nonnegative : ∀ axis, 0 ≤ inverseValue p axis) : ℝ :=
  divergence (sourceLayout p) a (inverseValues p nonnegative)
    (derivative (sourceLayout p) (timestepValue p)
      (faceValues p p.source.current.velocity.values fit.source) (stageValues p fit) 1) cell

/-- The signed register value before division by the triple lattice scale. -/
def signedUnits (negative : Bool) (n : NavierArithmeticSource.reference.Register 99#usize) : ℤ :=
  if negative then -(denote n : ℤ) else denote n

private theorem paired_units (terms : Std.Array Term 18#usize) (words : Words)
    (exact_terms : terms.val = signedTerms words) (finite : WordsFinite words) :
    ∃ first last, evaluate (firstGroup words) = ok (.Ok first) ∧
      evaluate (lastGroup words) = ok (.Ok last) ∧
      wordValue terms.to_slice = rowUnits first + rowUnits last := by
  have ⟨first_valid, last_valid⟩ := groups_admitted words finite
  obtain ⟨first, firstCall, _, _, firstUnits, _, _⟩ := evaluate_admitted _ first_valid
  obtain ⟨last, lastCall, _, _, lastUnits, _, _⟩ := evaluate_admitted _ last_valid
  refine ⟨first, last, firstCall, lastCall, ?_⟩
  simp only [rowUnits, firstUnits, lastUnits, wordValue, Array.to_slice,
    exact_terms, ← groups_append words, List.map_append, List.sum_append]

private theorem signed_units_abs (negative : Bool)
    (n : NavierArithmeticSource.reference.Register 99#usize) :
    |signedUnits negative n| = (denote n : ℤ) := by
  cases negative <;> simp [signedUnits]

private theorem row_real_units (row : Row) :
    MomentumMeaning.returnedReal row = (rowUnits row : ℝ) / 2 ^ 3222 := by
  simp only [MomentumMeaning.returnedReal, rowUnits, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, apply_ite, Rat.cast_neg, Rat.cast_natCast, Int.cast_neg, Int.cast_natCast]

theorem selected_merge_real (p : PreparedRadauTransport3)
    (a : AdmittedIntegerLayout (sourceLayout p)) (fit : FieldsFit p)
    (cell : Cells (sourceLayout p)) (finite : WordsFinite (storedWords p a fit cell))
    (nonnegative : ∀ axis, 0 ≤ inverseValue p axis) (step : 0 < timestepValue p) :
    ∃ (terms : Std.Array Term 18#usize) (negative : Bool)
        (numerator : NavierArithmeticSource.reference.Register 99#usize),
      select_terms p (wordOfFin (sourceLayout p).cells cell) = ok (some terms) ∧
      NavierRadauEndpointDivergenceCapture.reference.triple.evaluate_two_nines terms =
        ok (.Ok (negative, numerator)) ∧
      (signedUnits negative numerator : ℝ) / 2 ^ 3222 =
        2 * timestepValue p * endpointDivergence p a fit cell nonnegative := by
  obtain ⟨terms, negative, n, selected, exact_terms, merged, signed, _⟩ :=
    selection_merges p a fit cell finite
  obtain ⟨first, last, firstCall, lastCall, paired⟩ :=
    paired_units terms (storedWords p a fit cell) exact_terms finite
  have units : signedUnits negative n = rowUnits first + rowUnits last := signed.trans paired
  have scaled := returned_sum_eq_endpoint (sourceLayout p) a cell (storedWords p a fit cell)
    (inverseValues p nonnegative) step (faceValues p p.source.current.velocity.values fit.source)
    (stageValues p fit) (stored_fields_captured p a fit cell nonnegative) first last firstCall lastCall
  refine ⟨terms, negative, n, selected, merged, ?_⟩
  simpa only [units, Int.cast_add, add_div, ← row_real_units, endpointDivergence] using scaled

/-- Each call and the cell word identify the values retained by the public
borrowed row. These identities are explicit premises for the wrapper. -/
structure RowCalls (row : RadauEndpointDerivativeDivergence3)
    (cell : Cells (sourceLayout row.prepared)) : Prop where
  cellWord : row.cell = wordOfFin (sourceLayout row.prepared).cells cell
  selected : select_terms row.prepared row.cell = ok (some row.terms)
  merged : NavierRadauEndpointDivergenceCapture.reference.triple.evaluate_two_nines row.terms =
    ok (.Ok (row.negative, row.numerator))

private theorem signed_admitted (word : U64) (admitted : Navier.SourceProofs.Word.Admitted word) :
    signedWord word = (Navier.SourceProofs.Word.magnitude word : ℤ) := by
  rcases admitted.2 with sign | ⟨exponent, fraction⟩
  · simp only [signedWord, sign, if_true]
  · have zero : Navier.SourceProofs.Word.magnitude word = 0 := by
      simp only [Navier.SourceProofs.Word.magnitude, exponent, fraction, if_true]
    simp [signedWord, zero]

private theorem threshold_units (timestep limit : U64)
    (step : Navier.SourceProofs.Word.Admitted timestep) (cap : Navier.SourceProofs.Word.Admitted limit) :
    wordTermValue (thresholdTerm timestep limit) = ((
      2 ^ 1075 * Navier.SourceProofs.Word.magnitude timestep *
        Navier.SourceProofs.Word.magnitude limit : ℕ) : ℤ) := by
  have two : signedWord 0x4000000000000000#u64 = (((2 : ℕ) ^ 1075) : ℤ) := by
    norm_num [signedWord, Navier.SourceProofs.Word.magnitude, Navier.SourceProofs.Word.exponent,
      Navier.SourceProofs.Word.fraction]
  change signedWord 0x4000000000000000#u64 * signedWord timestep * signedWord limit = _
  rw [two, signed_admitted timestep step, signed_admitted limit cap]
  push_cast
  rfl

theorem retained_cap_iff (row : RadauEndpointDerivativeDivergence3)
    (a : AdmittedIntegerLayout (sourceLayout row.prepared)) (fit : FieldsFit row.prepared)
    (cell : Cells (sourceLayout row.prepared)) (calls : RowCalls row cell)
    (finite : WordsFinite (storedWords row.prepared a fit cell))
    (nonnegative : ∀ axis, 0 ≤ inverseValue row.prepared axis)
    (step : 0 < timestepValue row.prepared) (limit : NavierSource.F64)
    (step_admitted : Navier.SourceProofs.Word.Admitted row.prepared.receipt.timestep.bits)
    (limit_admitted : Navier.SourceProofs.Word.Admitted limit.bits) :
    RadauEndpointDerivativeDivergence3.within_absolute_limit row limit = ok (.Ok true) ↔
      |endpointDivergence row.prepared a fit cell nonnegative| ≤ (rationalWord limit.bits : ℝ) := by
  let p := row.prepared
  let words := storedWords p a fit cell
  obtain ⟨terms, neg, n, selected, exact_terms, merged, units, _⟩ :=
    selection_merges p a fit cell finite
  have retained : row.terms = terms := Option.some.inj (Result.ok.inj
    ((calls.cellWord ▸ selected).symm.trans calls.selected)).symm
  have combined : (row.negative, row.numerator) = (neg, n) :=
    core.result.Result.Ok.inj (Result.ok.inj ((retained ▸ calls.merged).symm.trans merged))
  obtain ⟨first, last, firstCall, lastCall, paired⟩ := paired_units terms words exact_terms finite
  have merged_units : signedUnits row.negative row.numerator = rowUnits first + rowUnits last := by
    have signs := congrArg (fun pair => signedUnits pair.1 pair.2) combined
    exact signs.trans (units.trans paired)
  have comparison := integer_cap_iff (sourceLayout p) a cell words (inverseValues p nonnegative)
    step (faceValues p p.source.current.velocity.values fit.source) (stageValues p fit)
    (stored_fields_captured p a fit cell nonnegative) first last firstCall lastCall limit.bits
  rw [← merged_units, signed_units_abs, threshold_units words.timestep limit.bits step_admitted
    limit_admitted, Int.ofNat_le] at comparison
  rw [within_absolute_limit_returns row limit step_admitted limit_admitted]
  simpa only [Result.ok.injEq, core.result.Result.Ok.injEq, decide_eq_true_eq,
    p, words, storedWords, endpointDivergence] using comparison

end

end Navier.RadauEndpointTermsCapture

/-- info: 'Navier.RadauEndpointTermsCapture.selected_merge_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointTermsCapture.selected_merge_real

/-- info: 'Navier.RadauEndpointTermsCapture.retained_cap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointTermsCapture.retained_cap_iff
