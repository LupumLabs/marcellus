import Max.Arithmetic.LedgerStepModel
import Max.Generated.LedgerStepSource
import Max.Geometry.RotationPolygonWordsBase

/-!
# Shared definitions for the capture of the remesh step replay

These definitions relate the Charon and Aeneas extraction `Max.LedgerStepSource`
of the Rust kernel `max::ledger_step::kernel::check` to the hand-written model
`Max.LedgerStepReplay.check` of `Max.LedgerStepModel`. A word stands for a signed
integer through its sign and the magnitude of its sixteen base-`2 ^ 32` limbs.
`decode` reads extracted tables as a model step, decoding a zero denominator as
one; `Positive` excludes zero denominators, as the `NonZeroU64` fields of the
public Rust `Step` do. `verdict` maps an extracted result to a model result and
a panic or divergence to `none`.
-/

namespace Max.LedgerStepCapture

open Aeneas Aeneas.Std Result
open MaxLedgerStepSource

set_option autoImplicit false

/-- Sixteen little-endian base-`2 ^ 32` limbs. -/
abbrev Limbs := Std.Array U32 16#usize

/-- The magnitude of sixteen limbs. -/
def magnitude (a : Limbs) : ℕ := RotationPolygonWords.digitsValue a.val

/-- The integer a word stands for. -/
def Word.val (w : ledger_step.word.Word) : ℤ :=
  if w.negative then -(magnitude w.limbs : ℤ) else magnitude w.limbs

/-- A canonical word: zero is never negative. -/
def Word.Canonical (w : ledger_step.word.Word) : Prop :=
  w.negative = true → magnitude w.limbs ≠ 0

/-- A checked magnitude: the run succeeds with `value` when it is below `2 ^ 512` and with `none`
otherwise. -/
def MagChecked (run : Result (Option Limbs)) (value : ℕ) : Prop :=
  ∃ r, run = ok r ∧
    r.map magnitude = if value < Max.LedgerStepReplay.wordBound then some value else none

/-- A checked word: the run succeeds with a canonical word for the model's `word z`. -/
def WordChecked (run : Result (Option ledger_step.word.Word)) (z : ℤ) : Prop :=
  ∃ r, run = ok r ∧ r.map Word.val = Max.LedgerStepReplay.word z ∧ ∀ w ∈ r, Word.Canonical w

/-- The model multipliers of extracted multipliers. -/
def Scales.val (s : ledger_step.kernel.Scales) : Max.LedgerStepReplay.Scales :=
  ⟨Word.val s.spread, Word.val s.read, Word.val s.gram, Word.val s.factor, Word.val s.clear⟩

/-- All five multipliers are canonical. -/
def Scales.Canonical (s : ledger_step.kernel.Scales) : Prop :=
  Word.Canonical s.spread ∧ Word.Canonical s.read ∧ Word.Canonical s.gram ∧
    Word.Canonical s.factor ∧ Word.Canonical s.clear

/-- The facts the dimension and shape checks establish before any row is computed. -/
def Shaped (t : ledger_step.kernel.Tables) : Prop :=
  1 ≤ t.dimension.val ∧ t.dimension.val ≤ 8 ∧
    t.gram.length = t.dimension.val * t.dimension.val ∧
    t.residual.length = t.dimension.val * t.dimension.val ∧
    t.read.length = t.dimension.val ∧
    t.lower.length = t.dimension.val * t.dimension.val ∧
    t.pivots.length = t.dimension.val

/-- Every denominator and the weight numerator are nonzero. -/
def Positive (t : ledger_step.kernel.Tables) : Prop :=
  t.gram_denominator.val ≠ 0 ∧ t.residual_denominator.val ≠ 0 ∧ t.read_denominator.val ≠ 0 ∧
    t.weight_numerator.val ≠ 0 ∧ t.weight_denominator.val ≠ 0 ∧
    t.coefficient_denominator.val ≠ 0 ∧ t.lower_denominator.val ≠ 0 ∧
    t.pivot_denominator.val ≠ 0

/-- The model table of extracted numerators and a denominator; zero decodes as one. -/
def decodeTable (l : Slice I128) (d : U64) : Max.LedgerStepReplay.Table :=
  ⟨l.val.map IScalar.val, Nat.toPNat' d.val⟩

/-- The model step of extracted tables. -/
def decode (t : ledger_step.kernel.Tables) : Max.LedgerStepReplay.Step where
  dimension := t.dimension.val
  gram := decodeTable t.gram t.gram_denominator
  residual := decodeTable t.residual t.residual_denominator
  read := decodeTable t.read t.read_denominator
  weightNumerator := Nat.toPNat' t.weight_numerator.val
  weightDenominator := Nat.toPNat' t.weight_denominator.val
  coefficientNumerator := t.coefficient_numerator.val
  coefficientDenominator := Nat.toPNat' t.coefficient_denominator.val
  lower := decodeTable t.lower t.lower_denominator
  pivots := decodeTable t.pivots t.pivot_denominator

/-- The model table name of an extracted table name. -/
def decodeName : ledger_step.Table → Max.LedgerStepReplay.TableName
  | .Gram => .gram
  | .Residual => .residual
  | .Read => .read
  | .Lower => .lower
  | .Pivots => .pivots

/-- The model error of an extracted error. -/
def decodeError : ledger_step.Error → Max.LedgerStepReplay.Error
  | .EmptyDimension => .emptyDimension
  | .DimensionLimit limit actual => .dimensionLimit limit.val actual.val
  | .Shape table expected actual => .shape (decodeName table) expected.val actual.val
  | .Asymmetric table row column => .asymmetric (decodeName table) row.val column.val
  | .NotUnitLower row column => .notUnitLower row.val column.val
  | .NegativePivot index => .negativePivot index.val
  | .NotDominant row => .notDominant row.val
  | .Overflow => .overflow

/-- The model result of an extracted result; a panic or divergence maps to `none`. -/
def verdict : Result (core.result.Result Unit ledger_step.Error) →
    Option (Except Max.LedgerStepReplay.Error Unit)
  | ok (.Ok ()) => some (.ok ())
  | ok (.Err e) => some (.error (decodeError e))
  | _ => none

@[simp] theorem decodeTable_numerators (l : Slice I128) (d : U64) :
    (decodeTable l d).numerators = l.val.map IScalar.val := rfl

@[simp] theorem decode_dimension (t : ledger_step.kernel.Tables) :
    (decode t).dimension = t.dimension.val := rfl

@[simp] theorem decode_coefficientNumerator (t : ledger_step.kernel.Tables) :
    (decode t).coefficientNumerator = t.coefficient_numerator.val := rfl

@[simp] theorem verdict_ok : verdict (ok (.Ok ())) = some (.ok ()) := rfl

@[simp] theorem verdict_err (e : ledger_step.Error) :
    verdict (ok (.Err e)) = some (.error (decodeError e)) := rfl

/-- The decoded Gram table. -/
theorem decode_gram (t : ledger_step.kernel.Tables) :
    (decode t).gram = decodeTable t.gram t.gram_denominator := rfl

/-- The decoded residual Gram table. -/
theorem decode_residual (t : ledger_step.kernel.Tables) :
    (decode t).residual = decodeTable t.residual t.residual_denominator := rfl

/-- The decoded reads. -/
theorem decode_read (t : ledger_step.kernel.Tables) :
    (decode t).read = decodeTable t.read t.read_denominator := rfl

/-- The decoded lower factor. -/
theorem decode_lower (t : ledger_step.kernel.Tables) :
    (decode t).lower = decodeTable t.lower t.lower_denominator := rfl

/-- The decoded pivots. -/
theorem decode_pivots (t : ledger_step.kernel.Tables) :
    (decode t).pivots = decodeTable t.pivots t.pivot_denominator := rfl

/-- A nonzero `U64` decodes to itself. -/
theorem decode_pnat {x : U64} (h : x.val ≠ 0) : ((Nat.toPNat' x.val : ℕ+) : ℕ) = x.val := by
  rw [Nat.toPNat'_coe, if_pos (Nat.pos_of_ne_zero h)]

theorem word_val_of_negative {w : ledger_step.word.Word} (h : w.negative = true) :
    Word.val w = -(magnitude w.limbs : ℤ) := by
  simp [Word.val, h]

theorem word_val_of_nonnegative {w : ledger_step.word.Word} (h : w.negative = false) :
    Word.val w = magnitude w.limbs := by
  simp [Word.val, h]

end Max.LedgerStepCapture
