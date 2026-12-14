import Max.Arithmetic.LedgerStepCaptureSound

/-!
# The captured public entry `verify`

The extraction `Max.LedgerStepSource` also captures the public
`max::ledger_step::verify` and the accessors of `Admitted`. The NonZero adapter of
`extract-rust.sh` models each `NonZeroU64` field as a `U64` value with a proof that it is
nonzero, and `NonZeroU64::get` as the projection to that value. `tablesOf` reads a public
step as the kernel tables that `verify` builds, and `decodeStep` reads it as a model step.
`positive_tablesOf` derives `Positive` from the nonzero fields, so `verify_spec` needs no
positivity hypothesis: the extracted `verify` returns the model's verdict on the decoded
step, error for error. An accepted result wraps the step it checked, and its accessors return
that step's coefficient, dimension and the step itself.
-/

namespace Max.LedgerStepCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxLedgerStepSource

set_option autoImplicit false

/-- A nonzero `u64` field of the public step, as the adapter models it. -/
abbrev NonZeroWord := core.num.nonzero.NonZero U64 core.num.niche_types.NonZeroU64Inner

/-- The kernel tables that `verify` builds from a public step. -/
def tablesOf (s : ledger_step.Step) : ledger_step.kernel.Tables where
  dimension := s.dimension
  gram := s.gram.numerators
  gram_denominator := Subtype.val s.gram.denominator
  residual := s.residual.numerators
  residual_denominator := Subtype.val s.residual.denominator
  read := s.read.numerators
  read_denominator := Subtype.val s.read.denominator
  weight_numerator := Subtype.val s.weight.numerator
  weight_denominator := Subtype.val s.weight.denominator
  coefficient_numerator := s.coefficient.numerator
  coefficient_denominator := Subtype.val s.coefficient.denominator
  lower := s.factor.lower.numerators
  lower_denominator := Subtype.val s.factor.lower.denominator
  pivots := s.factor.pivots.numerators
  pivot_denominator := Subtype.val s.factor.pivots.denominator

/-- The model step of a public step. -/
def decodeStep (s : ledger_step.Step) : Max.LedgerStepReplay.Step := decode (tablesOf s)

/-- The model result of a public result; a panic or divergence maps to `none`. -/
def publicVerdict : Result (core.result.Result ledger_step.Admitted ledger_step.Error) →
    Option (Except Max.LedgerStepReplay.Error Unit)
  | ok (.Ok _) => some (.ok ())
  | ok (.Err e) => some (.error (decodeError e))
  | _ => none

/-- A nonzero field has a nonzero value. -/
theorem nonzero_val (w : NonZeroWord) : (Subtype.val w).val ≠ 0 := by
  intro zero
  exact w.property ((UScalar.eq_equiv _ _).mpr (by simpa using zero))

/-- The tables that `verify` builds are positive. -/
theorem positive_tablesOf (s : ledger_step.Step) : Positive (tablesOf s) :=
  ⟨nonzero_val _, nonzero_val _, nonzero_val _, nonzero_val _, nonzero_val _, nonzero_val _,
    nonzero_val _, nonzero_val _⟩

/-- `verify` runs the kernel on `tablesOf` and wraps the step on acceptance. -/
theorem verify_eq (s : ledger_step.Step) :
    ledger_step.verify s = (do
      let r ← ledger_step.kernel.check (tablesOf s)
      match r with
      | .Ok _ => ok (.Ok ⟨s⟩)
      | .Err e => ok (.Err e)) := rfl

/-- The extracted `verify` returns the model's verdict on the decoded step. -/
theorem verify_spec (s : ledger_step.Step) :
    publicVerdict (ledger_step.verify s) = some (Max.LedgerStepReplay.check (decodeStep s)) := by
  rw [verify_eq, decodeStep, ← check_spec (tablesOf s) (positive_tablesOf s)]
  rcases ledger_step.kernel.check (tablesOf s) with (⟨⟩ | e) | e | _ <;> rfl

/-- An accepted result wraps the step it checked. -/
theorem verify_admits_step {s : ledger_step.Step} {a : ledger_step.Admitted}
    (accepted : ledger_step.verify s = ok (.Ok a)) : a.step = s := by
  rw [verify_eq] at accepted
  rcases h : ledger_step.kernel.check (tablesOf s) with (⟨⟩ | e) | e | _ <;> rw [h] at accepted
  · cases accepted
    rfl
  all_goals cases accepted

/-- The accessors of an accepted result return the checked step's coefficient and dimension and
the step itself. -/
theorem verify_accessors {s : ledger_step.Step} {a : ledger_step.Admitted}
    (accepted : ledger_step.verify s = ok (.Ok a)) :
    ledger_step.Admitted.coefficient a = ok s.coefficient ∧
      ledger_step.Admitted.dimension a = ok s.dimension ∧
      ledger_step.Admitted.impl.step a = ok s := by
  have same := verify_admits_step accepted
  simp [ledger_step.Admitted.coefficient, ledger_step.Admitted.dimension,
    ledger_step.Admitted.impl.step, same]

/-- An accepted public step is accepted by the model. -/
theorem check_of_verify {s : ledger_step.Step} {a : ledger_step.Admitted}
    (accepted : ledger_step.verify s = ok (.Ok a)) :
    Max.LedgerStepReplay.check (decodeStep s) = .ok () := by
  have spec := verify_spec s
  rw [accepted] at spec
  exact (Option.some.inj spec).symm

/-- The decoded dimension and coefficient are the public ones. -/
theorem decodeStep_coefficient (s : ledger_step.Step) :
    (decodeStep s).dimension = s.dimension.val ∧
      (decodeStep s).coefficientNumerator = s.coefficient.numerator.val ∧
      ((decodeStep s).coefficientDenominator : ℕ) = (Subtype.val s.coefficient.denominator).val :=
  ⟨rfl, rfl, decode_pnat (nonzero_val _)⟩

end Max.LedgerStepCapture
