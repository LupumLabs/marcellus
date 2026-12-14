import Navier.Arithmetic.GuardBudgets
import Navier.Arithmetic.PolygonTraversal
import Navier.Arithmetic.PeriodicAdmission

/-! Paid admission of the original polygon inputs and the first structural refusal. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open reference.operations reference.transport.periodic.audit.polygon

namespace Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

def originalInput (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius) : PolygonInput :=
  { source := model.source, rates := Array.make 2#usize [model.right_rate.bits, model.left_rate.bits],
    slabs, inherited }

def slabAt (input : PolygonInput) (index : Nat) : PolygonSlab :=
  (input.slabs.val[index]?).getD
    ⟨⟨0#u64, binary64.Finite.ZERO.magnitude⟩, ⟨[], by simp only [List.length_nil]; scalar_tac⟩⟩

def SlabShape (input : PolygonInput) (index : Nat) : Prop :=
  (slabAt input index).endpoint.val.length = input.source.val.length ∧
    (slabAt input index).duration.decoded.significand ≠ 0#u64

def SuffixShape (input : PolygonInput) (start : Nat) : Prop :=
  ∀ index, start ≤ index → index < input.slabs.val.length → SlabShape input index

structure Admitted (input : PolygonInput) : Prop where
  nonempty : 1 ≤ input.slabs.val.length
  bounded : input.slabs.val.length ≤ 8
  shape : SuffixShape input 0

/-- At the first bad slab, endpoint length is checked before its duration. -/
inductive SuffixRefusal (input : PolygonInput) (start : Nat) : PolygonError → Prop
  | cells (slab : Std.Usize) (inside : slab.val < input.slabs.val.length)
      (after_start : start ≤ slab.val)
      (earlier : ∀ index, start ≤ index → index < slab.val → SlabShape input index)
      (mismatch : (slabAt input slab.val).endpoint.val.length ≠ input.source.val.length) :
      SuffixRefusal input start (.CellCount slab (Slice.len (slabAt input slab.val).endpoint)
        (Slice.len input.source))
  | duration (slab : Std.Usize) (inside : slab.val < input.slabs.val.length)
      (after_start : start ≤ slab.val)
      (earlier : ∀ index, start ≤ index → index < slab.val → SlabShape input index)
      (shape : (slabAt input slab.val).endpoint.val.length = input.source.val.length)
      (zero : (slabAt input slab.val).duration.decoded.significand = 0#u64) :
      SuffixRefusal input start (.ZeroDuration slab)

inductive Refusal (input : PolygonInput) : PolygonError → Prop
  | count (invalid : input.slabs.val.length = 0 ∨ 8 < input.slabs.val.length) :
      Refusal input (.SlabCount (Slice.len input.slabs))
  | slab (nonempty : 1 ≤ input.slabs.val.length) (bounded : input.slabs.val.length ≤ 8)
      (error : PolygonError) (first : SuffixRefusal input 0 error) : Refusal input error

private theorem read_slab (input : PolygonInput) (slab : Std.Usize)
    (inside : slab.val < input.slabs.val.length) :
    Slice.index_usize input.slabs slab = ok (slabAt input slab.val) := by
  obtain ⟨current, called, same⟩ := spec_imp_exists
    (Slice.index_usize_spec input.slabs slab inside)
  simpa only [slabAt, List.getElem?_eq_getElem inside, Option.getD_some, same] using called

private theorem increment (slab : Std.Usize) (small : slab.val < 8) :
    ∃ next, slab + 1#usize = ok next ∧ next.val = slab.val + 1 := by
  have large : 8 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨next, called, arithmetic⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := slab) (y := 1#usize) (by change slab.val + 1 ≤ Std.Usize.max; omega))
  exact ⟨next, called, by scalar_tac⟩

private theorem suffix_refusal_previous (input : PolygonInput) (start next : Nat)
    (advanced : next = start + 1) (current : SlabShape input start)
    (error : PolygonError) (refusal : SuffixRefusal input next error) :
    SuffixRefusal input start error := by
  cases refusal with
  | cells slab inside after_start earlier mismatch =>
    refine .cells slab inside (by omega) ?_ mismatch
    intro index lower upper
    by_cases same : index = start
    · simpa only [same] using current
    · exact earlier index (by omega) upper
  | duration slab inside after_start earlier shape zero =>
    refine .duration slab inside (by omega) ?_ shape zero
    intro index lower upper
    by_cases same : index = start
    · simpa only [same] using current
    · exact earlier index (by omega) upper

/-- This specification uses the actual recursive validator, with no numerical work. -/
theorem validate_from_spec (input : PolygonInput) (slab : Std.Usize)
    (bounded : input.slabs.val.length ≤ 8) :
    PolygonInput.validate_from input (Slice.len input.slabs) slab ⦃ returned =>
      match returned with
      | .Ok _ => SuffixShape input slab.val
      | .Err error => SuffixRefusal input slab.val error ⦄ := by
  generalize remaining_eq : input.slabs.val.length - slab.val = remaining
  induction remaining using Nat.strong_induction_on generalizing slab with
  | h remaining ih =>
    rw [PolygonInput.validate_from.eq_def]
    by_cases finished : slab ≥ Slice.len input.slabs
    · simp only [if_pos finished, spec_ok]
      intro index lower upper
      have terminal : input.slabs.val.length ≤ slab.val := by scalar_tac
      omega
    have inside : slab.val < input.slabs.val.length := by scalar_tac
    rw [if_neg finished, read_slab input slab inside, bind_tc_ok]
    by_cases mismatch : Slice.len (slabAt input slab.val).endpoint != Slice.len input.source
    · simp only [if_pos mismatch, spec_ok]
      exact .cells slab inside (le_refl _) (by intro index lower upper; omega)
        (by scalar_tac)
    have shape : (slabAt input slab.val).endpoint.val.length = input.source.val.length := by
      scalar_tac
    rw [if_neg mismatch]
    simp! only [reference.duration.Duration.parts, binary64.Nonnegative.parts, bind_tc_ok]
    by_cases zero : (slabAt input slab.val).duration.decoded.significand = 0#u64
    · simp only [if_pos zero, spec_ok]
      exact .duration slab inside (le_refl _) (by intro index lower upper; omega) shape zero
    rw [if_neg zero]
    obtain ⟨next, called, advanced⟩ := increment slab (by omega)
    rw [called, bind_tc_ok]
    have smaller : input.slabs.val.length - next.val < remaining := by omega
    obtain ⟨returned, rest_called, checked⟩ := spec_imp_exists
      (ih (input.slabs.val.length - next.val) smaller next rfl)
    rw [rest_called]
    simp only [spec_ok]
    cases returned with
    | Err error => exact suffix_refusal_previous input slab.val next.val advanced ⟨shape, zero⟩ error checked
    | Ok value =>
      intro index lower upper
      by_cases same : index = slab.val
      · simpa only [same, SlabShape] using And.intro shape zero
      · exact checked index (by omega) upper

theorem validate_spec (input : PolygonInput) :
    PolygonInput.validate input ⦃ returned => match returned with
      | .Ok _ => Admitted input
      | .Err error => Refusal input error ⦄ := by
  unfold PolygonInput.validate
  by_cases empty : Slice.len input.slabs = 0#usize
  · simp only [if_pos empty, spec_ok]
    exact .count (Or.inl (by scalar_tac))
  rw [if_neg empty]
  by_cases excessive : Slice.len input.slabs > MAX_POLYGON_SLABS
  · simp only [if_pos excessive, spec_ok]
    exact .count (Or.inr (by simp only [MAX_POLYGON_SLABS] at excessive; scalar_tac))
  have nonempty : 1 ≤ input.slabs.val.length := by scalar_tac
  have bounded : input.slabs.val.length ≤ 8 := by simp only [MAX_POLYGON_SLABS] at excessive; scalar_tac
  rw [if_neg excessive]
  obtain ⟨returned, called, checked⟩ := spec_imp_exists (validate_from_spec input 0#usize bounded)
  rw [called]
  simp only [spec_ok]
  cases returned with
  | Ok value => exact ⟨nonempty, bounded, checked⟩
  | Err error => exact .slab nonempty bounded error checked

private theorem no_structural_refusal (input : PolygonInput) (admitted : Admitted input)
    (error : PolygonError) (refused : Refusal input error) : False := by
  cases refused with
  | count invalid => have := admitted.nonempty; have := admitted.bounded; omega
  | slab nonempty bounded error first =>
    cases first with
    | cells slab inside after_start earlier mismatch =>
      exact mismatch (admitted.shape slab.val (Nat.zero_le _) inside).1
    | duration slab inside after_start earlier shape zero =>
      exact (admitted.shape slab.val (Nat.zero_le _) inside).2 zero

theorem validate_success (input : PolygonInput) (admitted : Admitted input) :
    PolygonInput.validate input = ok (.Ok ()) := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists (validate_spec input)
  cases returned with
  | Ok value => cases value; exact called
  | Err error => exact False.elim (no_structural_refusal input admitted error checked)

theorem validate_count_refusal (input : PolygonInput)
    (invalid : input.slabs.val.length = 0 ∨ 8 < input.slabs.val.length) :
    PolygonInput.validate input = ok (.Err (.SlabCount (Slice.len input.slabs))) := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists (validate_spec input)
  cases returned with
  | Ok value => have := checked.nonempty; have := checked.bounded; omega
  | Err error =>
    cases checked with
    | count bad => exact called
    | slab nonempty bounded error first => omega

def Paid (budget updated : PolygonBudget) : Prop :=
  updated.remaining.val + 1 = budget.remaining.val

def CaptureOutcome (input : PolygonInput) (budget : PolygonBudget) :
    core.result.Result PolygonInput PolygonError × PolygonBudget → Prop
  | (.Ok captured, updated) => captured = input ∧ Admitted input ∧ Paid budget updated
  | (.Err error, updated) =>
    (budget.remaining = 0#usize ∧ error = .Exhausted ∧ updated = budget) ∨
    (Paid budget updated ∧ Refusal input error)

theorem capture_input_spec (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius) (budget : PolygonBudget) :
    capture_input model slabs inherited budget ⦃ returned =>
      CaptureOutcome (originalInput model slabs inherited) budget returned ⦄ := by
  obtain ⟨charged, charge_call, debit⟩ := spec_imp_exists (GuardBudgets.polygon_charge_spec budget)
  rcases charged with ⟨charged, updated⟩
  unfold capture_input PolygonInput.check_shape
  simp only [FiniteBinary64.to_bits, bind_tc_ok]
  rw [charge_call, bind_tc_ok]
  by_cases empty : budget.remaining = 0#usize
  · simp only [if_pos empty, Prod.mk.injEq] at debit
    obtain ⟨same, unchanged⟩ := debit
    subst charged updated
    simp! only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok, spec_ok, CaptureOutcome]
    exact Or.inl ⟨empty, trivial, trivial⟩
  · simp only [if_neg empty] at debit
    obtain ⟨accepted, paid⟩ := debit
    rw [accepted]
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨returned, called, checked⟩ := spec_imp_exists
      (validate_spec (originalInput model slabs inherited))
    change PolygonInput.validate
      { source := model.source, rates := Array.make 2#usize [model.right_rate.bits, model.left_rate.bits],
        slabs, inherited } = ok returned at called
    rw [called]
    cases returned with
    | Ok value =>
      simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, CaptureOutcome]
      exact ⟨rfl, checked, paid⟩
    | Err error =>
      simp! only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok, spec_ok, CaptureOutcome]
      exact Or.inr ⟨paid, checked⟩

theorem capture_exhausted (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius) (budget : PolygonBudget)
    (empty : budget.remaining = 0#usize) :
    capture_input model slabs inherited budget = ok (.Err .Exhausted, budget) := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists (capture_input_spec model slabs inherited budget)
  rcases returned with ⟨returned, updated⟩
  cases returned with
  | Ok captured => have := checked.2.2; unfold Paid at this; rw [empty] at this; contradiction
  | Err error =>
    rcases checked with ⟨_, same, unchanged⟩ | ⟨paid, _⟩
    · simpa only [same, unchanged] using called
    · unfold Paid at paid; rw [empty] at paid; contradiction

theorem capture_validation_result (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (budget updated : PolygonBudget) (returned : core.result.Result Unit PolygonError)
    (charged : PolygonBudget.charge budget = ok (.Ok (), updated))
    (validated : PolygonInput.validate (originalInput model slabs inherited) = ok returned) :
    capture_input model slabs inherited budget =
      ok ((match returned with
        | .Ok _ => .Ok (originalInput model slabs inherited)
        | .Err error => .Err error), updated) := by
  change PolygonInput.validate
    { source := model.source, rates := Array.make 2#usize [model.right_rate.bits, model.left_rate.bits],
      slabs, inherited } = ok returned at validated
  cases returned <;>
    simp! only [capture_input, PolygonInput.check_shape, FiniteBinary64.to_bits, charged, validated,
      bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, originalInput]

theorem capture_admitted (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (budget : PolygonBudget) (positive : 0 < budget.remaining.val)
    (admitted : Admitted (originalInput model slabs inherited)) :
    ∃ updated, capture_input model slabs inherited budget =
      ok (.Ok (originalInput model slabs inherited), updated) ∧ Paid budget updated := by
  obtain ⟨remaining, charged, paid⟩ := GuardBudgets.polygon_charge_positive budget positive
  exact ⟨⟨remaining⟩, capture_validation_result model slabs inherited budget ⟨remaining⟩ (.Ok ())
    charged (validate_success _ admitted), paid⟩

end Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission

/-! Exported theorem axiom guards. -/

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.validate_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.validate_from_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.validate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.validate_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.validate_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.validate_success

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.validate_count_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.validate_count_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.capture_input_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.capture_input_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.capture_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.capture_exhausted

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.capture_validation_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.capture_validation_result

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.capture_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission.capture_admitted
