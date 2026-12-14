import Navier.Arithmetic.PolygonConstruction

/-! Actual constructor priority, retained-debit and absolute-prefix regressions. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission
open Navier.SourceProofs.Arithmetic.PolygonConstruction
open reference.operations reference.transport.periodic.audit.polygon

namespace Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def emptySlabs : Slice PolygonSlab := ⟨[], by scalar_tac⟩
private def emptyNodes : Slice FiniteBinary64 := ⟨[], by scalar_tac⟩
private def zeroDuration : reference.duration.Duration := ⟨0#u64, ⟨0#u64, 0#usize⟩⟩

private def oneBadSlab : Slice PolygonSlab :=
  ⟨[⟨zeroDuration, emptyNodes⟩], by scalar_tac⟩

private def nineSlabs (current : PolygonSlab) : Slice PolygonSlab :=
  ⟨List.replicate 9 current, by simp only [List.length_replicate]; scalar_tac⟩

private def laterBadSlab (endpoint : Slice FiniteBinary64) (duration : reference.duration.Duration) :
    Slice PolygonSlab := ⟨[⟨duration, endpoint⟩, ⟨zeroDuration, emptyNodes⟩], by scalar_tac⟩

private theorem sole_slab (model : reference.transport.periodic.Periodic)
    (inherited : reference.history.AmountRadius) :
    slabAt (originalInput model oneBadSlab inherited) 0 = ⟨zeroDuration, emptyNodes⟩ := rfl

private theorem later_slab_zero (model : reference.transport.periodic.Periodic)
    (inherited : reference.history.AmountRadius) (endpoint : Slice FiniteBinary64)
    (duration : reference.duration.Duration) :
    slabAt (originalInput model (laterBadSlab endpoint duration) inherited) 0 = ⟨duration, endpoint⟩ := rfl

private theorem later_slab_one (model : reference.transport.periodic.Periodic)
    (inherited : reference.history.AmountRadius) (endpoint : Slice FiniteBinary64)
    (duration : reference.duration.Duration) :
    slabAt (originalInput model (laterBadSlab endpoint duration) inherited) 1 = ⟨zeroDuration, emptyNodes⟩ := rfl

theorem exhaustion_precedes_every_structural_and_numerical_check
    (model : reference.transport.periodic.Periodic) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius) :
    Periodic.polygon model slabs inherited ⟨0#usize⟩ = ok (.Err .Exhausted, ⟨0#usize⟩) := by
  exact evaluate_exhausted model slabs inherited ⟨0#usize⟩ rfl

theorem empty_slab_count_keeps_one_debit (model : reference.transport.periodic.Periodic)
    (inherited : reference.history.AmountRadius) (budget : PolygonBudget)
    (positive : 0 < budget.remaining.val) :
    ∃ updated, Periodic.polygon model emptySlabs inherited budget =
      ok (.Err (.SlabCount 0#usize), updated) ∧ Paid budget updated := by
  exact evaluate_structural_refusal model emptySlabs inherited budget (.SlabCount 0#usize) positive
    (validate_count_refusal _ (Or.inl rfl))

theorem nine_slabs_refuse_before_endpoint_or_duration_checks
    (model : reference.transport.periodic.Periodic) (current : PolygonSlab)
    (inherited : reference.history.AmountRadius) (budget : PolygonBudget)
    (positive : 0 < budget.remaining.val) :
    ∃ updated, Periodic.polygon model (nineSlabs current) inherited budget =
      ok (.Err (.SlabCount 9#usize), updated) ∧ Paid budget updated := by
  exact evaluate_structural_refusal model (nineSlabs current) inherited budget (.SlabCount 9#usize) positive
    (validate_count_refusal _ (Or.inr (by change 8 < (List.replicate 9 current).length; simp)))

private theorem mismatch_validation (model : reference.transport.periodic.Periodic)
    (inherited : reference.history.AmountRadius) (nonempty : 0 < model.source.val.length) :
    PolygonInput.validate (originalInput model oneBadSlab inherited) =
      ok (.Err (.CellCount 0#usize 0#usize (Slice.len model.source))) := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists
    (validate_spec (originalInput model oneBadSlab inherited))
  have count : (originalInput model oneBadSlab inherited).slabs.val.length = 1 := rfl
  cases returned with
  | Ok value =>
    have shape := (checked.shape 0 (Nat.zero_le _) (by omega)).1
    rw [sole_slab] at shape
    change 0 = model.source.val.length at shape
    omega
  | Err error =>
    cases checked with
    | count invalid => omega
    | slab nonempty_count bounded error first =>
      cases first with
      | cells slab inside after_start earlier mismatch =>
        have zero : slab = 0#usize := by scalar_tac
        subst slab
        exact called
      | duration slab inside after_start earlier shape zero =>
        have first : slab.val = 0 := by omega
        rw [first, sole_slab] at shape
        change 0 = model.source.val.length at shape
        omega

theorem endpoint_length_precedes_zero_duration (model : reference.transport.periodic.Periodic)
    (inherited : reference.history.AmountRadius) (budget : PolygonBudget)
    (nonempty : 0 < model.source.val.length) (positive : 0 < budget.remaining.val) :
    ∃ updated, Periodic.polygon model oneBadSlab inherited budget =
      ok (.Err (.CellCount 0#usize 0#usize (Slice.len model.source)), updated) ∧ Paid budget updated := by
  exact evaluate_structural_refusal model oneBadSlab inherited budget _ positive
    (mismatch_validation model inherited nonempty)

private theorem later_mismatch_validation (model : reference.transport.periodic.Periodic)
    (inherited : reference.history.AmountRadius) (endpoint : Slice FiniteBinary64)
    (duration : reference.duration.Duration) (nonempty : 0 < model.source.val.length)
    (shape : endpoint.val.length = model.source.val.length) (positive_time : duration.decoded.significand ≠ 0#u64) :
    PolygonInput.validate (originalInput model (laterBadSlab endpoint duration) inherited) =
      ok (.Err (.CellCount 1#usize 0#usize (Slice.len model.source))) := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists
    (validate_spec (originalInput model (laterBadSlab endpoint duration) inherited))
  have count : (originalInput model (laterBadSlab endpoint duration) inherited).slabs.val.length = 2 := rfl
  cases returned with
  | Ok value =>
    have shape := (checked.shape 1 (Nat.zero_le _) (by omega)).1
    rw [later_slab_one] at shape
    change 0 = model.source.val.length at shape
    omega
  | Err error =>
    cases checked with
    | count invalid => omega
    | slab nonempty_count bounded error first =>
      cases first with
      | cells slab inside after_start earlier mismatch =>
        have range : slab.val = 0 ∨ slab.val = 1 := by omega
        rcases range with first | last
        · rw [first, later_slab_zero] at mismatch
          exact False.elim (mismatch shape)
        · have one : slab = 1#usize := by scalar_tac
          subst slab
          exact called
      | duration slab inside after_start earlier endpoint_shape zero =>
        have range : slab.val = 0 ∨ slab.val = 1 := by omega
        rcases range with first | last
        · rw [first, later_slab_zero] at zero
          exact False.elim (positive_time zero)
        · rw [last, later_slab_one] at endpoint_shape
          change 0 = model.source.val.length at endpoint_shape
          omega

/-- The inherited register is arbitrary: even an earlier arithmetic overflow cannot run first. -/
theorem later_validation_precedes_all_numerical_work (model : reference.transport.periodic.Periodic)
    (inherited : reference.history.AmountRadius) (endpoint : Slice FiniteBinary64)
    (duration : reference.duration.Duration) (budget : PolygonBudget)
    (nonempty : 0 < model.source.val.length) (shape : endpoint.val.length = model.source.val.length)
    (positive_time : duration.decoded.significand ≠ 0#u64) (positive : 0 < budget.remaining.val) :
    ∃ updated, Periodic.polygon model (laterBadSlab endpoint duration) inherited budget =
      ok (.Err (.CellCount 1#usize 0#usize (Slice.len model.source)), updated) ∧ Paid budget updated := by
  exact evaluate_structural_refusal model (laterBadSlab endpoint duration) inherited budget _ positive
    (later_mismatch_validation model inherited endpoint duration nonempty shape positive_time)

theorem arithmetic_refusal_keeps_one_debit (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius) (budget : PolygonBudget)
    (positive : 0 < budget.remaining.val)
    (admitted : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (called : advance_slab model.source (slabAt (originalInput model slabs inherited) 0).endpoint
      (originalInput model slabs inherited).rates (slabAt (originalInput model slabs inherited) 0).duration
      0#usize inherited reference.history.ElapsedTime.ZERO =
        ok (.Err (.History 0#usize (.Capacity .FieldAmount)))) :
    ∃ updated, Periodic.polygon model slabs inherited budget =
      ok (.Err (.History 0#usize (.Capacity .FieldAmount)), updated) ∧ Paid budget updated := by
  exact evaluate_chain model slabs inherited budget _ (initialHistory inherited) 1 positive admitted
    (.refusal 0#usize model.source (initialHistory inherited) _ admitted.nonempty called)

theorem later_arithmetic_refusal_uses_updated_predecessor_and_history
    (model : reference.transport.periodic.Periodic) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius) (budget : PolygonBudget) (update : SlabUpdate)
    (error : PolygonError) (two : 2 ≤ slabs.val.length) (positive : 0 < budget.remaining.val)
    (admitted : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (first : advance_slab model.source (slabAt (originalInput model slabs inherited) 0).endpoint
      (originalInput model slabs inherited).rates (slabAt (originalInput model slabs inherited) 0).duration
      0#usize inherited reference.history.ElapsedTime.ZERO = ok (.Ok update))
    (second : advance_slab (slabAt (originalInput model slabs inherited) 0).endpoint
      (slabAt (originalInput model slabs inherited) 1).endpoint (originalInput model slabs inherited).rates
      (slabAt (originalInput model slabs inherited) 1).duration 1#usize update.radius update.elapsed = ok (.Err error)) :
    ∃ updated, Periodic.polygon model slabs inherited budget = ok (.Err error, updated) ∧ Paid budget updated := by
  have rest := Chain.refusal (input := originalInput model slabs inherited) 1#usize
    (slabAt (originalInput model slabs inherited) 0).endpoint
    (writtenHistory (initialHistory inherited) 0#usize update) error (by exact two) second
  have increment : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨next, called, arithmetic⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have same : next = 1#usize := by scalar_tac
    simpa only [same] using called
  have chain := Chain.next (input := originalInput model slabs inherited) 0#usize 1#usize model.source
    (initialHistory inherited) update (.Err error) (writtenHistory (initialHistory inherited) 0#usize update)
    1 admitted.nonempty (by decide) first increment rfl rest
  exact evaluate_chain model slabs inherited budget _ _ 2 positive admitted chain

theorem paid_refusal_then_exhaustion (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius) (updated : PolygonBudget)
    (error : PolygonError)
    (called : Periodic.polygon model slabs inherited ⟨1#usize⟩ = ok (.Err error, updated)) :
    updated.remaining = 0#usize ∧
      Periodic.polygon model slabs inherited updated = ok (.Err .Exhausted, updated) := by
  have debit := retained_debit model slabs inherited ⟨1#usize⟩ updated (.Err error) called
  have nonempty : (1#usize) ≠ 0#usize := by decide
  simp only [if_neg nonempty, Paid] at debit
  have empty : updated.remaining = 0#usize := by scalar_tac
  exact ⟨empty, evaluate_exhausted model slabs inherited updated empty⟩

theorem complete_success_preserves_original_inputs_and_absolute_prefixes
    (model : reference.transport.periodic.Periodic) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius) (budget updated : PolygonBudget) (bound : PolygonBound)
    (valid : PeriodicAdmission.ValidInput model) (coherent : CoherentSlabs (originalInput model slabs inherited))
    (called : Periodic.polygon model slabs inherited budget = ok (.Ok bound, updated)) :
    bound.source = model.source ∧ bound.rates = (originalInput model slabs inherited).rates ∧
    bound.slabs = slabs ∧ bound.inherited = inherited ∧ Paid budget updated ∧
    (∀ index, index < slabs.val.length →
      denote (slot bound.charges index) = slabNumerator (originalInput model slabs inherited) index ∧
      denote (slot bound.radii index) = denote inherited + chargePrefix (originalInput model slabs inherited) (index + 1) ∧
      denote (slot bound.cuts index) = timePrefix (originalInput model slabs inherited) (index + 1)) := by
  have checked := public_polygon_spec model slabs inherited budget valid coherent
  simp only [called, spec_ok, EvaluationOutcome] at checked
  obtain ⟨shape, paid, history, frames, same, chain, stored, counted⟩ := checked
  rw [same]
  refine ⟨rfl, rfl, rfl, rfl, paid, ?_⟩
  intro index inside
  exact ⟨stored.charges index inside, stored.radii index inside, stored.cuts index inside⟩

theorem successful_unused_suffix_is_exactly_zero (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (budget updated : PolygonBudget) (bound : PolygonBound)
    (valid : PeriodicAdmission.ValidInput model) (coherent : CoherentSlabs (originalInput model slabs inherited))
    (called : Periodic.polygon model slabs inherited budget = ok (.Ok bound, updated)) :
    ∀ index, slabs.val.length ≤ index → index < 8 →
      slot bound.charges index = reference.Register.ZERO 132#usize ∧
      slot bound.radii index = reference.Register.ZERO 132#usize ∧
      slot bound.cuts index = reference.Register.ZERO 34#usize := by
  have checked := public_polygon_spec model slabs inherited budget valid coherent
  simp only [called, spec_ok, EvaluationOutcome] at checked
  obtain ⟨shape, paid, history, frames, same, chain, stored, counted⟩ := checked
  rw [same]
  exact stored.unused

theorem successful_public_bound_enters_existing_cell_guard
    (model : reference.transport.periodic.Periodic) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius) (budget updated : PolygonBudget) (bound : PolygonBound)
    (cells : model.source.val.length ≤ 64)
    (called : Periodic.polygon model slabs inherited budget = ok (.Ok bound, updated)) :
    PolygonCellGuard.Admitted bound :=
  public_successful_guard_admission model slabs inherited budget updated bound cells called

end Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions

/-! Exported theorem axiom guards. -/

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.exhaustion_precedes_every_structural_and_numerical_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.exhaustion_precedes_every_structural_and_numerical_check

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.empty_slab_count_keeps_one_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.empty_slab_count_keeps_one_debit

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.nine_slabs_refuse_before_endpoint_or_duration_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.nine_slabs_refuse_before_endpoint_or_duration_checks

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.endpoint_length_precedes_zero_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.endpoint_length_precedes_zero_duration

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.later_validation_precedes_all_numerical_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.later_validation_precedes_all_numerical_work

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.arithmetic_refusal_keeps_one_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.arithmetic_refusal_keeps_one_debit

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.later_arithmetic_refusal_uses_updated_predecessor_and_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.later_arithmetic_refusal_uses_updated_predecessor_and_history

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.paid_refusal_then_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.paid_refusal_then_exhaustion

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.complete_success_preserves_original_inputs_and_absolute_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.complete_success_preserves_original_inputs_and_absolute_prefixes

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.successful_unused_suffix_is_exactly_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.successful_unused_suffix_is_exactly_zero

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.successful_public_bound_enters_existing_cell_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstructionRegressions.successful_public_bound_enters_existing_cell_guard
