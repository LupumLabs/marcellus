import Navier.Policy
import Navier.Accounting

/-! The actual charged binary64 adapter, relative to the stored-bit representation model. -/

open Aeneas Aeneas.Std Result WP
open NavierSource (F64)
open NavierSource.inventory
open Navier.SourceProofs.Policy Navier.SourceProofs.Accounting

namespace Navier.SourceProofs.Adapter

def words (input : Slice F64) : Slice Std.U64 :=
  ⟨input.val.map F64.bits, by simpa using input.property⟩

theorem words_len (input : Slice F64) : Slice.len (words input) = Slice.len input := by
  simp [words, Slice.len]

def Copied (input : Slice F64) (output : Array Std.U64 64#usize) (count : Nat) : Prop :=
  ∀ index < count, output.val[index]! = input.val[index]!.bits

private abbrev ConversionState :=
  core.ops.range.Range Std.Usize × Array Std.U64 64#usize × Array Std.U64 64#usize

theorem copied_set (input : Slice F64) (output : Array Std.U64 64#usize) (cell : Std.Usize)
    (bounded : cell.val < 64) (prior : Copied input output cell.val) :
    Copied input (output.set cell input.val[cell.val]!.bits) (cell.val + 1) := by
  intro index inside
  by_cases before : index < cell.val
  · have unchanged := Array.getElem!_Nat_set_ne output cell index input.val[cell.val]!.bits
      (by omega)
    simp only [Array.getElem!_Nat_eq] at unchanged
    exact unchanged.trans (prior index before)
  · have same : index = cell.val := by omega
    subst index
    simpa only [Array.getElem!_Nat_eq] using
      Array.getElem!_Nat_set_eq output cell cell.val input.val[cell.val]!.bits
        ⟨rfl, by simpa using bounded⟩

theorem conversion_spec (cells : Std.Usize) (source candidate : Slice F64)
    (source_shape : source.val.length = cells.val)
    (candidate_shape : candidate.val.length = cells.val) (bounded : cells.val ≤ 64) :
    InventoryPolicy.check_loop ⟨0#usize, cells⟩ source candidate
        (Array.repeat 64#usize 0#u64) (Array.repeat 64#usize 0#u64)
      ⦃ returned =>
        Copied source returned.1 cells.val ∧ Copied candidate returned.2 cells.val ⦄ := by
  unfold InventoryPolicy.check_loop
  apply loop.spec_decr_nat
    (measure := fun (state : ConversionState) => cells.val - state.1.start.val)
    (inv := fun (state : ConversionState) => state.1.end = cells ∧
      state.1.start.val ≤ cells.val ∧ Copied source state.2.1 state.1.start.val ∧
      Copied candidate state.2.2 state.1.start.val)
    (post := fun returned =>
      Copied source returned.1 cells.val ∧ Copied candidate returned.2 cells.val)
    (body := fun (state : ConversionState) =>
      InventoryPolicy.check_loop.body source candidate state.1 state.2.1 state.2.2)
    (x := ((⟨0#usize, cells⟩ : core.ops.range.Range Std.Usize),
      Array.repeat 64#usize 0#u64, Array.repeat 64#usize 0#u64))
  · intro state invariant
    rcases state with ⟨iter, source_words, candidate_words⟩
    rcases invariant with ⟨end_eq, count, source_prior, candidate_prior⟩
    dsimp only at end_eq count source_prior candidate_prior
    dsimp only
    by_cases inside : iter.start.val < cells.val
    · obtain ⟨⟨option, next⟩, advanced, option_eq, next_count, next_end⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec iter (by simpa [end_eq] using inside))
      subst option
      obtain ⟨source_value, source_read, source_at⟩ := spec_imp_exists
        (Slice.index_usize_spec source iter.start (by simpa [source_shape] using inside))
      obtain ⟨candidate_value, candidate_read, candidate_at⟩ := spec_imp_exists
        (Slice.index_usize_spec candidate iter.start (by simpa [candidate_shape] using inside))
      have source_digit : source_value = source.val[iter.start.val]! := by
        simp only [getElem!_pos source.val iter.start.val (by omega), source_at]
      have candidate_digit : candidate_value = candidate.val[iter.start.val]! := by
        simp only [getElem!_pos candidate.val iter.start.val (by omega), candidate_at]
      obtain ⟨source_next, source_update, source_eq⟩ := spec_imp_exists
        (Array.update_spec source_words iter.start source_value.bits (by scalar_tac))
      obtain ⟨candidate_next, candidate_update, candidate_eq⟩ := spec_imp_exists
        (Array.update_spec candidate_words iter.start candidate_value.bits (by scalar_tac))
      subst source_next candidate_next
      have body_eq : InventoryPolicy.check_loop.body source candidate iter source_words candidate_words =
          ok (.cont (next, source_words.set iter.start source_value.bits,
            candidate_words.set iter.start candidate_value.bits)) := by
        simp! only [InventoryPolicy.check_loop.body, advanced, bind_tc_ok, source_read, candidate_read,
          NavierSource.core.f64.F64.to_bits, source_update, candidate_update]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨next_end.trans end_eq, by omega, ?_, ?_⟩, by omega⟩
      · rw [next_count, source_digit]
        exact copied_set source source_words iter.start (by omega) source_prior
      · rw [next_count, candidate_digit]
        exact copied_set candidate candidate_words iter.start (by omega) candidate_prior
    · obtain ⟨⟨option, next⟩, finished, option_eq, next_eq⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_none_spec iter (by rw [end_eq]; omega))
      subst option next
      have final_count : iter.start.val = cells.val := by omega
      simp! only [InventoryPolicy.check_loop.body, finished, bind_tc_ok, spec_ok]
      simpa only [final_count] using And.intro source_prior candidate_prior
  · simp [Copied]

theorem copied_prefix (input : Slice F64) (output : Array Std.U64 64#usize) (cells : Std.Usize)
    (shape : input.val.length = cells.val) (bounded : cells.val ≤ 64)
    (copied : Copied input output cells.val) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) output ⟨cells⟩ = ok (words input) := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨result, actual, values, length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ⟨cells⟩ output.to_slice (by simpa using bounded))
  have exact_words : result = words input := by
    apply Subtype.ext
    apply List.ext_getElem
    · simpa [words, shape] using length
    · intro index in_result in_input
      have inside : index < cells.val := by simpa [Slice.length, length] using in_result
      have digit := copied index inside
      simp only [values, Array.to_slice, List.slice, Nat.sub_zero, List.drop_zero] at *
      simpa only [words, List.getElem_take, List.getElem_map,
        getElem!_pos output.val index (by simp; omega),
        getElem!_pos input.val index (by omega)] using digit
  rw [exact_words] at actual
  exact actual

theorem check_exhausted (policy : InventoryPolicy) (source candidate : Slice F64)
    (budget : InventoryBudget) (empty : budget.remaining = 0#u64) :
    InventoryPolicy.check policy source candidate budget = ok (.Err .Work, budget) := by
  simp! only [InventoryPolicy.check, charge_exhausted budget empty, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame, core.convert.FromSame.from]

theorem check_available (policy : AdmittedPolicy) (source candidate : Slice F64)
    (budget : InventoryBudget) (available : 0 < budget.remaining.val) :
    ∃ remaining, remaining.val + 1 = budget.remaining.val ∧
      InventoryPolicy.check policy.val source candidate budget = (do
        let result ← InventoryPolicy.check_words policy.val (words source) (words candidate)
        ok (result, InventoryBudget.mk remaining)) := by
  obtain ⟨remaining, count, charged⟩ := charge_available budget available
  refine ⟨remaining, count, ?_⟩
  by_cases source_shape : Slice.len source = policy.val.cells
  · by_cases candidate_shape : Slice.len candidate = policy.val.cells
    · have source_length : source.val.length = policy.val.cells.val := by
        simpa using congrArg UScalar.val source_shape
      have candidate_length : candidate.val.length = policy.val.cells.val := by
        simpa using congrArg UScalar.val candidate_shape
      have bounded : policy.val.cells.val ≤ 64 := by simpa [MAX_CELLS] using policy.property.2
      obtain ⟨⟨source_words, candidate_words⟩, converted, source_copied, candidate_copied⟩ :=
        spec_imp_exists (conversion_spec policy.val.cells source candidate
          source_length candidate_length bounded)
      have source_prefix := copied_prefix source source_words policy.val.cells source_length bounded source_copied
      have candidate_prefix := copied_prefix candidate candidate_words policy.val.cells candidate_length bounded candidate_copied
      simp! only [InventoryPolicy.check, charged, bind_tc_ok, check_shape_eq,
        if_pos source_shape, if_pos candidate_shape, core.result.Result.Insts.CoreOpsTry.branch,
        converted, source_prefix, candidate_prefix]
    · rw [check_words_candidate_shape policy.val (words source) (words candidate)
        (by simpa only [words_len] using source_shape) (by simpa only [words_len] using candidate_shape)]
      simp! only [InventoryPolicy.check, charged, bind_tc_ok, check_shape_eq,
        if_pos source_shape, if_neg candidate_shape, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, words_len]
  · rw [check_words_source_shape policy.val (words source) (words candidate)
      (by simpa only [words_len] using source_shape)]
    simp! only [InventoryPolicy.check, charged, bind_tc_ok, check_shape_eq,
      if_neg source_shape, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, words_len]

def Checked (policy : InventoryPolicy) (source candidate : Slice F64) (budget : InventoryBudget)
    (returned : core.result.Result InventoryReport InventoryError × InventoryBudget) : Prop :=
  if budget.remaining = 0#u64 then returned = (.Err .Work, budget)
  else returned.2.remaining.val + 1 = budget.remaining.val ∧
    Policy.Checked policy (words source) (words candidate) returned.1

theorem check_ordinary (policy : AdmittedPolicy) (source candidate : Slice F64) (budget : InventoryBudget) :
    ∃ returned, InventoryPolicy.check policy.val source candidate budget = ok returned ∧
      Checked policy.val source candidate budget returned := by
  by_cases empty : budget.remaining = 0#u64
  · exact ⟨(.Err .Work, budget), check_exhausted policy.val source candidate budget empty,
      by simp [Checked, empty]⟩
  · obtain ⟨remaining, count, charged⟩ := check_available policy source candidate budget (by scalar_tac)
    obtain ⟨result, checked, post⟩ := check_words_ordinary policy (words source) (words candidate)
    exact ⟨(result, ⟨remaining⟩), by simp only [charged, checked, bind_tc_ok],
      by simp only [Checked, if_neg empty]; exact ⟨count, post⟩⟩

theorem check_returns_checked (policy : AdmittedPolicy) (source candidate : Slice F64)
    (budget : InventoryBudget) (returned : core.result.Result InventoryReport InventoryError × InventoryBudget)
    (actual : InventoryPolicy.check policy.val source candidate budget = ok returned) :
    Checked policy.val source candidate budget returned := by
  obtain ⟨result, equation, checked⟩ := check_ordinary policy source candidate budget
  rw [actual] at equation
  cases equation
  exact checked

theorem check_returns_report (policy : AdmittedPolicy) (source candidate : Slice F64)
    (budget returned : InventoryBudget) (report : InventoryReport)
    (actual : InventoryPolicy.check policy.val source candidate budget = ok (.Ok report, returned)) :
    returned.remaining.val + 1 = budget.remaining.val ∧
      Accepted policy.val (words source) (words candidate) report := by
  have checked := check_returns_checked policy source candidate budget _ actual
  by_cases empty : budget.remaining = 0#u64
  · simp [Checked, empty] at checked
  · simp only [Checked, if_neg empty] at checked
    exact checked

theorem check_returns_refusal (policy : AdmittedPolicy) (source candidate : Slice F64)
    (budget returned : InventoryBudget) (error : InventoryError)
    (actual : InventoryPolicy.check policy.val source candidate budget = ok (.Err error, returned)) :
    (budget.remaining = 0#u64 ∧ error = .Work ∧ returned = budget) ∨
    (returned.remaining.val + 1 = budget.remaining.val ∧
      Refused policy.val (words source) (words candidate) error) := by
  have checked := check_returns_checked policy source candidate budget _ actual
  by_cases empty : budget.remaining = 0#u64
  · simp only [Checked, if_pos empty, Prod.mk.injEq, core.result.Result.Err.injEq] at checked
    exact Or.inl ⟨empty, checked⟩
  · simp only [Checked, if_neg empty] at checked
    exact Or.inr checked

theorem check_success_iff (policy : AdmittedPolicy) (source candidate : Slice F64) (budget : InventoryBudget) :
    (∃ report returned, InventoryPolicy.check policy.val source candidate budget = ok (.Ok report, returned)) ↔
      0 < budget.remaining.val ∧ Invariant policy.val (words source) (words candidate) := by
  constructor
  · rintro ⟨report, returned, actual⟩
    obtain ⟨debit, accepted⟩ := check_returns_report policy source candidate budget returned report actual
    exact ⟨by omega, accepted.1⟩
  · rintro ⟨available, invariant⟩
    obtain ⟨remaining, _, charged⟩ := check_available policy source candidate budget available
    obtain ⟨report, actual⟩ := (check_words_success_iff policy (words source) (words candidate)).mpr invariant
    exact ⟨report, ⟨remaining⟩, by simp only [charged, actual, bind_tc_ok]⟩

theorem exhausted_retry (policy : InventoryPolicy) (source candidate : Slice F64)
    (budget : InventoryBudget) (empty : budget.remaining = 0#u64) :
    (do
      let (_, returned) ← InventoryPolicy.check policy source candidate budget
      InventoryPolicy.check policy source candidate returned) = ok (.Err .Work, budget) := by
  simp! only [check_exhausted policy source candidate budget empty, bind_tc_ok]

theorem last_credit_retry (policy : AdmittedPolicy) (source candidate : Slice F64)
    (budget : InventoryBudget) (last : budget.remaining = 1#u64) :
    ∃ first, (do
      let (first, returned) ← InventoryPolicy.check policy.val source candidate budget
      let second ← InventoryPolicy.check policy.val source candidate returned
      ok (first, second)) = ok (first, .Err .Work, InventoryBudget.mk 0#u64) ∧
        Policy.Checked policy.val (words source) (words candidate) first := by
  obtain ⟨remaining, count, charged⟩ := check_available policy source candidate budget (by scalar_tac)
  have spent : remaining = 0#u64 := by scalar_tac
  subst remaining
  obtain ⟨first, checked, post⟩ := check_words_ordinary policy (words source) (words candidate)
  exact ⟨first, by simp! only [charged, checked, bind_tc_ok,
    check_exhausted policy.val source candidate ⟨0#u64⟩ rfl], post⟩

/-- Refining the entire ordinary return retains debit evidence even on domain refusal. -/
abbrev CertifiedOutcome (policy : AdmittedPolicy) (source candidate : Slice F64) (budget : InventoryBudget) :=
  { returned // Checked policy.val source candidate budget returned }

noncomputable def certifiedCheck (policy : AdmittedPolicy) (source candidate : Slice F64)
    (budget : InventoryBudget) : Result (CertifiedOutcome policy source candidate budget) :=
  match actual : InventoryPolicy.check policy.val source candidate budget with
  | .ok returned => ok ⟨returned, check_returns_checked policy source candidate budget returned actual⟩
  | .fail error => .fail error
  | .div => .div

theorem certifiedCheck_erases (policy : AdmittedPolicy) (source candidate : Slice F64) (budget : InventoryBudget) :
    (do
      let returned ← certifiedCheck policy source candidate budget
      ok returned.val) = InventoryPolicy.check policy.val source candidate budget := by
  unfold certifiedCheck
  split <;> simp_all

theorem certifiedCheck_ordinary (policy : AdmittedPolicy) (source candidate : Slice F64) (budget : InventoryBudget) :
    ∃ returned, certifiedCheck policy source candidate budget = ok returned := by
  obtain ⟨returned, actual, _⟩ := check_ordinary policy source candidate budget
  unfold certifiedCheck
  split <;> simp_all

end Navier.SourceProofs.Adapter

/-- info: 'Navier.SourceProofs.Adapter.words_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.words_len

/-- info: 'Navier.SourceProofs.Adapter.copied_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.copied_set

/-- info: 'Navier.SourceProofs.Adapter.conversion_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.conversion_spec

/-- info: 'Navier.SourceProofs.Adapter.copied_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.copied_prefix

/-- info: 'Navier.SourceProofs.Adapter.check_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.check_exhausted

/-- info: 'Navier.SourceProofs.Adapter.check_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.check_available

/-- info: 'Navier.SourceProofs.Adapter.check_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.check_ordinary

/-- info: 'Navier.SourceProofs.Adapter.check_returns_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.check_returns_checked

/-- info: 'Navier.SourceProofs.Adapter.check_returns_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.check_returns_report

/-- info: 'Navier.SourceProofs.Adapter.check_returns_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.check_returns_refusal

/-- info: 'Navier.SourceProofs.Adapter.check_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.check_success_iff

/-- info: 'Navier.SourceProofs.Adapter.exhausted_retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.exhausted_retry

/-- info: 'Navier.SourceProofs.Adapter.last_credit_retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.last_credit_retry

/-- info: 'Navier.SourceProofs.Adapter.certifiedCheck_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.certifiedCheck_erases

/-- info: 'Navier.SourceProofs.Adapter.certifiedCheck_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Adapter.certifiedCheck_ordinary
