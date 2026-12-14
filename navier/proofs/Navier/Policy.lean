import Navier.Cells
import ResultModel.Dependent

/-! Production policy admission and integer checking relative to the shared NonZero model.
The live float adapter and its budget/candidate ownership are separate boundaries.
-/

open Aeneas Aeneas.Std Result WP
open NavierSource.inventory
open Navier.SourceProofs.Inventory Navier.SourceProofs.Word
open Navier.SourceProofs.Cells Navier.SourceProofs.Tolerance

namespace Navier.SourceProofs.Policy

def Valid (policy : InventoryPolicy) : Prop :=
  0 < policy.cells.val ∧ policy.cells.val ≤ MAX_CELLS.val

abbrev AdmittedPolicy := { policy : InventoryPolicy // Valid policy }

def denominator (policy : InventoryPolicy) : Std.U64 := policy.denominator.val

theorem denominator_positive (policy : InventoryPolicy) : 0 < (denominator policy).val :=
  Nat.pos_of_ne_zero policy.denominator.property

theorem nonzero_new_eq (divisor : Std.U64) :
    NavierSource.core.num.nonzero.NonZero.new
      NavierSource.U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner divisor =
      ok (if h : divisor.val = 0 then none else some ⟨divisor, h⟩) := rfl

theorem nonzero_get_eq (policy : InventoryPolicy) :
    NavierSource.core.num.nonzero.NonZero.get
      NavierSource.U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner policy.denominator =
      ok (denominator policy) := rfl

theorem new_invalid_dimension (cells : Std.Usize) (numerator denominator : Std.U64)
    (invalid : cells.val = 0 ∨ MAX_CELLS.val < cells.val) :
    InventoryPolicy.new cells numerator denominator = ok (.Err (.Dimension cells)) := by
  rcases invalid with empty | large
  · have zero : cells = 0#usize := by scalar_tac
    simp [InventoryPolicy.new, zero]
  · by_cases empty : cells = 0#usize
    · simp [InventoryPolicy.new, empty]
    · have outside : cells > MAX_CELLS := by scalar_tac
      simp [InventoryPolicy.new, empty, outside]

theorem new_zero_denominator (cells : Std.Usize) (numerator : Std.U64)
    (positive : 0 < cells.val) (bounded : cells.val ≤ MAX_CELLS.val) :
    InventoryPolicy.new cells numerator 0#u64 = ok (.Err .Denominator) := by
  have nonempty : cells ≠ 0#usize := by scalar_tac
  have inside : ¬cells > MAX_CELLS := by scalar_tac
  simp [InventoryPolicy.new, nonempty, inside, nonzero_new_eq]

theorem new_positive (cells : Std.Usize) (numerator divisor : Std.U64)
    (positive : 0 < cells.val) (bounded : cells.val ≤ MAX_CELLS.val)
    (nonzero : divisor.val ≠ 0) :
    InventoryPolicy.new cells numerator divisor =
      ok (.Ok ⟨cells, numerator, ⟨divisor, nonzero⟩⟩) := by
  have nonempty : cells ≠ 0#usize := by scalar_tac
  have inside : ¬cells > MAX_CELLS := by scalar_tac
  simp [InventoryPolicy.new, nonempty, inside, nonzero_new_eq, nonzero]

def Constructed (cells : Std.Usize) (numerator divisor : Std.U64)
    (returned : core.result.Result InventoryPolicy InventoryError) : Prop :=
  match returned with
  | .Ok policy => Valid policy ∧ policy.cells = cells ∧ policy.numerator = numerator ∧
    denominator policy = divisor
  | .Err error =>
    ((cells.val = 0 ∨ MAX_CELLS.val < cells.val) ∧ error = .Dimension cells) ∨
    (0 < cells.val ∧ cells.val ≤ MAX_CELLS.val ∧ divisor.val = 0 ∧ error = .Denominator)

theorem new_ordinary (cells : Std.Usize) (numerator divisor : Std.U64) :
    ∃ returned, InventoryPolicy.new cells numerator divisor = ok returned ∧
      Constructed cells numerator divisor returned := by
  by_cases invalid : cells.val = 0 ∨ MAX_CELLS.val < cells.val
  · exact ⟨.Err (.Dimension cells), new_invalid_dimension cells numerator divisor invalid,
      Or.inl ⟨invalid, rfl⟩⟩
  have positive : 0 < cells.val := by omega
  have bounded : cells.val ≤ MAX_CELLS.val := by omega
  by_cases zero : divisor.val = 0
  · have divisor_zero : divisor = 0#u64 := by scalar_tac
    subst divisor
    exact ⟨.Err .Denominator, new_zero_denominator cells numerator positive bounded,
      Or.inr ⟨positive, bounded, rfl, rfl⟩⟩
  · exact ⟨.Ok ⟨cells, numerator, ⟨divisor, zero⟩⟩,
      new_positive cells numerator divisor positive bounded zero,
      ⟨⟨positive, bounded⟩, rfl, rfl, rfl⟩⟩

theorem new_returns_valid (cells : Std.Usize) (numerator divisor : Std.U64)
    (policy : InventoryPolicy) (actual : InventoryPolicy.new cells numerator divisor = ok (.Ok policy)) :
    Valid policy := by
  obtain ⟨returned, equation, constructed⟩ := new_ordinary cells numerator divisor
  rw [actual] at equation
  cases equation
  exact constructed.1

noncomputable def construct (cells : Std.Usize) (numerator divisor : Std.U64) :
    MinervaExtract.ResultModel.Dependent.Computation AdmittedPolicy InventoryError :=
  MinervaExtract.ResultModel.Dependent.certify Valid (InventoryPolicy.new cells numerator divisor)
    (new_returns_valid cells numerator divisor)

theorem construct_erases (cells : Std.Usize) (numerator divisor : Std.U64) :
    MinervaExtract.ResultModel.Dependent.chain (construct cells numerator divisor)
      (fun policy => ok (.Ok policy.val)) = InventoryPolicy.new cells numerator divisor :=
  MinervaExtract.ResultModel.Dependent.certify_erases _ _ _

theorem within_eq (drift : ScaledInventory) (policy : InventoryPolicy) :
    ScaledInventory.within drift policy =
      ok (decide (value drift.val 33 * (denominator policy).val ≤ policy.numerator.val * 2 ^ 1074)) := by
  simp only [ScaledInventory.within, nonzero_get_eq, bind_tc_ok, product_within_eq]

set_option exponentiation.threshold 1074 in
theorem within_rational (drift : ScaledInventory) (policy : InventoryPolicy) :
    ScaledInventory.within drift policy = ok true ↔
      (value drift.val 33 : ℚ) / (2 ^ 1074 : Nat) ≤
        (policy.numerator.val : ℚ) / (denominator policy).val := by
  rw [within_eq, Result.ok.injEq, decide_eq_true_eq]
  exact (rational_le_iff (value drift.val 33) policy.numerator.val (denominator policy).val
    (2 ^ 1074) (denominator_positive policy) (Nat.two_pow_pos 1074)).symm

theorem check_shape_eq (policy : InventoryPolicy) (actual : Std.Usize) (side : InventorySide) :
    InventoryPolicy.check_shape policy actual side =
      ok (if actual = policy.cells then .Ok () else .Err (.Shape side policy.cells actual)) := by
  by_cases shape : actual = policy.cells <;> simp [InventoryPolicy.check_shape, shape]

def Shape (policy : InventoryPolicy) (source candidate : Slice Std.U64) : Prop :=
  Slice.len source = policy.cells ∧ Slice.len candidate = policy.cells

def exact_drift (source candidate : Slice Std.U64) : Nat :=
  Nat.dist (source.val.map magnitude).sum (candidate.val.map magnitude).sum

def Invariant (policy : InventoryPolicy) (source candidate : Slice Std.U64) : Prop :=
  Shape policy source candidate ∧ PrefixAdmitted source candidate source.val.length ∧
    exact_drift source candidate * (denominator policy).val ≤ policy.numerator.val * 2 ^ 1074

def Accepted (policy : InventoryPolicy) (source candidate : Slice Std.U64)
    (report : InventoryReport) : Prop :=
  Invariant policy source candidate ∧ report.policy = policy ∧
    value report.drift.val 33 = exact_drift source candidate

inductive Refused (policy : InventoryPolicy) (source candidate : Slice Std.U64) :
    InventoryError → Prop where
  | source_shape (wrong : Slice.len source ≠ policy.cells) :
    Refused policy source candidate (.Shape .Source policy.cells (Slice.len source))
  | candidate_shape (source_shape : Slice.len source = policy.cells)
      (wrong : Slice.len candidate ≠ policy.cells) :
    Refused policy source candidate (.Shape .Candidate policy.cells (Slice.len candidate))
  | word (shape : Shape policy source candidate) {error : InventoryError}
      (first : FirstRefusal source candidate error) : Refused policy source candidate error
  | drift (shape : Shape policy source candidate)
      (admitted : PrefixAdmitted source candidate source.val.length)
      (excess : policy.numerator.val * 2 ^ 1074 <
        exact_drift source candidate * (denominator policy).val) : Refused policy source candidate .Drift

def Checked (policy : InventoryPolicy) (source candidate : Slice Std.U64)
    (returned : core.result.Result InventoryReport InventoryError) : Prop :=
  match returned with
  | .Ok report => Accepted policy source candidate report
  | .Err error => Refused policy source candidate error

theorem check_words_source_shape (policy : InventoryPolicy) (source candidate : Slice Std.U64)
    (wrong : Slice.len source ≠ policy.cells) :
    InventoryPolicy.check_words policy source candidate =
      ok (.Err (.Shape .Source policy.cells (Slice.len source))) := by
  simp! only [InventoryPolicy.check_words, check_shape_eq, if_neg wrong, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame, core.convert.FromSame.from]

theorem check_words_candidate_shape (policy : InventoryPolicy) (source candidate : Slice Std.U64)
    (source_shape : Slice.len source = policy.cells) (wrong : Slice.len candidate ≠ policy.cells) :
    InventoryPolicy.check_words policy source candidate =
      ok (.Err (.Shape .Candidate policy.cells (Slice.len candidate))) := by
  simp! only [InventoryPolicy.check_words, check_shape_eq, if_pos source_shape, if_neg wrong, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame, core.convert.FromSame.from]

theorem check_words_shaped (policy : InventoryPolicy) (source candidate : Slice Std.U64)
    (shape : Shape policy source candidate) :
    InventoryPolicy.check_words policy source candidate = (do
      let sums ← accumulate_words source candidate
      match sums with
      | .Err error => ok (.Err error)
      | .Ok (source_sum, candidate_sum) => do
        let drift ← ScaledInventory.difference source_sum candidate_sum
        let accepted ← ScaledInventory.within drift policy
        if accepted then ok (.Ok ⟨policy, drift⟩) else ok (.Err .Drift)) := by
  simp! only [InventoryPolicy.check_words, check_shape_eq, if_pos shape.1, if_pos shape.2, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame, core.convert.FromSame.from]
  congr 1
  funext sums
  cases sums <;> rfl

theorem check_words_spec (policy : AdmittedPolicy) (source candidate : Slice Std.U64) :
    InventoryPolicy.check_words policy.val source candidate
      ⦃ returned => Checked policy.val source candidate returned ⦄ := by
  rcases policy with ⟨policy, valid⟩
  by_cases source_shape : Slice.len source = policy.cells
  · by_cases candidate_shape : Slice.len candidate = policy.cells
    · have shape : Shape policy source candidate := ⟨source_shape, candidate_shape⟩
      have source_length : source.val.length = policy.cells.val := by
        simpa using congrArg UScalar.val source_shape
      have candidate_length : candidate.val.length = policy.cells.val := by
        simpa using congrArg UScalar.val candidate_shape
      have same : source.val.length = candidate.val.length := by omega
      have bounded : source.val.length ≤ 64 := by
        rw [source_length]
        simpa [Valid, MAX_CELLS] using valid.2
      obtain ⟨sums, accumulated, checked⟩ := accumulate_words_ordinary source candidate same bounded
      rw [check_words_shaped policy source candidate shape, accumulated, bind_tc_ok]
      cases sums with
      | Err error =>
        exact (show Refused policy source candidate error from .word shape checked)
      | Ok sums =>
        rcases sums with ⟨source_sum, candidate_sum⟩
        simp only []
        obtain ⟨admitted, source_value, candidate_value⟩ := checked
        have source_exact : value source_sum.val 33 = (source.val.map magnitude).sum := by
          simpa only [prefix_sum, List.take_length] using source_value
        have candidate_exact : value candidate_sum.val 33 = (candidate.val.map magnitude).sum := by
          simpa only [prefix_sum, List.take_length] using candidate_value
        obtain ⟨drift, difference_eq, drift_value⟩ := difference_ordinary source_sum candidate_sum
        have exact_value : value drift.val 33 = exact_drift source candidate := by
          simpa only [exact_drift, source_exact, candidate_exact] using drift_value
        rw [difference_eq, bind_tc_ok, within_eq, bind_tc_ok, exact_value]
        by_cases allowed : exact_drift source candidate * (denominator policy).val ≤
            policy.numerator.val * 2 ^ 1074
        · simp only [decide_eq_true allowed, ↓reduceIte, spec_ok, Checked]
          exact ⟨⟨shape, admitted, allowed⟩, rfl, exact_value⟩
        · simp only [decide_eq_false allowed, Checked]
          exact .drift shape admitted (Nat.lt_of_not_ge allowed)
    · rw [check_words_candidate_shape policy source candidate source_shape candidate_shape]
      exact (show Refused policy source candidate _ from .candidate_shape source_shape candidate_shape)
  · rw [check_words_source_shape policy source candidate source_shape]
    exact (show Refused policy source candidate _ from .source_shape source_shape)

theorem check_words_ordinary (policy : AdmittedPolicy) (source candidate : Slice Std.U64) :
    ∃ returned, InventoryPolicy.check_words policy.val source candidate = ok returned ∧
      Checked policy.val source candidate returned :=
  spec_imp_exists (check_words_spec policy source candidate)

theorem check_words_returns_accepted (policy : AdmittedPolicy) (source candidate : Slice Std.U64)
    (report : InventoryReport)
    (actual : InventoryPolicy.check_words policy.val source candidate = ok (.Ok report)) :
    Accepted policy.val source candidate report := by
  obtain ⟨returned, equation, checked⟩ := check_words_ordinary policy source candidate
  rw [actual] at equation
  cases equation
  exact checked

theorem refused_excludes_invariant (policy : InventoryPolicy) (source candidate : Slice Std.U64)
    (error : InventoryError) (refused : Refused policy source candidate error) :
    ¬Invariant policy source candidate := by
  intro invariant
  cases refused with
  | source_shape wrong => exact wrong invariant.1.1
  | candidate_shape _ wrong => exact wrong invariant.1.2
  | word _ first => exact admitted_excludes_refusal source candidate invariant.2.1 error first
  | drift _ _ excess => exact Nat.not_lt_of_ge invariant.2.2 excess

theorem check_words_success_iff (policy : AdmittedPolicy) (source candidate : Slice Std.U64) :
    (∃ report, InventoryPolicy.check_words policy.val source candidate = ok (.Ok report)) ↔
      Invariant policy.val source candidate := by
  constructor
  · rintro ⟨report, actual⟩
    exact (check_words_returns_accepted policy source candidate report actual).1
  · intro invariant
    obtain ⟨returned, actual, checked⟩ := check_words_ordinary policy source candidate
    cases returned with
    | Ok report => exact ⟨report, actual⟩
    | Err error =>
      exact False.elim (refused_excludes_invariant policy.val source candidate error checked invariant)

theorem check_words_returns_refused (policy : AdmittedPolicy) (source candidate : Slice Std.U64)
    (error : InventoryError)
    (actual : InventoryPolicy.check_words policy.val source candidate = ok (.Err error)) :
    Refused policy.val source candidate error := by
  obtain ⟨returned, equation, checked⟩ := check_words_ordinary policy source candidate
  rw [actual] at equation
  cases equation
  exact checked

noncomputable def certifiedCheckWords (policy : AdmittedPolicy) (source candidate : Slice Std.U64) :
    MinervaExtract.ResultModel.Dependent.Computation
      { report // Accepted policy.val source candidate report } InventoryError :=
  MinervaExtract.ResultModel.Dependent.certify (Accepted policy.val source candidate)
    (InventoryPolicy.check_words policy.val source candidate)
    (check_words_returns_accepted policy source candidate)

theorem certifiedCheckWords_erases (policy : AdmittedPolicy) (source candidate : Slice Std.U64) :
    MinervaExtract.ResultModel.Dependent.chain (certifiedCheckWords policy source candidate)
      (fun report => ok (.Ok report.val)) = InventoryPolicy.check_words policy.val source candidate :=
  MinervaExtract.ResultModel.Dependent.certify_erases _ _ _

end Navier.SourceProofs.Policy

/-- info: 'Navier.SourceProofs.Policy.denominator_positive' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.denominator_positive

/-- info: 'Navier.SourceProofs.Policy.nonzero_new_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.nonzero_new_eq

/-- info: 'Navier.SourceProofs.Policy.nonzero_get_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.nonzero_get_eq

/-- info: 'Navier.SourceProofs.Policy.new_invalid_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.new_invalid_dimension

/-- info: 'Navier.SourceProofs.Policy.new_zero_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.new_zero_denominator

/-- info: 'Navier.SourceProofs.Policy.new_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.new_positive

/-- info: 'Navier.SourceProofs.Policy.new_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.new_ordinary

/-- info: 'Navier.SourceProofs.Policy.new_returns_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.new_returns_valid

/-- info: 'Navier.SourceProofs.Policy.construct_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.construct_erases

/-- info: 'Navier.SourceProofs.Policy.within_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.within_eq

/-- info: 'Navier.SourceProofs.Policy.within_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.within_rational

/-- info: 'Navier.SourceProofs.Policy.check_shape_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.check_shape_eq

/-- info: 'Navier.SourceProofs.Policy.check_words_source_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.check_words_source_shape

/-- info: 'Navier.SourceProofs.Policy.check_words_candidate_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.check_words_candidate_shape

/-- info: 'Navier.SourceProofs.Policy.check_words_shaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.check_words_shaped

/-- info: 'Navier.SourceProofs.Policy.check_words_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.check_words_spec

/-- info: 'Navier.SourceProofs.Policy.check_words_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.check_words_ordinary

/-- info: 'Navier.SourceProofs.Policy.check_words_returns_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.check_words_returns_accepted

/-- info: 'Navier.SourceProofs.Policy.refused_excludes_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.refused_excludes_invariant

/-- info: 'Navier.SourceProofs.Policy.check_words_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.check_words_success_iff

/-- info: 'Navier.SourceProofs.Policy.check_words_returns_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.check_words_returns_refused

/-- info: 'Navier.SourceProofs.Policy.certifiedCheckWords_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Policy.certifiedCheckWords_erases
