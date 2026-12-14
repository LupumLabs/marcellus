import Navier.Arithmetic.PeriodicAudit
import Navier.Endpoint.AffineResidual

/-! A second exact audit supplies the affine residual's time-dependent coefficient. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.transport.periodic.audit reference.transport.periodic.audit.affine
open reference.rhs

namespace Navier.SourceProofs.Arithmetic.PeriodicAffine

open PeriodicReference PeriodicAdmission PeriodicCapture PeriodicAudit

def zeros (field : Slice Std.U64) : Slice Std.U64 :=
  ⟨List.replicate field.val.length 0#u64, by simpa using field.property⟩

def slopeWords (words : Words) : Words :=
  { words with source := words.derivative, derivative := zeros words.derivative }

theorem zero_at (field : Slice Std.U64) (index : Nat) (inside : index < field.val.length) :
    (zeros field).val[index]! = 0#u64 := by
  change (List.replicate field.val.length 0#u64)[index]! = 0#u64
  rw [getElem!_pos (List.replicate field.val.length 0#u64) index (by simpa using inside)]
  simp only [List.getElem_replicate]

theorem zero_prefix (field : Slice Std.U64) (bounded : field.val.length ≤ 64) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64))
      (Array.repeat 64#usize 0#u64) ⟨Slice.len field⟩ = ok (zeros field) := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨result, actual, values, _⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨Slice.len field⟩
      (Array.repeat 64#usize 0#u64).to_slice (by simpa using bounded))
  have same : result = zeros field := by
    apply Subtype.ext
    change result.val = (List.replicate 64 0#u64).slice 0 field.val.length at values
    simpa only [zeros, List.slice, Nat.sub_zero, List.drop_zero, List.take_replicate,
      Nat.min_eq_left bounded] using values
  simpa only [same] using actual

theorem slope_admitted (words : Words) (valid : RhsAudit.InputAdmitted words) :
    RhsAudit.InputAdmitted (slopeWords words) := by
  refine ⟨?_, ?_, ?_, valid.right, valid.left, ?_⟩
  · simpa only [slopeWords, ← valid.shape] using valid.minimum
  · simpa only [slopeWords, ← valid.shape] using valid.maximum
  · simp [slopeWords, zeros]
  · intro cell inside
    have in_source : cell < words.source.val.length := by simpa only [slopeWords, ← valid.shape] using inside
    refine ⟨(valid.fields cell in_source).2, ?_⟩
    simp only [slopeWords, zero_at words.derivative cell inside, Word.exponent]
    decide

theorem exhausted (audit : Audit) (budget : AuditBudget) (empty : budget.remaining = 0#usize) :
    Audit.affine audit budget = ok (.Err .Exhausted, budget) := by
  simp! only [Audit.affine, affine.evaluate, RhsAudit.charge_exhausted budget empty, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem evaluate_spec (audit : Audit) (words : Words) (observed : Audit.words audit = ok words)
    (valid : RhsAudit.InputAdmitted words) (budget : AuditBudget) :
    Audit.affine audit budget ⦃ returned =>
      if budget.remaining = 0#usize then returned = (.Err .Exhausted, budget)
      else returned.2.remaining.val + 1 = budget.remaining.val ∧ match returned.1 with
        | .Ok report => report.audit = audit ∧ denote report.slope = RhsAudit.wordNumerator (slopeWords words) ∧
            denote report.slope < 2 ^ 4205
        | .Err _ => False ⦄ := by
  by_cases empty : budget.remaining = 0#usize
  · simp only [exhausted audit budget empty, spec_ok, if_pos empty]
  have available : 0 < budget.remaining.val := by scalar_tac
  obtain ⟨remaining, debit, charged⟩ := RhsAudit.charge_available budget available
  obtain ⟨numerator, computed, exact_numerator, capacity⟩ := RhsAudit.compute_admitted _ (slope_admitted words valid)
  have bounded : words.derivative.val.length ≤ 64 := by have := valid.maximum; have := valid.shape; omega
  have attempted : AuditAttempt.evaluate ⟨()⟩ (slopeWords words) = ok (.Ok ⟨slopeWords words, numerator⟩) := by
    simp only [AuditAttempt.evaluate, computed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  simp only [slopeWords] at attempted
  simp! only [Audit.affine, affine.evaluate, charged, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    observed, zero_prefix words.derivative bounded, attempted, Residual.impl.numerator, clone_spec,
    spec_ok, if_neg empty]
  exact ⟨debit, trivial, exact_numerator, capacity⟩

theorem zero_field (field : Slice Std.U64) :
    RhsAudit.storedField (zeros field) field.val.length = 0 := by
  ext cell
  simp only [RhsAudit.storedField, zero_at field cell.val cell.isLt, Signed.signedWord,
    Word.magnitude, Word.exponent, Word.fraction]
  norm_num

theorem slope_denotes (words : Words) (valid : RhsAudit.InputAdmitted words) :
    (RhsAudit.wordNumerator (slopeWords words) : ℝ) / (2 : ℝ) ^ 2148 =
      Navier.Endpoint.distance
        ((RhsAudit.inputRing words valid).generator
          (RhsAudit.storedField words.derivative words.source.val.length)) 0 := by
  have denotes := RhsAudit.numerator_denotes (slopeWords words) (slope_admitted words valid)
  simp only [slopeWords, zero_field] at denotes
  let generator (cells : Nat) (field : Fin cells → ℝ) (cell : Fin cells) :=
    (Navier.Endpoint.decode words.right_rate : ℝ) * field ((finRotate cells).symm cell) +
      (Navier.Endpoint.decode words.left_rate : ℝ) * field (finRotate cells cell) -
      ((Navier.Endpoint.decode words.right_rate : ℝ) + (Navier.Endpoint.decode words.left_rate : ℝ)) * field cell
  have outgoing : ((Navier.Endpoint.decode words.right_rate + Navier.Endpoint.decode words.left_rate : ℚ) : ℝ) =
      (Navier.Endpoint.decode words.right_rate : ℝ) + (Navier.Endpoint.decode words.left_rate : ℝ) := Rat.cast_add _ _
  dsimp only [RhsAudit.inputRing, Navier.Endpoint.Ring.generator, Navier.Endpoint.Ring.generatorLinear,
    Navier.Endpoint.Ring.outgoing] at denotes ⊢
  simp only [outgoing] at denotes ⊢
  change _ = Navier.Endpoint.distance (generator words.source.val.length
    (RhsAudit.storedField words.derivative words.source.val.length)) 0
  change _ = Navier.Endpoint.distance (generator words.derivative.val.length
    (RhsAudit.storedField words.derivative words.derivative.val.length)) 0 at denotes
  rw [valid.shape]
  exact denotes

theorem successful_error (model : reference.transport.periodic.Periodic) (valid : ValidInput model)
    (initialBudget budget next : AuditBudget) (rounded : AuditedDerivative) (report : AffineResidual)
    (assembled : reference.transport.periodic.Periodic.evaluate_audited model initialBudget = ok (.Ok rounded, budget))
    (audited : Audit.affine rounded.audit budget = ok (.Ok report, next)) :
    let words := inputWords model rounded.values
    ∃ admitted : RhsAudit.InputAdmitted words,
      report.audit = rounded.audit ∧ next.remaining.val + 2 = initialBudget.remaining.val ∧
      denote report.slope < 2 ^ 4205 ∧
      ∀ time : ℝ, 0 ≤ time →
        Navier.Endpoint.distance
          (Navier.Semantics.AffineTransport.path
            (RhsAudit.storedField words.source words.source.val.length)
            (RhsAudit.storedField words.derivative words.source.val.length) time)
          ((RhsAudit.inputRing words admitted).endpoint time
            (RhsAudit.storedField words.source words.source.val.length)) ≤
        (time * (denote rounded.audit.numerator : ℝ) + time ^ 2 / 2 * (denote report.slope : ℝ)) / (2 : ℝ) ^ 2148 := by
  dsimp only
  obtain ⟨admitted, _, first_debit, observed, initial_distance⟩ :=
    PeriodicAudit.successful_distance model valid initialBudget budget rounded assembled
  have nonempty : budget.remaining ≠ 0#usize := by
    intro empty
    rw [exhausted rounded.audit budget empty] at audited
    cases audited
  have checked := evaluate_spec rounded.audit (inputWords model rounded.values) observed admitted budget
  simp only [audited, spec_ok, if_neg nonempty] at checked
  obtain ⟨debit, retained, numerator, capacity⟩ := checked
  refine ⟨admitted, retained, by omega, capacity, ?_⟩
  intro time nonnegative
  have slope_distance := slope_denotes (inputWords model rounded.values) admitted
  rw [← numerator] at slope_distance
  have bound := (RhsAudit.inputRing (inputWords model rounded.values) admitted).affine_error
    (RhsAudit.storedField (inputWords model rounded.values).source (inputWords model rounded.values).source.val.length)
    (RhsAudit.storedField (inputWords model rounded.values).derivative (inputWords model rounded.values).source.val.length) nonnegative
  rw [← initial_distance, ← slope_distance] at bound
  convert! bound using 1
  generalize (2 : ℝ) ^ 2148 = scale
  ring

theorem successful_endpoint_error (model : reference.transport.periodic.Periodic) (valid : ValidInput model)
    (initialBudget budget next : AuditBudget) (rounded : AuditedDerivative) (report : AffineResidual)
    (assembled : reference.transport.periodic.Periodic.evaluate_audited model initialBudget = ok (.Ok rounded, budget))
    (audited : Audit.affine rounded.audit budget = ok (.Ok report, next)) :
    let words := inputWords model rounded.values
    ∃ admitted : RhsAudit.InputAdmitted words,
      ∀ time : ℝ, 0 ≤ time → ∀ candidate : Fin words.source.val.length → ℝ,
        Navier.Endpoint.distance candidate
          ((RhsAudit.inputRing words admitted).endpoint time
            (RhsAudit.storedField words.source words.source.val.length)) ≤
        Navier.Endpoint.distance candidate (Navier.Semantics.AffineTransport.path
          (RhsAudit.storedField words.source words.source.val.length)
          (RhsAudit.storedField words.derivative words.source.val.length) time) +
        (time * (denote rounded.audit.numerator : ℝ) + time ^ 2 / 2 * (denote report.slope : ℝ)) / (2 : ℝ) ^ 2148 := by
  dsimp only
  obtain ⟨admitted, _, _, _, bound⟩ := successful_error model valid initialBudget budget next rounded report assembled audited
  refine ⟨admitted, ?_⟩
  intro time nonnegative candidate
  exact (Navier.Endpoint.distance_triangle candidate _ _).trans (add_le_add le_rfl (bound time nonnegative))

theorem accessors (report : AffineResidual) :
    AffineResidual.impl.audit report = ok report.audit ∧
      AffineResidual.slope_numerator report = ok report.slope := ⟨rfl, rfl⟩

end Navier.SourceProofs.Arithmetic.PeriodicAffine

/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAffine.zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAffine.zeros
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAffine.slopeWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAffine.slopeWords
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAffine.zero_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAffine.zero_at
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAffine.zero_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAffine.zero_prefix
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAffine.slope_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAffine.slope_admitted
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAffine.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAffine.exhausted
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAffine.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAffine.evaluate_spec
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAffine.zero_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAffine.zero_field
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAffine.slope_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAffine.slope_denotes
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAffine.successful_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAffine.successful_error
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAffine.successful_endpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAffine.successful_endpoint_error
/-- info: 'Navier.SourceProofs.Arithmetic.PeriodicAffine.accessors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PeriodicAffine.accessors
