import Navier.Barrier.RationalValue

/-! The native zero guard terminates before any recursive Ratio comparison. -/

open Aeneas Aeneas.Std Result WP NavierBarrierRationalSource

namespace Navier.SourceProofs.Barrier.Rational

variable [IntegerTypes] [ops : Operations]

/-- Only the ordering and division facts used by comparison with zero. -/
structure ZeroComparisonLaws (law : IntegerLaws) where
  ordering_equal : ∀ a b, ops.ordering_eq a b = ok (decide (a = b))
  cmp : ∀ a b, ops.cmp a b = ok
    (if law.integer a < law.integer b then .lt else if law.integer a = law.integer b then .eq else .gt)
  division : ∀ a b, law.integer b ≠ 0 → ∃ q r,
    ops.div_mod_floor a b = ok (q, r) ∧
    law.integer q * law.integer b + law.integer r = law.integer a ∧
    (law.integer a = 0 → law.integer q = 0 ∧ law.integer r = 0)

theorem equal_zero_spec (law : IntegerLaws) (comparison : ZeroComparisonLaws law)
    (a z : Value) (ha : law.WellFormed a)
    (zn : law.integer z.numer = 0) (zd : law.integer z.denom = 1) :
    equal a z = ok (decide (law.value a = 0)) := by
  change law.integer a.denom ≠ 0 at ha
  have value_zero : law.value a = 0 ↔ law.integer a.numer = 0 := by
    simp [IntegerLaws.value, ha]
  obtain ⟨zero, hz, vz⟩ := law.zero
  unfold equal num_rational.Ratio.Insts.CoreCmpPartialEqRatio.eq
  rw [num_rational.Ratio.Insts.CoreCmpOrd.cmp.eq_def]
  simp only [law.equal, bind_tc_ok, zn, zd]
  by_cases same : law.integer a.denom = 1
  · have positive_denominator :
        Aeneas.Std.core.cmp.PartialOrd.lt.default
          num_bigint.bigint.BigInt.Insts.CoreCmpPartialOrdBigInt.partial_cmp a.denom zero = ok false := by
      have h := integer_less_spec law a.denom zero
      simpa [integer_less, same, vz] using h
    simp only [same, decide_true, ite_true, comparison.cmp, hz, positive_denominator,
      bind_tc_ok, zn, comparison.ordering_equal, value_zero]
    by_cases neg : law.integer a.numer < 0 <;>
      by_cases az : law.integer a.numer = 0 <;> simp [neg, az]
  · simp only [same, decide_false, Bool.false_eq_true, ite_false]
    by_cases az : law.integer a.numer = 0
    · simp [az, law.is_zero, comparison.ordering_equal, value_zero]
    · obtain ⟨q, r, hqr, vqr, _⟩ := comparison.division a.numer a.denom ha
      obtain ⟨qz, rz, hzr, _, zqr⟩ := comparison.division z.numer z.denom (by omega)
      obtain ⟨vqz, vrz⟩ := zqr zn
      simp! only [az, decide_false, Bool.false_eq_true, ite_false, hqr, hzr,
        comparison.cmp, bind_tc_ok, vqz]
      by_cases neg : law.integer q < 0
      · simp [neg, comparison.ordering_equal, value_zero, az]
      · by_cases qzero : law.integer q = 0
        · have rn : law.integer r ≠ 0 := by
            intro h
            rw [qzero, h, zero_mul, zero_add] at vqr
            exact az vqr.symm
          simp [qzero, law.is_zero, rn, vrz, comparison.ordering_equal, value_zero, az]
        · simp [neg, qzero, comparison.ordering_equal, value_zero, az]

theorem div_value_spec (law : IntegerLaws) (comparison : ZeroComparisonLaws law)
    (budget : barrier.Budget) (a b : Value) (ha : law.WellFormed a) (hb : law.WellFormed b)
    (available : 0 < budget.operations.val)
    (reported : ∀ c, divide a b = ok c → Reportable c) :
    ∃ result next, barrier.arithmetic.Arithmetic.div budget a b = ok (result, next, (fun b => b)) ∧
      next.operations.val + 1 = budget.operations.val ∧ next.boxes = budget.boxes ∧
      Admitted (fun c => law.WellFormed c ∧ law.value c = law.value a / law.value b ∧
        law.value b ≠ 0) result := by
  obtain ⟨next, charge, boxes, call⟩ := div_charged budget a b available
  obtain ⟨zero, initialized, zd, zv⟩ := integer_spec law 0#i64
  have zn : law.integer zero.numer = 0 := by
    simpa [IntegerLaws.value, zd] using zv
  have compared := equal_zero_spec law comparison b zero hb zn zd
  by_cases isZero : law.value b = 0
  · refine ⟨.Err .Arithmetic, next, ?_, charge, boxes, rfl⟩
    simpa [initialized, compared, isZero] using call
  · obtain ⟨value, computed, wf, meaning⟩ := divide_spec law a b ha hb isZero
    obtain ⟨result, admitted, post⟩ := admit_total
      (fun c => law.WellFormed c ∧ law.value c = law.value a / law.value b ∧ law.value b ≠ 0)
      value ⟨wf, meaning, isZero⟩ (reported value computed)
    exact ⟨result, next, by simpa [initialized, compared, isZero, computed, admitted] using call,
      charge, boxes, post⟩

end Navier.SourceProofs.Barrier.Rational

/-- info: 'Navier.SourceProofs.Barrier.Rational.equal_zero_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.equal_zero_spec

/-- info: 'Navier.SourceProofs.Barrier.Rational.div_value_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Rational.div_value_spec
