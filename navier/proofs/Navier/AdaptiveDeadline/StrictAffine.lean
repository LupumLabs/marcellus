import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order

/-!
# Local mixed affine certificates

A finite table fixes the dimension and the admitted row references. The checker uses exact
rational arithmetic. Its soundness theorems interpret those same rows over any ordered field.
-/

open scoped BigOperators

namespace Navier.AdaptiveDeadline.StrictAffine

/-- A rational row represents `a · x ≤ b`, or `a · x < b` when `strict` is true. -/
structure Row (dimension : Nat) where
  linear : Fin dimension → ℚ
  bound : ℚ
  strict : Bool

/-- The admitted rows of one local system, with a common coordinate dimension. -/
abbrev Table (dimension rowCount : Nat) := Fin rowCount → Row dimension

namespace Row

variable {dimension : Nat}
variable {K : Type*} [Field K]

/-- Interpret the linear part of a rational row at a valuation in `K`. -/
def eval (row : Row dimension) (valuation : Fin dimension → K) : K :=
  ∑ coordinate, (row.linear coordinate : K) * valuation coordinate

/-- Multiply the rational coefficients and bound by the same factor. -/
def scale (row : Row dimension) (factor : ℚ) : Row dimension :=
  ⟨fun coordinate => factor * row.linear coordinate, factor * row.bound, row.strict⟩

/-- The literal complement reverses both signs and gives equality to the weak side. -/
def complement (row : Row dimension) : Row dimension :=
  ⟨fun coordinate => -row.linear coordinate, -row.bound, !row.strict⟩

private theorem eval_complement (row : Row dimension) (valuation : Fin dimension → K) :
    row.complement.eval valuation = -row.eval valuation := by
  simp only [eval, complement, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]

variable [LinearOrder K]

/-- Satisfaction uses the row's recorded comparison, including at equality. -/
def Holds (row : Row dimension) (valuation : Fin dimension → K) : Prop :=
  if row.strict then row.eval valuation < (row.bound : K)
  else row.eval valuation ≤ (row.bound : K)

private theorem eval_le_of_holds (row : Row dimension) (valuation : Fin dimension → K)
    (holds : row.Holds valuation) : row.eval valuation ≤ (row.bound : K) := by
  cases strict : row.strict
  · simpa [Holds, strict] using holds
  · exact le_of_lt (by simpa [Holds, strict] using holds)

variable [IsStrictOrderedRing K]

/-- A positive rational scale preserves the comparison at every valuation. -/
theorem holds_scale_iff (row : Row dimension) (factor : ℚ) (positive : 0 < factor)
    (valuation : Fin dimension → K) :
    (row.scale factor).Holds valuation ↔ row.Holds valuation := by
  have positiveK : (0 : K) < (factor : K) := Rat.cast_pos.mpr positive
  have scaledEval : (row.scale factor).eval valuation = (factor : K) * row.eval valuation := by
    simp only [scale, eval, Rat.cast_mul, Finset.mul_sum, mul_assoc]
  have scaledBound : ((row.scale factor).bound : K) = (factor : K) * (row.bound : K) :=
    Rat.cast_mul factor row.bound
  simp only [Holds, scaledEval, scaledBound, show (row.scale factor).strict = row.strict from rfl,
    mul_le_mul_iff_right₀ positiveK, mul_lt_mul_iff_right₀ positiveK]

theorem holds_complement_iff (row : Row dimension) (valuation : Fin dimension → K) :
    row.complement.Holds valuation ↔ ¬row.Holds valuation := by
  simp only [Holds, eval_complement]
  change
    (if !row.strict then -row.eval valuation < ((-row.bound : ℚ) : K)
      else -row.eval valuation ≤ ((-row.bound : ℚ) : K)) ↔
    ¬(if row.strict then row.eval valuation < (row.bound : K)
      else row.eval valuation ≤ (row.bound : K))
  rw [Rat.cast_neg]
  cases row.strict <;> simp

/-- At equality the weak literal holds, whether it is the row or its complement. -/
theorem tie_ownership (row : Row dimension) (valuation : Fin dimension → K)
    (atBound : row.eval valuation = (row.bound : K)) :
    (row.Holds valuation ↔ row.strict = false) ∧
      (row.complement.Holds valuation ↔ row.strict = true) := by
  have holds : row.Holds valuation ↔ row.strict = false := by
    cases strict : row.strict <;> simp [Holds, strict, atBound]
  refine ⟨holds, ?_⟩
  rw [holds_complement_iff, holds]
  cases row.strict <;> simp

end Row

/-- A weight refers to one row already present in the admitted table. -/
structure Premise (rowCount : Nat) where
  row : Fin rowCount
  weight : ℚ

/-- The finite sequence of weighted premises supplied for one contradiction. -/
structure Certificate (rowCount : Nat) where
  premiseCount : Nat
  premise : Fin premiseCount → Premise rowCount

namespace Certificate

variable {dimension rowCount : Nat}

/-- The rational coefficient of one coordinate in the weighted sum. -/
def combinedLinear (cert : Certificate rowCount) (rows : Table dimension rowCount)
    (coordinate : Fin dimension) : ℚ :=
  ∑ i, (cert.premise i).weight * (rows (cert.premise i).row).linear coordinate

/-- The rational right-hand side of the weighted sum. -/
def combinedBound (cert : Certificate rowCount) (rows : Table dimension rowCount) : ℚ :=
  ∑ i, (cert.premise i).weight * (rows (cert.premise i).row).bound

/-- Each multiplier is nonnegative and the combined linear part vanishes.
A zero combined bound requires a strict premise with strictly positive weight. -/
def Accepted (cert : Certificate rowCount) (rows : Table dimension rowCount) : Prop :=
  (∀ i, 0 ≤ (cert.premise i).weight) ∧
    (∀ coordinate, cert.combinedLinear rows coordinate = 0) ∧
    (cert.combinedBound rows < 0 ∨
      (cert.combinedBound rows = 0 ∧
        ∃ i, (rows (cert.premise i).row).strict = true ∧ 0 < (cert.premise i).weight))

instance (cert : Certificate rowCount) (rows : Table dimension rowCount) :
    Decidable (cert.Accepted rows) := by
  unfold Accepted
  infer_instance

/-- Decide the certificate's local arithmetic conditions in `ℚ`. -/
def check (cert : Certificate rowCount) (rows : Table dimension rowCount) : Bool :=
  decide (cert.Accepted rows)

theorem check_eq_true_iff (cert : Certificate rowCount) (rows : Table dimension rowCount) :
    cert.check rows = true ↔ cert.Accepted rows :=
  decide_eq_true_iff

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The checked arithmetic conditions exclude a common model in any ordered field. -/
theorem accepted_sound (cert : Certificate rowCount) (rows : Table dimension rowCount)
    (accepted : cert.Accepted rows) (valuation : Fin dimension → K) :
    ¬∀ i, (rows i).Holds valuation := by
  rintro satisfies
  obtain ⟨nonnegative, cancel, contradiction⟩ := accepted
  let lhs (i : Fin cert.premiseCount) : K :=
    ((cert.premise i).weight : K) * (rows (cert.premise i).row).eval valuation
  let rhs (i : Fin cert.premiseCount) : K :=
    ((cert.premise i).weight : K) * ((rows (cert.premise i).row).bound : K)
  have bound : ∑ i, rhs i = (cert.combinedBound rows : K) := by
    simp only [rhs, combinedBound, Rat.cast_sum, Rat.cast_mul]
  have zero : ∑ i, lhs i = 0 := by
    calc
      ∑ i, lhs i = ∑ coordinate, (cert.combinedLinear rows coordinate : K) * valuation coordinate := by
        simp only [lhs, Row.eval, combinedLinear, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum,
          Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp only [cancel, Rat.cast_zero, zero_mul, Finset.sum_const_zero]
  have bounded (i : Fin cert.premiseCount) : lhs i ≤ rhs i :=
    mul_le_mul_of_nonneg_left
      ((rows (cert.premise i).row).eval_le_of_holds valuation (satisfies (cert.premise i).row))
      (Rat.cast_nonneg.mpr (nonnegative i))
  rcases contradiction with negative | ⟨equal, i, strict, positive⟩
  · have weakSum : ∑ i, lhs i ≤ ∑ i, rhs i := Finset.sum_le_sum fun i _ => bounded i
    rw [zero, bound] at weakSum
    exact (not_lt_of_ge weakSum) (Rat.cast_lt_zero.mpr negative)
  · have strictAt : lhs i < rhs i := by
      apply mul_lt_mul_of_pos_left _ (Rat.cast_pos.mpr positive)
      simpa [Row.Holds, strict] using satisfies (cert.premise i).row
    have strictSum : ∑ i, lhs i < ∑ i, rhs i :=
      Finset.sum_lt_sum (fun j _ => bounded j) ⟨i, Finset.mem_univ i, strictAt⟩
    rw [zero, bound, equal, Rat.cast_zero] at strictSum
    exact (lt_irrefl 0) strictSum

theorem check_sound (cert : Certificate rowCount) (rows : Table dimension rowCount)
    (checked : cert.check rows = true) (valuation : Fin dimension → K) :
    ¬∀ i, (rows i).Holds valuation :=
  cert.accepted_sound rows ((cert.check_eq_true_iff rows).mp checked) valuation

/-- An implication is checked by appending the exact complement of its conclusion. -/
def checkImplication (cert : Certificate (rowCount + 1)) (rows : Table dimension rowCount)
    (conclusion : Row dimension) : Bool :=
  cert.check (Fin.snoc rows conclusion.complement)

theorem implication_sound (cert : Certificate (rowCount + 1)) (rows : Table dimension rowCount)
    (conclusion : Row dimension) (checked : cert.checkImplication rows conclusion = true)
    (valuation : Fin dimension → K) (premises : ∀ i, (rows i).Holds valuation) :
    conclusion.Holds valuation := by
  by_contra denied
  apply cert.check_sound (Fin.snoc rows conclusion.complement) checked valuation
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simpa only [Fin.snoc_last] using (conclusion.holds_complement_iff valuation).mpr denied
  · intro j
    simpa only [Fin.snoc_castSucc] using premises j

end Certificate

section Controls

private def weakZero : Row 1 := ⟨fun _ => 1, 0, false⟩

private def inclusiveZero : Table 1 2 :=
  Fin.snoc (fun _ => weakZero) weakZero.complement

private def weights (weight : ℚ) : Certificate 2 :=
  ⟨2, fun i => ⟨i, weight⟩⟩

/-- The inclusive row `x ≤ 0` and the strict row `x > 0` give a zero-bound contradiction. -/
theorem strict_zero_accepted : (weights 1).check inclusiveZero = true := by decide +kernel

private def weakTautology : Row 1 := ⟨fun _ => 0, 0, false⟩

private def strictUnused : Certificate 2 := ⟨2, fun i => ⟨i, if i = 0 then 1 else 0⟩⟩

/-- The weak tautology has unit weight, while the strict row `x > 0` has zero weight. -/
theorem zero_weight_strict_rejected :
    strictUnused.check (Fin.snoc (fun _ => weakTautology) weakZero.complement) = false := by
  decide +kernel

private def weakMidpoint : Row 1 := ⟨fun _ => 1, 1 / 2, false⟩

private def strictMidpoint : Row 1 := { weakMidpoint with strict := true }

-- At zero the strict midpoint row holds. Its zero scaling asks for `0 < 0`.
example : strictMidpoint.Holds (fun _ => (0 : ℚ)) ∧
    ¬(strictMidpoint.scale 0).Holds (fun _ => (0 : ℚ)) := by
  unfold Row.Holds
  decide +kernel

/-- A weak premise does not imply the strict row at its rational endpoint. -/
theorem weak_to_strict_midpoint_rejected :
    (weights 1).checkImplication (fun _ => weakMidpoint) strictMidpoint = false := by decide +kernel

/-- A strict premise does imply the weak row at the same endpoint. -/
theorem strict_to_weak_midpoint_accepted :
    (weights 1).checkImplication (fun _ => strictMidpoint) weakMidpoint = true := by decide +kernel

end Controls

/-- info: 'Navier.AdaptiveDeadline.StrictAffine.Row.holds_scale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row.holds_scale_iff

/-- info: 'Navier.AdaptiveDeadline.StrictAffine.Row.holds_complement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row.holds_complement_iff

/-- info: 'Navier.AdaptiveDeadline.StrictAffine.Row.tie_ownership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row.tie_ownership

/-- info: 'Navier.AdaptiveDeadline.StrictAffine.Certificate.check_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certificate.check_eq_true_iff

/-- info: 'Navier.AdaptiveDeadline.StrictAffine.Certificate.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certificate.check_sound

/-- info: 'Navier.AdaptiveDeadline.StrictAffine.Certificate.implication_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Certificate.implication_sound

/-- info: 'Navier.AdaptiveDeadline.StrictAffine.strict_zero_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_zero_accepted

/-- info: 'Navier.AdaptiveDeadline.StrictAffine.zero_weight_strict_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_weight_strict_rejected

/-- info: 'Navier.AdaptiveDeadline.StrictAffine.weak_to_strict_midpoint_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weak_to_strict_midpoint_rejected

/-- info: 'Navier.AdaptiveDeadline.StrictAffine.strict_to_weak_midpoint_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_to_weak_midpoint_accepted

end Navier.AdaptiveDeadline.StrictAffine
