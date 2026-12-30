import Navier.StaggeredCapture.PeriodicGradient
import Navier.ExactRoundCapture.Binary
import Navier.ExactSumCapture.FaceTerms

/-! Word-level pressure correction for ordinary and periodic rows. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Op cost addCost cost_zero overflow)
open Navier.ExactSumCapture (realValue)
open Navier.ExactSumCapture.Worker (negated negated_spec)
open Navier.SourceProofs.Word (exponent)

namespace BinaryGradient

def cp : core.marker.Copy U64 := ⟨{ clone := ok }⟩
def sub := GradientRow.minus Op.sub.word
def mul := GradientRow.times Op.mul.word

def jump (lo hi : U64) := Op.sub.word hi lo
def gradient (g lo hi : U64) := Op.mul.word g (jump lo hi)
def lane (g lo hi u : U64) := Op.sub.word u (gradient g lo hi)

/-- A single lane of a completed moving row. A periodic row takes
the predecessor of lane zero from its own last cell. -/
inductive Applied (g : U64) : U64 → U64 → U64 → U64 → Prop
  | aligned (below own out y : Slice U64) (i : ℕ)
      (left : out.val.length ≤ below.val.length)
      (right : out.val.length ≤ own.val.length)
      (run : stencil.subtract_row cp sub mul g below own out = ok y)
      (inside : i < out.val.length) :
      Applied g below.val[i]! own.val[i]! out.val[i]! y.val[i]!
  | periodic (own out y : Slice U64) (i : ℕ)
      (covers : out.val.length ≤ own.val.length)
      (run : stencil.subtract_periodic cp sub mul g own out = ok y)
      (inside : i < out.val.length) :
      Applied g own.val[GradientRow.previous out.val.length i]! own.val[i]! out.val[i]! y.val[i]!

variable {g lo hi u y : U64}

theorem Applied.value (h : Applied g lo hi u y) : y = lane g lo hi u := by
  cases h with
  | aligned below own out final i left right run inside =>
    have full := GradientRow.map cp Op.sub.word Op.mul.word g below own out left right
    unfold sub mul at run
    rw [run, spec_ok] at full
    exact full.2 i inside
  | periodic own out final i covers run inside =>
    have full := GradientRow.periodic cp Op.sub.word Op.mul.word g own out (by omega) covers
    unfold sub mul at run
    rw [run, spec_ok] at full
    exact full.2 i inside

theorem Applied.same (h : Applied g lo hi u y) {z : U64} (other : Applied g lo hi u z) :
    y = z := h.value.trans other.value.symm

theorem Applied.inputs (h : Applied g lo hi u y) (finite : exponent y < 2047) :
    exponent u < 2047 ∧ exponent g < 2047 ∧ exponent lo < 2047 ∧ exponent hi < 2047 := by
  rw [h.value] at finite
  obtain ⟨hu, grad⟩ := Op.operands finite
  obtain ⟨hg, diff⟩ := Op.operands grad
  exact ⟨hu, hg, (Op.operands diff).2, (Op.operands diff).1⟩

/-- Each operand, after the sign change on the right, is itself a
representable alternative to the rounded difference. -/
theorem sub_error {x y : U64} (finite : exponent (Op.sub.word x y) < 2047) :
    |realValue (Op.sub.word x y) - (realValue x - realValue y)| ≤
      addCost (realValue x) (-realValue y) := by
  unfold addCost
  rw [← sub_eq_add_neg]
  refine le_min (le_min ?_ ?_) (Op.error finite)
  · have le := ((Op.observed finite).nearest finite (negated y)
      (by rw [(negated_spec y).1]; exact (Op.operands finite).2)).minimal
    rwa [Op.exact, Op.eval, (negated_spec y).2, sub_neg_eq_add, sub_add_cancel,
      abs_sub_comm] at le
  · have le := ((Op.observed finite).nearest finite x (Op.operands finite).1).minimal
    rwa [Op.exact, Op.eval, sub_right_comm (realValue x) (realValue y) (realValue x),
      sub_self, zero_sub, abs_sub_comm] at le

def gradientCost (g lo hi : U64) :=
  cost (realValue g * realValue (jump lo hi)) +
    |realValue g| * addCost (realValue hi) (-realValue lo)

theorem gradient_error (finite : exponent (gradient g lo hi) < 2047) :
    |realValue (gradient g lo hi) - difference (realValue g) (realValue lo) (realValue hi)| ≤
      gradientCost g lo hi := by
  apply (abs_sub_le _ _ _).trans
  apply add_le_add (Op.error finite)
  rw [Op.exact, Op.eval, difference, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (sub_error (Op.operands finite).2) (abs_nonneg _)

def charge (g lo hi u : U64) :=
  addCost (realValue u) (-realValue (gradient g lo hi)) + gradientCost g lo hi

theorem Applied.error (h : Applied g lo hi u y) (finite : exponent y < 2047) :
    |realValue y - (realValue u - difference (realValue g) (realValue lo) (realValue hi))| ≤
      charge g lo hi u := by
  rw [h.value] at finite ⊢
  apply (abs_sub_le _ _ _).trans
  apply add_le_add (sub_error finite)
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact gradient_error (Op.operands finite).2

/-- Overflow of the raw jump cannot be undone by a small inverse
spacing or by cancellation in the final subtraction. -/
theorem Applied.finite_iff (h : Applied g lo hi u y) :
    exponent y < 2047 ↔ exponent u < 2047 ∧ exponent g < 2047 ∧
      exponent hi < 2047 ∧ exponent lo < 2047 ∧
      |realValue hi - realValue lo| < overflow ∧
      |realValue g * realValue (jump lo hi)| < overflow ∧
      |realValue u - realValue (gradient g lo hi)| < overflow := by
  rw [h.value, lane, Op.finite_iff, gradient, Op.finite_iff, jump, Op.finite_iff]
  simp only [Op.exact, Op.eval, ne_eq, reduceCtorEq, not_false_eq_true, true_or,
    true_and, and_assoc]

/-- Equal real potentials cost nothing, including opposite signed
zeros. The sign of a velocity zero can still change. -/
theorem Applied.constant (h : Applied g lo hi u y) (finite : exponent y < 2047)
    (equal : realValue hi = realValue lo) :
    charge g lo hi u = 0 ∧ realValue y = realValue u := by
  rw [h.value] at finite
  have grad := (Op.operands finite).2
  have d := Op.error (Op.operands grad).2
  change |realValue (jump lo hi) - (realValue hi - realValue lo)| ≤
    cost (realValue hi - realValue lo) at d
  simp only [equal, sub_self, cost_zero, sub_zero, abs_nonpos_iff] at d
  have t := Op.error grad
  change |realValue (gradient g lo hi) - realValue g * realValue (jump lo hi)| ≤
    cost (realValue g * realValue (jump lo hi)) at t
  simp only [d, mul_zero, sub_zero, cost_zero, abs_nonpos_iff] at t
  have zero (a : ℝ) : addCost a 0 = 0 := by
    have pos : 0 ≤ cost a :=
      le_min (abs_nonneg _) (le_max_of_le_right (by positivity))
    simp [addCost, min_eq_left pos]
  have same (a : ℝ) : addCost a (-a) = 0 := by
    simp [addCost, cost_zero]
  have free : charge g lo hi u = 0 := by
    simp only [charge, gradientCost, d, t, equal, neg_zero, zero, mul_zero, cost_zero,
      same, add_zero]
  rw [← h.value] at finite
  have e := h.error finite
  simp only [free, difference, equal, sub_self, mul_zero, sub_zero, abs_nonpos_iff,
    sub_eq_zero] at e
  exact ⟨free, e⟩

end BinaryGradient

/-- info: 'Navier.StaggeredCapture.BinaryGradient.Applied.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryGradient.Applied.value

/-- info: 'Navier.StaggeredCapture.BinaryGradient.Applied.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryGradient.Applied.inputs

/-- info: 'Navier.StaggeredCapture.BinaryGradient.Applied.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryGradient.Applied.error

/-- info: 'Navier.StaggeredCapture.BinaryGradient.Applied.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryGradient.Applied.finite_iff

/-- info: 'Navier.StaggeredCapture.BinaryGradient.Applied.constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryGradient.Applied.constant

end
end Navier.StaggeredCapture
