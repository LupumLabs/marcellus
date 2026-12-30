import Navier.ExactRoundCapture.NearestEven

/-! Finite binary64 operations and local rounding allowances for the captured traits. -/

namespace Navier.ExactRoundCapture

open Aeneas Aeneas.Std Result WP NavierExactRoundCapture
open Navier.Semantics.BinaryEncoding

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture (negative realValue)
open Navier.SourceProofs.Word (exponent)

/-- The four arithmetic calls made by the RK3 kernels. -/
inductive Op
  | add
  | sub
  | mul
  | div
  deriving DecidableEq

namespace Op

def eval : Op → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

/-- Sign of an exact zero in round-to-nearest. In particular a
cancellation of nonzero operands has positive sign. -/
def zero : Op → Bool → Bool → Bool
  | .add => (· && ·)
  | .sub => fun a b => a && !b
  | .mul | .div => (· ^^ ·)

variable (op : Op) (x y : U64)

def exact : ℝ := op.eval (realValue x) (realValue y)

def zeroSign : Bool := op.zero (negative x) (negative y)

/-- Outside the finite operand domain we retain only a nonfinite
marker. Division also requires a nonzero divisor. -/
def word : U64 :=
  if exponent x < 2047 ∧ exponent y < 2047 ∧ (op ≠ .div ∨ realValue y ≠ 0) then
    nearestEven (op.exact x y) (op.zeroSign x y)
  else 9221120237041090560#u64

theorem correct (hx : exponent x < 2047) (hy : exponent y < 2047)
    (valid : op ≠ .div ∨ realValue y ≠ 0) :
    Correct (op.exact x y) (resultSign (op.exact x y) (op.zeroSign x y)) (op.word x y) := by
  rw [word, if_pos ⟨hx, hy, valid⟩]
  exact nearestEven_correct _ _

theorem finite_iff : exponent (op.word x y) < 2047 ↔
    exponent x < 2047 ∧ exponent y < 2047 ∧ (op ≠ .div ∨ realValue y ≠ 0) ∧
      |op.exact x y| < overflow := by
  rw [word]
  split
  · rename_i h
    rw [(nearestEven_correct _ _).finite, and_iff_right h.1, and_iff_right h.2.1,
      and_iff_right h.2.2]
  · rename_i h
    exact iff_of_false (by decide) (fun a => h ⟨a.1, a.2.1, a.2.2.1⟩)

variable {op x y}

theorem operands (finite : exponent (op.word x y) < 2047) :
    exponent x < 2047 ∧ exponent y < 2047 :=
  ⟨((op.finite_iff x y).mp finite).1, ((op.finite_iff x y).mp finite).2.1⟩

theorem observed (finite : exponent (op.word x y) < 2047) :
    Correct (op.exact x y) (resultSign (op.exact x y) (op.zeroSign x y)) (op.word x y) :=
  op.correct x y (operands finite).1 (operands finite).2 ((op.finite_iff x y).mp finite).2.2.1

/-- An observed finite nearest-even instruction fixes the entire
word, including the sign of a zero result. -/
theorem agrees (hx : exponent x < 2047) (hy : exponent y < 2047)
    (valid : op ≠ .div ∨ realValue y ≠ 0) {w : U64}
    (run : Correct (op.exact x y) (resultSign (op.exact x y) (op.zeroSign x y)) w) :
    op.word x y = w := (op.correct x y hx hy valid).unique run

end Op

/-- Comparing with the zero word removes any fixed charge when the
exact result is zero, even at subnormal scale. -/
def cost (x : ℝ) : ℝ := min |x| (errorBound x)

theorem Correct.cost_bound {x : ℝ} {neg : Bool} {w : U64} (h : Correct x neg w)
    (finite : exponent w < 2047) : |realValue w - x| ≤ cost x := by
  refine le_min ?_ (h.error finite)
  have zero : realValue 0#u64 = 0 := by
    rw [value_eq, show Navier.SourceProofs.Word.magnitude 0#u64 = 0 by decide]
    simp [signedBy]
  have le := (h.nearest finite 0#u64 (by decide)).minimal
  rwa [zero, sub_zero, abs_sub_comm] at le

theorem cost_zero : cost 0 = 0 := by
  rw [cost, abs_zero, min_eq_left]
  exact le_max_of_le_left (half_pos (spacing_pos 0)).le

/-- In an addition we can also compare with either original operand.
An increment lost beside a large base costs at most the increment. -/
def addCost (x y : ℝ) := min (min |x| |y|) (cost (x + y))

theorem Op.error {op : Op} {x y : U64} (finite : exponent (op.word x y) < 2047) :
    |realValue (op.word x y) - op.exact x y| ≤ cost (op.exact x y) :=
  (Op.observed finite).cost_bound finite

theorem Op.add_error {x y : U64} (finite : exponent (Op.add.word x y) < 2047) :
    |realValue (Op.add.word x y) - (realValue x + realValue y)| ≤
      addCost (realValue x) (realValue y) := by
  refine le_min (le_min ?_ ?_) (Op.error finite)
  · have le := ((Op.observed finite).nearest finite y (Op.operands finite).2).minimal
    rwa [Op.exact, Op.eval, add_sub_cancel_right, abs_sub_comm] at le
  · have le := ((Op.observed finite).nearest finite x (Op.operands finite).1).minimal
    rwa [Op.exact, Op.eval, add_sub_cancel_left, abs_sub_comm] at le

/-- info: 'Navier.ExactRoundCapture.Op.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Op.finite_iff

/-- info: 'Navier.ExactRoundCapture.Op.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Op.agrees

/-- info: 'Navier.ExactRoundCapture.Op.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Op.error

/-- info: 'Navier.ExactRoundCapture.Op.add_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Op.add_error

end
end Navier.ExactRoundCapture
