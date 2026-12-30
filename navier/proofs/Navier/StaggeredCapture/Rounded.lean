import Navier.StaggeredCapture.BinaryGradient

/-! Real targets, safety and propagated allowances for the captured finite stencils. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Op addCost cost overflow)
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)

/-- A binary64 expression and the real expression it approximates.
Safety tests each instruction before cancellation or scaling.
The radius is meaningful only for a finite result. -/
structure Rounded where
  bits : U64
  target : ℝ
  radius : ℝ
  safe : Prop
  finite_iff : exponent bits < 2047 ↔ safe
  error : exponent bits < 2047 → |realValue bits - target| ≤ radius

namespace Rounded

def input (bits : U64) : Rounded where
  bits := bits
  target := realValue bits
  radius := 0
  safe := exponent bits < 2047
  finite_iff := Iff.rfl
  error _ := by rw [sub_self, abs_zero]

def zero := input 0#u64

theorem zero_target : zero.target = 0 := by
  change realValue 0#u64 = 0
  rw [ExactRoundCapture.value_eq, show Navier.SourceProofs.Word.magnitude 0#u64 = 0 by decide]
  simp [ExactRoundCapture.signedBy]

variable (x y : Rounded)

def value := realValue x.bits

def add : Rounded where
  bits := Op.add.word x.bits y.bits
  target := x.target + y.target
  radius := addCost x.value y.value + (x.radius + y.radius)
  safe := x.safe ∧ y.safe ∧ |x.value + y.value| < overflow
  finite_iff := by
    rw [Op.finite_iff, x.finite_iff, y.finite_iff, and_iff_right (Or.inl (by decide : Op.add ≠ .div))]
    rfl
  error finite := by
    obtain ⟨left, right⟩ := Op.operands finite
    apply (abs_sub_le _ _ _).trans
    apply add_le_add (Op.add_error finite)
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (x.error left) (y.error right))

def sub : Rounded where
  bits := Op.sub.word x.bits y.bits
  target := x.target - y.target
  radius := addCost x.value (-y.value) + (x.radius + y.radius)
  safe := x.safe ∧ y.safe ∧ |x.value - y.value| < overflow
  finite_iff := by
    rw [Op.finite_iff, x.finite_iff, y.finite_iff, and_iff_right (Or.inl (by decide : Op.sub ≠ .div))]
    rfl
  error finite := by
    obtain ⟨left, right⟩ := Op.operands finite
    apply (abs_sub_le _ _ _).trans
    apply add_le_add (BinaryGradient.sub_error finite)
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (x.error left) (y.error right))

/-- Expand the product error in either order. In particular, a
zero exact carrier can remove a transported ghost's entire error. -/
def propagated := |x.value| * y.radius + |y.target| * x.radius

private theorem product (left : exponent x.bits < 2047) (right : exponent y.bits < 2047) :
    |x.value * y.value - x.target * y.target| ≤ x.propagated y := by
  rw [show x.value * y.value - x.target * y.target =
    x.value * (y.value - y.target) + y.target * (x.value - x.target) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (y.error right) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (x.error left) (abs_nonneg _))

def mul : Rounded where
  bits := Op.mul.word x.bits y.bits
  target := x.target * y.target
  radius := cost (x.value * y.value) + min (x.propagated y) (y.propagated x)
  safe := x.safe ∧ y.safe ∧ |x.value * y.value| < overflow
  finite_iff := by
    rw [Op.finite_iff, x.finite_iff, y.finite_iff, and_iff_right (Or.inl (by decide : Op.mul ≠ .div))]
    rfl
  error finite := by
    obtain ⟨left, right⟩ := Op.operands finite
    apply (abs_sub_le _ (x.value * y.value) _).trans
    apply add_le_add (Op.error finite)
    apply le_min (x.product y left right)
    rw [mul_comm x.value, mul_comm x.target]
    exact y.product x right left

theorem radius_nonneg (h : exponent x.bits < 2047) : 0 ≤ x.radius := (abs_nonneg _).trans (x.error h)

end Rounded

/-- info: 'Navier.StaggeredCapture.Rounded.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rounded.add

/-- info: 'Navier.StaggeredCapture.Rounded.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rounded.sub

/-- info: 'Navier.StaggeredCapture.Rounded.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rounded.mul

/-- info: 'Navier.StaggeredCapture.Rounded.radius_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rounded.radius_nonneg

end
end Navier.StaggeredCapture
