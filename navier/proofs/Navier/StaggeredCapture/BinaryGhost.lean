import Navier.StaggeredCapture.BinaryDivergence
import Navier.StaggeredCapture.Energy
import Navier.WideCapture.Reflection
import Navier.StaggeredCapture.Rounded

/-! Captured tangential velocity ghosts in binary64 at moving and free-slip walls. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture (realValue)
open Navier.ExactRoundCapture (Op nearestEven addCost overflow)
open Navier.SourceProofs.Word (exponent)

namespace BinaryGhost

def two : U64 := nearestEven (↑(2 : ℕ)) false

theorem two_exact : exponent two < 2047 ∧ realValue two = 2 := by
  simpa only [two, Nat.cast_ofNat] using ExactRoundCapture.integer 2 (by decide)

private theorem exact_double {w : U64} (finite : exponent (Op.mul.word two w) < 2047) :
    realValue (Op.mul.word two w) = 2 * realValue w := by
  have correct := Op.observed finite
  rw [Op.exact, Op.eval, two_exact.2] at correct
  exact WideCapture.twice (Op.operands finite).2 ⟨_, _, finite, correct, rfl⟩

/-- The doubled word can overflow. Whenever finite it is exact,
even for a wall velocity in the subnormal range. -/
def double (w : U64) : Rounded where
  bits := Op.mul.word two w
  target := 2 * realValue w
  radius := 0
  safe := exponent w < 2047 ∧ |2 * realValue w| < overflow
  finite_iff := by
    rw [Op.finite_iff, and_iff_right two_exact.1,
      and_iff_right (Or.inl (by decide : Op.mul ≠ .div)), Op.exact, Op.eval, two_exact.2]
  error finite := by rw [exact_double finite, sub_self, abs_zero]

def reflect (u : U64) : Option U64 → Rounded
  | none => .input u
  | some w => (double w).sub (.input u)

theorem captured (u : U64) (wall : Option U64) :
    stencil.ghost BinaryDivergence.byte BinaryGradient.sub BinaryGradient.mul u wall =
      ok (reflect u wall).bits := by
  cases wall <;> rfl

theorem held_finite (u w : U64) : exponent (reflect u (some w)).bits < 2047 ↔
    (exponent w < 2047 ∧ |2 * realValue w| < overflow) ∧ exponent u < 2047 ∧
    |realValue (double w).bits - realValue u| < overflow := by
  rw [Rounded.finite_iff]
  rfl

theorem held_radius {u w : U64} (finite : exponent (reflect u (some w)).bits < 2047) :
    (reflect u (some w)).radius = addCost (2 * realValue w) (-realValue u) := by
  have d : exponent (Op.mul.word two w) < 2047 :=
    (Op.operands (x := (double w).bits) (y := u) (op := .sub) finite).1
  change addCost (realValue (Op.mul.word two w)) (-realValue u) + (0 + 0) = _
  rw [exact_double d, add_zero, add_zero]

/-- A free-slip face is copied bit for bit. -/
theorem free (u : U64) : (reflect u none).bits = u ∧ (reflect u none).radius = 0 :=
  ⟨rfl, rfl⟩

variable {A : Type}

/-- Free slip has no prescribed tangential velocity. A stationary
no-slip wall instead supplies a present word with value zero. -/
abbrev Wall (A : Type) := Option (A → U64)

def decode : Wall A → Boundary A
  | none => .freeSlip
  | some w => .noSlip fun a => realValue (w a)

def speed (wall : Wall A) (a : A) := wall.map fun w => w a

theorem target (u : U64) (wall : Wall A) (a : A) :
    (reflect u (speed wall a)).target = ((decode wall).tangent a).ghost (realValue u) := by
  cases wall <;> rfl

theorem no_source (wall : Wall A) (a : A) (g : ℝ) :
    ((decode wall).tangent a).source g = 0 := by
  cases wall <;> rfl

end BinaryGhost

/-- info: 'Navier.StaggeredCapture.BinaryGhost.captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryGhost.captured

/-- info: 'Navier.StaggeredCapture.BinaryGhost.held_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryGhost.held_finite

/-- info: 'Navier.StaggeredCapture.BinaryGhost.held_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryGhost.held_radius

/-- info: 'Navier.StaggeredCapture.BinaryGhost.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryGhost.target

end
end Navier.StaggeredCapture
