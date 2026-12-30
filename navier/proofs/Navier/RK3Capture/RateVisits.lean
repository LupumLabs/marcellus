import Navier.RK3Capture.RateError
import Navier.WideCapture.Reflection

/-! The ideal link and its actual pair of stored face words. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted (Sample)
open Navier.WideCapture (Jump)
open Navier.WideCapture.Row (Form term)
open NavierStaggeredCapture

namespace Viscous

/-- Interior links include those to the stored lower normal face.
The upper normal face is a fixed zero in the ghost layer. -/
inductive Kind (T : Type)
  | interior
  | normal
  | tangent (speed : Option T)

def Kind.values : Kind Sample → Kind ℝ
  | .interior => .interior
  | .normal => .normal
  | .tangent w => .tangent (w.map Sample.value)

def Kind.weight : Kind ℝ → Form → ℝ
  | .tangent _, .squares => 1 / 2
  | _, .squares => 1
  | .tangent (some w), .rise => w
  | _, .rise => 0

structure Visit where
  kind : Kind ℝ
  g : ℝ
  face : ℝ
  neighbor : ℝ

def moment (form : Form) (d : ℝ) :=
  match form with
  | .squares => d^2
  | .rise => d

def Visit.price (nu : ℝ) (form : Form) (v : Visit) : ℝ :=
  nu * v.g^2 * v.kind.weight form * moment form (v.neighbor - v.face)

def visit (k : Kind Sample) (g : Sample) (j : Jump) : Visit :=
  let u := realValue j.u
  ⟨k.values, g.value, u, match k with
    | .interior => realValue j.v
    | .normal => 0
    | .tangent none => u
    | .tangent (some w) => 2 * w.value - u⟩

/-- Interpret both generic operators of the captured ghost with finite
nearest-even hardware. A mirror requires no arithmetic observation. -/
def Reflected (u v : ℝ) (speed : Option Sample) : Prop :=
  ∃ round : ℝ → Result ℝ, (∀ x y, round x = ok y → WideCapture.Row.Step x y) ∧
    stencil.ghost fromByte ⟨fun a b => round (a - b)⟩ ⟨fun a b => round (a * b)⟩
      u (speed.map Sample.value) = ok v

def Present (k : Kind Sample) (j : Jump) : Prop :=
  match k with
  | .interior => True
  | .normal => realValue j.v = 0
  | .tangent speed => Reflected (realValue j.u) (realValue j.v) speed

def reflectionCost (k : Kind Sample) (j : Jump) : ℝ :=
  match k with
  | .tangent (some w) => errorBound (2 * w.value - realValue j.u)
  | _ => 0

private theorem reflected {u v : ℝ} {w : Sample} (h : Reflected u v (some w)) :
    |v - (2 * w.value - u)| ≤ errorBound (2 * w.value - u) := by
  obtain ⟨round, nearest, trace⟩ := h
  change (do let d ← round (((2 : ℕ) : ℝ) * w.value)
             round (d - u)) = ok v at trace
  rw [Nat.cast_ofNat] at trace
  cases run : round (2 * w.value) with
  | ok d =>
    rw [run, bind_tc_ok, WideCapture.twice w.finite (nearest _ _ run)] at trace
    obtain ⟨out, _, finite, correct, rfl⟩ := nearest _ _ trace
    exact correct.error finite
  | fail => simp [run] at trace
  | div => simp [run] at trace

def delta (k : Kind Sample) (j : Jump) : ℝ :=
  match k with
  | .interior => j.delta
  | .normal => 0 - realValue j.u
  | .tangent none => 0
  | .tangent (some w) => (2 * w.value - realValue j.u) - realValue j.u

theorem Present.error {k : Kind Sample} {j : Jump} (h : Present k j) :
    |j.delta - delta k j| ≤ reflectionCost k j := by
  cases k with
  | interior => simp [delta, reflectionCost]
  | normal =>
    change realValue j.v = 0 at h
    simp [delta, reflectionCost, Jump.delta, h]
  | tangent w =>
    cases w with
    | none =>
      obtain ⟨round, _, run⟩ := h
      change ok (realValue j.u) = ok (realValue j.v) at run
      simp [delta, Jump.delta, reflectionCost, Result.ok.inj run]
    | some w =>
      rw [Jump.delta, delta, sub_sub_sub_cancel_right]
      exact reflected h

def ghostTerm (form : Form) (k : Kind Sample) (j : Jump) :=
  match form with
  | .rise => reflectionCost k j
  | .squares => reflectionCost k j * |j.delta + delta k j|

theorem Present.moment_error {k : Kind Sample} {j : Jump} (h : Present k j) (form : Form) :
    |term form j - moment form (delta k j)| ≤ ghostTerm form k j := by
  cases form with
  | rise => exact h.error
  | squares =>
    rw [term, moment, sq_sub_sq, abs_mul, mul_comm, ghostTerm]
    exact mul_le_mul_of_nonneg_right h.error (abs_nonneg _)

theorem visit_price (form : Form) (k : Kind Sample) (g : Sample) (nu : ℝ) (j : Jump) :
    (visit k g j).price nu form =
      nu * g.value^2 * k.values.weight form * moment form (delta k j) := by
  cases k with
  | tangent w => cases w <;> simp [Visit.price, visit, delta]
  | _ => rfl

end Viscous

/-- info: 'Navier.RK3Capture.Viscous.Present.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.Present.error

/-- info: 'Navier.RK3Capture.Viscous.Present.moment_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.Present.moment_error

/-- info: 'Navier.RK3Capture.Viscous.visit_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.visit_price

end
end Navier.RK3Capture
