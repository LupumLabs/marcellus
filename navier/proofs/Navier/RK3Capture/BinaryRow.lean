import Navier.RK3Capture.BinaryAdvance
import Navier.RK3Capture.Quadrature

/-! The extracted binary64 row loop and its observations on scalar and velocity fields. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Binary64

def update (s : Stage) (dt : U64) (current base rate : Slice U64) :=
  Stage.update cp byte add sub mul div s dt current base rate

theorem update_spec (s : Stage) (dt : U64) (current base rate : Slice U64)
    (covers : current.val.length ≤ base.val.length)
    (rates : current.val.length ≤ rate.val.length) :
    update s dt current base rate ⦃ final =>
      final.val.length = current.val.length ∧ ∀ i < current.val.length,
        final.val[i]! = lane s base.val[i]! current.val[i]! dt rate.val[i]! ⦄ :=
  Row.map cp byte add sub mul div s dt _ (fun b u r => advance_word s b u dt r)
    current base rate covers rates

/-- One observed element of a completed `Stage::update`. The index
is shared by all four slices. Only the initial scratch is unconstrained. -/
def Updated (s : Stage) (dt base current rate out : U64) : Prop :=
  ∃ (u b r y : Slice U64) (i : ℕ),
    u.val.length ≤ b.val.length ∧ u.val.length ≤ r.val.length ∧
    update s dt u b r = ok y ∧ i < u.val.length ∧
    b.val[i]! = base ∧ (s = .First ∨ u.val[i]! = current) ∧
    r.val[i]! = rate ∧ y.val[i]! = out

namespace Updated

variable {s : Stage} {dt base current rate out : U64} (h : Updated s dt base current rate out)
include h

theorem value : out = lane s base current dt rate := by
  obtain ⟨u, b, r, y, i, cb, cr, run, hi, rfl, scratch, rfl, rfl⟩ := h
  have full := update_spec s dt u b r cb cr
  rw [run, spec_ok] at full
  rw [full.2 i hi]
  rcases scratch with rfl | rfl <;> rfl

theorem same {other : U64} (h' : Updated s dt base current rate other) : out = other :=
  h.value.trans h'.value.symm

theorem inputs (finite : exponent out < 2047) :
    exponent base < 2047 ∧ exponent dt < 2047 ∧ exponent rate < 2047 ∧
    (s = .First ∨ exponent current < 2047) := by
  rw [h.value] at finite
  exact Binary64.inputs finite

theorem error (finite : exponent out < 2047) :
    |realValue out - advance s (realValue base) (realValue current) (realValue dt)
      (realValue rate)| ≤ allowance s base current dt rate := by
  rw [h.value] at finite ⊢
  exact Binary64.error finite

end Updated

/-- The stored rate precedes the pressure correction. The samples
and the end state include it when the field is a velocity component. -/
structure Field (C : Type) where
  sample : Stage → C → U64
  rate : Stage → C → U64
  after : C → U64

namespace Field

variable {C : Type} (x : Field C)

def next : Stage → C → U64
  | .First => x.sample .Second
  | .Second => x.sample .Third
  | .Third => x.after

def step : Step C where
  sample s i := realValue (x.sample s i)
  rate s i := realValue (x.rate s i)
  after i := realValue (x.after i)

def charge (dt : U64) (s : Stage) (i : C) :=
  allowance s (x.sample .First i) (x.sample s i) dt (x.rate s i)

/-- The row placement is supplied by the adapter. Each output has
to come from the same lane as its three inputs. -/
def Updates (dt : U64) (predicted : Stage → C → U64) : Prop :=
  ∀ s i, Updated s dt (x.sample .First i) (x.sample s i) (x.rate s i) (predicted s i)

def Scalar (dt : U64) := x.Updates dt x.next

variable {x} {dt : U64}

theorem Scalar.agree (hx : x.Scalar dt) {y : Field C} (hy : y.Scalar dt)
    (start : x.sample .First = y.sample .First) (rates : x.rate = y.rate) : x = y := by
  have f (s : Stage) (i : C) (same : x.sample s = y.sample s) : x.next s i = y.next s i := by
    apply (hx s i).same
    rw [start, same, rates]
    exact hy _ _
  have two : x.sample .Second = y.sample .Second := funext fun i => f .First i start
  have three : x.sample .Third = y.sample .Third := funext fun i => f .Second i two
  have last : x.after = y.after := funext fun i => f .Third i three
  have all : x.sample = y.sample := by funext s; cases s <;> assumption
  cases x
  cases y
  rw [Field.mk.injEq]
  exact ⟨all, rates, last⟩

theorem Scalar.finite (run : x.Scalar dt) (i : C) (last : exponent (x.after i) < 2047)
    (s : Stage) : exponent (x.next s i) < 2047 := by
  have third := ((run .Third i).inputs last).2.2.2.resolve_left (by intro h; cases h)
  have second := ((run .Second i).inputs third).2.2.2.resolve_left (by intro h; cases h)
  cases s
  · exact second
  · exact third
  · exact last

end Field
end Binary64

/-- info: 'Navier.RK3Capture.Binary64.update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.update_spec

/-- info: 'Navier.RK3Capture.Binary64.Updated.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Updated.value

/-- info: 'Navier.RK3Capture.Binary64.Updated.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Updated.error

/-- info: 'Navier.RK3Capture.Binary64.Field.Scalar.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Field.Scalar.agree

/-- info: 'Navier.RK3Capture.Binary64.Field.Scalar.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Field.Scalar.finite

end
end Navier.RK3Capture
