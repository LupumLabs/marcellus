import Navier.StaggeredCapture.FluxRow
import Navier.StaggeredCapture.SourcedRow

/-! A missing source leaves the selected wall additions in axis order. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture
open Navier.ExactRoundCapture (Op)
open Navier.SourceProofs.Word (exponent)

set_option autoImplicit false
noncomputable section

namespace BinaryFlux

/-- One slot per axis. An active flux whose product rounds to
zero is still an addition. An unselected wall is not. -/
abbrev Slots := List (Option Rounded)

def rate (slot : Option Rounded) := slot.getD Rounded.zero

def update (x : Rounded) : Option Rounded → Rounded
  | none => x
  | some r => x.add r

def ordered (x : Rounded) (slots : Slots) := slots.foldl update x

theorem ordered_target (x : Rounded) (slots : Slots) :
    (ordered x slots).target = x.target + (slots.map fun r => (rate r).target).sum := by
  induction slots generalizing x with
  | nil => simp [ordered]
  | cons a xs ih =>
    rw [ordered, List.foldl_cons, ← ordered, ih, List.map_cons, List.sum_cons, ← add_assoc]
    cases a with
    | none => simp [update, rate, Rounded.zero_target]
    | some r => rfl

/-- The other planes visited in the row leave this lane untouched. -/
theorem plane (out result : Slice U64) (r : U64) (fixed : Option Usize) (wall : Usize)
    (fits : fixed = none → wall.val < out.val.length)
    (call : FluxRow.applyPlane BinaryGradient.cp Op.add.word out r fixed wall = ok result)
    (i : ℕ) (inside : i < out.val.length) :
    result.val[i]! = if (fixed.map UScalar.val).getD i = wall.val then Op.add.word out.val[i]! r
      else out.val[i]! := by
  have full := FluxRow.map BinaryGradient.cp Op.add.word out r fixed wall fits
  rw [call, spec_ok] at full
  exact full.2 i inside

def Hit (r : Rounded) (before after : U64) : Prop :=
  ∃ (out result : Slice U64) (fixed : Option Usize) (wall : Usize) (i : ℕ),
    i < out.val.length ∧ (fixed.map UScalar.val).getD i = wall.val ∧
    FluxRow.applyPlane BinaryGradient.cp Op.add.word out r.bits fixed wall = ok result ∧
    out.val[i]! = before ∧ result.val[i]! = after

theorem Hit.value {r : Rounded} {x y : U64} (hit : Hit r x y) : y = Op.add.word x r.bits := by
  obtain ⟨out, result, fixed, wall, i, inside, selected, call, rfl, rfl⟩ := hit
  have fits : fixed = none → wall.val < out.val.length := by
    rintro rfl
    rw [← selected]
    exact inside
  rw [plane _ _ _ _ _ fits call i inside, if_pos selected]

inductive Sweep : U64 → Slots → U64 → Prop where
  | done (x : U64) : Sweep x [] x
  | skip {x y slots} (rest : Sweep x slots y) : Sweep x (none :: slots) y
  | add {x y z r slots} (hit : Hit r x y) (rest : Sweep y slots z) :
      Sweep x (some r :: slots) z

theorem Sweep.value {x y : U64} {slots : Slots} (s : Sweep x slots y)
    (base : Rounded) (start : x = base.bits) : y = (ordered base slots).bits := by
  induction s generalizing base with
  | done => exact start
  | skip _ ih => exact ih base start
  | @add _ _ _ r _ hit _ ih =>
    apply ih (base.add r)
    rw [hit.value, start]
    rfl

end BinaryFlux

/-- info: 'Navier.StaggeredCapture.BinaryFlux.ordered_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryFlux.ordered_target

/-- info: 'Navier.StaggeredCapture.BinaryFlux.Sweep.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryFlux.Sweep.value

end
end Navier.StaggeredCapture
