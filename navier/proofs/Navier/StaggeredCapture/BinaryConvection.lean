import Navier.StaggeredCapture.ConvectionRow
import Navier.StaggeredCapture.RoundedFold

/-! From the in-place Rust calls to the ordered sum of rounded convective increments. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Op overflow)
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)
open ConvectionRow (Samples sample covers access read)

namespace BinaryConvection

structure Axis where
  quarter : Rounded
  samples : Samples Rounded

def Axis.increment (v : Axis) : Rounded :=
  ConvectionRow.term Rounded.add Rounded.sub Rounded.mul v.quarter v.samples

def run (rows : Samples (Slice U64)) (quarter : U64) (out : Slice U64) :=
  stencil.convection_row BinaryGradient.cp (DivergenceRow.plus Op.add.word)
    BinaryGradient.sub BinaryGradient.mul (access U64) out quarter (read rows)

/-- One lane in a captured directional update. Each operand is
identified by its bits, including the sign of a zero. -/
def Applied (v : Axis) (before after : U64) : Prop :=
  ∃ (rows : Samples (Slice U64)) (out result : Slice U64) (i : ℕ),
    covers rows out.val.length ∧ run rows v.quarter.bits out = ok result ∧
    i < out.val.length ∧ sample rows i = v.samples.map Rounded.bits ∧
    out.val[i]! = before ∧ result.val[i]! = after

theorem Applied.value {v : Axis} {before after : U64} (h : Applied v before after) :
    after = Op.add.word before v.increment.bits := by
  obtain ⟨rows, out, result, i, room, call, inside, slots, rfl, rfl⟩ := h
  have full := ConvectionRow.map rows BinaryGradient.cp Op.add.word Op.sub.word Op.mul.word
    v.quarter.bits out room
  change run rows v.quarter.bits out ⦃ y => _ ⦄ at full
  rw [call, spec_ok] at full
  rw [full.2 i inside, slots]
  rfl

variable (push : Rounded) (v : ℕ → Axis)

/-- Each axis adds to the word left by the previous axis. -/
inductive Sweep : ℕ → U64 → Prop where
  | start : Sweep 0 push.bits
  | next {n : ℕ} {x y : U64} (prior : Sweep n x) (step : Applied (v n) x y) :
      Sweep (n+1) y

def result := Rounded.fold push (fun a => (v a).increment)

namespace Sweep

variable {push v} {n : ℕ} {y : U64} (s : Sweep push v n y)
include s

theorem value : y = (result push v n).bits := by
  induction s with
  | start => rfl
  | next _ step ih =>
    rw [step.value, ih]
    rfl

theorem same {z : U64} (other : Sweep push v n z) : y = z := s.value.trans other.value.symm

theorem finite_iff : exponent y < 2047 ↔
    push.safe ∧ ∀ a < n, (v a).increment.safe ∧
      |(result push v a).value + (v a).increment.value| < overflow := by
  rw [s.value, Rounded.finite_iff]
  exact Rounded.fold_safe _ _ _

theorem error (finite : exponent y < 2047) :
    |realValue y - (push.target + ∑ a ∈ Finset.range n, (v a).increment.target)| ≤
      push.radius + ∑ a ∈ Finset.range n, Rounded.charge push (fun j => (v j).increment) a := by
  rw [s.value] at finite ⊢
  simpa only [result, Rounded.fold_target, Rounded.fold_radius] using
    (result push v n).error finite

end Sweep
end BinaryConvection

/-- info: 'Navier.StaggeredCapture.BinaryConvection.Applied.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryConvection.Applied.value

/-- info: 'Navier.StaggeredCapture.BinaryConvection.Sweep.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryConvection.Sweep.same

/-- info: 'Navier.StaggeredCapture.BinaryConvection.Sweep.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryConvection.Sweep.finite_iff

/-- info: 'Navier.StaggeredCapture.BinaryConvection.Sweep.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryConvection.Sweep.error

end
end Navier.StaggeredCapture
