import Navier.StaggeredCapture.ViscosityRow
import Navier.StaggeredCapture.RoundedFold
import Navier.StaggeredCapture.BinaryDivergence

/-! Binary64 diffusion in axis order, kept separate from the running rate. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Op overflow)
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)
open DivergenceRow
open BinaryDivergence (byte)

namespace BinaryViscosity

structure Axis where
  rate : Rounded
  down : Rounded
  up : Rounded

def Axis.increment (a : Axis) (own : Rounded) :=
  ViscosityRow.term Rounded.add Rounded.sub Rounded.mul a.rate a.down own a.up

def run {d : Usize} (out own : Slice U64) (rates : Std.Array U64 d) (lo hi : Rows U64 d) :=
  stencil.viscosity_row BinaryGradient.cp byte (plus Op.add.word) BinaryGradient.sub
    BinaryGradient.mul (access U64) out own rates (read lo hi)

variable (own : Rounded) (v : ℕ → Axis)

def sum := Rounded.fold Rounded.zero (fun a => (v a).increment own)

/-- All the directional increments use the same center slice,
including at a tangential wall. -/
def Applied (n : ℕ) (before after : U64) : Prop :=
  ∃ (d : Usize) (rates : Std.Array U64 d) (lo hi : Rows U64 d)
      (out center result : Slice U64) (i : ℕ),
    d.val = n ∧ out.val.length ≤ center.val.length ∧
    covers lo out.val.length ∧ covers hi out.val.length ∧
    run out center rates lo hi = ok result ∧ i < out.val.length ∧
    center.val[i]! = own.bits ∧ out.val[i]! = before ∧ result.val[i]! = after ∧
    ∀ a < n, rates.val[a]! = (v a).rate.bits ∧ face lo i a = (v a).down.bits ∧
      face hi i a = (v a).up.bits

theorem sum_target (n : ℕ) :
    (sum own v n).target = ∑ a ∈ Finset.range n, ((v a).increment own).target := by
  rw [sum, Rounded.fold_target, Rounded.zero_target, zero_add]

theorem sum_safe (n : ℕ) : (sum own v n).safe ↔ ∀ a < n,
    ((v a).increment own).safe ∧
      |(sum own v a).value + ((v a).increment own).value| < overflow := by
  unfold sum
  rw [Rounded.fold_safe, and_iff_right (show Rounded.zero.safe by
    change exponent 0#u64 < 2047; decide)]

namespace Applied

variable {own v} {n : ℕ} {x y : U64} (h : Applied own v n x y)
include h

theorem value : y = Op.add.word x (sum own v n).bits := by
  obtain ⟨d, rates, lo, hi, out, center, result, i, rfl, room, left, right, call,
    inside, u, rfl, rfl, axes⟩ := h
  have full := ViscosityRow.map BinaryGradient.cp Op.add.word Op.sub.word Op.mul.word 0#u64
    center rates lo hi byte BinaryDivergence.init out room left right
  change run out center rates lo hi ⦃ y => _ ⦄ at full
  rw [call, spec_ok] at full
  rw [full.2 i inside, ViscosityRow.lane]
  apply congrArg (Op.add.word _)
  refine Rounded.fold_bits Rounded.zero (fun a => (v a).increment own) ?_
  intro a ha
  obtain ⟨r, l, h⟩ := axes a ha
  rw [ViscosityRow.direction, u, r, l, h]
  rfl

theorem same {z : U64} (other : Applied own v n x z) : y = z :=
  h.value.trans other.value.symm

theorem finite_iff : exponent y < 2047 ↔
    exponent x < 2047 ∧ (sum own v n).safe ∧
      |realValue x + (sum own v n).value| < overflow := by
  rw [h.value, Op.finite_iff, Rounded.finite_iff,
    and_iff_right (Or.inl (by decide : Op.add ≠ .div))]
  rfl

theorem error (finite : exponent y < 2047) :
    |realValue y - (realValue x + ∑ a ∈ Finset.range n, ((v a).increment own).target)| ≤
      ((Rounded.input x).add (sum own v n)).radius := by
  rw [h.value] at finite ⊢
  rw [← sum_target]
  exact ((Rounded.input x).add (sum own v n)).error finite

end Applied
end BinaryViscosity

/-- info: 'Navier.StaggeredCapture.BinaryViscosity.sum_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryViscosity.sum_safe

/-- info: 'Navier.StaggeredCapture.BinaryViscosity.Applied.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryViscosity.Applied.same

/-- info: 'Navier.StaggeredCapture.BinaryViscosity.Applied.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryViscosity.Applied.finite_iff

/-- info: 'Navier.StaggeredCapture.BinaryViscosity.Applied.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryViscosity.Applied.error

end
end Navier.StaggeredCapture
