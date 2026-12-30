import Navier.StaggeredCapture.BinaryConvection
import Navier.StaggeredCapture.BinaryViscosity
import Navier.StaggeredCapture.QuarterSpacing

/-! From the rounded applied push to the full pre-projection rate. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Op addCost overflow)
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)
open Finset

namespace BinaryMomentum

/-- Both passes read the same spacing and transported neighbours.
At a wall the latter can include rounded ghost values. -/
structure Axis where
  g : U64
  down : Rounded
  up : Rounded
  lo₀ : U64
  lo₁ : U64
  hi₀ : U64
  hi₁ : U64

def Axis.advect (a : Axis) (u : U64) : BinaryConvection.Axis :=
  ⟨factor a.g, a.down, .input u, a.up, .input a.lo₀, .input a.lo₁,
    .input a.hi₀, .input a.hi₁⟩

def Axis.diffuse (a : Axis) (nu : U64) : BinaryViscosity.Axis :=
  let g := Rounded.input a.g
  ⟨(Rounded.input nu).mul (g.mul g), a.down, a.up⟩

structure Lane where
  push : U64
  own : U64
  nu : U64
  direction : ℕ → Axis

namespace Lane

variable (x : Lane)

def advect (a : ℕ) := (x.direction a).advect x.own
def diffuse (a : ℕ) := (x.direction a).diffuse x.nu

def transport := BinaryConvection.result (.input x.push) x.advect
def diffusion := BinaryViscosity.sum (.input x.own) x.diffuse
def result (n : ℕ) := (x.transport n).add (x.diffusion n)

/-- The intermediate word is the output of the last convection
pass and the input of the single diffusion pass. -/
def Applied (n : ℕ) (y : U64) : Prop :=
  ∃ z, BinaryConvection.Sweep (.input x.push) x.advect n z ∧
    BinaryViscosity.Applied (.input x.own) x.diffuse n z y

def Safe (n : ℕ) : Prop :=
  exponent x.push < 2047 ∧
    (∀ a < n, (x.advect a).increment.safe ∧
      |(x.transport a).value + (x.advect a).increment.value| < overflow) ∧
    (∀ a < n, ((x.diffuse a).increment (.input x.own)).safe ∧
      |(x.diffusion a).value + ((x.diffuse a).increment (.input x.own)).value| < overflow) ∧
    |(x.transport n).value + (x.diffusion n).value| < overflow

def target (n : ℕ) :=
  realValue x.push + (∑ a ∈ range n, (x.advect a).increment.target) +
    ∑ a ∈ range n, ((x.diffuse a).increment (.input x.own)).target

theorem result_target (n : ℕ) : (x.result n).target = x.target n := by
  change (x.transport n).target + (x.diffusion n).target = _
  rw [transport, BinaryConvection.result, Rounded.fold_target, diffusion,
    BinaryViscosity.sum_target]
  rfl

theorem result_radius (n : ℕ) :
    (x.result n).radius =
      addCost (x.transport n).value (x.diffusion n).value +
        ((∑ a ∈ range n, Rounded.charge (.input x.push) (fun j => (x.advect j).increment) a) +
          ∑ a ∈ range n, Rounded.charge .zero
            (fun j => (x.diffuse j).increment (.input x.own)) a) := by
  change _ + ((x.transport n).radius + (x.diffusion n).radius) = _
  simp only [transport, BinaryConvection.result, diffusion, BinaryViscosity.sum, Rounded.fold_radius,
    show (Rounded.input x.push).radius = 0 by rfl, show Rounded.zero.radius = 0 by rfl, zero_add]

namespace Applied

variable {x} {n : ℕ} {y : U64} (h : x.Applied n y)
include h

theorem value : y = (x.result n).bits := by
  obtain ⟨z, adv, diff⟩ := h
  rw [diff.value, adv.value]
  rfl

theorem same {z : U64} (other : x.Applied n z) : y = z := h.value.trans other.value.symm

theorem finite_iff : exponent y < 2047 ↔ x.Safe n := by
  obtain ⟨z, adv, diff⟩ := h
  rw [diff.finite_iff, adv.finite_iff, BinaryViscosity.sum_safe, adv.value, and_assoc]
  rfl

theorem error (finite : exponent y < 2047) :
    |realValue y - x.target n| ≤ (x.result n).radius := by
  rw [h.value] at finite ⊢
  rw [← result_target]
  exact (x.result n).error finite

end Applied
end Lane
end BinaryMomentum

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Lane.result_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Lane.result_target

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Lane.result_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Lane.result_radius

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Lane.Applied.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Lane.Applied.same

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Lane.Applied.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Lane.Applied.finite_iff

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Lane.Applied.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Lane.Applied.error

end
end Navier.StaggeredCapture
