import Navier.RK3Capture.ScalarDirection

/-! The complete scalar stencil, starting from the zeroed rate in Flow. -/

namespace Navier.RK3Capture.Transport

open Aeneas Aeneas.Std Navier.StaggeredCapture
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)
open BinaryMomentum (values)
open Weighted Finset

set_option autoImplicit false
noncomputable section

variable {A C : Type} [Fintype A] {m : Mesh A C} {w : Walls m} {k : Sample}
  (p : Transport w k) (u : A → C → U64) (c : C → U64) (i : C)

def lane : BinaryMomentum.Lane :=
  ⟨0#u64, c i, k.bits, fun j => p.direction u c (p.axis j) i⟩

def slots : BinaryFlux.Slots :=
  (List.range (Fintype.card A)).map fun j => p.slot (p.axis j) i

def sourceAt := p.source.map fun q => q i

def heating := BinaryFlux.heating (p.sourceAt i)

def result := BinaryFlux.result ((p.lane u c i).result (Fintype.card A)) (p.slots i) (p.sourceAt i)

theorem sum_axes (f : A → ℝ) :
    (∑ j ∈ range (Fintype.card A), f (p.axis j)) = ∑ a, f a := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (Equiv.ofBijective _ p.order) _ _ (fun _ => rfl)

theorem slots_target :
    BinaryFlux.total (p.slots i) = ∑ a, (BinaryFlux.rate (p.slot a i)).target := by
  rw [BinaryFlux.total, slots, List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  exact p.sum_axes (fun a => (BinaryFlux.rate (p.slot a i)).target)

theorem result_target (closed : w.Closed (values u)) :
    (p.result u c i).target =
      w.sourced p.sides k.value (values u) (realValue ∘ c) p.heating i := by
  have adv := p.sum_axes fun a => ((p.direction u c a i).advect (c i)).increment.target
  have diff := p.sum_axes fun a =>
    (((p.direction u c a i).diffuse k.bits).increment (.input (c i))).target
  have zero : realValue 0#u64 = 0 := Rounded.zero_target
  rw [result, BinaryFlux.result_target, BinaryMomentum.Lane.result_target, p.slots_target]
  simp only [BinaryMomentum.Lane.target, BinaryMomentum.Lane.advect, BinaryMomentum.Lane.diffuse,
    lane, zero, zero_add, adv, diff]
  rw [show ∀ a b d e : ℝ, a + b + d + e = a + (b + e) + d by intros; ring,
    ← sum_add_distrib]
  simp only [p.advection u c _ i closed, p.diffusion]
  rfl

/-- The word left by viscosity feeds the very next wall/source
operation. Slab ownership may differ among stages. -/
def Applied (out : C → U64) : Prop :=
  ∀ i, ∃ z, (p.lane u c i).Applied (Fintype.card A) z ∧
    BinaryFlux.Applied (p.slots i) (p.sourceAt i) z (out i)

namespace Applied

variable {p u c} {out : C → U64} (h : p.Applied u c out)
include h

theorem value : out i = (p.result u c i).bits := by
  obtain ⟨z, first, last⟩ := h i
  rw [first.value] at last
  exact last.value

theorem same {other : C → U64} (also : p.Applied u c other) : out = other :=
  funext fun j => (h.value j).trans (also.value j).symm

theorem finite_iff : exponent (out i) < 2047 ↔ (p.result u c i).safe := by
  rw [h.value i, Rounded.finite_iff]

theorem error (closed : w.Closed (values u)) (finite : exponent (out i) < 2047) :
    |realValue (out i) - w.sourced p.sides k.value (values u) (realValue ∘ c) p.heating i| ≤
      (p.result u c i).radius := by
  rw [h.value i] at finite ⊢
  rw [← p.result_target u c i closed]
  exact (p.result u c i).error finite

end Applied

/-- info: 'Navier.RK3Capture.Transport.result_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result_target

/-- info: 'Navier.RK3Capture.Transport.Applied.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Applied.same

/-- info: 'Navier.RK3Capture.Transport.Applied.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Applied.finite_iff

/-- info: 'Navier.RK3Capture.Transport.Applied.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Applied.error

end
end Navier.RK3Capture.Transport
