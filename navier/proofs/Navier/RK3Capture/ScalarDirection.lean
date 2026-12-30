import Navier.RK3Capture.Inflow
import Navier.StaggeredCapture.MomentumDirection
import Navier.StaggeredCapture.ScalarInjection

/-! Scalar transport reuses the momentum stencils with the same carrier twice. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Navier.StaggeredCapture
open Navier.ExactSumCapture (realValue)
open BinaryMomentum (values)
open Weighted

set_option autoImplicit false
noncomputable section

variable {k : Sample}

namespace Inflow.End

def heldWord : End k → Option U64
  | .held w _ => some w.bits
  | _ => none

def injection (g : U64) : End k → Option Rounded
  | .flux q =>
    if q.value = 0 then none else some ((Rounded.input q.bits).mul (.input g))
  | _ => none

theorem reflect (e : End k) (x : U64) :
    (BinaryGhost.reflect x e.heldWord).target = e.side.ghost (realValue x) := by
  cases e <;> rfl

theorem product_target (e : End k) (g : U64) :
    (BinaryFlux.rate (e.injection g)).target = e.side.source (realValue g) := by
  cases e with
  | flux q =>
    by_cases z : q.value = 0
    · simp [side, Side.source, injection, z, BinaryFlux.rate, Rounded.zero_target]
    · rw [injection, if_neg z]
      rfl
  | _ => exact Rounded.zero_target

end Inflow.End

variable {A C : Type} [Fintype A] {m : Mesh A C} {w : Walls m}

/-- Fixed throughout the three stages. No cell is incident to
both ends of one axis. A present zero source selects the sourced path. -/
structure Transport (w : Walls m) (k : Sample) where
  axis : ℕ → A
  order : Function.Bijective (fun i : Fin (Fintype.card A) => axis i.val)
  g : A → U64
  spacing : ∀ a, realValue (g a) = m.g a
  separate : ∀ a i, w.cut a i → ¬ w.cut a (m.next a i)
  boundary : A → Inflow.Axis k
  source : Option (C → U64)

namespace Transport

variable (p : Transport w k) (u : A → C → U64) (c : C → U64) (a : A) (i : C)

def lower : Inflow.End k := ((p.boundary a).map Inflow.Pair.lower).getD .insulated
def upper : Inflow.End k := ((p.boundary a).map Inflow.Pair.upper).getD .insulated
def sides := Inflow.sides ∘ p.boundary

theorem ends : p.sides a = ((p.lower a).side, (p.upper a).side) := by
  simp only [sides, Function.comp_apply, lower, upper]
  cases p.boundary a <;> rfl

def direction : BinaryMomentum.Axis :=
  let j := m.next a i
  let down := if w.cut a i then BinaryGhost.reflect (c i) (p.lower a).heldWord
    else Rounded.input (c (m.prev a i))
  let up := if w.cut a j then BinaryGhost.reflect (c i) (p.upper a).heldWord
    else Rounded.input (c j)
  ⟨p.g a, down, up, u a i, u a i, u a j, u a j⟩

def slot : Option Rounded :=
  if w.cut a i then (p.lower a).injection (p.g a)
  else if w.cut a (m.next a i) then (p.upper a).injection (p.g a)
  else none

/-- At a cut the scalar may see a held ghost, but its face
carrier is the zero normal velocity on both copies of the seam. -/
theorem advection (closed : w.Closed (values u)) :
    ((p.direction u c a i).advect (c i)).increment.target =
      m.incoming id (values u) (realValue ∘ c) a i -
        m.incoming id (values u) (realValue ∘ c) a (m.next a i) := by
  rw [BinaryMomentum.Axis.transport]
  simp only [direction, p.spacing, Mesh.incoming, id_eq, Function.comp_apply,
    show m.prev a (m.next a i) = i from (m.next a).symm_apply_apply i]
  congr 1
  · split
    · rename_i cut
      rw [show realValue (u a i) = 0 from closed a i cut, closed a i cut]
      simp [flux]
    · rfl
  · split
    · rename_i cut
      rw [show realValue (u a (m.next a i)) = 0 from closed a _ cut, closed a _ cut]
      simp [flux]
    · rfl

theorem incident :
    (BinaryFlux.rate (p.slot a i)).target =
      (w.scalarLinks p.sides a i).lowerSource (m.g a) +
      (w.scalarLinks p.sides a (m.next a i)).upperSource (m.g a) := by
  by_cases lo : w.cut a i
  · simp [slot, lo, p.separate a i lo, Inflow.End.product_target, p.spacing,
      Walls.scalarLinks, p.ends, Link.lowerSource, Link.upperSource]
  · by_cases hi : w.cut a (m.next a i)
    · simp [slot, lo, hi, Inflow.End.product_target, p.spacing, Walls.scalarLinks, p.ends,
        Link.lowerSource, Link.upperSource]
    · simp [slot, lo, hi, Walls.scalarLinks, Link.lowerSource, Link.upperSource,
        BinaryFlux.rate, Rounded.zero_target]

theorem diffusion :
    let e := w.scalarLinks p.sides a
    let y := realValue ∘ c
    (((p.direction u c a i).diffuse k.bits).increment (.input (c i))).target +
        (BinaryFlux.rate (p.slot a i)).target =
      (e i).rightRate k.value (m.g a) (y (m.prev a i)) (y i) +
      (e (m.next a i)).leftRate k.value (m.g a) (y i) (y (m.next a i)) := by
  dsimp only
  rw [BinaryMomentum.Axis.diffusion, p.incident]
  cases lo : w.cut a i <;> cases hi : w.cut a (m.next a i) <;>
    simp only [direction, p.spacing, lo, hi, Bool.false_eq_true, ↓reduceIte, Inflow.End.reflect,
      Function.comp_apply, Link.rightRate, Link.leftRate, Walls.scalarLinks, p.ends, Link.down,
      Link.up, Sample.value, Rounded.input] <;> ring

end Transport

/-- info: 'Navier.RK3Capture.Transport.advection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transport.advection

/-- info: 'Navier.RK3Capture.Transport.incident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transport.incident

/-- info: 'Navier.RK3Capture.Transport.diffusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transport.diffusion

end
end Navier.RK3Capture
