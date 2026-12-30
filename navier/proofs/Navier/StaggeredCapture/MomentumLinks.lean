import Navier.StaggeredCapture.BinaryGhost

/-! Map the two transported neighbours to the physical ends of each link. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture (realValue)
open BinaryGhost (decode speed reflect)

namespace BinaryMomentum

variable {A C : Type} {m : Mesh A C}

/-- A periodic direction never reads either wall entry. -/
structure Boundaries (A : Type) where
  lower : A → BinaryGhost.Wall A
  upper : A → BinaryGhost.Wall A

def Boundaries.ends (e : Boundaries A) : Ends A :=
  fun b => (decode (e.lower b), decode (e.upper b))

def values (u : A → C → U64) (a : A) (i : C) := realValue (u a i)

namespace Boundaries

variable [DecidableEq A] (e : Boundaries A) (w : Walls m) (u : A → C → U64)
  (a b : A) (i : C)

/-- Each link has its lower neighbour on the left. At a cut
both ends have separate ghosts. Fixed normal faces stay in the
ordinary stencil as the zero at the seam. -/
def down : Rounded :=
  if a = b ∨ w.cut a i then .input (u a (m.prev b i))
  else if w.cut b i then reflect (u a i) (speed (e.lower b) a)
  else .input (u a (m.prev b i))

def up : Rounded :=
  if a = b ∨ w.cut a i then .input (u a i)
  else if w.cut b i then reflect (u a (m.prev b i)) (speed (e.upper b) a)
  else .input (u a i)

theorem down_target :
    (e.down w u a b i).target =
      (w.velocityLinks e.ends a b i).down (values u a (m.prev b i)) (values u a i) := by
  rw [down, Walls.velocityLinks]
  split
  · rfl
  split
  · exact BinaryGhost.target _ _ _
  · rfl

theorem up_target :
    (e.up w u a b i).target =
      (w.velocityLinks e.ends a b i).up (values u a (m.prev b i)) (values u a i) := by
  rw [up, Walls.velocityLinks]
  split
  · rfl
  split
  · exact BinaryGhost.target _ _ _
  · rfl

theorem no_sources :
    let edge := w.velocityLinks e.ends a b i
    edge.lowerSource (m.g b) = 0 ∧ edge.upperSource (m.g b) = 0 := by
  unfold Walls.velocityLinks
  split
  · exact ⟨rfl, rfl⟩
  split
  · exact ⟨BinaryGhost.no_source _ _ _, BinaryGhost.no_source _ _ _⟩
  · exact ⟨rfl, rfl⟩

variable (closed : w.Closed (values u))

include closed

/-- The real transport identity uses cyclic neighbours. Replacing
one by a tangential ghost changes neither flux. Both carriers
vanish, even if the wall is moving. -/
theorem lower_flux :
    flux (m.g b) (values u b (m.prev a i)) (values u b i)
      (e.down w u a b i).target (values u a i) =
      m.incoming (m.prev a) (values u) (values u a) b i := by
  rw [Mesh.incoming, down]
  split
  · rfl
  · rename_i tangent
    split
    · rename_i cut
      rw [w.tangential_seam _ closed a b (not_or.mp tangent).1 i cut,
        w.tangential_seam _ closed a b (not_or.mp tangent).1 i cut]
    · rfl

theorem upper_flux :
    flux (m.g b) (values u b (m.prev a i)) (values u b i)
      (values u a (m.prev b i)) (e.up w u a b i).target =
      m.incoming (m.prev a) (values u) (values u a) b i := by
  rw [Mesh.incoming, up]
  split
  · rfl
  · rename_i tangent
    split
    · rename_i cut
      rw [w.tangential_seam _ closed a b (not_or.mp tangent).1 i cut,
        w.tangential_seam _ closed a b (not_or.mp tangent).1 i cut]
    · rfl

end Boundaries
end BinaryMomentum

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Boundaries.down_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Boundaries.down_target

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Boundaries.up_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Boundaries.up_target

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Boundaries.lower_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Boundaries.lower_flux

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Boundaries.upper_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Boundaries.upper_flux

end
end Navier.StaggeredCapture
