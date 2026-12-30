import Navier.StaggeredCapture.MomentumLinks
import Navier.StaggeredCapture.BinaryMomentum

/-! One physical axis of the binary64 momentum rate on the staggered mesh. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture (realValue)
open Navier.ExactRoundCapture (Op)
open Navier.SourceProofs.Word (exponent)

namespace BinaryMomentum

theorem Axis.transport (x : Axis) (u : U64) :
    (x.advect u).increment.target =
      flux (realValue x.g) (realValue x.lo₀) (realValue x.lo₁) x.down.target (realValue u) -
      flux (realValue x.g) (realValue x.hi₀) (realValue x.hi₁) (realValue u) x.up.target := by
  change (factor x.g).target *
    ((realValue x.lo₀ + realValue x.lo₁) * (x.down.target + realValue u) -
      (realValue x.hi₀ + realValue x.hi₁) * (realValue u + x.up.target)) = _
  rw [factor_target]
  unfold flux
  ring

theorem Axis.diffusion (x : Axis) (u nu : U64) :
    ((x.diffuse nu).increment (.input u)).target =
      realValue nu * (realValue x.g)^2 *
        ((x.up.target - realValue u) + (x.down.target - realValue u)) := by
  rw [pow_two]
  rfl

variable {A C : Type} [Fintype A] {m : Mesh A C} {g : A → U64}

/-- The same permutation of the axes and stored inverse spacings
serve both passes and all components on a slab. -/
structure Grid (m : Mesh A C) (g : A → U64) where
  walls : Boundaries A
  order : Fin (Fintype.card A) ≃ A
  spacing : ∀ a, realValue (g a) = m.g a
  normal : ∀ a, 0 < exponent (Op.mul.word (g a) (g a)) ∧
    exponent (Op.mul.word (g a) (g a)) < 2047

namespace Grid

variable (p : Grid m g) [DecidableEq A] (w : Walls m) (u : A → C → U64) (a b : A) (i : C)

/-- Carriers straddle the moving face. When a normal upper face
is a ghost, it aliases the pinned lower face in the cyclic model. -/
def direction : Axis :=
  let j := m.next b i
  ⟨g b, p.walls.down w u a b i, p.walls.up w u a b j,
    u b (m.prev a i), u b i, u b (m.prev a j), u b j⟩

theorem factor_free :
    ((p.direction w u a b i).advect (u a i)).quarter.radius = 0 :=
  factor_radius (p.normal b).1 (p.normal b).2

theorem transport (closed : w.Closed (values u)) :
    ((p.direction w u a b i).advect (u a i)).increment.target =
      m.incoming (m.prev a) (values u) (values u a) b i -
        m.incoming (m.prev a) (values u) (values u a) b (m.next b i) := by
  rw [Axis.transport]
  simp only [direction, p.spacing]
  congr 1
  · exact p.walls.lower_flux w u a b i closed
  · have top := p.walls.upper_flux w u a b (m.next b i) closed
    rw [show m.prev b (m.next b i) = i from (m.next b).symm_apply_apply i] at top
    exact top

theorem diffusion (nu : U64) :
    let e := w.velocityLinks p.walls.ends a b
    let y := values u a
    (((p.direction w u a b i).diffuse nu).increment (.input (u a i))).target =
      (e i).rightRate (realValue nu) (m.g b) (y (m.prev b i)) (y i) +
      (e (m.next b i)).leftRate (realValue nu) (m.g b) (y i) (y (m.next b i)) := by
  dsimp only
  rw [Axis.diffusion]
  simp only [direction, p.spacing, p.walls.up_target, p.walls.down_target,
    show m.prev b (m.next b i) = i from (m.next b).symm_apply_apply i,
    Link.rightRate, Link.leftRate, (p.walls.no_sources w a b i).1,
    (p.walls.no_sources w a b (m.next b i)).2, values]
  ring

end Grid
end BinaryMomentum

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Grid.factor_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Grid.factor_free

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Grid.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Grid.transport

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Grid.diffusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Grid.diffusion

end
end Navier.StaggeredCapture
