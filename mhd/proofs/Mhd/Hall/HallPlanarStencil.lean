import Mhd.Hall.HallMidpointDirectional

/-!
# Scalar Hall stencil for an axial field on a periodic cube

The field is independent of the axial coordinate. The integer stencil retains
the unnormalized centered differences and transverse smoothing. Its factor
of 64 comes from two centered differences and four averages. The axial guide
drops out because the centered differences in distinct directions commute.
-/

namespace Mhd.HallPlanarPair

open HallAdjoint (Triple hallCross)
open HallAdjoint.Periodic (cartesian Field)
open HallMidpoint NativeHallGuide

abbrev Site (n : ℕ) := Fin n × Fin n × Fin n
abbrev Plane (n : ℕ) := Fin n → Fin n → ℤ

noncomputable def grid (n : ℕ) (d : ℝ) (hd : 0 < d) : Grid (Site n) :=
  ⟨cartesian n n n, (d, d, d), hd, hd, hd⟩

variable {n : ℕ}

def dx (f : Plane n) : Plane n :=
  fun i j ↦ f (finRotate n i) j - f ((finRotate n).symm i) j

def dy (f : Plane n) : Plane n :=
  fun i j ↦ f i (finRotate n j) - f i ((finRotate n).symm j)

def sx (f : Plane n) : Plane n :=
  fun i j ↦ f (finRotate n i) j + 2 * f i j + f ((finRotate n).symm i) j

def sy (f : Plane n) : Plane n :=
  fun i j ↦ f i (finRotate n j) + 2 * f i j + f i ((finRotate n).symm j)

def stencil (f : Plane n) : Plane n :=
  dx (dy f * sx (sy f)) - dy (dx f * sx (sy f))

noncomputable def axial (f : Plane n) (a G : ℝ) : Density (Site n) :=
  fun p ↦ (0, 0, a * f p.1 p.2.1 + G)

variable (d : ℝ) (hd : 0 < d) (f : Plane n) (a G : ℝ)

private theorem gathered_current :
    gatherEdges (grid n d hd) (current (grid n d hd) (axial f a G)) =
      fun p ↦ (a * d⁻¹ * dy f p.1 p.2.1 / 2, -(a * d⁻¹ * dx f p.1 p.2.1 / 2), 0) := by
  funext ⟨i,j,k⟩
  simp [-finRotate_apply, -finRotate_symm_apply, gatherEdges, current, Field.ofComponents, Field.x, Field.y, Field.z, grid, cartesian,
    Module.End.mul_apply, axial, dx, dy, Prod.ext_iff]
  all_goals (repeat' apply And.intro) <;> ring

private theorem gathered_pairing :
    gatherEdges (grid n d hd) (pairing (grid n d hd) (axial f a G)) =
      fun p ↦ (0, 0, a * sx (sy f) p.1 p.2.1 / 16 + G) := by
  funext ⟨i,j,k⟩
  simp [-finRotate_apply, -finRotate_symm_apply, gatherEdges, pairing, scatter, gatherFaces, Field.ofComponents, Field.x, Field.y,
    Field.z, grid, cartesian, Module.End.mul_apply, axial, sx, sy, Prod.ext_iff]
  ring

private theorem scattered_rate (u v : Fin n → Fin n → ℝ) :
    -curl (grid n d hd) (scatter (grid n d hd) fun p ↦ (u p.1 p.2.1, v p.1 p.2.1, 0)) =
      fun p ↦ (0, 0, d⁻¹ / 2 *
        ((u p.1 (finRotate n p.2.1) - u p.1 ((finRotate n).symm p.2.1)) -
         (v (finRotate n p.1) p.2.1 - v ((finRotate n).symm p.1) p.2.1))) := by
  funext ⟨i,j,k⟩
  simp [-finRotate_apply, -finRotate_symm_apply, curl, scatter, Field.ofComponents, Field.x, Field.y, Field.z, grid, cartesian,
    Module.End.mul_apply, Prod.ext_iff]
  ring

/-- Exact unnormalized integer formula for the native Hall rate at unit material. -/
theorem axial_rate :
    rate (grid n d hd) (fun _ ↦ 1) (axial f a G) =
    axial (stencil f) (a ^ 2 * d⁻¹ ^ 2 / 64) 0 := by
  unfold rate electricField
  rw [gathered_current, gathered_pairing]
  let u := fun i j ↦ -(a * d⁻¹ * dx f i j / 2) * (a * sx (sy f) i j / 16 + G)
  let v := fun i j ↦ -(a * d⁻¹ * dy f i j / 2) * (a * sx (sy f) i j / 16 + G)
  refine Eq.trans ?_ ((scattered_rate d hd u v).trans ?_)
  · apply congrArg (fun b ↦ -curl (grid n d hd) (scatter (grid n d hd) b))
    funext ⟨i,j,k⟩
    simp [u, v, hallCross]
  · funext ⟨i,j,k⟩
    simp [axial, stencil, u, v, dx, dy]
    ring

/-- A planar integer primitive realizes a periodic native curl at any spacing. -/
theorem axial_mem_range (x y : Plane n)
    (hp : ∀ i j, y (finRotate n i) j - y i j - (x i (finRotate n j) - x i j) = f i j) :
    axial f a 0 ∈ LinearMap.range (curl (grid n d hd)) := by
  refine ⟨fun p ↦ (a * d * x p.1 p.2.1, a * d * y p.1 p.2.1, 0), ?_⟩
  funext ⟨i,j,k⟩
  simp [-finRotate_apply, -finRotate_symm_apply, curl, Field.ofComponents, Field.x, Field.y, Field.z, grid, cartesian, axial]
  rw [← hp]
  push_cast
  field_simp

end Mhd.HallPlanarPair
