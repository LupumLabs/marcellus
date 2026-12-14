import Mhd.Hall.Layer.Data

/-!
# Native guide stencil on transverse Hall layers

The forward edge gather centers the backward curl. After multiplication by
the sampled material, the backward scatter and forward curl center it again.
Only the normal guide component enters the resulting pair of line equations.
-/

namespace Mhd.HallLayer

open HallAdjoint (Triple hallCross)
open HallAdjoint.Periodic (Field cartesian)
open NativeHallGuide HallMidpoint

variable {n ny nz : ℕ} {m : Grid (Site n ny nz)}

/-- The two tangential components of the gathered current are centered differences. -/
theorem gathered_current_field (hw : m.wraps = cartesian n ny nz) (y z : Fin n → ℝ) :
    gatherEdges m (current m (field ny nz y z)) = fun p ↦
      (0, -((z (finRotate n p.1) - z ((finRotate n).symm p.1)) / (2 * m.spacing.1)),
        (y (finRotate n p.1) - y ((finRotate n).symm p.1)) / (2 * m.spacing.1)) := by
  funext ⟨i, j, l⟩
  simp [-finRotate_apply, -finRotate_symm_apply, gatherEdges, current, Field.ofComponents,
    Field.x, Field.y, Field.z, Module.End.mul_apply, hw, cartesian, field, Prod.ext_iff]
  constructor <;> ring

private theorem curl_scatter (hw : m.wraps = cartesian n ny nz) (u : Fin n → Triple) :
    curl m (scatter m fun p ↦ u p.1) = field ny nz
      (fun i ↦ -(((u (finRotate n i)).2.2 - (u ((finRotate n).symm i)).2.2) /
        (2 * m.spacing.1)))
      (fun i ↦ ((u (finRotate n i)).2.1 - (u ((finRotate n).symm i)).2.1) /
        (2 * m.spacing.1)) := by
  funext ⟨i, j, l⟩
  simp [-finRotate_apply, -finRotate_symm_apply, curl, scatter, Field.ofComponents,
    Field.x, Field.y, Field.z, Module.End.mul_apply, hw, cartesian, field, Prod.ext_iff]
  constructor <;> ring

private theorem pairing_guide (m : Grid (Site n ny nz)) (guide : Triple) :
    pairing m (constant guide) = constant guide := by
  rw [pairing, LinearMap.comp_apply, gatherFaces_constant]
  funext p
  simp [scatter, constant, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y, Field.z]

/-- The native guide equation reduces exactly to two coupled equations on the line. -/
theorem guidePreconditioner_field (hw : m.wraps = cartesian n ny nz)
    (k y z : Fin n → ℝ) (guide : Triple) (h : ℝ) :
    guidePreconditioner m (material ny nz k) guide h (field ny nz y z) = field ny nz
      (fun i ↦ y i - h * guide.1 / (8 * m.spacing.1 ^ 2) * bend k z i)
      (fun i ↦ z i + h * guide.1 / (8 * m.spacing.1 ^ 2) * bend k y i) := by
  change field ny nz y z - (h / 2) •
    -curl m (bilinearElectric m (material ny nz k) (field ny nz y z) (constant guide)) = _
  unfold bilinearElectric material
  rw [pairing_guide, gatherEdges_constant, gathered_current_field hw]
  let u := fun i ↦ hallCross (k i)
    (0, -((z (finRotate n i) - z ((finRotate n).symm i)) / (2 * m.spacing.1)),
      (y (finRotate n i) - y ((finRotate n).symm i)) / (2 * m.spacing.1)) guide
  change field ny nz y z - (h / 2) • -curl m (scatter m fun p ↦ u p.1) = _
  rw [curl_scatter hw]
  funext p
  simp [-finRotate_apply, -finRotate_symm_apply, field, u, hallCross, bend, flux, Prod.ext_iff]
  constructor <;> ring

end Mhd.HallLayer
